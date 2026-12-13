//! Instrument readings a thread that is **not** the worker can sample while the
//! worker is still running.
//!
//! # The problem this exists for
//!
//! Every diagnostic instrument in this workspace follows the same shape: an
//! opt-in `Cell<bool>` collection flag, a thread-local accumulator, a
//! `*Guard::enable()` that arms it, and a `last_*()` reader — see
//! `crate::cdclt::TheoryLayerStatsGuard`, [`crate::BvLayerStatsGuard`],
//! `crate::DlOnlineStatsGuard`, `crate::FrontDoorStatsGuard`,
//! `crate::RouteAttributionGuard`. The accumulator is thread-local to the
//! thread that ran the stage, and the snapshot is published when the stage
//! returns.
//!
//! Both halves fail together under a wall-clock watchdog. `axeyum-bench`'s
//! `smtcomp_cli` runs the whole pipeline on a worker thread and enforces the
//! budget from the main thread, because the soft deadline inside the solve
//! cannot see the ingest stage. When the watchdog fires, the worker has not
//! returned — so no snapshot was ever published — and the watchdog is on
//! another thread — so it could not read one anyway. The runs that most need
//! the numbers are precisely the runs that report none: 22 of 33 lost `QF_LRA`
//! files printed no theory-layer line at all, and 3 of 5 traced `QF_IDL`
//! timeouts hit the same path.
//!
//! A [`LiveInstruments`] board is the shared half. The harness creates one,
//! [`install`]s it on the worker thread, and every instrument that already has
//! a publish point mirrors its reading onto it. The watchdog samples the board
//! from wherever it is.
//!
//! # What a sample is, and what it is never
//!
//! Every sample carries [`Sampled`], which says whether the reading is the
//! instrument's finished answer or a state the search happened to be in. A
//! consumer must **label a mid-flight reading as partial** wherever it presents
//! it: a truncated count that reads like a complete one is worse than no count,
//! because somebody will divide by it. Nothing sampled here is a rate's
//! denominator.
//!
//! # Cost
//!
//! Nothing is installed unless a caller installs it, and [`publish_live`] tests
//! one thread-local `Cell<bool>` and returns when nothing is. Every publish site
//! additionally sits inside its own instrument's existing collection flag, so a
//! default run reaches none of them. There is deliberately no atomic per counter
//! increment: instruments mirror whole snapshots at stage boundaries (and, for
//! the one search loop long enough to need it, on a fixed iteration cadence —
//! see `axeyum_cnf::NativeLayerStatsMirror`), because a shared write on the
//! propagation path would perturb the very timings the instrument reports.
//!
//! # Adding an instrument
//!
//! Give it a name in [`instrument`], call [`publish_live`] wherever it already
//! publishes its thread-local snapshot, and read it back with
//! [`LiveInstruments::sample`]. Nothing else is needed: the board stores any
//! `Any + Send + Sync` value, so an instrument keeps its own typed snapshot
//! rather than being flattened into a counter map that would lose the fields a
//! typed renderer already knows how to print.

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

/// The instrument names this workspace publishes, as a closed vocabulary.
///
/// `&'static str` constants rather than free text, for the same reason
/// `crate::route_trace`'s route labels are: a name is matched against on the
/// reading side, and a typo would be an instrument that silently never appears
/// rather than a compile error.
pub mod instrument {
    /// [`crate::layers::TheoryLayerStats`] from a completed CDCL(T) search.
    pub const THEORY_LAYER: &str = "theory-layer";
    /// The `axeyum_cnf::NativeLayerStatsMirror` a *running* native CDCL(T)
    /// search writes to. Sampled through `crate::live_theory_layer_stats`,
    /// which resolves it against [`THEORY_LAYER`] and hands back one answer.
    pub const THEORY_LAYER_MIRROR: &str = "theory-layer-mirror";
    /// The theory-side `crate::theory_interface::TheoryEngineCounters` a running
    /// search's adapter mirrors; the native core cannot read them itself,
    /// because the theory is mutably borrowed by the search at the flush point.
    pub const THEORY_ENGINE_MIRROR: &str = "theory-engine-mirror";
    /// [`crate::BvLayerStats`] from a completed `sat-bv` check.
    pub const BV_LAYER: &str = "bv-layer";
    /// `crate::FrontDoorStats` as of the last completed parse.
    pub const FRONT_DOOR: &str = "front-door";
    /// `(Duration, u64)`: cumulative `dl_online` call time and call count.
    pub const DL_ONLINE: &str = "dl-online";
    /// `crate::RouteTrace` as of the last recorded route attempt.
    pub const ROUTE: &str = "route";
    /// `crate::AbvStats` as of the last `QF_ABV` array-route recording site.
    ///
    /// Always sampled [`super::Sampled::InFlight`]: the array routes publish
    /// between recording sites, not at a stage boundary, which is the whole
    /// point — the route that spends a lost `QF_ABV` file's budget is the one
    /// that never reaches a boundary to publish at.
    pub const ABV: &str = "abv";
    /// The `crate::layers::BvStageMirror` a *running* `sat-bv` check writes to
    /// at every stage boundary. [`BV_LAYER`] is published only when the check
    /// RETURNS, so a check killed inside bit-blasting or inside the SAT search
    /// — which is every `sat-bv` file we lose — publishes nothing there.
    /// Sampled through `crate::live_bv_layer_stats`, which resolves it against
    /// [`BV_LAYER`] and also reports which stages had been reached.
    pub const BV_LAYER_MIRROR: &str = "bv-layer-mirror";
    /// The `crate::config_registry::ConfigTraceMirror` a running query's
    /// `note_consulted` / `note_crossed` calls write to. The registry itself is
    /// static, so only the consulted/crossed sets need a cross-thread home;
    /// `crate::live_config_trace_line` renders the whole `; config` line from
    /// this thread plus the static half.
    pub const CONFIG: &str = "config";
    /// `crate::LiaCounters` as of the last completed integer-route solve, i.e.
    /// when the `LiaCountersGuard` was dropped.
    pub const LIA_COUNTERS: &str = "lia-counters";
    /// The `crate::lia_counters::LiaCountersMirror` a running integer-route
    /// solve flushes to on a fixed record cadence. Sampled through
    /// `crate::live_lia_counters`, which orders it against [`LIA_COUNTERS`].
    pub const LIA_COUNTERS_MIRROR: &str = "lia-counters-mirror";
    /// `crate::UfArithOverboundStats` as of the last recorded over-bound
    /// UF+arithmetic dispatch decision. Republished on every decision rather
    /// than mirrored through a handle, because the decision point is reached a
    /// handful of times per query, never in a loop.
    pub const UF_OVERBOUND: &str = "uf-overbound";
    /// `crate::EufOnlineAtomStats` for `euf-online`'s Boolean-skeleton
    /// admission decision. Republished on every recording, for the same reason
    /// [`UF_OVERBOUND`] is: the route is entered a handful of times per query,
    /// never in a loop. It has to survive a watchdog kill for exactly the reason
    /// [`UFLIA_INTERFACE`] does — the query where this route declines in a
    /// millisecond is the query that then spends 24 s elsewhere and never
    /// returns.
    pub const EUF_ONLINE_ATOMS: &str = "euf-online-atoms";
    /// `crate::UfliaInterfaceCounters` for the `QF_UFLIA` online combination's
    /// interface layer. Unlike [`UF_OVERBOUND`] this instrument records once
    /// per interface-DFS node, so it is flushed on a fixed cadence rather than
    /// on every recording — a `Sampled::InFlight` reading here is a lower bound
    /// on every field, and the `Sampled::Complete` one is published when the
    /// `UfliaInterfaceCountersGuard` drops.
    pub const UFLIA_INTERFACE: &str = "uflia-interface";
    /// `crate::LazySmtCounters` as of the last completed lazy-SMT query, i.e.
    /// when the `LazySmtCountersGuard` was dropped.
    pub const LAZY_SMT: &str = "lazy-smt";
    /// The `crate::lazy_smt_counters::LazySmtCountersMirror` a running
    /// abstraction/refinement loop flushes to at the end of every round.
    /// Sampled through `crate::live_lazy_smt_counters`, which orders it against
    /// [`LAZY_SMT`].
    pub const LAZY_SMT_MIRROR: &str = "lazy-smt-mirror";
    /// `crate::RelevanceFunnel` for the quantifier instantiation loop's
    /// instance-selection policy: how many deferred candidates the policy
    /// scored and how many it declined.
    ///
    /// Republished on every instantiation round as `Sampled::InFlight` and once
    /// more at the loop's fixpoint or ground-ceiling exit as
    /// `Sampled::Complete`. The in-flight cadence is not decoration: on the
    /// population this policy was built for, 13 of 32 files time out or are
    /// killed and never reach an exit at all, so the only reading that exists
    /// for them is the one a running round left behind.
    pub const QINST_RELEVANCE: &str = "qinst-relevance";
    /// An `Arc<crate::PhaseBreadcrumb>`: the phase stack the worker is inside
    /// **right now**, written on ENTRY rather than on return.
    ///
    /// Unlike every other name here this slot holds a live handle, not a
    /// snapshot — it is published once, when the breadcrumb is installed, and
    /// the reader takes its own reading through
    /// `crate::PhaseBreadcrumb::snapshot` at the instant it needs one. That is
    /// the only shape that answers "where is it now": a snapshot mirrored at a
    /// cadence would be as stale as the boundary instruments are, and the
    /// question this exists for is asked precisely when nothing has reached a
    /// boundary for 25 seconds.
    ///
    /// Always sampled [`super::Sampled::InFlight`] on the watchdog path, for
    /// the same reason: a stack read while the worker runs is a state, never a
    /// total.
    pub const PHASE: &str = "phase";
}

/// Whether a reading is an instrument's finished answer or a state the run
/// happened to be in when it was taken.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sampled {
    /// Taken while the stage was still running. **Partial**: monotone counters
    /// are lower bounds, timings are lower bounds, and a value derived from
    /// them (a rate, a share, a mean) is not defined.
    InFlight,
    /// Taken when the stage returned. Complete for that stage — which is not
    /// the same as complete for the query, since a query can run a stage more
    /// than once.
    Complete,
}

impl Sampled {
    /// The token a report line prints, so one spelling is used everywhere.
    #[must_use]
    pub fn label(self) -> &'static str {
        match self {
            Sampled::InFlight => "in-flight",
            Sampled::Complete => "complete",
        }
    }
}

/// One instrument's reading, with the provenance a consumer has to print.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LiveSample<T> {
    /// The reading itself.
    pub value: T,
    /// Whether [`LiveSample::value`] is partial; see [`Sampled`].
    pub sampled: Sampled,
    /// The board-wide publish sequence number this reading was stored at.
    /// Monotone across *all* instruments, so two slots can be ordered against
    /// each other — which is how a still-running search is told apart from a
    /// completed earlier one.
    pub sequence: u64,
}

/// One stored reading.
struct Slot {
    value: Arc<dyn Any + Send + Sync>,
    sampled: Sampled,
    sequence: u64,
}

/// A board of instrument readings, shared across threads.
///
/// Created by whoever enforces the wall clock, installed on the worker thread
/// with [`install`], and sampled from any thread at any time — including while
/// the worker runs and including after the worker has been abandoned.
#[derive(Default)]
pub struct LiveInstruments {
    /// A `BTreeMap`, never a `HashMap`: [`LiveInstruments::published`] feeds a
    /// report line, and this tree's determinism promise forbids output whose
    /// order depends on per-process hash seeding.
    slots: Mutex<BTreeMap<&'static str, Slot>>,
    /// The next publish sequence number.
    sequence: AtomicU64,
}

impl std::fmt::Debug for LiveInstruments {
    /// Hand-written because a `Slot` holds a `dyn Any`, which has no `Debug`.
    /// Prints what a reader can act on: which instruments have published and
    /// with what provenance.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LiveInstruments")
            .field("published", &self.published())
            .finish()
    }
}

impl LiveInstruments {
    /// An empty board.
    #[must_use]
    pub fn new() -> Arc<Self> {
        Arc::new(Self::default())
    }

    /// Stores `value` for `name`, replacing whatever was there.
    ///
    /// A poisoned lock is recovered rather than propagated: this is telemetry,
    /// and a panic on one thread must never become a second panic inside a
    /// solve.
    pub fn publish<T: Any + Send + Sync>(&self, name: &'static str, value: T, sampled: Sampled) {
        let value = Arc::new(value);
        let mut slots = self.slots.lock().unwrap_or_else(PoisonError::into_inner);
        // Order by installation, even when multiple workers race to publish.
        let sequence = self.sequence.fetch_add(1, Ordering::Relaxed);
        let previous = slots.insert(
            name,
            Slot {
                value,
                sampled,
                sequence,
            },
        );
        // A payload destructor can call back into the board.
        drop(slots);
        drop(previous);
    }

    /// The reading stored for `name`, if any and if it is a `T`.
    ///
    /// A type mismatch reports `None` rather than panicking: a board is shared
    /// state and a wrong-typed read is a reader's bug, not a reason to take the
    /// process down mid-solve.
    #[must_use]
    pub fn sample<T: Any + Send + Sync + Clone>(&self, name: &str) -> Option<LiveSample<T>> {
        let slots = self.slots.lock().unwrap_or_else(PoisonError::into_inner);
        let slot = slots.get(name)?;
        let (value, sampled, sequence) = (Arc::clone(&slot.value), slot.sampled, slot.sequence);
        // Snapshot metadata and payload together. Arbitrary Clone code must
        // not hold the board lock or block a worker publishing progress.
        drop(slots);
        Some(LiveSample {
            value: value.downcast_ref::<T>()?.clone(),
            sampled,
            sequence,
        })
    }

    /// Every instrument that has published, with its provenance and sequence
    /// number, in name order.
    #[must_use]
    pub fn published(&self) -> Vec<(&'static str, Sampled, u64)> {
        let slots = self.slots.lock().unwrap_or_else(PoisonError::into_inner);
        slots
            .iter()
            .map(|(name, slot)| (*name, slot.sampled, slot.sequence))
            .collect()
    }

    /// Whether any instrument has published.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.slots
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .is_empty()
    }
}

thread_local! {
    /// Whether a board is installed on this thread. Split out of the
    /// `RefCell` below so [`publish_live`] on an uninstrumented thread — which
    /// is every thread on a default run — is one `Cell<bool>` read and a
    /// return, with no borrow and no `Arc` traffic.
    static LIVE_ACTIVE: Cell<bool> = const { Cell::new(false) };
    /// The board installed on this thread, if any.
    static LIVE_BOARDS: RefCell<Vec<Option<Arc<LiveInstruments>>>> = const { RefCell::new(Vec::new()) };
}

/// Installs `board` for the lifetime of the returned guard, restoring whatever
/// was installed before on drop so nested installs compose.
///
/// Same RAII convention as every collection guard in this crate. Installing a
/// board does not enable any instrument: each one still consults its own
/// collection flag, so a board on a thread with no guards armed simply never
/// receives anything.
pub fn install(board: &Arc<LiveInstruments>) -> LiveInstrumentsGuard {
    let index = LIVE_BOARDS.with(|slot| {
        let mut boards = slot.borrow_mut();
        boards.push(Some(Arc::clone(board)));
        boards.len() - 1
    });
    LIVE_ACTIVE.with(|flag| flag.set(true));
    LiveInstrumentsGuard(index, core::marker::PhantomData)
}

/// Restores the most recent still-installed board on the installing thread.
///
/// ```compile_fail,E0277
/// fn transferable<T: Send>() {}
/// transferable::<axeyum_solver::live_instruments::LiveInstrumentsGuard>();
/// ```
pub struct LiveInstrumentsGuard(usize, core::marker::PhantomData<*const ()>);

impl Drop for LiveInstrumentsGuard {
    fn drop(&mut self) {
        LIVE_BOARDS.with(|slot| {
            let mut boards = slot.borrow_mut();
            let removed = boards[self.0].take();
            while matches!(boards.last(), Some(None)) {
                boards.pop();
            }
            LIVE_ACTIVE.with(|flag| flag.set(!boards.is_empty()));
            drop(boards);
            drop(removed);
        });
    }
}

/// Whether a board is installed on this thread.
///
/// Call this before building a value that only exists to be published: the
/// publish itself is already a no-op without a board, but constructing the
/// value is not.
#[must_use]
pub fn installed() -> bool {
    LIVE_ACTIVE.with(Cell::get)
}

/// Publishes `value` to this thread's board, if one is installed.
///
/// A silent no-op otherwise — the same convention every other lever in this
/// crate follows when its flag is off.
pub fn publish_live<T: Any + Send + Sync>(name: &'static str, value: T, sampled: Sampled) {
    if !installed() {
        return;
    }
    let board = LIVE_BOARDS.with(|slot| slot.try_borrow().ok()?.last()?.clone());
    if let Some(board) = board {
        board.publish(name, value, sampled);
    }
}

#[cfg(test)]
mod tests {
    use super::{LiveInstruments, Sampled, install, installed, instrument, publish_live};
    use std::sync::Arc;
    use std::sync::mpsc;

    #[test]
    fn removing_a_shadowed_board_never_resurrects_it() {
        let outer = LiveInstruments::new();
        let inner = LiveInstruments::new();
        let first = install(&outer);
        let second = install(&inner);
        drop(first);
        publish_live(instrument::ROUTE, 3_u32, Sampled::InFlight);
        assert_eq!(inner.sample::<u32>(instrument::ROUTE).unwrap().value, 3);
        drop(second);
        assert!(!installed());
        assert!(outer.is_empty());
    }

    #[test]
    fn sample_and_replacement_run_user_code_outside_the_slot_lock() {
        struct Reading(
            std::sync::Weak<LiveInstruments>,
            Arc<std::sync::atomic::AtomicBool>,
        );
        impl Reading {
            fn probe(&self) {
                if let Some(board) = self.0.upgrade() {
                    self.1.store(
                        board.slots.try_lock().is_ok(),
                        std::sync::atomic::Ordering::Relaxed,
                    );
                }
            }
        }
        impl Clone for Reading {
            fn clone(&self) -> Self {
                self.probe();
                Self(self.0.clone(), self.1.clone())
            }
        }
        impl Drop for Reading {
            fn drop(&mut self) {
                self.probe();
            }
        }
        let board = LiveInstruments::new();
        let free = Arc::new(std::sync::atomic::AtomicBool::new(false));
        board.publish(
            "x",
            Reading(Arc::downgrade(&board), free.clone()),
            Sampled::Complete,
        );
        let _sample = board.sample::<Reading>("x").unwrap();
        assert!(free.swap(false, std::sync::atomic::Ordering::Relaxed));
        board.publish("x", 1_u8, Sampled::InFlight);
        assert!(free.load(std::sync::atomic::Ordering::Relaxed));
    }

    #[test]
    fn publishing_without_a_board_is_a_no_op() {
        assert!(!installed(), "no board is installed by default");
        publish_live(instrument::FRONT_DOOR, 7_u32, Sampled::Complete);
        // Nothing to assert against but the absence of a panic and of a board:
        // the point is that an uninstrumented thread reaches the publish site
        // and nothing happens.
        assert!(!installed());
    }

    #[test]
    fn a_sample_round_trips_with_its_provenance() {
        let board = LiveInstruments::new();
        let _guard = install(&board);
        publish_live(instrument::FRONT_DOOR, 3_u32, Sampled::InFlight);
        let sample = board
            .sample::<u32>(instrument::FRONT_DOOR)
            .expect("just published");
        assert_eq!(sample.value, 3);
        assert_eq!(sample.sampled, Sampled::InFlight);
        assert_eq!(sample.sampled.label(), "in-flight");
    }

    #[test]
    fn a_wrong_typed_read_reports_absence_rather_than_panicking() {
        let board = LiveInstruments::new();
        board.publish(instrument::BV_LAYER, 1_u32, Sampled::Complete);
        assert!(board.sample::<String>(instrument::BV_LAYER).is_none());
        assert!(board.sample::<u32>(instrument::BV_LAYER).is_some());
    }

    #[test]
    fn sequence_numbers_order_two_different_instruments() {
        let board = LiveInstruments::new();
        board.publish(instrument::ROUTE, 1_u32, Sampled::InFlight);
        board.publish(instrument::BV_LAYER, 2_u32, Sampled::Complete);
        let first = board.sample::<u32>(instrument::ROUTE).unwrap();
        let second = board.sample::<u32>(instrument::BV_LAYER).unwrap();
        assert!(
            first.sequence < second.sequence,
            "{first:?} was published first"
        );
    }

    #[test]
    fn dropping_the_guard_restores_the_previous_board() {
        let outer = LiveInstruments::new();
        let guard = install(&outer);
        {
            let inner = LiveInstruments::new();
            let _inner_guard = install(&inner);
            publish_live(instrument::ROUTE, 1_u32, Sampled::InFlight);
            assert!(inner.sample::<u32>(instrument::ROUTE).is_some());
        }
        publish_live(instrument::ROUTE, 2_u32, Sampled::InFlight);
        assert_eq!(outer.sample::<u32>(instrument::ROUTE).unwrap().value, 2);
        drop(guard);
        assert!(!installed(), "the board is gone with its guard");
    }

    /// The property the whole module exists for: a reading published on one
    /// thread is visible from another **while that thread is still running**.
    ///
    /// The worker never returns anything and is never joined until the reading
    /// has been taken — exactly the shape of a watchdog giving up on a solve —
    /// and the main thread still gets the counter.
    #[test]
    fn a_reading_published_by_a_running_worker_is_visible_from_another_thread() {
        let board = LiveInstruments::new();
        let worker_board = Arc::clone(&board);
        let (published_tx, published_rx) = mpsc::channel();
        let (release_tx, release_rx) = mpsc::channel::<()>();
        let worker = std::thread::spawn(move || {
            let _guard = install(&worker_board);
            publish_live(instrument::THEORY_LAYER, 41_u32, Sampled::InFlight);
            published_tx.send(()).expect("receiver alive");
            // Blocks until the main thread has read the board, so the reading
            // is taken from a thread that has NOT finished.
            let _ = release_rx.recv();
        });
        published_rx.recv().expect("worker published");
        let sample = board
            .sample::<u32>(instrument::THEORY_LAYER)
            .expect("a running worker's reading is readable from here");
        assert_eq!(sample.value, 41);
        assert_eq!(sample.sampled, Sampled::InFlight);
        let _ = release_tx.send(());
        worker.join().expect("worker finished");
    }
}
