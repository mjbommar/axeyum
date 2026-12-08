// Shared by the Node gate and browser smoke page; all calls execute real WASM.
export function checkRuntime(wasm) {
  let checks = 0;
  function equal(actual, expected, label) {
    if (JSON.stringify(actual) !== JSON.stringify(expected)) {
      throw new Error(`${label}: expected ${JSON.stringify(expected)}, got ${JSON.stringify(actual)}`);
    }
    checks++;
  }
  function solve(label, script, expected) {
    const result = JSON.parse(wasm.solve_smtlib_json(script, 2000));
    equal(result.status, expected, `${label}: ${JSON.stringify(result)}`);
  }
  for (const [logic, declaration, predicate] of [
    ['QF_BV', '(declare-const x (_ BitVec 8))', '(= x #x2a)'],
    ['QF_LIA', '(declare-const x Int)', '(= x 42)'],
    ['QF_LRA', '(declare-const x Real)', '(= x (/ 1 2))'],
  ]) {
    solve(`${logic} sat`, `(set-logic ${logic}) ${declaration} (assert ${predicate}) (check-sat)`, 'sat');
    solve(`${logic} unsat`, `(set-logic ${logic}) ${declaration} (assert ${predicate}) (assert (not ${predicate})) (check-sat)`, 'unsat');
  }
  for (const [label, script, expected] of [
    ['UF congruence', `(set-logic QF_UF) (declare-sort U 0) (declare-const x U) (declare-const y U)
      (declare-fun f (U) U) (assert (= x y)) (assert (distinct (f x) (f y))) (check-sat)`, 'unsat'],
    ['integer integrality', `(set-logic QF_LIA) (declare-const x Int) (assert (= (* 2 x) 1)) (check-sat)`, 'unsat'],
    ['real interval', `(set-logic QF_LRA) (declare-const x Real) (assert (> x 0)) (assert (< x 1)) (check-sat)`, 'sat'],
    ['array read over write', `(set-logic QF_ABV) (declare-const a (Array (_ BitVec 4) (_ BitVec 8)))
      (declare-const i (_ BitVec 4)) (declare-const v (_ BitVec 8))
      (assert (distinct (select (store a i v) i) v)) (check-sat)`, 'unsat'],
    ['datatype tester', `(set-logic QF_DT) (declare-datatypes ((Color 0)) (((red) (green) (blue))))
      (declare-const c Color) (assert ((_ is red) c)) (assert (distinct c red)) (check-sat)`, 'unsat'],
    ['FP NaN totality', `(set-logic QF_FP) (assert (fp.eq (_ NaN 8 24) (_ NaN 8 24))) (check-sat)`, 'unsat'],
    ['string witness', `(set-logic QF_S) (declare-const s String) (assert (= (str.++ s "b") "ab")) (check-sat)`, 'sat'],
    ['quantified BV', `(set-logic BV) (assert (forall ((x (_ BitVec 4))) (= (bvadd x #x0) x))) (check-sat)`, 'sat'],
    ['BV division by zero', `(set-logic QF_BV) (declare-const x (_ BitVec 8))
      (assert (distinct (bvudiv x #x00) #xff)) (check-sat)`, 'unsat'],
    ['FP symbolic witness', `(set-logic QF_FP) (declare-const f (_ FloatingPoint 5 11))
      (assert (fp.isNormal f)) (check-sat)`, 'sat'],
    ['datatype witness', `(set-logic QF_DT) (declare-datatypes ((Color 0)) (((red) (green) (blue))))
      (declare-const c Color) (assert (distinct c red)) (assert (distinct c green)) (check-sat)`, 'sat'],
    ['UF instantiation', `(set-logic UF) (declare-sort U 0) (declare-const a U) (declare-fun f (U) U)
      (assert (forall ((x U)) (= (f x) x))) (assert (distinct (f a) a)) (check-sat)`, 'unsat'],
    ['quantified nonlinear BV witness', `(set-logic BV)
      (assert (exists ((x (_ BitVec 4))) (= (bvmul x x) #x9))) (check-sat)`, 'sat'],
    ['wide reduced multiplication witness', `(set-logic QF_BV)
      (declare-const p (_ BitVec 8192)) (declare-const q (_ BitVec 8192))
      (assert (= (bvmul p q) (_ bv1 8192))) (check-sat)`, 'sat'],
    ['bounded wide product encoding refusal', `(set-logic QF_BV)
      (declare-const p (_ BitVec 8192)) (declare-const q (_ BitVec 8192))
      (assert (= (bvmul p q) (_ bv1 8192)))
      (assert (bvugt p (_ bv1 8192))) (assert (bvugt q (_ bv1 8192))) (check-sat)`, 'unknown'],
    ['malformed input', '(assert', 'error'],
  ]) solve(label, script, expected);
  const zero = JSON.parse(wasm.solve_smtlib_json('(declare-const x Int) (assert (> x 0)) (check-sat)', 0));
  equal(zero.status, 'unknown', 'zero budget');
  const session = JSON.parse(wasm.solve_smtlib_session_json(`
    (declare-const x Int) (assert (= x 42)) (check-sat) (get-value (x))
    (push 1) (assert (= x 43)) (check-sat) (pop 1) (check-sat) (get-model)
    (reset-assertions) (assert (= x 43)) (check-sat) (get-value (x))
    (echo "done")`, 2000));
  equal(session.status, 'ok', 'session completed');
  const r = session.responses;
  equal(r.filter(x => x.kind === 'check-sat').map(x => x.status), ['sat', 'unsat', 'sat', 'sat'], 'scoped verdicts');
  equal(r.filter(x => x.kind === 'values').map(x => x.values), [[['x', '42']], [['x', '43']]], 'model values');
  equal(r.find(x => x.kind === 'model').text.includes('define-fun'), true, 'model rendered');
  equal(r.at(-1), {kind: 'echo', text: '"done"'}, 'echo text');
  const assumptions = JSON.parse(wasm.solve_smtlib_session_json(`
    (declare-const p Bool) (check-sat-assuming (p (not p))) (check-sat)`, 2000));
  equal(assumptions.responses.map(x => x.status), ['unsat', 'sat'], 'temporary assumptions');
  const core = JSON.parse(wasm.solve_smtlib_session_json(`
    (set-option :produce-unsat-cores true) (declare-const p Bool)
    (assert (! p :named yes)) (assert (! (not p) :named no)) (check-sat) (get-unsat-core)`, 2000));
  equal(core.responses[1], {kind: 'unsat-core', labels: ['yes', 'no']}, 'named core');
  const proof = JSON.parse(wasm.solve_smtlib_session_json(`
    (set-logic QF_LIA) (set-option :produce-proofs true)
    (declare-const x Int) (assert (> x 5)) (assert (< x 3)) (check-sat) (get-proof)`, 2000));
  equal(proof.responses[0].status, 'unsat', 'proof verdict');
  equal(proof.responses[1].kind, 'proof', 'checked proof response');
  equal(proof.responses[1].text.includes('(cl)'), true, 'empty clause');
  const errors = JSON.parse(wasm.solve_smtlib_session_json('(get-model) (set-option :not-an-option true)', 2000));
  equal(errors.responses.map(x => x.kind), ['error', 'unsupported'], 'command errors');
  const objectives = `(declare-const x Int) (declare-const y Int)
    (assert (<= (+ x y) 10)) (assert (>= x 0)) (assert (>= y 0))
    (maximize y) (maximize x) (check-sat)`;
  for (const [lex, expected] of [[true, ['10', '0']], [false, ['10', '10']]]) {
    const result = JSON.parse(wasm.optimize_smtlib_json(objectives, 2000, lex));
    equal(result.status, 'ok', 'optimization completed');
    equal(result.objectives.map(x => [x.status, x.value]), expected.map(v => ['optimal', v]), 'objective priority');
  }
  const exact = JSON.parse(wasm.optimize_smtlib_json(`(declare-const x (_ BitVec 64))
    (assert (= x (_ bv9007199254740993 64))) (maximize x)`, 2000, false));
  equal(exact.objectives[0], {status: 'optimal', value: '9007199254740993'}, 'exact optimum beyond 2^53');
  const stopped = JSON.parse(wasm.optimize_smtlib_json(`(declare-const x Int) (declare-const y Int)
    (assert (<= y 3)) (maximize x) (maximize y)`, 2000, true));
  equal(stopped.objectives, [{status: 'unbounded'}], 'lex stops after unbounded predecessor');
  const impossible = JSON.parse(wasm.optimize_smtlib_json(`(declare-const x Int)
    (assert (> x 5)) (assert (< x 3)) (maximize x)`, 2000, false));
  equal(impossible.objectives, [{status: 'infeasible'}], 'infeasible objective');
  const limited = JSON.parse(wasm.optimize_smtlib_json(`(declare-const x (_ BitVec 8))
    (assert (bvule x #x64)) (maximize x)`, 0, false));
  equal(limited.objectives[0].status, 'unknown', 'optimizer budget propagation');
  return checks;
}
