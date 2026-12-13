import { checkTypedArrays } from './wasm-typed-array-cases.mjs';
import { checkGroundArrays } from './wasm-array-ground-cases.mjs';
import { checkSequenceModels } from './wasm-sequence-model-cases.mjs';
import {checkSequences} from './wasm-sequence-cases.mjs';
import {checkQueryExport} from './wasm-export-cases.mjs';
import {checkStrings} from './wasm-string-cases.mjs';
import {checkFiniteSets} from './wasm-finite-set-cases.mjs';
import {checkFPSelect} from './wasm-fp-select-cases.mjs';
import {checkFPRemainder} from './wasm-fp-remainder-cases.mjs';
import {checkFPToReal} from './wasm-fp-to-real-cases.mjs';
import {checkFPToInteger} from './wasm-fp-to-integer-cases.mjs';
import {checkNamedFunctions} from './wasm-named-function-cases.mjs';
import {checkFPRational} from './wasm-fp-rational-cases.mjs';
import {checkFPInteger} from './wasm-fp-integer-cases.mjs';
import {checkFPConversion} from './wasm-fp-conversion-cases.mjs';
import {checkFPArithmetic} from './wasm-fp-arithmetic-cases.mjs';
import {checkConstructionLimits} from './wasm-construction-limit-cases.mjs';
import {checkFPBuilders} from './wasm-fp-builder-cases.mjs';
import {checkIRFunctions} from './wasm-ir-function-cases.mjs';
import {checkSourceFunctions} from './wasm-source-function-cases.mjs';
import {checkFunctions} from './wasm-function-cases.mjs';
import {checkAlgebraicModels} from './wasm-algebraic-model-cases.mjs';
import {checkTypedQuerySearch} from './wasm-query-solve-cases.mjs';
import {checkTypedQueries} from './wasm-query-cases.mjs';
import {checkTypedReals} from './wasm-ir-real-cases.mjs';
import {checkBVBuilders} from './wasm-ir-bv-builder-cases.mjs';
import {checkIntegerCrossings} from './wasm-ir-conversion-cases.mjs';
import {checkTypedIntegers} from './wasm-ir-integer-cases.mjs';
import {checkTypedIR} from './wasm-ir-cases.mjs';
import {checkIntegralHomology} from './wasm-homology-cases.mjs';
import {checkIntegerNormalForms} from './wasm-normalforms-cases.mjs';
import {checkMatrixActions} from './wasm-matrix-action-cases.mjs';
import {checkGroupInvariants} from './wasm-group-invariants-cases.mjs';
import {checkGroupIsomorphism} from './wasm-group-iso-cases.mjs';
// Shared by the Node gate and browser smoke page; all calls execute real WASM.
import {checkRootRuntime} from './wasm-root-cases.mjs';
export function checkRuntime(wasm) {
  let checks = checkTypedArrays(wasm) + checkGroundArrays(wasm) + checkSequenceModels(wasm) + checkSequences(wasm) + checkQueryExport(wasm) + checkStrings(wasm) + checkFPSelect(wasm) + checkFPRemainder(wasm) + checkFPToReal(wasm) + checkFPToInteger(wasm) + checkNamedFunctions(wasm) + checkFPRational(wasm) + checkFPInteger(wasm) + checkFPConversion(wasm) + checkFPBuilders(wasm) + checkConstructionLimits(wasm) + checkFPArithmetic(wasm);
  function equal(actual, expected, label) {
    const canonical = value => Array.isArray(value) ? value.map(canonical)
      : value !== null && typeof value === 'object'
        ? Object.fromEntries(Object.keys(value).sort().map(key => [key, canonical(value[key])])) : value;
    if (JSON.stringify(canonical(actual)) !== JSON.stringify(canonical(expected))) {
      throw new Error(`${label}: expected ${JSON.stringify(expected)}, got ${JSON.stringify(actual)}`);
    }
    checks++;
  }
  // Incremental CNF: original user formulas, independent evidence replay, and scopes.
  const cnfCall = (session, op) => JSON.parse(session.execute_json(JSON.stringify(op)));
  function replaySession(result) {
    const request = result.status === 'sat'
      ? {op: 'model', formula: result.formula, assignment: result.assignment}
      : {op: 'drat', formula: result.formula, proof: result.proof, max_steps: 10000};
    equal(JSON.parse(wasm.check_cnf_evidence_json(JSON.stringify(request))).status, 'verified', 'session evidence replay');
  }
  const cnfSession = new wasm.CnfSession('{}');
  try {
    cnfCall(cnfSession, {op: 'add_clause', literals: [1]});
    cnfCall(cnfSession, {op: 'push'});
    cnfCall(cnfSession, {op: 'add_clause', literals: [-1, 2]});
    equal(cnfCall(cnfSession, {op: 'inspect'}).user_to_native, [1, 3], 'session selectors separate from user IDs');
    const under = cnfCall(cnfSession, {op: 'solve', assumptions: [-2]});
    equal(under.status, 'unsat', 'session scoped assumption contradiction');
    equal(under.failed_assumptions, [-2], 'session checked failed assumptions');
    replaySession(under);
    cnfCall(cnfSession, {op: 'pop'});
    const after = cnfCall(cnfSession, {op: 'solve', assumptions: [-2]});
    equal(after.status, 'sat', 'session popped clause inactive');
    replaySession(after);
  } finally { cnfSession.free(); }
  const quotaGroup = (session, offset) => {
    for (const c of [[1, 2], [-1, 2], [1, -2]]) cnfCall(session, {op: 'add_clause', literals: c.map(n => n < 0 ? n - offset : n + offset)});
  };
  for (const [limits, reason] of [[{max_derived_clauses: 0}, 'derived_clause_limit'], [{max_derived_literals: 0}, 'derived_literal_limit']]) {
    const session = new wasm.CnfSession(JSON.stringify(limits));
    try {
      cnfCall(session, {op: 'set_phase', polarity: false});
      cnfCall(session, {op: 'set_keep_trail', enabled: true});
      quotaGroup(session, 0);
      const limited = cnfCall(session, {op: 'solve'});
      equal([limited.status, limited.reason], ['unknown', reason], 'warm derivation admission is explicit');
      equal([limited.session.stored_clauses, limited.session.stored_literals], [3, 6], 'refused derivation does not grow permanent storage');
      equal([limited.session.derivation.clauses, limited.session.derivation.literals, limited.session.retained_trail], ['0', '0', 0], 'refused derivation is atomic and clears its incomplete trail');
      cnfCall(session, {op: 'set_phase', polarity: true});
      const recovered = cnfCall(session, {op: 'solve'});
      equal(recovered.status, 'sat', 'a no-learning model remains available under zero derivation admission');
      replaySession(recovered);
    } finally { session.free(); }
  }
  const cumulativeSession = new wasm.CnfSession(JSON.stringify({max_derived_clauses: 1}));
  try {
    cnfCall(cumulativeSession, {op: 'set_phase', polarity: false});
    quotaGroup(cumulativeSession, 0);
    const first = cnfCall(cumulativeSession, {op: 'solve'}); replaySession(first);
    equal(first.session.derivation.clauses, '1', 'warm quota charges an accepted derived clause');
    cnfCall(cumulativeSession, {op: 'push'}); quotaGroup(cumulativeSession, 2);
    equal(cnfCall(cumulativeSession, {op: 'solve'}).reason, 'derived_clause_limit', 'derivation quota survives solve boundaries and new inputs');
    cnfCall(cumulativeSession, {op: 'pop'});
    const popped = cnfCall(cumulativeSession, {op: 'solve'});
    equal(popped.status, 'sat', 'scope deactivation can admit a model after quota refusal'); replaySession(popped);
    equal(popped.session.derivation.clauses, '1', 'popping a scope does not refund derivation usage');
  } finally { cumulativeSession.free(); }
  const refusedRoot = new wasm.CnfSession(JSON.stringify({max_derived_clauses: 0}));
  try {
    cnfCall(refusedRoot, {op: 'set_keep_trail', enabled: true});
    for (const literals of [[1], [-1, 2], [-1, -2]]) cnfCall(refusedRoot, {op: 'add_clause', literals});
    for (let i = 0; i < 2; i++) {
      const limited = cnfCall(refusedRoot, {op: 'solve'});
      equal([limited.status, limited.reason, limited.session.retained_trail], ['unknown', 'derived_clause_limit', 0], 'root refusal cannot reuse a consumed conflict');
    }
  } finally { refusedRoot.free(); }
  const directBudgetFormula = 'p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n';
  for (const [limits, reason] of [[{max_literals: 7}, 'literal_limit'], [{max_proof_steps: 0}, 'proof_step_limit'], [{max_proof_literals: 0}, 'proof_literal_limit'], [{max_proof_bytes: 0}, 'proof_byte_limit']]) {
    const result = JSON.parse(wasm.solve_cnf_json(JSON.stringify({formula: directBudgetFormula, limits})));
    equal([result.status, result.reason, result.proof], ['unknown', reason, undefined], 'one-shot proof recording is admitted during search');
  }
  const directAdmitted = JSON.parse(wasm.solve_cnf_json(JSON.stringify({formula: directBudgetFormula, limits: {max_literals: 8, max_proof_steps: 2, max_proof_literals: 1, max_proof_bytes: 20}})));
  equal(directAdmitted.status, 'unsat', 'raised one-shot producer limits admit the same source');
  equal(JSON.parse(wasm.check_cnf_evidence_json(JSON.stringify({op: 'drat', formula: directBudgetFormula, proof: directAdmitted.proof, max_steps: 2}))).status, 'verified', 'bounded one-shot proof independently replays');
  const directAddress = JSON.parse(wasm.solve_cnf_json(JSON.stringify({formula: 'p cnf 4294967295 0\n', limits: {max_variables: 4294967295}})));
  equal([directAddress.status, directAddress.reason], ['unknown', 'variable_address_space_limit'], 'one-shot wasm32 addressing precedes variable allocation');
  const warmSession = new wasm.CnfSession('{}');
  try {
    cnfCall(warmSession, {op: 'reserve', variables: 3});
    cnfCall(warmSession, {op: 'set_phase', polarity: false});
    cnfCall(warmSession, {op: 'set_keep_trail', enabled: true});
    for (const literals of [[1, 2], [-1, 2], [1, -2]]) cnfCall(warmSession, {op: 'add_clause', literals});
    const first = cnfCall(warmSession, {op: 'solve'});
    const next = cnfCall(warmSession, {op: 'solve'});
    equal(first.status, 'sat', 'warm CNF first model');
    equal(first.session.learned_clauses > 0, true, 'warm CNF records learned clauses');
    equal(next.session.learned_clauses >= first.session.learned_clauses, true, 'warm CNF retains learning');
    equal(next.session.reused_trail > 0, true, 'warm CNF actually reuses retained trail');
    replaySession(first); replaySession(next);
  } finally { warmSession.free(); }
  const cnfCandidates = [[1], [-1], [2], [-2], [1, 2], [-1, 2], [1, -2], [-1, -2]];
  for (let bits = 0; bits < 256; bits++) {
    const session = new wasm.CnfSession('{}');
    try {
      cnfCall(session, {op: 'reserve', variables: 2});
      cnfCall(session, {op: 'set_keep_trail', enabled: bits % 2 === 0});
      const clauses = cnfCandidates.filter((_, i) => bits & (1 << i));
      for (const literals of clauses) cnfCall(session, {op: 'add_clause', literals});
      for (const assumptions of [[], [1], [-1], [2], [-2], [1, -2], [1, -1]]) {
        const literalTrue = (lit, mask) => Boolean(mask & (1 << (Math.abs(lit) - 1))) === (lit > 0);
        const satisfiable = [0, 1, 2, 3].some(mask => clauses.every(c => c.some(l => literalTrue(l, mask))) && assumptions.every(l => literalTrue(l, mask)));
        const result = cnfCall(session, {op: 'solve', assumptions});
        equal(result.status, satisfiable ? 'sat' : 'unsat', 'session finite truth-table reference');
        replaySession(result);
      }
    } finally { session.free(); }
  }
  for (const [limits, operations, expected] of [
    [{max_user_variables: 1}, [{op: 'reserve', variables: 2}], 'user_variable_limit'],
    [{max_native_variables: 1}, [{op: 'push'}, {op: 'reserve', variables: 1}], 'native_variable_limit'],
    [{max_proof_steps: 0}, [{op: 'add_clause', literals: []}, {op: 'solve'}], 'proof_recording_limit'],
    [{max_formula_bytes: 9}, [{op: 'solve'}], 'formula_byte_limit'],
    [{max_assumptions: 0}, [{op: 'solve', assumptions: [1]}], 'assumption_limit'],
  ]) {
    const session = new wasm.CnfSession(JSON.stringify(limits));
    try {
      let last;
      for (const op of operations) last = cnfCall(session, op);
      equal(last.status, 'unknown', 'incremental CNF resource decline');
      equal(last.reason, expected, 'incremental CNF effective resource reason');
    } finally { session.free(); }
  }
  const addressSession = new wasm.CnfSession(JSON.stringify({max_user_variables: 4294967295, max_native_variables: 4294967295}));
  try {
    equal(cnfCall(addressSession, {op: 'reserve', variables: 4294967295}).reason, 'address_space_limit', 'incremental CNF wasm32 preallocation check');
  } finally { addressSession.free(); }
  const sessionBatch = JSON.parse(wasm.cnf_session_json(JSON.stringify({operations: [{op: 'add_clause', literals: []}, {op: 'solve'}]})));
  equal(sessionBatch.status, 'ok', 'session batch envelope');
  equal(sessionBatch.results[1].status, 'unsat', 'session batch empty clause');
  replaySession(sessionBatch.results[1]);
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
    ['quantified BV free-Boolean model refinement', `(set-logic BV)
      (declare-const p Bool)
      (assert (forall ((b Bool) (x (_ BitVec 13)))
        (=> (or b (not p)) (= (ite b x (_ bv0 13)) x)))) (check-sat)`, 'sat'],
    ['quantified BV multiple source instances', `(set-logic BV)
      (declare-const p Bool) (declare-const q Bool)
      (assert (forall ((x (_ BitVec 13)))
        (and (=> (= x (_ bv0 13)) p) (=> (= x (_ bv1 13)) q))))
      (assert (not (and p q))) (check-sat)`, 'unsat'],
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
    ['literal-first set cardinality refutation', `(set-logic QF_UFLIAFS)
      (assert (< 2 (set.card (set.singleton 1)))) (check-sat)`, 'unsat'],
    ['literal-first set cardinality witness', `(set-logic QF_UFLIAFS)
      (assert (> 2 (set.card (set.singleton 1)))) (check-sat)`, 'sat'],
    ['malformed input', '(assert', 'error'],
  ]) solve(label, script, expected);
  const zero = JSON.parse(wasm.solve_smtlib_json('(declare-const x Int) (assert (> x 0)) (check-sat)', 0));
  equal(zero.status, 'unknown', 'zero budget');
  equal(zero.reason.kind, 'timeout', 'zero budget structured reason');
  equal(typeof zero.reason.detail, 'string', 'zero budget reason detail');
  const session = JSON.parse(wasm.solve_smtlib_session_json(`
    (set-option :global-declarations true)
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
  const scoped = text => JSON.parse(wasm.solve_smtlib_session_json(text, 2000));
  const retired = scoped('(push 1)(declare-const x Bool)(pop 1)(assert x)(check-sat)');
  equal(retired.status, 'error', 'retired name cannot appear in a later assertion');

  const history = scoped(`
    (set-option :global-declarations false)(set-logic QF_UFLIA)
    (push 1)(declare-const x Bool)(assert x)(check-sat)(get-model)(pop 1)
    (declare-const x Int)(assert (= x 17))(check-sat)(get-model)`);
  equal(history.status, 'ok', 'redeclaration session completed');
  equal(history.responses.filter(x => x.kind === 'check-sat').map(x => x.status),
    ['sat', 'sat'], 'redeclaration verdicts');
  equal(history.responses.filter(x => x.kind === 'model').map(x => x.text),
    ['(\n  (define-fun x () Bool true)\n)', '(\n  (define-fun x () Int 17)\n)'],
    'historical models keep their own declaration types');

  const unused = scoped(`
    (set-logic QF_UF)(declare-fun f (Bool) Bool)(check-sat)
    (get-model)(get-value ((f true)))`);
  equal(unused.responses[1].text.includes('(define-fun f ((x!0 Bool)) Bool false)'), true,
    'unused visible function has an interpretation');
  equal(unused.responses[2].values, [['(f true)', 'false']], 'fresh application agrees with model');

  const word = 'a'.repeat(32);
  const wide = scoped(`
    (set-logic QF_S)(declare-const s String)(assert (= s "${word}"))
    (check-sat)(get-model)(get-value (s))`);
  equal(wide.responses[0].status, 'sat', 'wide packed string verdict');
  equal(wide.responses[1].text.includes(`(define-fun s () String "${word}")`), true,
    'wide packed model contains a string literal');
  equal(wide.responses[2].values, [['s', `"${word}"`]], 'wide value agrees with model');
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
  const proofRetry = JSON.parse(wasm.solve_smtlib_session_json(`
    (set-logic QF_LIA) (set-option :produce-proofs true)
    (declare-const x Int) (assert (> x 5)) (assert (< x 3)) (check-sat)
    (set-option :timeout 0) (get-proof) (set-option :timeout 2000) (get-proof)`, 2000));
  equal(proofRetry.responses[0].status, 'unsat', 'proof timeout keeps the original UNSAT');
  equal(proofRetry.responses[1], {kind: 'unsupported', command: 'get-proof', detail: 'proof export exhausted its timeout'},
    'expired proof request is explicit');
  equal(proofRetry.responses[2], proof.responses[1], 'proof retry uses the same active assertions');
  const errors = JSON.parse(wasm.solve_smtlib_session_json('(get-model) (set-option :not-an-option true)', 2000));
  equal(errors.responses.map(x => x.kind), ['error', 'unsupported'], 'command errors');
  const optionSnapshots = JSON.parse(wasm.solve_smtlib_session_json(`
    (get-option :print-success) (set-option :print-success true)
    (get-option :print-success) (set-option :print-success false)
    (get-option :print-success)`, 2000));
  equal(optionSnapshots.responses, [
    {kind: 'option', key: ':print-success', value: 'false'},
    {kind: 'success'},
    {kind: 'option', key: ':print-success', value: 'true'},
    {kind: 'option', key: ':print-success', value: 'false'},
  ], 'get-option observes the current option binding');
  const scopeAcks = JSON.parse(wasm.solve_smtlib_session_json(`
    (set-option :print-success true) (push 1) (assert false) (pop 1)
    (pop 1) (check-sat) (assert false) (reset-assertions) (check-sat)
    (set-option :print-success false) (push 1) (pop 1) (reset-assertions)`, 2000));
  equal(scopeAcks.responses.map(response => response.status ?? response.kind),
    ['success', 'success', 'success', 'success', 'error', 'sat', 'success', 'success', 'sat'],
    'successful assertions and scope transitions are acknowledged while enabled');
  equal(scopeAcks.responses[4].command, 'pop', 'underflow retains its own error response');
  const loweredAcks = JSON.parse(wasm.solve_smtlib_session_json(
    '(set-option :print-success true) (declare-const a (Array Int Int)) (echo "declared") ' +
    '(assert (= a ((as const (Array Int Int)) 1))) (echo "defined") ' +
    '(assert (not (= (select a 0) 1))) (check-sat)', 2000));
  equal(loweredAcks.responses.map(response => response.status ?? response.kind),
    ['success', 'success', 'echo', 'success', 'echo', 'success', 'unsat'],
    'eliminated array declaration and assertion preserve their acknowledgement positions');
  const binderSource = value => `
    (set-logic QF_ALIA) (declare-const x Int) (declare-const a (Array Int Int))
    (assert (= x 0)) (assert (= a ((as const (Array Int Int)) x)))
    (assert (let ((x 1)) (= (select a 0) ${value}))) (check-sat)`;
  equal([0, 1].map(value => JSON.parse(wasm.solve_smtlib_session_json(binderSource(value), 3000))
    .responses[0].status), ['sat', 'unsat'], 'array alias values retain their lexical bindings');
  const malformedConstantArrays = [
    '(= (select ((as const (Array Int Int)) 1) false) 1)',
    '(= (select ((as const (Array Int Int)) 1) missing) 1)',
    '(= (select ((as const (Array Int Bool)) 1) 0) 1)',
    '(= ((as const (Array Int Int)) 1) ((as const (Array Bool Int)) 1))',
  ];
  equal(malformedConstantArrays.map(body => JSON.parse(
    wasm.solve_smtlib_session_json(`(assert ${body})(check-sat)`, 3000)).status),
    Array(4).fill('error'), 'constant-array reduction validates source operands before erasing them');
  const atomic = JSON.parse(wasm.solve_smtlib_session_json(
    '(set-logic QF_EIA)(push 2)(assert false)(pop 3)(check-sat)', 2000));
  equal(atomic.responses.map(x => x.status ?? x.kind), ['error', 'unsat'], 'invalid pop preserves scope');
  const boundedString = `(declare-const s String)(declare-const n Int)(assert (= n (str.to_int s)))
    (assert (> n 1000000000))(assert (= (str.len s) 40))(maximize n)(minimize n)(check-sat)`;
  for (const [lex, count] of [[true, 1], [false, 2]]) {
    const limited = JSON.parse(wasm.optimize_smtlib_json(boundedString, 2000, lex));
    equal(limited.objectives.length, count, 'bounded lex stops before successor');
    for (const item of limited.objectives) {
      equal(item.status, 'unknown', 'finite window cannot certify infeasibility');
      equal(item.detail.includes('Incomplete'), true, 'bounded objective reason');
      equal(item.reason.kind, 'incomplete', 'bounded objective structured reason');
    }
  }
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
  const cas = request => JSON.parse(wasm.cas_json(JSON.stringify(request)));
  const variable = name => ({kind: 'var', name});
  const rational = (numerator, denominator = '1') => ({kind: 'rational', numerator: String(numerator), denominator: String(denominator)});
  const x = variable('x');
  const square = {kind: 'pow', base: x, exponent: 2};
  const catalog = cas({op: 'capabilities'});
  equal(catalog.status, 'ok', 'CAS capabilities');
  equal(catalog.operations.includes('integrate') && catalog.operations.includes('poly_div'), true, 'CAS operation discovery');
  for (const func of catalog.unary_functions) {
    const result = cas({op: 'differentiate', var: 'x', expr: {kind: 'call', function: func, arg: x}});
    equal(result.status, 'computed', `CAS unary derivative ${JSON.stringify(func)}: ${JSON.stringify(result)}`);
  }
  const derivative = cas({op: 'differentiate', expr: square, var: 'x'});
  const atThreeHalves = cas({op: 'eval', expr: derivative.expr, bindings: {x: {numerator: '3', denominator: '2'}}});
  equal(atThreeHalves.value, {denominator: '1', numerator: '3'}, 'exact symbolic derivative');
  const integral = cas({op: 'integrate', expr: square, var: 'x'});
  equal([integral.certificate.status, integral.certificate.equal, integral.certificate.assurance], ['certified', true, 'cas_rechecked'], 'rechecked CAS integral');
  const polynomial = {kind: 'add', args: [square, rational('-1')]};
  const factored = cas({op: 'factor', expr: polynomial, var: 'x'});
  equal(factored.expr.kind, 'mul', 'polynomial factors remain factored');
  equal(cas({op: 'eval', expr: factored.expr, bindings: {x: {numerator: '3', denominator: '1'}}}).value,
    {denominator: '1', numerator: '8'}, 'factorization value');
  const division = cas({op: 'poly_div', left: polynomial, right: {kind: 'add', args: [x, rational('-1')]}, var: 'x'});
  equal(division.remainder, rational('0'), 'polynomial remainder');
  equal(cas({op: 'eval', expr: division.quotient, bindings: {x: {numerator: '3', denominator: '1'}}}).value,
    {denominator: '1', numerator: '4'}, 'polynomial quotient');
  for (const name of ['I', 'pi', '2', '\u0000sqrt:2', '_axeyum_wasm_var_78', 'λ x']) {
    equal(cas({op: 'eval', expr: variable(name), bindings: {[name]: {numerator: '7', denominator: '2'}}}).value,
      {denominator: '2', numerator: '7'}, `CAS variable hygiene ${JSON.stringify(name)}`);
  }
  equal(cas({op: 'equal', left: {kind: 'pow', base: variable('I'), exponent: 2}, right: rational('-1')}).equal,
    false, 'ordinary I is not the imaginary constant');
  equal(cas({op: 'equal', left: {kind: 'pow', base: {kind: 'named_constant', name: 'imaginary_unit'}, exponent: 2}, right: rational('-1')}).equal,
    true, 'explicit imaginary unit');
  const pow160 = {kind: 'pow', base: {kind: 'add', args: [x, rational('1')]}, exponent: 160};
  const big = cas({op: 'equal', left: {kind: 'mul', args: [rational('2'), pow160]}, right: pow160});
  equal([big.status, big.equal, big.witness.kind], ['certified', false, 'integer_monomials'], 'large CAS witness');
  equal(big.witness.terms.some(term => term.coefficient.length > 39), true, 'large coefficients remain strings');
  equal(cas({op: 'normalize', expr: {kind: 'div', numerator: x, denominator: rational('0')}}).status, 'unknown', 'CAS partial division declines');
  equal(cas({op: 'normalize', expr: rational('1', '0')}).status, 'error', 'invalid rational is not a trap');
  equal(cas({op: 'differentiate', expr: x, var: 'x', typo: true}).status, 'error', 'CAS rejects ignored fields');
  equal(cas({op: 'differentiate', expr: {kind: 'call', function: {poly_gamma: 4294967295}, arg: x}, var: 'x'}).status,
    'unknown', 'unrepresentable derivative successor declines');
  for (const head of ['bessel_j', 'bessel_i']) {
    equal(cas({op: 'differentiate', expr: {kind: 'call', function: {[head]: 4294967295}, arg: x}, var: 'x'}).status,
      'computed', `maximum ${head} order retains the backward derivative`);
  }
  const maximumPsi = {kind: 'call', function: {poly_gamma: 4294967295}, arg: x};
  equal(cas({op: 'equal', left: maximumPsi, right: maximumPsi}).equal, true, 'maximum polygamma still supports identity checks');
  equal(cas({op: 'prove_derivative', expr: maximumPsi, var: 'x', claimed: maximumPsi}).status,
    'unknown', 'maximum polygamma cannot certify its own derivative');
  const nextToMaximumPsi = {kind: 'call', function: {poly_gamma: 4294967294}, arg: x};
  equal(cas({op: 'differentiate_n', expr: nextToMaximumPsi, var: 'x', order: 2}).status,
    'unknown', 'repeated derivative checks every intermediate order');
  const cubic = {kind: 'pow', base: x, exponent: 3};
  const third = cas({op: 'differentiate_n', expr: cubic, var: 'x', order: 3});
  equal(cas({op: 'eval', expr: third.expr, bindings: {}}).value,
    {denominator: '1', numerator: '6'}, 'higher polynomial derivative');
  for (const [integrand, normalization] of [
    [{kind: 'call', function: 'exp', arg: {kind: 'mul', args: [rational('-2'), square]}}, 'radicals'],
    [{kind: 'div', numerator: rational('1'), denominator: {kind: 'add', args: [rational('1'), {kind: 'call', function: 'cos', arg: x}]}}, 'half_angle'],
  ]) {
    const computed = cas({op: 'integrate', expr: integrand, var: 'x'});
    equal([computed.certificate.status, computed.certificate.equal], ['certified', true], `${normalization} integral certificate`);
    equal(computed.certificate.derivative_reference.normalization, normalization, 'normalization context is explicit');
    const rechecked = cas({op: 'prove_derivative', expr: computed.antiderivative, var: 'x', claimed: integrand});
    equal([rechecked.status, rechecked.equal, rechecked.variable], ['certified', true, 'x'], 'full native derivative certification and name lifting');
  }
  // Fixed seed classes include zero denominators deliberately, not by chance.
  let rationalSeed = 0xc45abc;
  let zeroDenominators = 0;
  for (let i = 0; i < 32; i++) {
    rationalSeed = (Math.imul(rationalSeed, 1664525) + 1013904223) >>> 0;
    let numerator = BigInt(rationalSeed % 201 - 100);
    let denominator = i % 8 === 0 ? 0n : [1n, -1n, 2n, -2n, 7n][rationalSeed % 5];
    if (i % 3 === 0) numerator *= 1n << 192n;
    if (i % 5 === 0) denominator *= 1n << 160n;
    const result = cas({op: 'eval', expr: rational(numerator, denominator), bindings: {}});
    if (denominator === 0n) {
      zeroDenominators++;
      equal(result.status, 'error', 'seeded zero-denominator class');
    } else {
      if (denominator < 0n) { numerator = -numerator; denominator = -denominator; }
      let a = numerator < 0n ? -numerator : numerator;
      let b = denominator;
      while (b !== 0n) { const remainder = a % b; a = b; b = remainder; }
      equal(result.value, {numerator: String(numerator / a), denominator: String(denominator / a)}, 'independent exact rational normalization');
    }
  }
  equal(zeroDenominators, 4, 'degenerate rational seed class actually executed');
  const wideNumerator = (1n << 256n) + 1n;
  const wideDenominator = 1n << 160n;
  const wideValue = cas({op: 'eval', expr: rational(wideNumerator, -wideDenominator), bindings: {}});
  equal(wideValue.value, {numerator: String(-wideNumerator), denominator: String(wideDenominator)}, 'wide rational components retain every bit');
  const promotedLiteral = cas({op: 'normalize', expr: rational(-(1n << 127n), -1n)});
  equal(cas({op: 'eval', expr: promotedLiteral.expr, bindings: {}}).value,
    {numerator: String(1n << 127n), denominator: '1'}, 'promoted rational output is reusable input');
  equal(cas({op: 'eval', expr: x, bindings: {x: wideValue.value}}).value, wideValue.value, 'wide evaluation bindings');
  equal(cas({op: 'normalize', expr: {kind: 'pow', base: rational('2'), exponent: 256}}).expr, rational(1n << 256n), 'closed rational normalization promotes arithmetic');
  equal(cas({op: 'eval', expr: {kind: 'pow', base: rational('2'), exponent: 256}, bindings: {}}).value,
    {numerator: String(1n << 256n), denominator: '1'}, 'wide evaluation promotes arithmetic intermediates');
  equal(cas({op: 'eval', expr: {kind: 'pow', base: rational('-1'), exponent: 4294967295}, bindings: {}}).value,
    {numerator: '-1', denominator: '1'}, 'wide powering is logarithmic at maximum exponent');
  equal(cas({op: 'eval', expr: {kind: 'div', numerator: rational(wideNumerator), denominator: rational('0')}, bindings: {}}).status,
    'unknown', 'wide arithmetic division by zero declines');
  equal(cas({op: 'simplify_radicals', expr: rational(wideNumerator)}).reason,
    'wide_rational_outside_native_route', 'wide literals do not reach legacy integer-only routines');
  const commonMagnitude = 1n << 512n;
  equal(cas({op: 'eval', expr: rational(commonMagnitude * 3n, commonMagnitude * -6n), bindings: {}}).value,
    {numerator: '-1', denominator: '2'}, 'large fractions reduce exactly to small values');
  equal(cas({op: 'normalize', expr: rational(wideNumerator, 0n)}).status, 'error', 'wide zero denominator rejected before native construction');
  equal(cas({op: 'normalize', expr: rational('not-an-integer', '1')}).status, 'error', 'malformed wide rational rejected');
  const wideMatrix = {rows: 1, cols: 1, data: [rational(1n << 200n, 3n)]};
  const wideInverse = cas({op: 'matrix', request: {operation: {op: 'inverse', input: wideMatrix}}});
  equal(wideInverse.status, 'computed', 'wide matrix inverse');
  const wideIdentity = cas({op: 'matrix', request: {operation: {op: 'mul', left: wideMatrix, right: wideInverse.matrix}}});
  equal(wideIdentity.matrix.data, [rational('1')], 'wide matrix output round trips to exact identity');
  equal(cas({op: 'capabilities'}).rational_input_components, 'arbitrary-precision decimal strings', 'wide rational capability contract');
  equal(cas({op: 'capabilities'}).rational_pool_capacity > 0, true, 'rational pool capacity is explicit');
  let undefinedWideDivisions = 0;
  let definedWideDivisions = 0;
  for (let i = 0; i < 32; i++) {
    rationalSeed = (Math.imul(rationalSeed, 1664525) + 1013904223) >>> 0;
    let n = (1n << 192n) + BigInt(rationalSeed % 101);
    let d = i % 4 === 0 ? 0n : [1n, -1n, 2n, -2n, 5n][rationalSeed % 5];
    const result = cas({op: 'eval', expr: {kind: 'div', numerator: rational(n), denominator: rational(d)}, bindings: {}});
    if (d === 0n) {
      undefinedWideDivisions++;
      equal(result.status, 'unknown', 'seeded wide arithmetic zero divisor');
    } else {
      definedWideDivisions++;
      if (d < 0n) { n = -n; d = -d; }
      let a = n < 0n ? -n : n, b = d;
      while (b !== 0n) { const r = a % b; a = b; b = r; }
      equal(result.value, {numerator: String(n / a), denominator: String(d / a)}, 'independent wide quotient oracle');
    }
  }
  equal([undefinedWideDivisions, definedWideDivisions], [8, 24], 'wide division seed classes are nonempty');
  const smallInputWideResult = {rows: 2, cols: 2, data: [rational(-(1n << 127n)), rational('1'), rational('1'), rational('0')]};
  const grownInverse = cas({op: 'matrix', request: {operation: {op: 'inverse', input: smallInputWideResult}}});
  equal(grownInverse.matrix.data, [rational('0'), rational('1'), rational('1'), rational(1n << 127n)], 'small input may require a wide inverse result');
  const grownIdentity = cas({op: 'matrix', request: {operation: {op: 'mul', left: smallInputWideResult, right: grownInverse.matrix}}});
  equal(grownIdentity.matrix.data, ['1', '0', '0', '1'].map(value => rational(value)), 'wide intermediate inverse reconstructs from bounded input');
  let singularWideMatrices = 0;
  let invertibleWideMatrices = 0;
  for (let i = 0; i < 8; i++) {
    const n = (1n << 192n) + BigInt(i + 1);
    const input = {rows: 2, cols: 2, data: (i % 2 === 0 ? [n, n, n, n] : [n, 0n, 0n, n + 1n]).map(value => rational(value))};
    const inverse = cas({op: 'matrix', request: {operation: {op: 'inverse', input}}});
    if (i % 2 === 0) {
      singularWideMatrices++;
      equal(inverse.status, 'unknown', 'seeded singular wide inverse');
    } else {
      invertibleWideMatrices++;
      equal(inverse.status, 'computed', 'seeded invertible wide matrix');
      const product = cas({op: 'matrix', request: {operation: {op: 'mul', left: input, right: inverse.matrix}}});
      equal(product.matrix.data, ['1', '0', '0', '1'].map(value => rational(value)), 'seeded wide inverse reconstructs identity');
    }
  }
  equal([singularWideMatrices, invertibleWideMatrices], [4, 4], 'wide inverse seed classes are nonempty');
  const leanStream = "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"example-untrusted-provenance\",\"version\":\"4.30.0\"}}}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"identity\"}}\n{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n{\"ie\":0,\"sort\":0}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n{\"ie\":2,\"bvar\":0}\n{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n{\"ie\":4,\"lam\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n{\"thm\":{\"all\":[2],\"levelParams\":[],\"name\":2,\"type\":3,\"value\":4}}\n";
  const lean = JSON.parse(wasm.check_lean_export_json(leanStream, 1000000, 10000));
  equal(lean.status, 'checked', 'Lean kernel admission');
  equal(lean.counts.admitted_declarations, 2, 'completed declaration population');
  equal(lean.footprints.length, lean.declarations.length, 'footprints cover admitted population');
  equal(lean.footprints.find(row => row.name === 'identity').assumptions.map(a => a.name), ['P'], 'actual theorem assumptions');
  equal(lean.input_sha256, '8a1efec5b2d8917d548fdffad4d8d376b2ceeeb46251c2aae248112268fb372d', 'independent delivered byte digest');
  equal(JSON.parse(wasm.check_lean_export_json(leanStream, 1000000, 10000)), lean, 'deterministic import receipt');
  const badLean = JSON.parse(wasm.check_lean_export_json(leanStream.replace('"value":4', '"value":1'), 1000000, 10000));
  equal(badLean.status, 'rejected', 'forged Lean proof rejected');
  equal(badLean.category, 'kernel', 'kernel rejection classification');
  equal(Object.hasOwn(badLean, 'declarations'), false, 'failed import publishes no partial state');
  equal(JSON.parse(wasm.check_lean_export_json(leanStream, 32, 10000)).category, 'resource_limit', 'record byte ceiling');
  equal(JSON.parse(wasm.check_lean_export_json(leanStream, 1000000, 1)).category, 'resource_limit', 'record count ceiling');
  equal(JSON.parse(wasm.check_lean_export_json('invalid JSON', 1000000, 10000)).status, 'error', 'invalid export syntax');
  equal(JSON.parse(wasm.check_lean_export_json(leanStream, 0, 10000)).category, 'configuration', 'positive import limits');
  const evidence = request => JSON.parse(wasm.check_cnf_evidence_json(JSON.stringify(request)));
  const cnfSolve = (formula, limits = {}) => JSON.parse(wasm.solve_cnf_json(JSON.stringify({formula, limits})));
  const searchUnsat = 'p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n';
  const generatedProof = cnfSolve(searchUnsat);
  equal([generatedProof.status, generatedProof.assurance], ['unsat', 'drat_rechecked'], 'native CDCL produces checked DRAT');
  const proofReplay = evidence({op: 'drat', formula: searchUnsat, proof: generatedProof.proof, max_steps: 100});
  equal(proofReplay.claim, 'unsat', 'generated proof independently replayed');
  equal([generatedProof.formula_sha256, generatedProof.proof_sha256], [proofReplay.formula_sha256, proofReplay.evidence_sha256], 'search binds exact premise and proof bytes');
  equal(cnfSolve(searchUnsat), generatedProof, 'direct CNF search is deterministic');
  const boundedReceipt = {op: 'drat', formula: searchUnsat, proof: generatedProof.proof, max_steps: 100};
  for (const [field, reason] of [
    ['max_request_bytes', 'request_byte_limit'], ['max_formula_bytes', 'formula_byte_limit'],
    ['max_clauses', 'clause_limit'], ['max_literals', 'literal_limit'],
    ['max_proof_bytes', 'proof_byte_limit'], ['max_proof_literals', 'proof_literal_limit'],
    ['max_step_literals', 'step_literal_limit']
  ]) {
    const low = evidence({...boundedReceipt, limits: {[field]: 0}});
    equal(low.status, 'unknown', 'evidence admission remains undecided');
    equal(low.reason, reason, 'typed evidence admission reason');
    equal(low.claim, undefined, 'evidence refusal carries no claim');
    equal(low.effective_limits[field], 0, 'evidence profile is inspectable');
  }
  const exactReceipt = evidence({...boundedReceipt, limits: {max_proof_literals: 1, max_step_literals: 1}});
  equal(exactReceipt.status, 'verified', 'raised exact proof volume preserves native replay');
  equal(exactReceipt.evidence_sha256, proofReplay.evidence_sha256, 'admission preserves exact evidence binding');
  equal(evidence({...boundedReceipt, limits: {typo: 1}}).status, 'error', 'strict evidence profile');
  for (const [limits, reason] of [
    [{max_conflicts: 0}, 'conflict_limit'], [{max_variables: 1}, 'variable_limit'],
    [{max_clauses: 3}, 'clause_limit'], [{max_proof_steps: 0}, 'proof_step_limit'],
    [{max_request_bytes: 0}, 'request_byte_limit'],
  ]) {
    const result = cnfSolve(searchUnsat, limits);
    equal([result.status, result.reason, result.proof], ['unknown', reason, undefined], 'CNF admission is not a verdict');
    equal(cnfSolve(searchUnsat, result.effective_limits), result, 'CNF effective profile replays');
  }
  equal(cnfSolve('p cnf 4294967295 0\n').reason, 'variable_limit', 'declared population admitted before solver allocation');
  for (const formula of ['', 'p cnf 1 1\n2 0\n', 'p cnf 1 2\n1 0\n']) equal(cnfSolve(formula).status, 'error', 'malformed DIMACS rejected');
  for (const limits of [{max_conflicts: '0'}, {typo: 1}]) equal(cnfSolve(searchUnsat, limits).status, 'error', 'strict CNF controls');
  // Exhaust all subsets of a fixed clause population; brute force is independent of search.
  const clausePopulation = [[1], [-1], [2], [-2], [1, 2], [-1, -2]];
  for (let mask = 0; mask < 64; mask++) {
    const clauses = clausePopulation.filter((_, i) => mask & (1 << i));
    const formula = `p cnf 3 ${clauses.length}\n${clauses.map(c => c.join(' ') + ' 0').join('\n')}\n`;
    const sat = [0, 1, 2, 3].some(bits => clauses.every(c => c.some(l => Boolean(bits & (1 << (Math.abs(l) - 1))) === (l > 0))));
    const result = cnfSolve(formula);
    equal(result.status, sat ? 'sat' : 'unsat', 'CNF exhaustive truth assignment comparison');
    const replay = sat ? evidence({op: 'model', formula, assignment: result.assignment})
      : evidence({op: 'drat', formula, proof: result.proof, max_steps: 100});
    equal(replay.claim, result.status, 'every direct CNF result carries reusable evidence');
    if (sat) equal(result.assignment.length, 3, 'CNF model includes unused declared variables');
  }
  for (const [formula, expected] of [['p cnf 0 0\n', 'sat'], ['p cnf 0 1\n0\n', 'unsat'], ['p cnf 2 1\n1 -1 0\n', 'sat']]) equal(cnfSolve(formula).status, expected, 'degenerate CNF remains supported');
  const unsatCnf = 'p cnf 1 2\n1 0\n-1 0\n';
  const satCnf = 'p cnf 1 1\n1 0\n';
  const modelRefusal = evidence({op: 'model', formula: satCnf, assignment: [true], limits: {max_assignment_values: 0}});
  equal(modelRefusal.status, 'unknown', 'model volume refusal is undecided');
  equal(modelRefusal.reason, 'assignment_value_limit', 'model volume reason');
  equal(evidence({op: 'model', formula: satCnf, assignment: [true], limits: {max_assignment_values: 1}}).status, 'verified', 'raised model volume replays');
  for (const [op, proof] of [['drat', '0\n'], ['drat_binary', [97, 0]], ['lrat', '3 0 1 2 0\n']]) {
    const accepted = evidence({op, formula: unsatCnf, proof, max_steps: 1});
    equal(accepted.status, 'verified', `${op} independently verified`);
    equal(accepted.claim, 'unsat', `${op} empty-clause claim`);
    const byteRefusal = evidence({op, formula: unsatCnf, proof, max_steps: 1, limits: {max_proof_bytes: 0}});
    equal(byteRefusal.status, 'unknown', `${op} proof bytes admitted before parsing`);
    equal(byteRefusal.reason, 'proof_byte_limit', `${op} typed proof-byte refusal`);
    if (op === 'lrat') for (const [field, reason] of [['max_proof_references', 'proof_reference_limit'], ['max_step_references', 'step_reference_limit']]) {
      const low = evidence({op, formula: unsatCnf, proof, max_steps: 1, limits: {[field]: 0}});
      equal(low.status, 'unknown', 'LRAT references admitted before checking');
      equal(low.reason, reason, 'typed LRAT reference refusal');
    }
    equal(accepted.formula_sha256, 'ac42a371b5a124286c410ed5dfa2e3be7ee7d5b1feac6f08e7e1715f0c3669a8', `${op} exact premise digest`);
    equal(evidence({op, formula: satCnf, proof, max_steps: 1}).status, 'rejected', `${op} wrong premises rejected`);
    equal(evidence({op, formula: unsatCnf, proof, max_steps: 0}).reason, 'step_limit', `${op} resource decline`);
  }
  equal(evidence({op: 'drat', formula: unsatCnf, proof: '', max_steps: 1}).status, 'unknown', 'no empty clause is not evidence');
  equal(evidence({op: 'drat', formula: unsatCnf, proof: '0\ngarbage\n', max_steps: 2}).status, 'error', 'unreadable proof tail is not verified');
  equal(evidence({op: 'model', formula: satCnf, assignment: [true]}).claim, 'sat', 'full CNF model checked');
  equal(evidence({op: 'model', formula: satCnf, assignment: [false]}).status, 'rejected', 'false model rejected');
  equal(evidence({op: 'model', formula: satCnf, assignment: []}).status, 'error', 'incomplete assignment rejected');
  const configured = (mode, input, config = {}) => JSON.parse(wasm.solver_json(JSON.stringify({op: 'run', mode, input, config})));
  const solverCatalog = JSON.parse(wasm.solver_json('{"op":"capabilities"}'));
  equal(solverCatalog.modes, ['solve', 'session', 'box', 'lex'], 'configured solver modes');
  const configInput = '(set-logic QF_BV) (declare-const x (_ BitVec 8)) (assert (= x #x2a)) (check-sat)';
  const limitedConfig = configured('solve', configInput, {node_budget: '0', preprocess: false});
  equal(limitedConfig.status, 'unknown', 'configured node budget actually enforced');
  equal(limitedConfig.detail.includes('NodeBudget'), true, 'configured node budget classified');
  equal(configured('solve', configInput, {node_budget: '18446744073709551615'}).effective_config.node_budget,
    '18446744073709551615', 'u64 limit preserved beyond JS number precision');
  for (const option of solverCatalog.boolean_fields) {
    const result = configured('solve', configInput, {[option]: true});
    equal(result.status, 'sat', `${option} native config route`);
    equal(result.effective_config[option], true, `${option} recorded value`);
  }
  for (const kind of solverCatalog.bit_lowering) {
    const result = configured('solve', configInput, {bit_lowering: {kind}});
    equal(result.status, 'sat', `${kind} lowering`);
    equal(result.effective_config.bit_lowering.kind, kind, `${kind} recorded lowering`);
  }
  for (const model_preference of solverCatalog.model_preferences) {
    const result = configured('session', `${configInput} (get-value (x))`, {model_preference});
    equal(result.responses[0].status, 'sat', `${model_preference} model preference`);
    equal(result.effective_config.model_preference, model_preference, 'recorded preference');
  }
  for (const config of [{node_budget: 1}, {node_budget: '18446744073709551616'}, {unknown_option: true},
    {bit_lowering: {kind: 'range_sliced', policy: {min_exact_avoided_percent: 101}}}]) {
    equal(configured('solve', configInput, config).status, 'error', 'invalid config rejected');
  }
  const optInput = '(set-logic QF_BV) (declare-const x (_ BitVec 8)) (assert (bvule x #x0a)) (minimize x)';
  for (const mode of ['box', 'lex']) {
    equal(configured(mode, optInput, {node_budget: '0', preprocess: false}).objectives[0].status, 'unknown', `${mode} propagates configured node budget`);
    equal(configured(mode, optInput, {timeout_ms: 2000}).objectives[0].value, '0', `${mode} configured optimum`);
  }
  const effectiveConfig = configured('solve', configInput, {timeout_ms: 2000}).effective_config;
  equal(configured('solve', configInput, effectiveConfig).status, 'sat', 'effective config is replayable');
  const orNames = Array.from({length: 1000}, (_, i) => `wide_or_${i}`);
  const wideOrInput = `(set-logic QF_BV) ${orNames.map(n => `(declare-const ${n} Bool)`).join(' ')}
    (declare-const wide_or_z Bool) (assert (not (and (or ${orNames.join(' ')}) wide_or_z))) (check-sat)`;
  equal(configured('solve', wideOrInput, {timeout_ms: 10000, preprocess: false}).status, 'sat', 'wide OR front door with preprocessing disabled');
  const boolean = (operation, limits = {}) => cas({op: 'boolean', request: {operation, ...limits}});
  const bv = name => ({kind: 'var', name});
  const bp = bv('p'), bq = bv('q');
  equal(boolean({op: 'capabilities'}).operations.includes('simplify_qmc'), true, 'Boolean catalog');
  for (const [kind, value] of [['and', true], ['or', false], ['xor', false]]) {
    equal(boolean({op: 'evaluate', expr: {kind, args: []}, assignment: {}}).value, value, `empty Boolean ${kind}`);
  }
  for (const name of ['true', '__proto__', 'π"\\\n']) {
    equal(boolean({op: 'evaluate', expr: bv(name), assignment: Object.fromEntries([[name, false]])}).value, false, 'literal Boolean names');
  }
  equal(boolean({op: 'evaluate', expr: {kind: 'or', args: [{kind: 'const', value: true}, bp]}, assignment: {}}).status, 'error', 'strict complete Boolean assignment');
  equal(boolean({op: 'evaluate', expr: {kind: 'not', arg: bp}, assignment: {p: false}}).value, true, 'Boolean negation');
  equal(boolean({op: 'evaluate', expr: {kind: 'iff', left: bp, right: bq}, assignment: {p: true, q: false}}).value, false, 'Boolean iff');
  const implication = {kind: 'implies', left: bv('a'), right: bv('b')};
  const truthTable = boolean({op: 'truth_table', expr: implication}, {max_rows: 4});
  equal(truthTable.variables, ['a', 'b'], 'Boolean variable order');
  equal(truthTable.rows, [[[false, false], true], [[false, true], true], [[true, false], false], [[true, true], true]], 'Boolean binary row order');
  equal(boolean({op: 'truth_table', expr: implication}, {max_rows: 3}).status, 'unknown', 'Boolean row limit');
  equal(boolean({op: 'properties', expr: {kind: 'or', args: [bp, {kind: 'not', arg: bp}]}}).tautology, true, 'Boolean tautology');
  const contradiction = boolean({op: 'properties', expr: {kind: 'and', args: [bp, {kind: 'not', arg: bp}]}});
  equal([contradiction.satisfiable, contradiction.contradiction, contradiction.rows_checked], [false, true, 2], 'Boolean contradiction');
  equal(boolean({op: 'equivalent', left: bp, right: bq}, {max_rows: 2}).status, 'unknown', 'Boolean union admission');
  equal(boolean({op: 'equivalent', left: bp, right: bq}, {max_rows: 4}).equivalent, false, 'Boolean inequivalence');
  equal(boolean({op: 'properties', expr: {kind: 'const', value: true}}, {max_rows: 0}).status, 'unknown', 'Boolean constant row still charged');
  equal(boolean({op: 'inspect', expr: {kind: 'xor', args: [bq, bp]}}).variables, ['p', 'q'], 'Boolean inspection');
  const parity = {kind: 'xor', args: [bp, bq]};
  for (const op of ['to_dnf', 'to_cnf', 'simplify_qmc']) {
    const result = boolean({op, expr: parity});
    equal(result.status, 'computed', `Boolean ${op}`);
    equal(result.equivalent_rechecked, true, `Boolean ${op} native replay`);
    equal(boolean({op: 'equivalent', left: parity, right: result.expr}).equivalent, true, `Boolean ${op} wire replay`);
    equal(boolean({op, expr: parity}, {max_expression_nodes: result.nodes}).status, 'computed', `Boolean ${op} output at bound`);
    equal(boolean({op, expr: parity}, {max_expression_nodes: result.nodes - 1}).status, 'unknown', `Boolean ${op} output beyond bound`);
  }
  const thirteen = {kind: 'and', args: Array.from({length: 13}, (_, i) => bv(`v${i}`))};
  equal(boolean({op: 'properties', expr: thirteen}).reason, 'boolean_row_budget', 'Boolean default row bound');
  equal(boolean({op: 'properties', expr: thirteen}, {max_rows: 8192}).satisfiable, true, 'Boolean caller can raise row bound');
  const twentyOne = {kind: 'or', args: Array.from({length: 21}, (_, i) => bv(`v${i}`))};
  equal(boolean({op: 'properties', expr: twentyOne}, {max_rows: 4294967295}).reason, 'boolean_variable_limit', 'Boolean native cap');
  equal(boolean({op: 'evaluate', expr: {...bp, unexpected: 1}, assignment: {p: true}}).status, 'error', 'Boolean AST unknown fields');
  const fps = (operation, limits = {}) => cas({op: 'fps', request: {operation, limits}});
  const fq = n => ({numerator: String(n), denominator: '1'});
  const fs = (order, coefficients) => ({order, coefficients: coefficients.map(fq)});
  const fpsCatalog = fps({op: 'capabilities'});
  equal(fpsCatalog.operations, ['capabilities', 'from_coefficients', 'zero', 'one', 'constant', 'identity', 'coefficient', 'truncate', 'add', 'sub', 'mul', 'neg', 'scale', 'shift_left', 'shift_right', 'derivative', 'integral', 'compose', 'inverse', 'reversion', 'rational_expansion', 'from_recurrence', 'check'], 'native formal series catalog');
  const fmul = (a, b, order) => Array.from({length: order + 1}, (_, n) => {
    let sum = 0n;
    for (let i = 0; i <= n; i++) sum += (a[i] || 0n) * (b[n - i] || 0n);
    return sum;
  });
  const fcompose = (a, b, order) => {
    let powers = [1n, ...Array(order).fill(0n)], result = Array(order + 1).fill(0n);
    for (let k = 0; k <= order; k++) {
      result = result.map((value, n) => value + (a[k] || 0n) * powers[n]);
      powers = fmul(powers, b, order);
    }
    return result;
  };
  const fvalues = result => result.series.coefficients.map(c => {
    if (c.denominator !== '1') throw new Error('expected integer series reference');
    return BigInt(c.numerator);
  });
  for (const a of [[0, 0, 0], [1, 2, -1], [-2, 0, 3]]) for (const b of [[1, 1, 1], [0, -1, 2]]) {
    const left = fs(2, a), right = fs(2, b);
    equal(fps({op: 'add', left, right}).series, fs(2, a.map((x, i) => x + b[i])), 'formal coefficientwise sum');
    equal(fps({op: 'sub', left, right}).series, fs(2, a.map((x, i) => x - b[i])), 'formal coefficientwise difference');
    equal(fps({op: 'mul', left, right}).series, fs(2, fmul(a.map(BigInt), b.map(BigInt), 2)), 'formal Cauchy product independently evaluated');
    const inner = fs(2, [0, b[1], b[2]]);
    equal(fps({op: 'compose', outer: left, inner}).series, fs(2, fcompose(a.map(BigInt), [0n, BigInt(b[1]), BigInt(b[2])], 2)), 'formal composition independently sums powers');
  }
  equal(fps({op: 'add', left: fs(4, [1, 2]), right: fs(1, [3, 4])}).series, fs(1, [4, 6]), 'binary formal precision is the minimum order');
  equal(fps({op: 'from_coefficients', input: fs(1, [1, 2, 99])}).series, fs(1, [1, 2]), 'constructor truncates supplied coefficients');
  equal(fps({op: 'from_coefficients', input: fs(3, [1])}).series, fs(3, [1, 0, 0, 0]), 'constructor pads known coefficients');
  equal(fps({op: 'zero', order: 0}).series, fs(0, [0]), 'zero order contains one known coefficient');
  equal(fps({op: 'one', order: 3}).series, fs(3, [1, 0, 0, 0]), 'formal one constructor');
  equal(fps({op: 'identity', order: 3}).series, fs(3, [0, 1, 0, 0]), 'formal identity constructor');
  equal(fps({op: 'neg', input: fs(2, [1, -2, 3])}).series, fs(2, [-1, 2, -3]), 'formal negation');
  equal(fps({op: 'scale', input: fs(2, [1, -2, 3]), factor: fq(-2)}).series, fs(2, [-2, 4, -6]), 'formal scalar multiplication');
  equal(fps({op: 'derivative', input: fs(3, [1, 2, 3, 4])}).series, fs(2, [2, 6, 12]), 'formal derivative loses one order');
  equal(fps({op: 'integral', input: fs(2, [1, 2, 3])}).series, fs(3, [0, 1, 1, 1]), 'formal integral gains one order');
  equal(fps({op: 'integral', input: fs(0, [2])}).series, fs(1, [0, 2]), 'order-zero integral retains precision');
  equal(fps({op: 'derivative', input: fs(0, [1])}).reason, 'fps_derivative_precision', 'unknown derivative coefficient is not fabricated as zero');
  equal(fps({op: 'coefficient', input: fs(1, [1, 2]), index: 4294967295}).reason, 'fps_coefficient_unknown', 'coefficient beyond truncation is unknown');
  equal(fps({op: 'coefficient', input: fs(1, [1, 2]), index: 1}).value, fq(2), 'known formal coefficient');
  equal(fps({op: 'truncate', input: fs(3, [1, 2, 3, 4]), order: 4294967295}).series, fs(3, [1, 2, 3, 4]), 're-truncation never invents precision');
  equal(fps({op: 'shift_left', input: fs(3, [1, 2, 3, 4]), amount: 4294967295}).series, fs(3, [0, 0, 0, 0]), 'full-u32 shift is exactly zero without target overflow');
  equal(fps({op: 'shift_left', input: fs(3, [1, 2]), amount: 2}).series, fs(3, [0, 0, 1, 2]), 'formal left shift');
  equal(fps({op: 'shift_right', input: fs(3, [0, 0, 2, 3]), amount: 2}).series, fs(1, [2, 3]), 'formal division loses known orders');
  const fg = fps({op: 'inverse', input: fs(128, [1, -1])});
  equal(fg.status, 'certified', 'ordinary order128 geometric inverse remains admitted');
  equal(fg.series, fs(128, Array(129).fill(1)), 'geometric inverse has independently known coefficients');
  const producedFps = [fg];
  for (const input of [fs(5, [1, 2, -1]), fs(7, [-1, 0, 1])]) {
    const result = fps({op: 'inverse', input});
    equal(result.status, 'certified', 'formal inverse carries native certificate');
    equal(fmul(input.coefficients.map(c => BigInt(c.numerator)), fvalues(result), input.order).map(String), ['1', ...Array(input.order).fill('0')], 'inverse product independently checked');
    producedFps.push(result);
  }
  const reversed = fps({op: 'reversion', input: fs(12, [0, 1, 1])});
  equal(reversed.status, 'certified', 'formal reversion carries native certificate');
  equal(fcompose([0n, 1n, 1n], fvalues(reversed), 12).map(String), ['0', '1', ...Array(11).fill('0')], 'reversion independently composes to x');
  producedFps.push(reversed);
  const rationalExpansion = fps({op: 'rational_expansion', numerator: [fq(1)], denominator: [fq(1), fq(-1), fq(-1)], order: 10});
  equal(rationalExpansion.status, 'certified', 'rational expansion carries native certificate');
  equal(rationalExpansion.series, fs(10, [1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89]), 'rational expansion independently known Fibonacci coefficients');
  producedFps.push(rationalExpansion);
  const recurrent = fps({op: 'from_recurrence', coefficients: [fq(1), fq(1)], initial_terms: [fq(0), fq(1)], order: 10});
  equal([recurrent.status, recurrent.equations_checked], ['certified', 9], 'recurrence checks every produced non-initial term');
  equal(recurrent.series, fs(10, [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55]), 'native recurrence sequence independently known');
  producedFps.push(recurrent);
  for (const produced of producedFps) {
    equal(fps({op: 'check', certificate: produced.certificate}).status, 'verified', 'stored formal-series evidence independently replays');
    const forged = structuredClone(produced.certificate);
    if (forged.kind === 'inverse') forged.inverse.coefficients[0] = fq(9);
    else if (forged.kind === 'reversion') forged.reversion.coefficients[1] = fq(9);
    else if (forged.kind === 'rational_expansion') forged.expansion.coefficients[0] = fq(9);
    else forged.terms[forged.terms.length - 1] = fq(999);
    equal(fps({op: 'check', certificate: forged}).status, 'rejected', 'forged formal-series coefficients rejected');
    const wrongOrder = {...produced.certificate, order: produced.certificate.order + 1};
    equal(fps({op: 'check', certificate: wrongOrder}, {max_order: 129}).status, 'rejected', 'declared identity/recurrence order is preserved and checked');
  }
  const noncanonicalFps = structuredClone(fg.certificate);
  noncanonicalFps.series.coefficients.push(fq(0));
  equal(fps({op: 'check', certificate: noncanonicalFps}).reason, 'fps_noncanonical_certificate_series', 'certificate series never truncate away carried data');
  const extraNumerator = structuredClone(rationalExpansion.certificate);
  extraNumerator.numerator = Array(12).fill(fq(0));
  equal(fps({op: 'check', certificate: extraNumerator}).status, 'rejected', 'rational certificate data past truncation is rejected');
  for (const patch of [{terms_fitted: 999}, {terms: [fq(0)], terms_fitted: 1}]) equal(fps({op: 'check', certificate: {...recurrent.certificate, ...patch}}).status, 'rejected', 'recurrence metadata/vacuity cannot be normalized away');
  equal(fps({op: 'from_recurrence', coefficients: [fq(1)], initial_terms: [fq(1), fq(2)], order: 3}).status, 'invalid', 'inconsistent supplied initial recurrence equations rejected');
  const fw = (1n << 256n) + 3n;
  equal(fps({op: 'scale', input: fs(1, [fw, -fw]), factor: fq(fw)}).series, fs(1, [fw * fw, -fw * fw]), 'formal coefficients compute beyond i128');
  const fpsWideInverse = fps({op: 'inverse', input: fs(2, [fw])});
  equal(fpsWideInverse.series.coefficients[0], {numerator: '1', denominator: String(fw)}, 'formal inverse retains arbitrary-precision denominator');
  equal(fps({op: 'check', certificate: fpsWideInverse.certificate}).status, 'verified', 'wide inverse identity independently replays');
  for (const [operation, limits, reason] of [
    [{op: 'zero', order: 3}, {max_order: 2}, 'fps_order_budget'],
    [{op: 'from_coefficients', input: fs(1, [1, 2])}, {max_coefficients: 1}, 'fps_coefficient_budget'],
    [{op: 'constant', order: 0, value: fq(1000)}, {max_component_bits: 2}, 'fps_component_bit_budget'],
    [{op: 'zero', order: 0}, {max_estimated_work_bits: '0'}, 'fps_work_budget'],
  ]) {
    const result = fps(operation, limits);
    equal([result.status, result.reason], ['unknown', reason], 'formal series admission refuses before native work');
    equal(fps(operation, result.effective_limits), result, 'formal series effective profile replays');
    equal(fps(operation).status, 'computed', 'raised default formal series limits admit same operation');
  }
  const impossibleFps = fps({op: 'zero', order: 4294967295}, {max_order: 4294967295, max_estimated_work_bits: '18446744073709551615'});
  equal([impossibleFps.status, impossibleFps.reason], ['unknown', 'fps_address_space_limit'], 'raised formal order cannot overflow WASM vector capacity');
  equal(fps({op: 'one', order: 0}).series, fs(0, [1]), 'instance remains usable after impossible formal order');
  for (const operation of [
    {op: 'inverse', input: fs(2, [0, 1])}, {op: 'reversion', input: fs(2, [1, 1])},
    {op: 'reversion', input: fs(0, [0])}, {op: 'compose', outer: fs(2, [1, 1]), inner: fs(2, [1])},
    {op: 'shift_right', input: fs(2, [1]), amount: 1}, {op: 'shift_right', input: fs(2, [0]), amount: 4294967295},
    {op: 'rational_expansion', numerator: [fq(1)], denominator: [], order: 2},
    {op: 'rational_expansion', numerator: [fq(1)], denominator: [fq(0)], order: 2},
  ]) equal(fps(operation).reason, 'fps_native_decline', 'native formal fragment/side-condition declines preserved');
  for (const limits of [{typo: 1}, {max_estimated_work_bits: 1}, {max_estimated_work_bits: 'bad'}]) equal(fps({op: 'capabilities'}, limits).status, 'error', 'strict formal series controls');
  equal(fps({op: 'capabilities'}, {max_estimated_work_bits: '18446744073709551615'}).effective_limits.max_estimated_work_bits, '18446744073709551615', 'formal work budget crosses full u64 exactly');
  equal(fps({op: 'constant', order: 0, value: {numerator: '1', denominator: '0'}}).status, 'error', 'zero rational denominator is not a formal coefficient');
  const statistics = (operation, limits = {}) => cas({op: 'statistics', request: {operation, limits}});
  equal(statistics({op: 'capabilities'}).operations, ['capabilities', 'mean', 'median', 'mode', 'variance', 'sample_variance', 'covariance'], 'native rational statistics catalog');
  function q(n, d = 1n) {
    if (d < 0n) { n = -n; d = -d; }
    let a = n < 0n ? -n : n, b = d;
    while (b) [a, b] = [b, a % b];
    return [n / a, d / a];
  }
  const qAdd = (a, b) => q(a[0] * b[1] + b[0] * a[1], a[1] * b[1]);
  const qMul = (a, b) => q(a[0] * b[0], a[1] * b[1]);
  const qNeg = a => [-a[0], a[1]];
  const qScale = (a, divisor) => q(a[0], a[1] * BigInt(divisor));
  const qWire = a => ({numerator: String(a[0]), denominator: String(a[1])});
  const qSum = values => values.reduce(qAdd, [0n, 1n]);
  const qCompare = (a, b) => a[0] * b[1] < b[0] * a[1] ? -1 : a[0] * b[1] > b[0] * a[1] ? 1 : 0;
  const statAlphabet = [q(-1n, 2n), q(0n), q(3n, 2n)];
  function sequences(length) { return length ? sequences(length - 1).flatMap(xs => statAlphabet.map(x => [...xs, x])) : [[]]; }
  for (let length = 0; length <= 4; length++) for (const xs of sequences(length)) {
    const input = xs.map(qWire), sorted = [...xs].sort(qCompare);
    const mean = length ? qScale(qSum(xs), length) : null;
    // E[X²]-E[X]², independently of the native squared-deviation loop.
    const variance = length ? qAdd(qScale(qSum(xs.map(x => qMul(x, x))), length), qNeg(qMul(mean, mean))) : null;
    const median = !length ? null : length % 2 ? sorted[Math.floor(length / 2)] : qScale(qAdd(sorted[length / 2 - 1], sorted[length / 2]), 2);
    const sampleVariance = length < 2 ? null : qScale(qMul(variance, [BigInt(length), 1n]), length - 1);
    for (const [op, expected] of [['mean', mean], ['median', median], ['variance', variance], ['sample_variance', sampleVariance]]) {
      const result = statistics({op, input});
      equal(expected ? [result.status, result.value] : [result.status, result.reason],
        expected ? ['computed', qWire(expected)] : ['unknown', 'statistics_undefined'], `exact ${op} matches independent rational reference`);
    }
    const counts = new Map();
    xs.forEach(x => { const key = JSON.stringify(qWire(x)); counts.set(key, (counts.get(key) || 0) + 1); });
    const highest = Math.max(0, ...counts.values());
    const modes = statAlphabet.filter(x => counts.get(JSON.stringify(qWire(x))) === highest).map(qWire);
    const modeResult = statistics({op: 'mode', input});
    equal([modeResult.status, modeResult.values], ['computed', modes], 'exact modes match independent frequency map');
    const ys = xs.map((x, i) => qAdd(qMul(x, q(2n)), q(BigInt(i + 1))));
    const meanY = length ? qScale(qSum(ys), length) : null;
    const covariance = length ? qAdd(qScale(qSum(xs.map((x, i) => qMul(x, ys[i]))), length), qNeg(qMul(mean, meanY))) : null;
    const covResult = statistics({op: 'covariance', xs: input, ys: ys.map(qWire)});
    equal(covariance ? [covResult.status, covResult.value] : [covResult.status, covResult.reason],
      covariance ? ['computed', qWire(covariance)] : ['unknown', 'statistics_undefined'], 'population covariance matches independent cross-moment reference');
  }
  const statMean = {op: 'mean', input: [qWire(q(1n)), qWire(q(2n))]};
  for (const [operation, limits, reason] of [
    [statMean, {max_values: 1}, 'statistics_value_budget'],
    [{op: 'covariance', xs: [qWire(q(1n))], ys: [qWire(q(2n))]}, {max_values: 1}, 'statistics_value_budget'],
    [statMean, {max_component_bits: 3}, 'statistics_component_bit_budget'],
    [statMean, {max_estimated_work_bits: '335'}, 'statistics_work_budget'],
    [{op: 'mean', input: [{numerator: '0'.repeat(5000) + '1', denominator: '1'}]}, {max_estimated_work_bits: '1000'}, 'statistics_work_budget'],
  ]) {
    const result = statistics(operation, limits);
    equal([result.status, result.reason], ['unknown', reason], 'statistics admission is distinct from arithmetic decline');
    equal(statistics(operation, result.effective_limits), result, 'statistics effective profile replays');
    equal(statistics(operation).status, 'computed', 'raised statistics limits admit the same data');
  }
  equal(statistics(statMean, {max_values: 2, max_component_bits: 4, max_estimated_work_bits: '367'}).value, qWire(q(3n, 2n)), 'raw plus native nominal statistics boundary');
  equal(statistics({op: 'mode', input: []}, {max_values: 0, max_component_bits: 0, max_estimated_work_bits: '0'}).values, [], 'empty mode is defined under zero admission');
  const statBig = 10n ** 100n + 7n;
  const statWideInput = [qWire(q(statBig)), qWire(q(statBig + 1n)), {numerator: String(statBig * 2n), denominator: '2'}];
  const wideMode = statistics({op: 'mode', input: statWideInput});
  equal(wideMode.values, [qWire(q(statBig))], 'wide mode counts canonical rational values');
  equal(statistics({op: 'median', input: statWideInput}).value, qWire(q(statBig)), 'odd median retains arbitrary-precision values');
  equal(statistics({op: 'mode', input: wideMode.values}).values, wideMode.values, 'wide statistical output is reusable input');
  equal(statistics({op: 'median', input: [qWire(q(-statBig)), qWire(q(statBig))]}).value, qWire(q(0n)), 'even wide median can cancel to a native result');
  equal(statistics({op: 'median', input: [qWire(q(0n)), qWire(q(1n, statBig)), qWire(q(1n))]}).value, qWire(q(1n, statBig)), 'wide denominators retain exact ordering');
  for (const [operation, expected] of [
    [{op: 'mean', input: [qWire(q(statBig))]}, q(statBig)],
    [{op: 'median', input: [qWire(q(statBig)), qWire(q(statBig))]}, q(statBig)],
    [{op: 'mean', input: [qWire(q((1n << 127n) - 1n)), qWire(q((1n << 127n) - 1n))]}, q((1n << 127n) - 1n)],
  ]) equal(statistics(operation).value, qWire(expected), 'wide arithmetic computed without demotion');
  for (const [magnitude, low, raised] of [[4n, 4, 5], [1n << 200n, 210, 410]]) {
    const operation = {op: 'variance', input: [qWire(q(magnitude)), qWire(q(-magnitude))]};
    const declined = statistics(operation, {max_component_bits: low});
    equal([declined.status, declined.reason], ['unknown', 'statistics_component_bit_budget'], 'native output width is admitted independently of raw input width');
    equal(statistics(operation, {max_component_bits: raised}).value, qWire(q(magnitude * magnitude)), 'native output width can be raised');
  }
  const wideStatSets = [
    [q(statBig - 3n), q(statBig), q(statBig + 2n), q(statBig + 7n)],
    [q(1n, (1n << 151n) + 3n), q(-7n, (1n << 157n) + 1n), q(11n, (1n << 163n) + 5n)],
    [q(-statBig), q(statBig)],
  ];
  for (const xs of wideStatSets) {
    const n = xs.length, sorted = [...xs].sort(qCompare);
    const pairSum = qSum(xs.flatMap(x => xs.map(y => { const d = qAdd(x, qNeg(y)); return qMul(d, d); })));
    const ys = xs.map((x, i) => qAdd(qMul(x, q(-2n)), q(BigInt(i))));
    const cross = qSum(xs.flatMap((x, i) => xs.map((y, j) => qMul(qAdd(x, qNeg(y)), qAdd(ys[i], qNeg(ys[j]))))));
    for (const [op, expected] of [
      ['mean', qScale(qSum(xs), n)],
      ['median', n % 2 ? sorted[Math.floor(n / 2)] : qScale(qAdd(sorted[n / 2 - 1], sorted[n / 2]), 2)],
      ['variance', qScale(pairSum, 2 * n * n)],
      ['sample_variance', qScale(pairSum, 2 * n * (n - 1))],
    ]) {
      const result = statistics({op, input: xs.map(qWire)});
      equal([result.status, result.value], ['computed', qWire(expected)], 'wide statistic matches independent pairwise reference');
      equal(BigInt(result.work_bits_used) > 0n, true, 'wide statistics charges native work');
    }
    equal(statistics({op: 'covariance', xs: xs.map(qWire), ys: ys.map(qWire)}).value, qWire(qScale(cross, 2 * n * n)), 'wide covariance matches independent pairwise reference');
  }
  equal(statistics(statMean).work_bits_used, '367', 'native arithmetic work is included');
  equal(statistics(statMean, {max_estimated_work_bits: '366'}).reason, 'statistics_work_budget', 'native work is admitted after raw preflight');
  equal(statistics(statMean, {max_intermediate_bits: 2}).reason, 'statistics_intermediate_bit_budget', 'native temporary width admission');
  equal(statistics(statMean, {max_intermediate_bits: 4}).status, 'computed', 'native temporary width can be raised');
  equal(statistics({op: 'mean', input: [{numerator: '1', denominator: '-2'}]}).value, qWire(q(-1n, 2n)), 'valid wire denominator signs normalize before native validation');
  equal(statistics({op: 'covariance', xs: [], ys: [qWire(q(1n))]}).status, 'invalid', 'covariance requires equal lengths');
  for (const input of [[{numerator: '1', denominator: '0'}], [{numerator: 'bad', denominator: '1'}], [{numerator: 1, denominator: '1'}]]) equal(statistics({op: 'mean', input}).status, 'error', 'invalid exact data rejected');
  for (const limits of [{max_values: -1}, {typo: 1}, {max_estimated_work_bits: 10}, {max_estimated_work_bits: 'bad'}]) equal(statistics({op: 'capabilities'}, limits).status, 'error', 'strict statistics profile');
  equal(statistics({op: 'capabilities'}, {max_estimated_work_bits: '18446744073709551615'}).effective_limits.max_estimated_work_bits, '18446744073709551615', 'statistics work precision survives JS');
  const statLiteralLimited = JSON.parse(wasm.cas_json_with_limits(JSON.stringify({op: 'statistics', request: {operation: {op: 'mean', input: [qWire(q(10n))]}}}), JSON.stringify({max_literal_digits: 1})));
  equal(statLiteralLimited.reason, 'cas_integer_literal_digits', 'enclosing literal admission applies before statistics parse');
  const sequence = (operation, limits = {}) => cas({op: 'sequences', request: {operation, limits}});
  equal(sequence({op: 'capabilities'}).operations, ['capabilities', 'guess_linear_recurrence', 'rational_generating_function', 'guess_p_recursive', 'check'], 'sequence producer and replay catalog');
  const readQ = x => q(BigInt(x.numerator), BigInt(x.denominator));
  const sequenceTerms = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34].map(fq);
  const linearFit = sequence({op: 'guess_linear_recurrence', terms: sequenceTerms});
  equal([linearFit.status, linearFit.claim_scope, linearFit.terms_checked], ['certified', 'supplied terms only', 10], 'linear fit explicitly covers finite supplied population');
  equal(linearFit.certificate.terms, sequenceTerms, 'linear certificate binds actual input terms');
  const linearCoefficients = linearFit.certificate.coefficients.map(readQ);
  for (let i = linearCoefficients.length; i < sequenceTerms.length; i++) {
    equal(qWire(qSum(linearCoefficients.map((a, j) => qMul(a, readQ(sequenceTerms[i - j - 1]))))), sequenceTerms[i], 'independent rational linear recurrence replay');
  }
  equal(fps({op: 'check', certificate: linearFit.certificate}).status, 'verified', 'sequence recurrence interoperates with FPS replay');
  const generatingFit = sequence({op: 'rational_generating_function', recurrence: linearFit.certificate});
  equal(generatingFit.status, 'certified', 'native rational generating function exposed');
  equal(sequence({op: 'check', certificate: generatingFit.certificate}).status, 'verified', 'generating function native evidence replay');
  const generatingCertificate = generatingFit.certificate;
  for (let i = 0; i < sequenceTerms.length; i++) {
    const convolution = qSum(generatingCertificate.denominator.slice(0, i + 1).map((a, j) => qMul(readQ(a), readQ(sequenceTerms[i - j]))));
    equal(qWire(convolution), generatingCertificate.numerator[i] || fq(0), 'independent generating function convolution');
  }
  let sequenceFactorial = 1n;
  const factorialTerms = Array.from({length: 41}, (_, i) => { if (i) sequenceFactorial *= BigInt(i); return qWire(q(sequenceFactorial)); });
  const polynomialFit = sequence({op: 'guess_p_recursive', terms: factorialTerms, max_order: 1, max_degree: 1});
  equal([polynomialFit.status, polynomialFit.terms_checked, polynomialFit.equations_checked], ['certified', 41, 40], 'wide factorial P-recursive fit');
  equal(polynomialFit.certificate.terms, factorialTerms, 'P-recursive fit binds every wide input term');
  const polyEvaluate = (coefficients, n) => coefficients.reduceRight((acc, coefficient) => qAdd(readQ(coefficient), qMul(q(BigInt(n)), acc)), q(0n));
  for (let n = 0; n < 40; n++) {
    equal(qWire(qSum(polynomialFit.certificate.coefficients.map((poly, shift) => qMul(polyEvaluate(poly, n), readQ(factorialTerms[n + shift]))))), fq(0), 'independent polynomial recurrence evaluation');
  }
  equal(sequence({op: 'check', certificate: polynomialFit.certificate}).equations_checked, 40, 'P-recursive stored replay covers actual equations');
  const quadraticSequenceTerms = [1n, 2n];
  for (let n = 0; n < 28; n++) quadraticSequenceTerms.push(BigInt(n + 1) ** 2n * quadraticSequenceTerms[n] + quadraticSequenceTerms[n + 1]);
  const quadraticSequenceFit = sequence({op: 'guess_p_recursive', terms: quadraticSequenceTerms.map(fq), max_order: 2, max_degree: 2});
  equal([quadraticSequenceFit.status, quadraticSequenceFit.certificate.order, quadraticSequenceFit.certificate.degree, quadraticSequenceFit.equations_checked], ['certified', 2, 2, 28], 'higher-order quadratic polynomial recurrence retains both dimensions');
  equal(sequence({op: 'check', certificate: quadraticSequenceFit.certificate}).status, 'verified', 'higher-order polynomial evidence replays');
  for (let n = 0; n < 28; n++) {
    equal(qWire(qSum(quadraticSequenceFit.certificate.coefficients.map((poly, shift) => qMul(polyEvaluate(poly, n), q(quadraticSequenceTerms[n + shift]))))), fq(0), 'independent higher-order polynomial recurrence evaluation');
  }

  for (const [key, value] of [['degree', 2], ['order', 2], ['terms_fitted', 40], ['terms', factorialTerms.slice(1)], ['coefficients', [[fq(1), fq(1)], []]]]) {
    const bad = {...polynomialFit.certificate, [key]: value};
    equal(sequence({op: 'check', certificate: bad}).status, 'rejected', `P-recursive forged ${key} rejected`);
  }
  for (const [key, value] of [['numerator', [fq(7)]], ['denominator', [fq(1), fq(-2)]], ['terms', [...sequenceTerms.slice(0, -1), fq(35)]]]) {
    equal(sequence({op: 'check', certificate: {...generatingCertificate, [key]: value}}).status, 'rejected', `generating function forged ${key} rejected`);
  }
  const vacuousSequence = {kind: 'p_recursive', coefficients: [[fq(0), fq(-1), fq(1)], [fq(0), fq(-1), fq(1)]], terms: [fq(1), fq(2), fq(3)], order: 1, degree: 2, terms_fitted: 3};
  equal(sequence({op: 'check', certificate: vacuousSequence}).status, 'rejected', 'polynomial operator vanishing on every observed index is rejected');
  const wrongNestedIdentity = fps({op: 'inverse', input: fs(9, [1, -1])}).certificate;
  equal(fps({op: 'check', certificate: wrongNestedIdentity}).status, 'verified', 'wrong-kind nested identity has a valid independent control');
  equal(sequence({op: 'check', certificate: {...generatingCertificate, expansion: wrongNestedIdentity}}).status, 'rejected', 'valid inverse cannot substitute for rational-expansion evidence');
  const tailedGenerating = JSON.parse(JSON.stringify(generatingCertificate));
  tailedGenerating.expansion.expansion.coefficients.push(fq(0));
  equal(sequence({op: 'check', certificate: tailedGenerating}).status, 'rejected', 'nested generating-function evidence cannot erase data beyond precision');
  const zeroSequenceFit = sequence({op: 'guess_linear_recurrence', terms: Array(6).fill(fq(0))});
  equal(zeroSequenceFit.status, 'certified', 'native zero sequence fit retained');
  equal(sequence({op: 'check', certificate: zeroSequenceFit.certificate}).status, 'verified', 'zero sequence finite fit replays');
  equal(sequence({op: 'guess_p_recursive', terms: [], max_order: 0, max_degree: 0}, {max_estimated_work_bits: '0'}).reason, 'sequence_no_terms', 'empty sequence is a native decline under zero work');
  const shortSequence = sequence({op: 'guess_p_recursive', terms: [fq(1), fq(2)], max_order: 0, max_degree: 1});
  equal([shortSequence.reason, shortSequence.unknowns, shortSequence.equations, shortSequence.effective_search.max_order], ['sequence_underdetermined', 2, 1, 1], 'native underdetermination and normalized search caps retained');
  equal(sequence({op: 'guess_p_recursive', terms: [2, 3, 5, 7, 11, 13].map(fq), max_order: 1, max_degree: 0}).reason, 'sequence_no_recurrence_found', 'native no-fit decline retained');
  const sequenceLinearOperation = {op: 'guess_linear_recurrence', terms: sequenceTerms};
  for (const [limits, reason] of [[{max_order: 2}, 'fps_order_budget'], [{max_coefficients: 2}, 'fps_coefficient_budget'], [{max_component_bits: 1}, 'fps_component_bit_budget'], [{max_estimated_work_bits: '0'}, 'fps_work_budget']]) {
    equal(sequence(sequenceLinearOperation, limits).reason, reason, 'shared FPS admission applies to sequence producer');
    equal(sequence(sequenceLinearOperation).status, 'certified', 'default profile admits same sequence');
  }
  equal(fps({op: 'zero', order: 67108862}, {max_order: 67108862, max_estimated_work_bits: '0'}).reason, 'fps_work_budget', 'individual sequence search dimension is addressable before matrix-product control');
  const impossibleSequenceShape = sequence({op: 'guess_p_recursive', terms: Array(129).fill(fq(0)), max_order: 128, max_degree: 67108862}, {max_order: 67108862, max_estimated_work_bits: '18446744073709551615'});
  equal(impossibleSequenceShape.reason, 'fps_address_space_limit', 'P-recursive matrix dimensions cannot overflow target pointer width');
  equal(sequence(sequenceLinearOperation).status, 'certified', 'runtime remains usable after impossible sequence shape');
  const analytic = (operation, limits = {}) => cas({op: 'analytic_series', request: {operation, limits}});
  const analyticMaxWork = {max_estimated_work_bits: '18446744073709551615'};
  const analyticCatalog = analytic({op: 'capabilities'});
  equal(analyticCatalog.operations, ['capabilities', 'radius_of_convergence', 'coefficient_asymptotics', 'dominant_pole_amplitude', 'check'], 'complete analytic producer/replay catalog');
  equal(analyticCatalog.certificate_kinds, ['radius', 'coefficient_asymptotics', 'dominant_pole_amplitude', 'factor_modulus_bound'], 'complete native analytic wire kinds');
  const analyticEval = (coefficients, x) => coefficients.reduceRight((acc, coefficient) => qAdd(readQ(coefficient), qMul(x, acc)), q(0n));
  for (const [numerator, denominator, kind, value] of [
    [[1], [2], 'infinite', null],
    [[1, -1], [1, -1], 'infinite', null],
    [[1], [1, -2], 'exact', q(1n, 2n)],
    [[1], [4, 0, 1], 'exact', q(2n)],
    [[1], [1, -1, -1], 'algebraic', null],
    [[1], Array(11).fill(1), 'lower_bound', q(1n, 2n)],
  ]) {
    const result = analytic({op: 'radius_of_convergence', numerator: numerator.map(fq), denominator: denominator.map(fq)}, analyticMaxWork);
    equal([result.status, result.assurance], ['certified', 'analytic_radius_rechecked'], 'native analytic radius conclusion rechecked');
    const data = result.certificate.data, conclusion = data.radius;
    equal(conclusion.kind, kind, 'radius preserves exact/algebraic/infinite/lower-bound distinction');
    if (value) equal(conclusion.value, qWire(value), 'known rational radius or lower bound');
    if (kind === 'algebraic') {
      const lower = readQ(conclusion.lower), upper = readQ(conclusion.upper);
      equal(qCompare(lower, upper), -1, 'algebraic radius has nonempty exact bracket');
      equal(qCompare(analyticEval([fq(-1), fq(1), fq(1)], lower), q(0n)), -1, 'independent Fibonacci radius polynomial below zero at lower endpoint');
      equal(qCompare(analyticEval([fq(-1), fq(1), fq(1)], upper), q(0n)), 1, 'independent Fibonacci radius polynomial above zero at upper endpoint');
    }
    equal(analytic({op: 'check', certificate: result.certificate}, analyticMaxWork).status, 'verified', 'complete stored analytic radius replays');
    for (const factor of data.factors) equal(analytic({op: 'check', certificate: {kind: 'factor_modulus_bound', data: factor}}, analyticMaxWork).status, 'verified', 'native factor-modulus evidence replays independently');
  }
  for (const denominator of [[1, -2], [1, -2, 1]]) {
    const base = denominator.length === 2 ? 8 : 128;
    const result = analytic({op: 'coefficient_asymptotics', numerator: [fq(1)], denominator: denominator.map(fq), base});
    equal([result.status, result.assurance], ['sampled', 'asymptotic_verified_at_finite_n'], 'finite coefficient observations retain sampled assurance');
    equal(result.sample_indices, [base, 2 * base, 4 * base], 'requested finite sample population is bound');
    const c = result.certificate.data, rho = readQ(c.rho), exponent = c.exponent;
    const ratios = c.samples.map((n, i) => {
      const coefficient = denominator.length === 2 ? q(2n ** BigInt(n)) : q(BigInt(n + 1));
      equal(c.coefficients[i], qWire(coefficient), 'independent exact sampled coefficient');
      const ratio = qMul(coefficient, q(rho[0] ** BigInt(n), rho[1] ** BigInt(n) * BigInt(n) ** BigInt(exponent)));
      equal(c.ratios[i], qWire(ratio), 'independent exact normalized sample ratio');
      return ratio;
    });
    const reference = ratios[2];
    for (let i = 0; i < 3; i++) {
      const delta = qAdd(q(ratios[i][0] * reference[1], ratios[i][1] * reference[0]), q(-1n));
      equal(c.relative_errors[i], qWire([delta[0] < 0n ? -delta[0] : delta[0], delta[1]]), 'independent exact finite relative spread');
    }
    equal(analytic({op: 'check', certificate: result.certificate}).assurance, 'asymptotic_verified_at_finite_n', 'stored replay does not upgrade samples to a limit proof');
  }
  for (const [numerator, denominator, base, amplitudeValue, multiplicity] of [
    [[3], [1, -2], 8, q(3n), 1],
    [[1], [1, -2, 1], 128, q(1n), 2],
    [[1], [1, -3, 3, -1], 512, q(1n, 2n), 3],
  ]) {
    const result = analytic({op: 'dominant_pole_amplitude', numerator: numerator.map(fq), denominator: denominator.map(fq), base}, analyticMaxWork);
    equal([result.status, result.assurance], ['certified', 'dominant_pole_amplitude_rechecked'], 'exact dominant-pole amplitude rechecked');
    const c = result.certificate.data;
    equal(c.amplitude, {kind: 'rational', value: qWire(amplitudeValue)}, 'known rational amplitude');
    equal(c.pole, {kind: 'rational', value: qWire(multiplicity === 1 ? q(1n, 2n) : q(1n))}, 'known exact rational dominant pole');
    equal(c.multiplicity, multiplicity, 'pole multiplicity retained');
    equal(c.tail.kind, 'only_singularity', 'single pole retains complete tail claim');
    for (let i = 0; i < 4; i++) {
      const n = base + i;
      const coefficient = multiplicity === 1 ? q(3n * 2n ** BigInt(n)) : multiplicity === 2 ? q(BigInt(n + 1)) : q(BigInt(n + 1) * BigInt(n + 2), 2n);
      equal(c.samples[i].index, n, 'amplitude window binds actual requested indices');
      equal(c.samples[i].coefficient, qWire(coefficient), 'independent exact amplitude-window coefficient');
      const error = multiplicity === 1 ? q(0n) : multiplicity === 2 ? q(1n, BigInt(n)) : q(3n * BigInt(n) + 2n, BigInt(n) ** 2n);
      equal(c.samples[i].error_bound, qWire(error), 'independent exact relative error at rational pole');
    }
    equal(analytic({op: 'check', certificate: result.certificate}, analyticMaxWork).status, 'verified', 'stored amplitude and complete nested radius replay');
  }
  const analyticFib = analytic({op: 'dominant_pole_amplitude', numerator: [fq(1)], denominator: [1, -1, -1].map(fq), base: 16}, analyticMaxWork);
  equal(analyticFib.status, 'certified', 'algebraic pole amplitude supported');
  equal(analyticFib.certificate.data.amplitude, {kind: 'algebraic', coefficients: [qWire(q(3n, 5n)), qWire(q(1n, 5n))]}, 'independent Fibonacci amplitude in pole power basis');
  const analyticFibNumbers = [0n, 1n];
  for (let i = 2; i <= 20; i++) analyticFibNumbers.push(analyticFibNumbers[i - 1] + analyticFibNumbers[i - 2]);
  for (const sample of analyticFib.certificate.data.samples) equal(sample.coefficient, fq(analyticFibNumbers[sample.index + 1]), 'independent Fibonacci coefficient in algebraic window');
  const analyticFibTail = readQ(analyticFib.certificate.data.tail.value);
  equal(qCompare(analyticFibTail, readQ(analyticFib.certificate.data.radius.radius.upper)), 1, 'tail gap lies beyond algebraic radius bracket');
  equal(qCompare(analyticEval([fq(-1), fq(-1), fq(1)], analyticFibTail), q(0n)), -1, 'independent Fibonacci second-modulus polynomial validates the gap');
  equal(analytic({op: 'check', certificate: analyticFib.certificate}, analyticMaxWork).status, 'verified', 'algebraic pole/amplitude/tail codec replays');
  for (const numerator of [-1, 0, 1]) for (const [denominator, reason] of [[[], 'empty_denominator'], [[0], 'empty_denominator'], [[0, 0], 'empty_denominator'], [[0, 1], 'singular_at_zero']]) {
    const result = analytic({op: 'radius_of_convergence', numerator: [fq(numerator)], denominator: denominator.map(fq)});
    equal([result.status, result.native_decline], ['unknown', reason], 'degenerate denominator seed class retains native decline');
  }
  const analyticPeriodicSamples = analytic({op: 'coefficient_asymptotics', numerator: [fq(1)], denominator: [1, 0, -1].map(fq), base: 8});
  equal([analyticPeriodicSamples.status, analyticPeriodicSamples.assurance, analyticPeriodicSamples.certificate.data.coefficients], ['sampled', 'asymptotic_verified_at_finite_n', [fq(1), fq(1), fq(1)]], 'periodic observations at selected indices remain finite evidence');
  equal(analytic({op: 'check', certificate: analyticPeriodicSamples.certificate}).assurance, 'asymptotic_verified_at_finite_n', 'replay retains finite scope for periodic observations');
  const analyticPeriodic = analytic({op: 'dominant_pole_amplitude', numerator: [fq(1)], denominator: [1, 0, -1].map(fq), base: 8});
  equal([analyticPeriodic.status, analyticPeriodic.native_decline, analyticPeriodic.fields.factors], ['unknown', 'shared_dominant_modulus', 2], 'periodic competing poles are declined');
  const analyticNestedDecline = analytic({op: 'dominant_pole_amplitude', numerator: [fq(1)], denominator: [], base: 8});
  equal([analyticNestedDecline.status, analyticNestedDecline.native_decline, analyticNestedDecline.fields.cause.native_decline], ['unknown', 'radius', 'empty_denominator'], 'nested producer decline retains its radius stage');
  const analyticTooEarly = analytic({op: 'coefficient_asymptotics', numerator: [fq(1)], denominator: [1, -2, 1].map(fq), base: 8});
  equal([analyticTooEarly.status, analyticTooEarly.native_decline, analyticTooEarly.fields.error], ['unknown', 'tolerance_exceeded', qWire(q(1n, 11n))], 'finite sample failure retains exact measured spread');
  const analyticOperation = {op: 'radius_of_convergence', numerator: [fq(1)], denominator: [1, -1].map(fq)};
  for (const [limits, reason] of [
    [{max_polynomial_degree: 0}, 'analytic_degree_budget'],
    [{max_analysis_degree: 0}, 'analytic_analysis_degree_budget'],
    [{max_factors: 0}, 'analytic_factorization_shape_budget'],
    [{max_total_multiplicity: 0}, 'analytic_factorization_shape_budget'],
    [{max_coefficients: 1}, 'fps_coefficient_budget'],
    [{max_component_bits: 1}, 'fps_component_bit_budget'],
    [{max_estimated_work_bits: '0'}, 'fps_work_budget'],
  ]) {
    const limited = analytic(analyticOperation, limits);
    equal([limited.status, limited.reason], ['unknown', reason], 'analytic producer admission declines before native work');
    equal(analytic(analyticOperation, limited.effective_limits), limited, 'effective analytic profile deterministically replays');
    equal(analytic(analyticOperation).status, 'certified', 'raised default profile admits same rational function');
  }
  const analyticOrdinary = analytic(analyticOperation);
  equal(analytic({op: 'check', certificate: analyticOrdinary.certificate}, {max_total_multiplicity: 0}).reason, 'analytic_multiplicity_budget', 'stored native powers use actual carried multiplicity');
  equal(analytic({op: 'check', certificate: analyticOrdinary.certificate}, {max_analysis_degree: 2}).status, 'verified', 'stored replay uses actual analysis shape');
  const analyticLargeSamples = analytic({op: 'coefficient_asymptotics', numerator: [fq(1)], denominator: [1, -1].map(fq), base: 4294967295}, {max_sample_index: 4294967295, max_estimated_work_bits: '18446744073709551615'});
  equal([analyticLargeSamples.status, analyticLargeSamples.reason], ['unknown', 'fps_address_space_limit'], 'full-u32 sample products cannot overflow WASM pointer arithmetic');
  equal(analytic(analyticOperation).status, 'certified', 'instance remains usable after impossible sample shape');
  const analyticGrowing = {op: 'coefficient_asymptotics', numerator: [fq(1)], denominator: [1, -2].map(fq), base: 32};
  equal(analytic(analyticGrowing, {max_component_bits: 64}).reason, 'analytic_component_bit_budget', 'generated wide sample values also spend component admission');
  const analyticGrowingRaised = analytic(analyticGrowing, {max_component_bits: 1024});
  equal(analyticGrowingRaised.status, 'sampled', 'raised output component profile admits wide exact sample');
  equal(analyticGrowingRaised.certificate.data.coefficients[2], fq(2n ** 128n), 'wide generated coefficient survives the WASM JSON boundary exactly');
  const analyticGrowingDenominator = {op: 'coefficient_asymptotics', numerator: [fq(1)], denominator: [fq(1), qWire(q(-1n, 2n))], base: 32};
  equal(analytic(analyticGrowingDenominator, {max_component_bits: 64}).reason, 'analytic_component_bit_budget', 'generated sample denominators also spend component admission');
  const analyticDenominatorRaised = analytic(analyticGrowingDenominator, {max_component_bits: 1024});
  equal(analyticDenominatorRaised.status, 'sampled', 'raised profile admits exact wide sample denominators');
  equal(analyticDenominatorRaised.certificate.data.coefficients[2], qWire(q(1n, 2n ** 128n)), 'wide generated denominator survives the WASM JSON boundary exactly');
  equal(analytic({op: 'capabilities', unexpected: 1}).status, 'error', 'analytic operations reject unknown fields');
  for (const limits of [{typo: 1}, {max_estimated_work_bits: 1}, {max_estimated_work_bits: '18446744073709551616'}]) equal(analytic({op: 'capabilities'}, limits).status, 'error', 'analytic profile rejects invalid controls');
  const analyticLiteral = JSON.parse(wasm.cas_json_with_limits(JSON.stringify({op: 'analytic_series', request: {operation: {op: 'radius_of_convergence', numerator: [fq(10)], denominator: [fq(1)]}}}), JSON.stringify({max_literal_digits: 1})));
  equal(analyticLiteral.reason, 'cas_integer_literal_digits', 'enclosing literal admission reaches analytic input parser');
  // Complete native group receipts, independently replayed after wire encoding.
  const groupCall = (operation, limits = {}) => cas({op: 'permutation_group', request: {operation, limits}});
  function groupGenerators(n) {
    if (n < 2) return [];
    const cycle = Array.from({length: n}, (_, i) => (i + 1) % n);
    const swap = Array.from({length: n}, (_, i) => i); [swap[0], swap[1]] = [swap[1], swap[0]];
    return [cycle, swap];
  }
  const groupCatalog = groupCall({op: 'capabilities'});
  equal(groupCatalog.operations, ['capabilities', 'isomorphism', 'presentation', 'order', 'membership', 'orbit', 'stabilizer', 'abelianness', 'cayley_table', 'cosets', 'center', 'conjugacy_classes', 'derived_subgroup', 'normality', 'quotient_order', 'normal_closure', 'sylow_subgroup', 'sylow_count', 'invariants', 'distinguish', 'check'], 'group operation catalog');
  equal(groupCatalog.certificate_schema, 'axeyum.permutation_group.v1', 'group schema version');
  checkGroupInvariants({groupCall, groupGenerators, equal});
  checkGroupIsomorphism({groupCall, groupGenerators, equal});
  // Tables and cosets use admitted enumeration and replay genuine native receipts.
  for (const [degree, generators, order] of [
    [0, [], 1], [1, [], 1], [3, groupGenerators(3), 6],
    [4, groupGenerators(4), 24], [5, groupGenerators(5), 120],
    [129, [Array.from({length:129}, (_, i) => (i + 1) % 129)], 129],
  ]) {
    const produced = groupCall({op:'cayley_table', degree, generators});
    equal(produced.status, 'certified', 'admitted Cayley table publication');
    equal(produced.order, String(order), 'table exact order');
    equal(produced.certificate.claim.data.table.length, order, 'table row count');
    equal(produced.certificate.claim.data.table.every(row => row.length === order), true, 'table square shape');
    const checked = groupCall({op:'check', certificate:produced.certificate});
    equal(checked.status, 'verified', 'table independent wire replay');
    equal(checked.source_sha256, produced.source_sha256, 'table source binding');
    equal(checked.certificate_sha256, produced.certificate_sha256, 'table receipt binding');
  }
  const cosetSource = {op:'cosets', degree:4, generators:groupGenerators(4), subgroup_generators:[[0,2,1,3],[0,1,3,2]]};
  const cosetReceipt = groupCall(cosetSource);
  equal(cosetReceipt.status, 'certified', 'coset publication');
  equal([cosetReceipt.group_order, cosetReceipt.subgroup_order, cosetReceipt.coset_count], ['24','6','4'], 'coset cardinalities');
  equal(groupCall({op:'check',certificate:cosetReceipt.certificate}).status, 'verified', 'coset wire replay');
  const reorderedCosets = groupCall({...cosetSource, subgroup_generators:[[0,1,3,2],[0,2,1,3],[0,2,1,3]]});
  equal(reorderedCosets.coset_count, '4', 'duplicate subgroup sources preserve index');
  equal(reorderedCosets.source_sha256 === cosetReceipt.source_sha256, false, 'subgroup source order and multiplicity are bound');
  for (const operation of [
    {op:'cayley_table',degree:3,generators:groupGenerators(3)},
    {op:'cosets',degree:3,generators:groupGenerators(3),subgroup_generators:[]},
  ]) {
    for (const limits of [{max_elements:5},{max_work:'0'},{max_wire_items:0},{max_wire_bytes:0}]) {
      const refused = groupCall(operation, limits);
      equal(refused.status, 'unknown', 'table/coset admission refusal');
      equal(refused.certificate, undefined, 'table/coset refusal has no receipt');
    }
    const valid = groupCall(operation);
    equal(groupCall({op:'check',certificate:valid.certificate},{max_elements:0}).reason, 'group_element_budget', 'imported enumeration cap');
    equal(groupCall({op:'check',certificate:valid.certificate},{max_work:'0'}).reason, 'group_work_budget', 'imported native replay work');
  }
  equal(groupCall({op:'order',degree:8,generators:groupGenerators(8)},{max_elements:0}).order, '40320', 'enumeration cap leaves nonenumerating order available');
  equal(groupCall({op:'cosets',degree:3,generators:[[1,0,2]],subgroup_generators:[[0,2,1]]}).status, 'invalid', 'ordinary nonnested sources refused');
  for (const [degree, subgroup, expected] of [[0,[],'1'],[3,[],'1'],[3,[[1,0,2]],'6'],[3,[[1,2,0]],'3'],[4,[[1,2,0,3]],'12']]) {
    const operation = {op:'normal_closure',degree,generators:groupGenerators(degree),subgroup_generators:subgroup};
    const produced = groupCall(operation);
    equal(produced.status,'certified','normal closure checked before publication');
    equal(produced.closure_order,expected,'exact normal closure order');
    equal(produced.certificate.claim.data.group_order.original_generators,operation.generators,'normal closure binds ambient source');
    equal(produced.certificate.claim.data.subgroup_order.original_generators,subgroup,'normal closure binds subgroup source');
    const checked = groupCall({op:'check',certificate:produced.certificate});
    equal(checked.status,'verified','normal closure replays');
    equal(checked.source_sha256,produced.source_sha256,'normal closure source digest replays');
    equal(checked.certificate_sha256,produced.certificate_sha256,'normal closure receipt digest replays');
  }
  // Genuine native Sylow receipts; no manufactured certificate input.
  const sylowPrimeSources = [];
  for (const [degree, prime, order, count] of [[3,'2','2','3'],[3,'3','3','1'],[4,'2','8','3'],[4,'3','3','4']]) {
    const produced = groupCall({op:'sylow_subgroup',degree,generators:groupGenerators(degree),prime});
    equal(produced.status,'certified','Sylow subgroup publication');
    equal(produced.sylow_order,order,'full prime-part subgroup order');
    equal(produced.prime,prime,'decimal Sylow prime');
    equal(produced.certificate.claim.data.group_order.original_generators,groupGenerators(degree),'Sylow ambient source binding');
    const checked = groupCall({op:'check',certificate:produced.certificate});
    equal(checked.status,'verified','Sylow subgroup independent replay');
    equal(checked.source_sha256,produced.source_sha256,'Sylow subgroup source hash');
    equal(checked.certificate_sha256,produced.certificate_sha256,'Sylow subgroup receipt hash');
    if (degree===3) sylowPrimeSources.push(produced.source_sha256);
    const subgroup = produced.certificate.claim.data.sylow_order.original_generators;
    const counted = groupCall({op:'sylow_count',degree,generators:groupGenerators(degree),subgroup_generators:subgroup,prime});
    equal(counted.status,'certified','Sylow count publication after premise replay');
    equal(counted.n_p,count,'exact Sylow subgroup count');
    equal(counted.certificate.claim.data.sylow_order.original_generators,subgroup,'Sylow count ordered subgroup source');
    const replayed = groupCall({op:'check',certificate:counted.certificate});
    equal(replayed.status,'verified','Sylow count independent replay');
    equal(replayed.source_sha256,counted.source_sha256,'Sylow count source hash');
    equal(replayed.certificate_sha256,counted.certificate_sha256,'Sylow count receipt hash');
  }
  equal(sylowPrimeSources[0]===sylowPrimeSources[1],false,'Sylow statement binds prime');
  for (const operation of [
    {op:'sylow_subgroup',degree:3,generators:groupGenerators(3),prime:'2'},
    {op:'sylow_count',degree:3,generators:groupGenerators(3),subgroup_generators:[[1,0,2]],prime:'2'},
  ]) {
    const valid = groupCall(operation);
    for (const limits of [{max_elements:1},{max_work:'0'},{max_wire_items:0},{max_wire_bytes:0}]) {
      const refused = groupCall(operation,limits);
      equal(refused.status,'unknown','Sylow production admission refusal');
      equal(refused.certificate,undefined,'Sylow refusal has no receipt');
      equal(refused.claim,undefined,'Sylow refusal has no partial claim');
    }
    for (const limits of [{max_elements:1},{max_work:'0'},{max_wire_items:0}]) {
      const refused = groupCall({op:'check',certificate:valid.certificate},limits);
      equal(refused.status,'unknown','Sylow import admission refusal');
      equal(refused.certificate,undefined,'Sylow import refusal has no receipt');
      equal(refused.claim,undefined,'Sylow import refusal has no partial claim');
    }
  }
  const nonSylowQuestion = groupCall({op:'sylow_count',degree:3,generators:groupGenerators(3),subgroup_generators:groupGenerators(3),prime:'2'});
  equal(nonSylowQuestion.status,'rejected','ordinary subgroup requires Sylow premise');
  equal(nonSylowQuestion.certificate,undefined,'ordinary non-Sylow question publishes no receipt');
  const normalClosureOperation = {op:'normal_closure',degree:3,generators:groupGenerators(3),subgroup_generators:[[1,0,2]]};
  const normalClosureReceipt = groupCall(normalClosureOperation);
  const changedNormalClosure = groupCall({...normalClosureOperation,generators:groupGenerators(3).reverse(),subgroup_generators:[[1,0,2],[1,0,2]]});
  equal(changedNormalClosure.closure_order,normalClosureReceipt.closure_order,'duplicate ordered sources preserve closure');
  equal(changedNormalClosure.source_sha256 === normalClosureReceipt.source_sha256,false,'normal closure ordered sources affect digest');
  for (const limits of [{max_elements:5},{max_work:'0'},{max_images:'0'},{max_nodes:'0'},{max_wire_items:0},{max_wire_bytes:0}]) {
    const refused = groupCall(normalClosureOperation,limits);
    equal(refused.status,'unknown','normal closure resource refusal');
    equal(refused.certificate,undefined,'normal closure refusal has no receipt');
    equal(refused.claim,undefined,'normal closure refusal has no claim');
  }
  equal(groupCall({op:'check',certificate:normalClosureReceipt.certificate},{max_elements:0}).reason,'group_element_budget','imported normal closure enumeration allowance');
  equal(groupCall({op:'check',certificate:normalClosureReceipt.certificate},{max_work:'0'}).reason,'group_work_budget','imported normal closure replay allowance');
  equal(groupCall({...normalClosureOperation,generators:[[1,0,2]],subgroup_generators:[[1,2,0]]}).status,'rejected','normal closure requires source containment');
  for (const [subgroup, normal] of [[[[1,2,0]],true],[[[1,0,2]],false],[[],true]]) {
    const operation = {op:'normality',degree:3,generators:groupGenerators(3),subgroup_generators:subgroup};
    const produced = groupCall(operation);
    equal(produced.status,'certified','normality checked before publication');
    equal(produced.normal,normal,'exact normality decision');
    equal(produced.certificate.claim.data.subgroup_order.original_generators,subgroup,'normality preserves subgroup source');
    const checked = groupCall({op:'check',certificate:produced.certificate});
    equal(checked.status,'verified','normality receipt replays');
    equal(checked.source_sha256,produced.source_sha256,'normality source digest replays');
    equal(checked.certificate_sha256,produced.certificate_sha256,'normality receipt digest replays');
  }
  for (const op of ['normality','quotient_order']) {
    const operation = {op,degree:3,generators:groupGenerators(3),subgroup_generators:[[1,2,0]]};
    const produced = groupCall(operation);
    if (op === 'quotient_order') equal(produced.quotient_order,'2','normal subgroup quotient order');
    const checked = groupCall({op:'check',certificate:produced.certificate});
    equal(checked.status,'verified','structural group receipt replays');
    equal(checked.source_sha256,produced.source_sha256,'both structural sources bound');
    const changed = groupCall({...operation,generators:groupGenerators(3).reverse(),subgroup_generators:[[1,2,0],[1,2,0]]});
    equal(changed.status,'certified','ordered duplicate sources remain valid');
    equal(changed.source_sha256 === produced.source_sha256,false,'ordered structural sources affect digest');
    for (const limits of [{max_elements:5},{max_work:'0'},{max_images:'0'},{max_nodes:'0'},{max_wire_items:0},{max_wire_bytes:0}]) {
      const refused = groupCall(operation,limits);
      equal(refused.status,'unknown','structural resource refusal');
      equal(refused.certificate,undefined,'structural refusal has no receipt');
      equal(refused.claim,undefined,'structural refusal has no claim');
    }
    equal(groupCall({op:'check',certificate:produced.certificate},{max_elements:0}).reason,'group_element_budget','structural imported element allowance');
    equal(groupCall({op:'check',certificate:produced.certificate},{max_work:'0'}).reason,'group_work_budget','structural imported replay allowance');
    equal(groupCall({...operation,generators:[[1,0,2]]}).status,'rejected','structural source containment required');
    const trivial = groupCall({op,degree:0,generators:[],subgroup_generators:[]});
    equal(trivial.status,'certified','zero degree structural action');
    equal(groupCall({op:'check',certificate:trivial.certificate}).status,'verified','zero degree structural receipt replays');
  }
  const quotientNonNormal = groupCall({op:'quotient_order',degree:3,generators:groupGenerators(3),subgroup_generators:[[1,0,2]]});
  equal(quotientNonNormal.status,'invalid','quotient requires normal subgroup');
  equal(quotientNonNormal.certificate,undefined,'non-normal source has no quotient receipt');
  for (const [n, derivedOrder] of [[0,'1'],[1,'1'],[2,'1'],[3,'3'],[4,'12']]) {
    const operation = {op:'derived_subgroup',degree:n,generators:groupGenerators(n)};
    const produced = groupCall(operation);
    equal(produced.status,'certified','derived subgroup checked before publication');
    equal(produced.derived_order,derivedOrder,'exact derived subgroup order');
    equal(produced.certificate.claim.data.group_order.original_generators,operation.generators,'derived source generators preserved');
    const checked = groupCall({op:'check',certificate:produced.certificate});
    equal(checked.status,'verified','derived closure replays');
    equal(checked.source_sha256,produced.source_sha256,'derived source digest replays');
    equal(checked.certificate_sha256,produced.certificate_sha256,'derived typed receipt digest replays');
  }
  const derivedOperation = {op:'derived_subgroup',degree:3,generators:groupGenerators(3)};
  const derivedReceipt = groupCall(derivedOperation);
  const derivedSource = groupGenerators(3).reverse(); derivedSource.push(derivedSource[0]);
  const reorderedDerived = groupCall({...derivedOperation,generators:derivedSource});
  equal(reorderedDerived.derived_order,derivedReceipt.derived_order,'source order preserves derived subgroup order');
  equal(reorderedDerived.source_sha256===derivedReceipt.source_sha256,false,'derived binds ordered generators and duplicates');
  for (const limits of [{max_elements:5},{max_work:'0'},{max_images:'0'},{max_nodes:'0'},{max_wire_items:0},{max_wire_bytes:0}]) {
    const refused = groupCall(derivedOperation,limits);
    equal(refused.status,'unknown','derived refusal is unknown');
    equal(refused.claim,undefined,'derived refusal publishes no claim');
    equal(refused.certificate,undefined,'derived refusal publishes no receipt');
  }
  equal(groupCall({op:'check',certificate:derivedReceipt.certificate},{max_elements:0}).reason,'group_element_budget','derived imported enumeration admitted');
  equal(groupCall({op:'check',certificate:derivedReceipt.certificate},{max_work:'0'}).reason,'group_work_budget','derived imported replay spends work');
  equal(groupCall({...derivedOperation,generators:[[0]]}).status,'invalid','derived source degree is explicit');
  for (const [degree, generators, centerOrder] of [
    [0, [], '1'], [1, [], '1'], [2, groupGenerators(2), '2'],
    [3, groupGenerators(3), '1'], [5, groupGenerators(5), '1'],
    [7, [[1,2,3,4,5,6,0]], '7'],
  ]) {
    const produced = groupCall({op:'center',degree,generators});
    equal(produced.status, 'certified', 'native exact center publication');
    equal(produced.center_order, centerOrder, 'center exact order');
    equal(produced.certificate.claim.data.group_order.original_generators, generators, 'center preserves ordered source');
    const checked = groupCall({op:'check',certificate:produced.certificate});
    equal(checked.status, 'verified', 'center independent native replay');
    equal(checked.source_sha256, produced.source_sha256, 'center replay source binding');
    equal(checked.certificate_sha256, produced.certificate_sha256, 'center replay receipt binding');
  }
  const centerOperation = {op:'center',degree:3,generators:groupGenerators(3)};
  const centerReceipt = groupCall(centerOperation);
  for (const limits of [{max_elements:5},{max_work:'0'},{max_wire_items:0},{max_wire_bytes:0}]) {
    const refused = groupCall(centerOperation, limits);
    equal(refused.status, 'unknown', 'center budget refusal');
    equal(refused.certificate, undefined, 'center refusal has no partial receipt');
  }
  equal(groupCall({op:'check',certificate:centerReceipt.certificate},{max_elements:0}).reason, 'group_element_budget', 'center imported enumeration admission');
  equal(groupCall({op:'check',certificate:centerReceipt.certificate},{max_work:'0'}).reason, 'group_work_budget', 'center imported replay admission');
  // Direct commutativity uses source generators, without an order certificate.
  for (const [degree, generators, abelian] of [
    [0, [], true], [1, [[0]], true], [3, [[1,2,0],[2,0,1]], true],
    [3, [[1,0,2],[0,2,1]], false],
    [129, [Array.from({length:129},(_,i)=>(i+1)%129)], true],
    [8, groupGenerators(8), false],
  ]) {
    const result = groupCall({op:'abelianness',degree,generators});
    equal(result.status,'certified','direct commutativity receipt');
    equal(result.abelian,abelian,'direct commutativity conclusion');
    equal(result.certificate.claim.data.original_generators,generators,'commutativity source preserved');
    equal('order' in result,false,'direct commutativity has no group order');
    for (const counter of ['images','word_codes','nodes']) equal(result.native_usage[counter],'0','direct commutativity avoids native products and chains');
    const checked=groupCall({op:'check',certificate:result.certificate});
    equal(checked.status,'verified','direct commutativity replay');
    equal(checked.source_sha256,result.source_sha256,'commutativity source digest');
    equal(checked.certificate_sha256,result.certificate_sha256,'commutativity receipt digest');
  }
  const emptyCommutativity={op:'abelianness',degree:0,generators:[]};
  for (const limits of [{max_work:'0'},{max_work:'1'},{max_wire_items:0}]) {
    const result=groupCall(emptyCommutativity,limits);
    equal(result.status,'unknown','commutativity shares bounded production and replay');
    equal('certificate' in result,false,'bounded commutativity publishes no receipt');
  }
  const emptyCommutativityReceipt=groupCall(emptyCommutativity);
  const emptyCommutativityCheck=groupCall({op:'check',certificate:emptyCommutativityReceipt.certificate},{max_work:'0'});
  equal(emptyCommutativityCheck.status,'unknown','imported commutativity replay admits work');
  equal('certificate' in emptyCommutativityCheck,false,'declined check publishes no receipt');
  const noncommutingOperation={op:'abelianness',degree:3,generators:[[1,0,2],[0,2,1]]};
  const noProductCommutativity=groupCall(noncommutingOperation,{max_images:'0',max_nodes:'0',max_word_codes:'0'});
  equal(noProductCommutativity.status,'certified','zero native volume admits direct comparison');
  equal(noProductCommutativity.abelian,false,'noncommutativity survives zero native volume');
  equal(groupCall({op:'abelianness',degree:3,generators:[[0]]}).status,'invalid','commutativity rejects mixed action dimensions');
  const reorderedCommutativity=groupCall({...noncommutingOperation,generators:[[0,2,1],[1,0,2],[1,0,2]]});
  equal(reorderedCommutativity.source_sha256===noProductCommutativity.source_sha256,false,'commutativity binds generator order and duplicates');
  for (let n = 0; n <= 8; n++) {
    const operation = {op: 'order', degree: n, generators: groupGenerators(n)};
    const produced = groupCall(operation);
    const order = Array.from({length: n}, (_, i) => BigInt(i + 1)).reduce((a, b) => a * b, 1n).toString();
    equal(produced.status, 'certified', 'native group order is checked before publication');
    equal(produced.order, order, 'symmetric group order');
    equal(produced.certificate.schema, 'axeyum.permutation_group.v1', 'stored group receipt schema');
    equal(produced.certificate.claim.data.original_generators, operation.generators, 'original ordered generators preserved');
    equal(produced.certificate.claim.data.strong_generator_words.flat().every(c => typeof c === 'string'), true, 'signed group codes are decimal strings');
    const checked = groupCall({op: 'check', certificate: produced.certificate});
    equal(checked.status, 'verified', 'stored order receipt independently replays');
    equal(checked.claim, 'group_order', 'order replay keeps claim scope');
    equal(checked.source_sha256, produced.source_sha256, 'order source binding survives replay');
    equal(checked.certificate_sha256, produced.certificate_sha256, 'canonical typed receipt hash survives replay');
    equal(groupCall(operation), produced, 'native group output and counters deterministic');
  }
  for (const [n, classCount] of [[0,1],[1,1],[2,2],[3,3],[4,5],[5,7]]) {
    const operation = {op:'conjugacy_classes',degree:n,generators:groupGenerators(n)};
    const produced = groupCall(operation);
    equal(produced.status,'certified','conjugacy partition checked before publication');
    equal(produced.class_count,String(classCount),'symmetric group conjugacy count');
    equal(produced.certificate.claim.data.classes.flat().length.toString(),produced.group_order,'class equation counts complete source');
    equal(produced.certificate.claim.data.group_order.original_generators,operation.generators,'conjugacy receipt binds ordered source');
    const checked = groupCall({op:'check',certificate:produced.certificate});
    equal(checked.status,'verified','exact conjugacy orbits replay');
    equal(checked.source_sha256,produced.source_sha256,'conjugacy source hash replays');
    equal(checked.certificate_sha256,produced.certificate_sha256,'conjugacy typed receipt hash replays');
  }
  const conjugacyOperation = {op:'conjugacy_classes',degree:3,generators:groupGenerators(3)};
  const conjugacyReceipt = groupCall(conjugacyOperation);
  const reorderedConjugacySource = groupGenerators(3).reverse(); reorderedConjugacySource.push(reorderedConjugacySource[0]);
  const reorderedConjugacy = groupCall({...conjugacyOperation,generators:reorderedConjugacySource});
  equal(reorderedConjugacy.class_count,conjugacyReceipt.class_count,'generator ordering preserves conjugacy count');
  equal(reorderedConjugacy.source_sha256===conjugacyReceipt.source_sha256,false,'conjugacy binds source order and duplicates');
  for (const limits of [{max_elements:5},{max_work:'0'},{max_images:'0'},{max_nodes:'0'},{max_wire_items:0},{max_wire_bytes:0}]) {
    const refused = groupCall(conjugacyOperation,limits);
    equal(refused.status,'unknown','conjugacy refusal is unknown');
    equal(refused.claim,undefined,'conjugacy refusal publishes no claim');
    equal(refused.certificate,undefined,'conjugacy refusal publishes no receipt');
  }
  equal(groupCall({op:'check',certificate:conjugacyReceipt.certificate},{max_elements:0}).reason,'group_element_budget','conjugacy imported element volume admitted');
  equal(groupCall({op:'check',certificate:conjugacyReceipt.certificate},{max_work:'0'}).reason,'group_work_budget','conjugacy imported replay spends work');
  equal(groupCall({...conjugacyOperation,generators:[[0]]}).status,'invalid','conjugacy source degree is explicit');
  const orderedGroup = groupCall({op: 'order', degree: 3, generators: groupGenerators(3)});
  const changedSource = groupGenerators(3).reverse(); changedSource.push(changedSource[0]);
  const sameGroup = groupCall({op: 'order', degree: 3, generators: changedSource});
  equal(sameGroup.order, orderedGroup.order, 'source ordering does not change generated group order');
  equal(sameGroup.source_sha256 === orderedGroup.source_sha256, false, 'ordered generator source remains bound');
  for (const [subject, claim] of [[[1, 2, 0], 'member'], [[1, 0, 2], 'non_member'], [[], 'degree_mismatch']]) {
    const produced = groupCall({op: 'membership', degree: 3, generators: [[1, 2, 0]], subject});
    equal(produced.status, 'certified', 'relative membership receipt checked');
    equal(produced.claim, claim, 'native membership distinction preserved');
    equal(produced.certificate.claim.data.subject, subject, 'actual membership subject preserved');
    equal(produced.certificate.claim.data.result.kind, claim, 'wire membership variant preserved');
    if (claim === 'non_member') equal(produced.certificate.claim.data.result.residual_point, null, 'terminal residual is portable null');
    const checked = groupCall({op: 'check', certificate: produced.certificate});
    equal(checked.status, 'verified', 'membership receipt replays');
    equal(checked.source_sha256, produced.source_sha256, 'membership question source binding');
    equal(checked.certificate_sha256, produced.certificate_sha256, 'membership typed receipt hash');
  }
  const earlyNonmember = groupCall({op: 'membership', degree: 3, generators: [[0, 2, 1]], subject: [1, 0, 2]});
  equal(earlyNonmember.claim, 'non_member', 'nonterminal nonmembership is checked');
  equal(earlyNonmember.certificate.claim.data.result.residual_point, 0, 'zero residual point stays distinct from terminal null');
  equal(groupCall({op: 'check', certificate: earlyNonmember.certificate}).status, 'verified', 'nonterminal witness replays');
  for (const n of [1, 3, 35, 129]) {
    const cycle = Array.from({length: n}, (_, i) => (i + 1) % n);
    const produced = groupCall({op: 'orbit', degree: n, generators: [cycle], point: 0});
    equal(produced.status, 'certified', 'standalone orbit receipt checked');
    equal(produced.certificate.claim.data.orbit, Array.from({length: n}, (_, i) => i), 'complete cyclic orbit');
    equal(produced.certificate.claim.data.claimed_order, undefined, 'orbit receipt does not need a group order');
    equal(produced.native_usage.images, '0', 'standalone orbit avoids permutation temporaries');
    equal(produced.native_usage.word_codes, '0', 'standalone orbit avoids transversal words');
    const checked = groupCall({op: 'check', certificate: produced.certificate});
    equal(checked.status, 'verified', 'orbit receipt replays');
    equal(checked.source_sha256, produced.source_sha256, 'orbit source binding survives replay');
  }
  const fixedOrbit = groupCall({op: 'orbit', degree: 4096, generators: [], point: 4095});
  equal(fixedOrbit.certificate.claim.data.orbit, [4095], 'empty generator family has a singleton orbit');
  for (const n of [2, 3, 4, 5]) {
    const produced = groupCall({op: 'stabilizer', degree: n, generators: groupGenerators(n), point: 0});
    const order = Array.from({length: n}, (_, i) => BigInt(i + 1)).reduce((a, b) => a * b, 1n);
    equal(produced.status, 'certified', 'stabilizer relation checked');
    equal(produced.group_order, order.toString(), 'ambient group order');
    equal(produced.stabilizer_order, (order / BigInt(n)).toString(), 'point stabilizer order');
    equal(produced.orbit_size, String(n), 'orbit-stabilizer relation');
    const checked = groupCall({op: 'check', certificate: produced.certificate});
    equal(checked.status, 'verified', 'stabilizer receipt replays');
    equal(checked.certificate_sha256, produced.certificate_sha256, 'stabilizer typed hash survives replay');
  }
  for (const [limits, reason] of [
    [{max_degree: 0}, 'group_degree_budget'], [{max_work: '0'}, 'group_work_budget'],
    [{max_images: '0'}, 'group_image_budget'], [{max_word_codes: '0'}, 'group_word_budget'],
    [{max_nodes: '0'}, 'group_node_budget'], [{max_wire_items: 0}, 'group_wire_item_budget'],
    [{max_wire_bytes: 0}, 'group_wire_byte_budget']
  ]) {
    const low = groupCall({op: 'order', degree: 3, generators: groupGenerators(3)}, limits);
    equal(low.status, 'unknown', 'group admission remains undecided');
    equal(low.reason, reason, 'typed group admission refusal');
    equal(low.claim, undefined, 'refusal has no mathematical claim');
    equal(low.certificate, undefined, 'refusal publishes no partial receipt');
  }
  const noReplay = groupCall({op: 'check', certificate: orderedGroup.certificate}, {max_work: '0'});
  equal(noReplay.reason, 'group_work_budget', 'stored receipts spend checking work');
  equal(noReplay.claim, undefined, 'unperformed checking is not verified');
  for (const degree of [0, 1, 3]) equal(groupCall({op: 'orbit', degree, generators: [], point: degree}).status, 'invalid', 'orbit seed class includes out-of-range and empty actions');
  for (const limits of [{typo: 1}, {max_work: 1}]) equal(groupCall({op: 'order', degree: 3, generators: groupGenerators(3)}, limits).status, 'error', 'group profiles are strict');
  equal(groupCall({op: 'order', degree: 3, generators: groupGenerators(3)}, {max_work: '+1'}).status, 'invalid', 'group count literals are canonical unsigned decimals');
  const groupAddress = groupCall({op: 'order', degree: 4294967295, generators: []}, {max_degree: 4294967295});
  equal(groupAddress.status, 'unknown', 'actual wasm32 group degree addressing admitted before allocation');
  equal(groupAddress.reason, 'group_address_space_limit', 'raised profile cannot bypass native target limits');
  equal(groupAddress.certificate, undefined, 'target refusal has no certificate');

  const permutation = (operation, limits = {}) => cas({op: 'permutation', request: {operation, limits}});
  const permutationCatalog = permutation({op: 'capabilities'});
  equal(permutationCatalog.operations, ['capabilities', 'identity', 'from_cycles', 'compose', 'inverse', 'cycles', 'order', 'sign', 'apply', 'power'], 'complete native permutation operation catalog');
  equal(permutationCatalog.composition, 'left after right', 'composition convention explicit');
  function permutations(values) {
    return values.length ? values.flatMap((value, i) => permutations(values.filter((_, j) => i !== j)).map(rest => [value, ...rest])) : [[]];
  }
  const exponent = 18446744073709551614n;
  for (let n = 0; n <= 4; n++) for (const input of permutations(Array.from({length: n}, (_, i) => i))) {
    const inverse = Array.from({length: n}, (_, i) => input.indexOf(i));
    equal(permutation({op: 'inverse', input}).images, inverse, 'all small permutation inverses independently computed');
    equal(permutation({op: 'apply', input, points: Array.from({length: n}, (_, i) => i)}).values, input, 'all small point actions');
    const cycleResult = permutation({op: 'cycles', input});
    const rebuilt = Array.from({length: n}, (_, i) => i);
    for (const cycle of cycleResult.cycles) cycle.forEach((point, i) => { rebuilt[point] = cycle[(i + 1) % cycle.length]; });
    equal(rebuilt, input, 'cycle decomposition reconstructs each small permutation');
    equal(permutation({op: 'from_cycles', degree: n, cycles: cycleResult.cycles}).images, input, 'cycle constructor round trip');
    let order = 1;
    const identity = Array.from({length: n}, (_, i) => i);
    let current = [...input];
    while (current.some((p, i) => p !== i)) { current = current.map(p => input[p]); order++; }
    equal(permutation({op: 'order', input}).order, String(order), 'order independently established by repeated action');
    let inversions = 0;
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) inversions += Number(input[i] > input[j]);
    equal(permutation({op: 'sign', input}).sign, inversions % 2 ? -1 : 1, 'parity independently established by inversions');
    let expectedPower = identity;
    for (let i = 0; i < Number(exponent % BigInt(order)); i++) expectedPower = expectedPower.map(p => input[p]);
    equal(permutation({op: 'power', input, exponent: String(exponent)}).images, expectedPower, 'full-u64 powers independently reduce by permutation order');
    equal(permutation({op: 'power', input, exponent: '0'}).images, identity, 'zero power is identity including degree zero');
  }
  for (const left of permutations([0, 1, 2])) for (const right of permutations([0, 1, 2]))
    equal(permutation({op: 'compose', left, right}).images, right.map(p => left[p]), 'all S3 products preserve noncommutative convention');
  for (const [operation, limits, reason] of [
    [{op: 'identity', degree: 3}, {max_degree: 2}, 'permutation_degree_budget'],
    [{op: 'identity', degree: 3}, {max_point_work: '5'}, 'permutation_point_work_budget'],
    [{op: 'power', input: [1, 2, 0], exponent: '100'}, {max_point_work: '10'}, 'permutation_point_work_budget'],
  ]) {
    const result = permutation(operation, limits);
    equal([result.status, result.reason], ['unknown', reason], 'permutation admission declines before allocation/work');
    equal(permutation(operation, result.effective_limits), result, 'permutation effective profile replays');
    equal(permutation(operation).status, 'computed', 'raised default admits the same operation');
  }
  equal(permutation({op: 'identity', degree: 3}, {max_degree: 3, max_point_work: '6'}).images, [0, 1, 2], 'exact nominal point-work boundary');
  equal(permutation({op: 'identity', degree: 4294967295}).reason, 'permutation_degree_budget', 'declared degree admitted before native allocation');
  const impossiblePermutation = permutation({op: 'identity', degree: 4294967295}, {max_degree: 4294967295, max_point_work: '18446744073709551615'});
  equal([impossiblePermutation.status, impossiblePermutation.reason], ['unknown', 'permutation_address_space_limit'], 'raised profiles cannot overflow target vector addressing');
  equal(permutation({op: 'identity', degree: 2}).images, [0, 1], 'instance remains usable after address-space refusal');
  equal(permutation({op: 'identity', degree: 0}, {max_degree: 0, max_point_work: '0'}).images, [], 'empty permutation uses zero point work');
  equal(permutation({op: 'from_cycles', degree: 3, cycles: [[], [0, 2]]}).images, [2, 1, 0], 'empty cycles and fixed points retain native semantics');
  for (const operation of [
    {op: 'inverse', input: [0, 0]}, {op: 'inverse', input: [1]},
    {op: 'compose', left: [], right: [0]}, {op: 'apply', input: [], points: [0]},
    {op: 'from_cycles', degree: 2, cycles: [[0], [0]]}, {op: 'from_cycles', degree: 2, cycles: [[2]]},
    {op: 'power', input: [0], exponent: '-1'}, {op: 'power', input: [0], exponent: '18446744073709551616'},
  ]) equal(permutation(operation).status, 'invalid', 'invalid permutation or power declines');
  for (const [operation, limits] of [[{op: 'power', input: [0], exponent: 2}, {}], [{op: 'capabilities'}, {max_point_work: 10}], [{op: 'capabilities'}, {typo: 1}]]) equal(permutation(operation, limits).status, 'error', 'strict permutation controls');
  equal(permutation({op: 'capabilities'}, {max_point_work: 'bad'}).status, 'error', 'invalid work string is a configuration error');
  equal(permutation({op: 'capabilities'}, {max_point_work: '18446744073709551615'}).effective_limits.max_point_work, '18446744073709551615', 'full-u64 point work preserved');
  const primeCycles = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103];
  let primeImages = [], primeOrder = 1n;
  for (const length of primeCycles) {
    const offset = primeImages.length;
    primeImages.push(...Array.from({length}, (_, i) => offset + (i + 1) % length));
    primeOrder *= BigInt(length);
    const result = permutation({op: 'order', input: primeImages});
    if (primeOrder < (1n << 128n)) equal(result.order, String(primeOrder), 'large permutation order is exact beyond JS precision');
    else equal([result.status, result.reason], ['unknown', 'permutation_order_overflow'], 'native u128 order overflow is explicit');
  }
  const numberTheory = (operation, limits = {}) => cas({op: 'number_theory', request: {operation, limits}});
  equal(numberTheory({op: 'capabilities'}).operations.length, 9, 'number-theory producer/checker catalog');
  const ntPrime = n => {
    if (n < 2n) return false;
    for (let d = 2n; d * d <= n; d++) if (n % d === 0n) return false;
    return true;
  };
  const ntPower = (a, e, m) => {
    let out = 1n; a %= m;
    for (; e; e >>= 1n, a = a * a % m) if (e & 1n) out = out * a % m;
    return out;
  };
  const ntPratt = (n, c) => {
    if (!ntPrime(n) || c.factors.length !== c.subcerts.length) return false;
    const w = BigInt(c.witness);
    if (w <= 0n || w >= n) return false;
    let product = 1n; let previous = 1n;
    for (let i = 0; i < c.factors.length; i++) {
      const [base, exponent] = c.factors[i]; const q = BigInt(base);
      if (q <= previous || exponent < 1 || !ntPratt(q, c.subcerts[i])) return false;
      previous = q; product *= q ** BigInt(exponent);
      if (ntPower(w, (n - 1n) / q, n) === 1n) return false;
    }
    return product === n - 1n && ntPower(w, n - 1n, n) === 1n;
  };
  let ntZeroInputs = 0; let ntNonzeroInputs = 0;
  for (let n = -32n; n <= 32n; n++) {
    const input = String(n);
    const prime = numberTheory({op: 'certify_prime', input});
    if (ntPrime(n)) {
      equal(prime.status, 'certified', `prime receipt ${n}`);
      equal(ntPratt(n, prime.certificate), true, `independent Pratt replay ${n}`);
      equal(numberTheory({op: 'check_primality_certificate', input, certificate: prime.certificate}).valid, true, `stored prime receipt ${n}`);
    } else equal(prime.status, 'unknown', `no prime receipt is not an opposite claim ${n}`);
    const composite = numberTheory({op: 'certify_composite', input});
    if (n >= 4n && !ntPrime(n)) {
      const d = BigInt(composite.certificate.divisor);
      equal(composite.status, 'certified', `composite receipt ${n}`);
      equal(d > 1n && d < n && n % d === 0n, true, `independent divisor replay ${n}`);
      equal(numberTheory({op: 'check_composite_certificate', input, certificate: composite.certificate}).valid, true, `stored composite receipt ${n}`);
    } else equal(composite.status, 'unknown', `no composite receipt is not a primality claim ${n}`);
    const factor = numberTheory({op: 'certify_factorization', input});
    if (!n) { ntZeroInputs++; equal(factor.status, 'unknown', 'zero has no finite prime factorization'); }
    else {
      ntNonzeroInputs++;
      equal(factor.status, 'certified', `factorization receipt ${n}`);
      let product = 1n;
      for (let i = 0; i < factor.certificate.factors.length; i++) {
        const [base, exponent] = factor.certificate.factors[i]; const q = BigInt(base);
        equal(ntPratt(q, factor.certificate.primality[i]), true, `factor prime replay ${n}/${q}`);
        product *= q ** BigInt(exponent);
      }
      equal(String(product), String(n < 0n ? -n : n), `independent factor product ${n}`);
      equal(factor.subject.unit, n < 0n ? '-1' : '1', `factor sign retained ${n}`);
      equal(numberTheory({op: 'check_factorization_certificate', input, certificate: factor.certificate}).valid, true, `stored factorization receipt ${n}`);
    }
  }
  equal([ntZeroInputs, ntNonzeroInputs], [1, 64], 'number-theory zero seed population');
  const ntGcd = (a, b) => { while (b) [a, b] = [b, a % b]; return a; };
  const ntClass = (a, m) => (a % m + m) % m;
  let crtConsistent = 0; let crtInconsistent = 0;
  for (let seed = 0; seed < 32; seed++) {
    const values = [[BigInt(seed % 7 - 3), BigInt([2, 3, 4, 6][seed % 4])], [BigInt((seed * 3) % 7 - 3), BigInt([6, 4, 3, 2][seed % 4])]];
    const residues = values.map(pair => pair.map(String));
    const p = numberTheory({op: 'certify_crt', residues});
    const c = p.certificate;
    const lcm = values[0][1] / ntGcd(values[0][1], values[1][1]) * values[1][1];
    let solution = null;
    for (let x = 0n; x < lcm; x++) if (values.every(([a, m]) => ntClass(x, m) === ntClass(a, m))) { solution = x; break; }
    equal(p.status, 'certified', `CRT receipt ${seed}`);
    if (solution === null) {
      crtInconsistent++;
      equal(c.kind, 'inconsistent', `CRT independently unsolvable ${seed}`);
      const [a, m] = values[c.left]; const [b, n] = values[c.right]; const g = ntGcd(m, n);
      equal(ntClass(a, g) !== ntClass(b, g), true, `CRT pair conflict replay ${seed}`);
    } else {
      crtConsistent++;
      equal(c.kind, 'solution', `CRT independently solvable ${seed}`);
      equal([c.solution, c.modulus], [String(solution), String(lcm)], `CRT canonical solution and least spacing ${seed}`);
    }
    equal(numberTheory({op: 'check_crt_certificate', residues, certificate: c}).valid, true, `stored CRT receipt ${seed}`);
  }
  equal(crtConsistent > 0 && crtInconsistent > 0, true, 'both CRT outcome classes are nonempty');
  equal(numberTheory({op: 'certify_crt', residues: []}).certificate, {kind: 'solution', solution: '0', modulus: '1'}, 'empty CRT is all integers');
  const ntMin = String(-(1n << 127n)); const ntMax = String((1n << 127n) - 1n);
  const minFactor = numberTheory({op: 'certify_factorization', input: ntMin}, {max_producer_abs: String(1n << 127n)});
  equal([minFactor.status, minFactor.subject.unit, minFactor.certificate.factors], ['certified', '-1', [['2', 127]]], 'minimum signed input factorization preserves unsigned magnitude');
  equal(numberTheory({op: 'check_factorization_certificate', input: ntMin, certificate: minFactor.certificate}).valid, true, 'minimum integer factor receipt replay');
  equal(numberTheory({op: 'certify_crt', residues: [[ntMin, '3']]}).certificate, {kind: 'solution', solution: '1', modulus: '3'}, 'extreme signed CRT production');
  for (const [label, residues, certificate] of [
    ['wrapped false solution', [[ntMin, '3']], {kind: 'solution', solution: '2', modulus: '3'}],
    ['wrapped false inconsistency', [[ntMin, '3'], [ntMax, '3']], {kind: 'inconsistent', left: 0, right: 1}],
    ['common spacing is not least', [['1', '4'], ['3', '6']], {kind: 'solution', solution: '9', modulus: '24'}],
    ['out of range pair', [['1', '3']], {kind: 'inconsistent', left: 0, right: 4294967295}],
  ]) equal(numberTheory({op: 'check_crt_certificate', residues, certificate}).status, 'invalid', `CRT rejects ${label}`);
  let invalidModuli = 0;
  for (const m of ['0', '-1', '-170141183460469231731687303715884105728']) {
    invalidModuli++;
    equal(numberTheory({op: 'certify_crt', residues: [['0', m]]}).status, 'unknown', `CRT producer partial modulus ${m}`);
    equal(numberTheory({op: 'check_crt_certificate', residues: [['0', m]], certificate: {kind: 'solution', solution: '0', modulus: '1'}}).status, 'invalid', `CRT checker partial modulus ${m}`);
  }
  equal(invalidModuli, 3, 'CRT nonpositive modulus seed class');
  const primeSeven = numberTheory({op: 'certify_prime', input: '7'}).certificate;
  equal(numberTheory({op: 'check_primality_certificate', input: '11', certificate: primeSeven}).status, 'invalid', 'Pratt receipt bound to explicit integer');
  const missingFactors = JSON.parse(JSON.stringify(primeSeven)); missingFactors.factors.pop(); missingFactors.subcerts.pop();
  equal(numberTheory({op: 'check_primality_certificate', input: '7', certificate: missingFactors}).status, 'invalid', 'Pratt factor completeness');
  equal(numberTheory({op: 'check_factorization_certificate', input: '1', certificate: {factors: [['1', 4294967295]], primality: []}}).status, 'invalid', 'forged unit base rejected before native exponent loop');
  equal(numberTheory({op: 'check_composite_certificate', input: String((1n << 127n) - 2n), certificate: {divisor: '2'}}).valid, true, 'stored checkers bypass producer magnitude admission');
  equal(numberTheory({op: 'certify_prime', input: '7'}, {max_producer_abs: '6'}).reason, 'ntheory_producer_input_budget', 'integer producer magnitude admission');
  equal(numberTheory({op: 'certify_prime', input: '7'}, {max_certificate_units: 0}).reason, 'ntheory_certificate_budget', 'prime receipt output admission');
  equal(numberTheory({op: 'certify_factorization', input: '12'}, {max_certificate_units: 0}).reason, 'ntheory_certificate_budget', 'factorization receipt output admission');
  equal(numberTheory({op: 'check_primality_certificate', input: '7', certificate: primeSeven}, {max_certificate_depth: 0}).reason, 'ntheory_certificate_depth', 'Pratt depth admission');
  equal(numberTheory({op: 'certify_crt', residues: [['1', '3']]}, {max_residues: 0}).reason, 'ntheory_residue_budget', 'CRT count admission');
  equal(numberTheory({op: 'certify_prime', input: 'not-an-integer'}).status, 'error', 'number-theory malformed decimal');
  equal(numberTheory({op: 'certify_crt', residues: [['0', ntMax], ['0', '2']]}).status, 'unknown', 'consistent CRT beyond i128 least spacing declines');
  equal(numberTheory({op: 'check_crt_certificate', residues: [['0', ntMax], ['0', '2']], certificate: {kind: 'solution', solution: '0', modulus: ntMax}}).status, 'invalid', 'CRT overflow never certifies wrong finite spacing');
  equal(numberTheory({op: 'check_primality_certificate', input: '7', certificate: primeSeven}, {max_certificate_units: 0}).reason, 'ntheory_certificate_budget', 'stored Pratt input admission');
  equal(numberTheory({op: 'certify_prime', input: '7'}, {max_certificate_depth: 129}).reason, 'ntheory_stack_admission', 'certificate conversion stack setting admission');
  for (const base of ['0', '1', '2']) equal(numberTheory({op: 'check_factorization_certificate', input: '1', certificate: {factors: [[base, 4294967295]], primality: []}}).status, 'invalid', `forged huge prime power ${base} rejected`);
  equal(numberTheory({op: 'certify_crt', residues: [['1', '3']]}, {max_producer_abs: '0'}).status, 'certified', 'CRT is independent of integer-producer magnitude setting');
  equal(numberTheory({op: 'check_composite_certificate', input: '9', certificate: {divisor: '3', proved: true}}).status, 'error', 'receipt does not accept a producer proof flag');
  const twelveReceipt = numberTheory({op: 'certify_factorization', input: '12'}).certificate;
  equal(numberTheory({op: 'check_factorization_certificate', input: '18', certificate: twelveReceipt}).status, 'invalid', 'factor product bound to explicit absolute input');
  equal(numberTheory({op: 'check_factorization_certificate', input: '-12', certificate: twelveReceipt}).valid, true, 'absolute factorization statement permits either input sign');

  const limitedCas = (request, limits = {}) => JSON.parse(wasm.cas_json_with_limits(JSON.stringify(request), JSON.stringify(limits)));
  const budgetRational = n => ({kind: 'rational', numerator: String(n), denominator: '1'});
  const budgetPower = exponent => ({kind: 'pow', base: budgetRational(2), exponent});
  const powerRequest = {op: 'eval', expr: budgetPower(256), bindings: {}};
  equal(cas({op: 'capabilities'}).bounded_entrypoint, 'cas_json_with_limits', 'CAS resource entrypoint discovery');
  equal(limitedCas(powerRequest, {max_estimated_bits: 128}).reason, 'cas_evaluation_growth_budget', 'conservative power growth admission');
  const admittedPower = limitedCas(powerRequest, {max_estimated_bits: 512});
  equal(admittedPower.value.numerator, String(1n << 256n), 'explicitly raised power admission');
  equal(limitedCas(powerRequest, admittedPower.resource_limits).value, admittedPower.value, 'effective CAS resource profile replays');
  equal(admittedPower.schema, 'axeyum.cas.v1', 'limited CAS keeps the existing result schema');
  equal(cas({op: 'eval', expr: budgetPower(4294967295), bindings: {}}).reason, 'cas_evaluation_growth_budget', 'tiny huge-power request declines before evaluation');
  equal(cas({op: 'normalize', expr: budgetPower(4294967295)}).reason, 'cas_evaluation_growth_budget', 'closed normalization has the same admission');
  equal(cas({op: 'matrix', request: {operation: {op: 'inverse', input: {rows: 1, cols: 1, data: [budgetPower(4294967295)]}}}}).reason, 'cas_evaluation_growth_budget', 'closed matrix entry growth admission');
  const unitPower = {op: 'eval', expr: {kind: 'pow', base: budgetRational(-1), exponent: 4294967295}, bindings: {}};
  equal(limitedCas(unitPower, {max_estimated_bits: 2, max_evaluation_nodes: 2}).value.numerator, '-1', 'unit powers remain supported at maximum exponent');
  equal(limitedCas(unitPower, {max_evaluation_nodes: 1}).reason, 'cas_evaluation_node_budget', 'node admission has an exact positive control');
  const divideZero = limitedCas({op: 'eval', expr: {kind: 'div', numerator: budgetPower(4294967295), denominator: budgetRational(0)}, bindings: {}});
  equal([divideZero.status, divideZero.reason], ['unknown', undefined], 'native denominator-first undefined division avoids huge numerator');
  equal(limitedCas({op: 'eval', expr: {kind: 'call', function: 'sin', arg: budgetPower(4294967295)}, bindings: {}}).status, 'unknown', 'unsupported exact head avoids irrelevant huge argument');
  const byteRequest = JSON.stringify({op: 'eval', expr: {kind: 'var', name: 'π'}, bindings: {'π': {numerator: '7', denominator: '1'}}});
  const byteLength = new TextEncoder().encode(byteRequest).length;
  const byteDenied = JSON.parse(wasm.cas_json_with_limits(byteRequest, JSON.stringify({max_input_bytes: byteLength - 1})));
  equal(byteDenied.reason, 'cas_input_byte_budget', 'CAS UTF8 input byte admission');
  equal(JSON.parse(wasm.cas_json_with_limits(byteRequest, JSON.stringify({max_input_bytes: byteLength}))).value.numerator, '7', 'CAS exact input byte boundary');
  equal(JSON.parse(wasm.cas_json_with_limits('not JSON', '{"max_input_bytes":0}')).reason, 'cas_input_byte_budget', 'byte admission precedes request decoding');
  equal(JSON.parse(wasm.cas_json_with_limits('{}', ' '.repeat(8193))).reason, 'cas_limits_byte_budget', 'limits JSON text has separate admission');
  equal(limitedCas({op: 'capabilities'}, {max_estimated_work_bits: 'bad'}).status, 'error', 'work-volume limit decimal format');
  equal(limitedCas({op: 'capabilities'}, {unbounded: true}).status, 'error', 'unknown resource controls are rejected');
  equal(limitedCas(powerRequest, {max_estimated_bits: 512, max_estimated_work_bits: '18446744073709551615'}).resource_limits.max_estimated_work_bits, '18446744073709551615', 'u64 work admission round-trips exactly');
  const literalRequest = {op: 'eval', expr: budgetRational('000123'), bindings: {}};
  equal(limitedCas(literalRequest, {max_literal_digits: 2}).reason, 'cas_integer_literal_digits', 'significant literal admission before integer parse');
  equal(limitedCas(literalRequest, {max_literal_digits: 3}).value.numerator, '123', 'leading zeros do not consume significant digits');
  equal(limitedCas({op: 'integer_gcd', left: '123', right: '0'}, {max_literal_digits: 2}).reason, 'cas_integer_literal_digits', 'arbitrary GCD operands share literal admission');
  equal(limitedCas({op: 'integer_gcd', left: '123', right: '0'}, {max_literal_digits: 3}).gcd, '123', 'GCD literal admission positive control');
  const sumInput = {op: 'eval', expr: {kind: 'add', args: Array.from({length: 100}, () => ({kind: 'var', name: 'x'}))}, bindings: {x: {numerator: String(1n << 1024n), denominator: '1'}}};
  equal(limitedCas(sumInput, {max_estimated_work_bits: '10000'}).reason, 'cas_evaluation_work_budget', 'cumulative intermediate volume admission');
  equal(limitedCas(sumInput, {max_estimated_work_bits: '1000000'}).value.numerator, String(100n * (1n << 1024n)), 'volume admission can be raised for the same question');
  const matrixBudget = {op: 'matrix', request: {operation: {op: 'solve', left: {rows: 2, cols: 2, data: [1, 0, 0, 1].map(budgetRational)}, right: {rows: 2, cols: 1, data: [7, 11].map(budgetRational)}}}};
  equal(limitedCas(matrixBudget, {max_evaluation_nodes: 5}).reason, 'cas_evaluation_node_budget', 'closed matrix entries share node admission across inputs');
  equal(limitedCas(matrixBudget, {max_estimated_work_bits: '14'}).reason, 'cas_evaluation_work_budget', 'closed matrix entries share volume admission across inputs');
  equal(limitedCas(matrixBudget, {max_evaluation_nodes: 6, max_estimated_work_bits: '15'}).matrix.data.map(x => x.numerator), ['7', '11'], 'shared matrix admission exact positive control');
  const outerProduct = {op: 'matrix', request: {operation: {op: 'mul',
    left: {rows: 2, cols: 1, data: [budgetRational(1n << 256n), budgetRational(1n << 256n)]},
    right: {rows: 1, cols: 2, data: [budgetRational(1n << 256n), budgetRational(1n << 256n)]}}}};
  equal(limitedCas(outerProduct, {max_estimated_bits: 300}).reason, 'cas_evaluation_growth_budget', 'matrix product intermediates have component admission');
  equal(limitedCas(outerProduct, {max_estimated_work_bits: '2000'}).reason, 'cas_evaluation_work_budget', 'matrix outer product shares cumulative volume admission');
  equal(limitedCas(outerProduct, {max_evaluation_nodes: 4}).reason, 'cas_evaluation_node_budget', 'matrix product arithmetic consumes node admission');
  const outerAnswer = limitedCas(outerProduct, {max_estimated_bits: 600, max_estimated_work_bits: '10000', max_evaluation_nodes: 16});
  equal(outerAnswer.matrix.data.map(x => x.numerator), Array(4).fill(String(1n << 512n)), 'raised budgets preserve native exact outer product');
  const emptyInnerProduct = {op: 'matrix', request: {operation: {op: 'mul', left: {rows: 2, cols: 0, data: []}, right: {rows: 0, cols: 2, data: []}}}};
  equal(limitedCas(emptyInnerProduct, {max_evaluation_nodes: 3}).reason, 'cas_evaluation_node_budget', 'empty inner product still admits output cells');
  equal(limitedCas(emptyInnerProduct, {max_evaluation_nodes: 4}).matrix.data.map(x => x.numerator), ['0', '0', '0', '0'], 'empty inner product admission positive control');
  const structuralMatrix = {rows: 3, cols: 3, data: [1, 2, 3, 0, 4, 5, 1, 0, 6].map(budgetRational)};
  const limitedMatrix = (operation, nodes) => limitedCas({op: 'matrix', request: {operation}}, {max_evaluation_nodes: nodes});
  for (const [operation, cost, expected] of [
    [{op: 'determinant', input: structuralMatrix}, 10, '22'],
    [{op: 'cofactor', input: structuralMatrix, row: 1, col: 0}, 3, '-12'],
    [{op: 'adjugate', input: structuralMatrix}, 27, ['24', '-12', '-2', '5', '3', '-5', '-4', '2', '4']],
  ]) {
    equal(limitedMatrix(operation, cost - 1).reason, 'cas_evaluation_node_budget', `${operation.op} recursion admission`);
    const r = limitedMatrix(operation, cost);
    equal(operation.op === 'adjugate' ? r.matrix.data.map(x => x.numerator) : r.expr.numerator, expected, `${operation.op} raised-budget exact result`);
  }
  const nineIdentity = {rows: 9, cols: 9, data: Array.from({length: 81}, (_, i) => budgetRational(Math.floor(i / 9) === i % 9 ? 1 : 0))};
  equal(cas({op: 'matrix', request: {operation: {op: 'determinant', input: nineIdentity}}}).reason, 'cas_evaluation_node_budget', 'default admission covers factorial recursion');
  equal(cas({op: 'matrix', request: {operation: {op: 'bareiss_determinant', input: nineIdentity}}}).expr.numerator, '1', 'native Bareiss remains available for larger numeric determinants');
  const structuralEmpty = {rows: 0, cols: 0, data: []};
  equal(limitedMatrix({op: 'determinant', input: structuralEmpty}, 1).expr.numerator, '1', 'empty determinant convention survives structural admission');
  equal(limitedMatrix({op: 'adjugate', input: structuralEmpty}, 0).matrix, structuralEmpty, 'empty adjugate needs no cofactor visits');
  const negativeUnit = {rows: 1, cols: 1, data: [budgetRational(-1)]};
  equal(limitedMatrix({op: 'cofactor', input: negativeUnit, row: 0, col: 0}, 1).expr.numerator, '1', 'one-by-one cofactor is empty determinant');
  const invalidCofactor = limitedMatrix({op: 'cofactor', input: negativeUnit, row: 1, col: 0}, 0);
  equal([invalidCofactor.status, invalidCofactor.reason], ['unknown', undefined], 'out-of-range cofactor keeps native unknown');
  const structuralRectangle = {rows: 1, cols: 2, data: [budgetRational(1), budgetRational(2)]};
  for (const op of ['determinant', 'adjugate', 'pow']) {
    const r = limitedMatrix({op, input: structuralRectangle, ...(op === 'pow' ? {exponent: 4} : {})}, 0);
    equal([r.status, r.reason], ['unknown', undefined], `nonsquare ${op} keeps native unknown`);
  }
  const symbolicPowerInput = {rows: 1, cols: 1, data: [{kind: 'var', name: 'x'}]};
  equal(limitedMatrix({op: 'pow', input: symbolicPowerInput, exponent: 4}, 15).reason, 'cas_evaluation_node_budget', 'symbolic matrix linear exponent loop admission');
  equal(limitedMatrix({op: 'pow', input: symbolicPowerInput, exponent: 4}, 16).matrix.data, [{kind: 'pow', base: {kind: 'var', name: 'x'}, exponent: 4}], 'symbolic matrix linear power raised-budget positive control');
  equal(limitedMatrix({op: 'pow', input: negativeUnit, exponent: 0}, 0).matrix.data.map(x => x.numerator), ['1'], 'zero exponent needs no multiplication visits');
  equal(limitedMatrix({op: 'pow', input: structuralEmpty, exponent: 4}, 2).reason, 'cas_evaluation_node_budget', 'empty power admits repeated-squaring loop visits');
  equal(limitedMatrix({op: 'pow', input: structuralEmpty, exponent: 4}, 3).matrix, structuralEmpty, 'empty power step admission positive control');
  const symbolicDeterminant = {op: 'determinant', input: {rows: 2, cols: 2, data: [{kind: 'var', name: 'x'}, budgetRational(0), budgetRational(0), budgetRational(1)]}};
  equal(limitedMatrix(symbolicDeterminant, 2).reason, 'cas_evaluation_node_budget', 'symbolic determinants share structural admission');
  equal(limitedMatrix(symbolicDeterminant, 3).expr, {kind: 'var', name: 'x'}, 'symbolic determinant retains native result');
  const nativeMatrixPower = (input, exponent) => cas({op: 'matrix', request: {operation: {op: 'pow', input, exponent}}});
  equal(cas({op: 'capabilities'}).wide_rational_routes.includes('rational_matrix_pow'), true, 'wide matrix power capability discovery');
  equal(nativeMatrixPower(negativeUnit, 4294967295).matrix.data.map(x => x.numerator), ['-1'], 'maximum-exponent negative unit power is practical');
  const rotationPowerInput = {rows: 2, cols: 2, data: [0, -1, 1, 0].map(budgetRational)};
  equal(nativeMatrixPower(rotationPowerInput, 4294967295).matrix.data.map(x => x.numerator), ['0', '1', '-1', '0'], 'maximum-exponent rotation power');
  const nilpotentPowerInput = {rows: 2, cols: 2, data: [0, 1, 0, 0].map(budgetRational)};
  equal(nativeMatrixPower(nilpotentPowerInput, 4294967295).matrix.data.map(x => x.numerator), ['0', '0', '0', '0'], 'maximum-exponent nilpotent power');
  const bigPowerInput = {rows: 1, cols: 1, data: [budgetRational(1n << 200n)]};
  const bigSquared = nativeMatrixPower(bigPowerInput, 2);
  equal(bigSquared.matrix.data[0].numerator, String(1n << 400n), 'wide numeric power input');
  equal(nativeMatrixPower(bigSquared.matrix, 2).matrix.data[0].numerator, String(1n << 800n), 'wide power output can be reused');
  const fractionalPowerInput = {rows: 1, cols: 1, data: [{kind: 'rational', numerator: String(1n << 130n), denominator: '3'}]};
  const fractionalCube = nativeMatrixPower(fractionalPowerInput, 3).matrix.data[0];
  equal([fractionalCube.numerator, fractionalCube.denominator], [String(1n << 390n), '27'], 'wide rational powers preserve exact denominator');
  const shearPowerInput = {rows: 2, cols: 2, data: [1n, 1n << 200n, 0n, 1n].map(budgetRational)};
  equal(nativeMatrixPower(shearPowerInput, 17).matrix.data.map(x => x.numerator), ['1', String(17n * (1n << 200n)), '0', '1'], 'wide off-diagonal shear power');
  equal(nativeMatrixPower({rows: 1, cols: 1, data: [{kind: 'add', args: [budgetRational(2), budgetRational(3)]}]}, 3).matrix.data[0].numerator, '125', 'closed numeric power entries are evaluated');
  const powerBudgetRequest = {op: 'matrix', request: {operation: {op: 'pow', input: {rows: 1, cols: 1, data: [budgetRational(1n << 128n)]}, exponent: 4}}};
  equal(limitedCas(powerBudgetRequest, {max_estimated_bits: 300}).reason, 'cas_evaluation_growth_budget', 'each numeric power product admits growth');
  equal(limitedCas(powerBudgetRequest, {max_estimated_work_bits: '500'}).reason, 'cas_evaluation_work_budget', 'numeric power products share volume admission');
  equal(limitedCas(powerBudgetRequest, {max_evaluation_nodes: 12}).reason, 'cas_evaluation_node_budget', 'numeric power input, loop and products share nodes');
  const admittedMatrixPower = limitedCas(powerBudgetRequest, {max_estimated_bits: 600, max_estimated_work_bits: '10000', max_evaluation_nodes: 13});
  equal(admittedMatrixPower.matrix.data[0].numerator, String(1n << 512n), 'raised numeric power budgets admit the same question');
  equal(limitedCas(powerBudgetRequest, admittedMatrixPower.resource_limits).matrix, admittedMatrixPower.matrix, 'numeric power effective profile replays');
  equal(nativeMatrixPower(structuralEmpty, 4294967295).matrix, structuralEmpty, 'maximum-exponent empty power is practical');
  equal(limitedMatrix({op: 'pow', input: structuralEmpty, exponent: 4294967295}, 31).reason, 'cas_evaluation_node_budget', 'maximum exponent has bounded nonzero loop admission');
  equal(limitedMatrix({op: 'pow', input: structuralEmpty, exponent: 4294967295}, 32).matrix, structuralEmpty, 'maximum exponent loop admission positive control');
  const unusedHugePower = {rows: 1, cols: 1, data: [budgetPower(4294967295)]};
  equal(limitedMatrix({op: 'pow', input: unusedHugePower, exponent: 0}, 0).matrix.data.map(x => x.numerator), ['1'], 'zero matrix exponent skips unused huge numeric evaluation');
  equal(limitedMatrix({op: 'pow', input: {rows: 1, cols: 1, data: [{kind: 'rational', numerator: '1', denominator: '0'}]}, exponent: 0}, 0).status, 'error', 'zero exponent still validates rational syntax');
  const unusedRectangle = limitedMatrix({op: 'pow', input: {rows: 1, cols: 2, data: [budgetPower(4294967295), budgetRational(0)]}, exponent: 1}, 0);
  equal([unusedRectangle.status, unusedRectangle.reason], ['unknown', undefined], 'nonsquare power rejects shape without evaluating huge unused entries');
  const symbolicWidePower = nativeMatrixPower({rows: 1, cols: 1, data: [{kind: 'add', args: [{kind: 'var', name: 'x'}, budgetRational(1n << 200n)]}]}, 2);
  equal(symbolicWidePower.reason, 'wide_rational_outside_native_route', 'wide symbolic powers preserve explicit native-route decline');
  equal(nativeMatrixPower({rows: 1, cols: 1, data: [{kind: 'div', numerator: budgetRational(1), denominator: budgetRational(0)}]}, 1).status, 'computed', 'undefined closed expression retains native symbolic power representation');
  // Independent naive repeated multiplication, rather than repeated squaring.
  const multiply2 = (a, b) => [a[0]*b[0]+a[1]*b[2], a[0]*b[1]+a[1]*b[3], a[2]*b[0]+a[3]*b[2], a[2]*b[1]+a[3]*b[3]];
  for (const entries of [[1n,2n,3n,5n], [0n,1n,-1n,2n], [-2n,1n,1n,0n], [2n,-1n,3n,1n]]) {
    for (const exponent of [0, 1, 2, 3, 7, 15]) {
      let expected = [1n,0n,0n,1n];
      for (let i = 0; i < exponent; i++) expected = multiply2(expected, entries);
      const r = nativeMatrixPower({rows: 2, cols: 2, data: entries.map(budgetRational)}, exponent).matrix;
      equal(r.data.map(x => x.numerator), expected.map(String), 'matrix power agrees with independent BigInt iteration');
      equal(r.data.map(x => x.denominator), ['1', '1', '1', '1'], 'integer matrix power denominators');
    }
  }
  equal(cas({op: 'capabilities'}).matrix_entry_clone_node_bytes, 64, 'portable matrix clone node weight');
  equal(cas({op: 'capabilities'}).default_resource_limits.max_matrix_entry_clone_bytes, '67108864', 'matrix entry clone default discovery');
  const cloneLimited = (operation, bytes) => limitedCas({op: 'matrix', request: {operation}}, {max_matrix_entry_clone_bytes: String(bytes)});
  const cloneName = 'λ'.repeat(64);
  const cloneVar = {kind: 'var', name: cloneName};
  const cloneBottom = {rows: 2, cols: 2, data: [budgetRational(1), budgetRational(0), budgetRational(0), cloneVar]};
  for (const operation of [{op: 'determinant', input: cloneBottom}, {op: 'cofactor', input: cloneBottom, row: 0, col: 0}, {op: 'adjugate', input: cloneBottom}]) {
    equal(cloneLimited(operation, 1).reason, 'cas_matrix_entry_clone_budget', `${operation.op} admits source-entry cloning volume`);
    const r = cloneLimited(operation, 1000000);
    equal(operation.op === 'adjugate' ? r.matrix.data : r.expr, operation.op === 'adjugate' ? [cloneVar, budgetRational(0), budgetRational(0), budgetRational(1)] : cloneVar, `${operation.op} clone admission raised-budget native result`);
  }
  const nameMatrix = name => ({rows: 2, cols: 2, data: [budgetRational(1), budgetRational(0), budgetRational(0), {kind: 'var', name}]});
  equal(cloneLimited({op: 'determinant', input: nameMatrix('x'.repeat(100))}, 1600).expr, {kind: 'var', name: 'x'.repeat(100)}, 'ASCII clone volume positive control');
  equal(cloneLimited({op: 'determinant', input: nameMatrix('λ'.repeat(100))}, 1600).reason, 'cas_matrix_entry_clone_budget', 'UTF8 bytes distinguish equal character counts');
  equal(cloneLimited({op: 'determinant', input: nameMatrix('λ'.repeat(100))}, 3200).expr, {kind: 'var', name: 'λ'.repeat(100)}, 'UTF8 clone volume can be raised');
  const cloneTop = {rows: 2, cols: 2, data: [cloneVar, budgetRational(0), budgetRational(0), budgetRational(1)]};
  equal(cloneLimited({op: 'determinant', input: cloneTop}, 1300).expr, cloneVar, 'row-sensitive clone admission preserves cheaper source placement');
  equal(cloneLimited({op: 'determinant', input: cloneBottom}, 1300).reason, 'cas_matrix_entry_clone_budget', 'later rows have greater native clone multiplicity');
  const cloneBadProfile = JSON.parse(wasm.cas_json_with_limits('not JSON', '{"max_matrix_entry_clone_bytes":"bad"}'));
  equal(cloneBadProfile.detail, 'max_matrix_entry_clone_bytes must be a u64 decimal string', 'clone profile validated before request decoding');
  equal(limitedCas({op: 'capabilities'}, {max_matrix_entry_clone_bytes: 1}).status, 'error', 'clone byte budget requires an exact decimal string');
  equal(limitedCas({op: 'capabilities'}, {max_matrix_entry_clone_bytes: '18446744073709551615'}).resource_limits.max_matrix_entry_clone_bytes, '18446744073709551615', 'clone profile preserves full u64 range');
  equal(cloneLimited({op: 'determinant', input: structuralEmpty}, 0).expr, budgetRational(1), 'empty determinant needs no source-entry clones');
  equal(cloneLimited({op: 'adjugate', input: structuralEmpty}, 0).matrix, structuralEmpty, 'empty adjugate needs no source-entry clones');
  const invalidCloneCofactor = cloneLimited({op: 'cofactor', input: cloneBottom, row: 9, col: 0}, 0);
  equal([invalidCloneCofactor.status, invalidCloneCofactor.reason], ['unknown', undefined], 'invalid cofactor skips unexecuted clone work');
  equal(cloneLimited({op: 'cofactor', input: {rows: 1, cols: 1, data: [cloneVar]}, row: 0, col: 0}, 1).reason, 'cas_matrix_entry_clone_budget', 'one-cell cofactor still clones its input grid');
  equal(cloneLimited({op: 'cofactor', input: {rows: 1, cols: 1, data: [cloneVar]}, row: 0, col: 0}, 1000000).expr, budgetRational(1), 'one-cell cofactor clone positive control');
  const polynomialNormalize = (expr, limits = {}) => limitedCas({op: 'normalize', expr}, limits);
  const polynomialBinomial = {kind: 'add', args: [{kind: 'var', name: 'x'}, {kind: 'var', name: 'y'}]};
  const polynomialPower = n => ({kind: 'pow', base: polynomialBinomial, exponent: n});
  const polynomialProduct = {kind: 'mul', args: Array.from({length: 6}, (_, i) => ({kind: 'add', args: [{kind: 'var', name: `p${i}`}, budgetRational(1)]}))};
  equal(cas({op: 'capabilities'}).default_resource_limits.max_polynomial_terms, 65536, 'polynomial completed-term default discovery');
  equal(cas({op: 'capabilities'}).default_resource_limits.max_polynomial_term_work, '1048576', 'polynomial work default discovery');
  equal(polynomialNormalize(polynomialProduct, {max_polynomial_term_work: '32'}).reason, 'cas_normalization_work_budget', 'polynomial expansion work admission');
  const admittedPolynomial = polynomialNormalize(polynomialProduct);
  equal(admittedPolynomial.status, 'computed', 'raised polynomial work admits the same expression');
  equal(polynomialNormalize(polynomialProduct, admittedPolynomial.resource_limits).expr, admittedPolynomial.expr, 'polynomial effective profile replay');
  for (const point of [0n, 1n, 2n]) {
    const bindings = Object.fromEntries(Array.from({length: 6}, (_, i) => [`p${i}`, {numerator: String(point), denominator: '1'}]));
    equal(cas({op: 'eval', expr: admittedPolynomial.expr, bindings}).value.numerator, String((point + 1n) ** 6n), 'independent BigInt evaluation of normalized product');
  }
  equal(polynomialNormalize(polynomialPower(10), {max_polynomial_terms: 10}).reason, 'cas_normalization_term_budget', 'completed polynomial term admission');
  equal(polynomialNormalize(polynomialPower(10), {max_evaluation_nodes: 3}).reason, 'cas_normalization_node_budget', 'polynomial input-node admission');
  equal(polynomialNormalize(polynomialPower(10), {max_polynomial_depth: 1}).reason, 'cas_normalization_depth_budget', 'polynomial input-depth admission');
  equal(polynomialNormalize(polynomialPower(10), {max_polynomial_terms: 11, max_evaluation_nodes: 4, max_polynomial_depth: 2}).expr.args.length, 11, 'polynomial input/term admission exact positive control');
  const admittedBinomial = polynomialNormalize(polynomialPower(100), {max_polynomial_terms: 101});
  equal(admittedBinomial.expr.args.length, 101, 'degree100 binomial remains practical with101 terms');
  equal(cas({op: 'eval', expr: admittedBinomial.expr, bindings: {x: {numerator: '1', denominator: '1'}, y: {numerator: '1', denominator: '1'}}}).value.numerator, String(1n << 100n), 'independent BigInt evaluation of degree100 binomial');
  const variableMaxPower = {kind: 'pow', base: {kind: 'var', name: 'x'}, exponent: 4294967295};
  equal(polynomialNormalize(variableMaxPower).expr, variableMaxPower, 'full-u32 variable powers do not face a fixed exponent cutoff');
  const cancellationPolynomial = {kind: 'add', args: [{kind: 'var', name: 'x'}, {kind: 'neg', arg: {kind: 'var', name: 'x'}}]};
  equal(polynomialNormalize(cancellationPolynomial, {max_polynomial_terms: 1}).expr, budgetRational(0), 'actual completed-term counts preserve cancellation');
  equal(polynomialNormalize({kind: 'var', name: 'x'}, {max_polynomial_terms: 0}).reason, 'cas_normalization_term_budget', 'variable constructor term admission');
  equal(polynomialNormalize({kind: 'var', name: 'λ'.repeat(100)}, {max_polynomial_clone_bytes: '1'}).reason, 'cas_normalization_clone_budget', 'polynomial name cloning admitted before allocation');
  equal(polynomialNormalize({kind: 'var', name: 'x'.repeat(100)}, {max_polynomial_clone_bytes: '450'}).expr, {kind: 'var', name: 'x'.repeat(100)}, 'polynomial ASCII clone positive control');
  equal(polynomialNormalize({kind: 'var', name: 'λ'.repeat(100)}, {max_polynomial_clone_bytes: '450'}).reason, 'cas_normalization_clone_budget', 'polynomial clone admission counts UTF8 bytes');
  equal(polynomialNormalize({kind: 'var', name: 'λ'.repeat(100)}, {max_polynomial_clone_bytes: '600'}).expr, {kind: 'var', name: 'λ'.repeat(100)}, 'polynomial Unicode clone raised-budget control');
  for (const field of ['max_polynomial_term_work', 'max_polynomial_clone_bytes']) {
    const malformed = JSON.parse(wasm.cas_json_with_limits('not JSON', JSON.stringify({[field]: 'bad'})));
    equal(malformed.detail, `${field} must be a u64 decimal string`, 'polynomial profile validated before request decoding');
    equal(limitedCas({op: 'capabilities'}, {[field]: 1}).status, 'error', 'polynomial u64 controls require decimal strings');
    equal(limitedCas({op: 'capabilities'}, {[field]: '18446744073709551615'}).resource_limits[field], '18446744073709551615', 'polynomial u64 controls preserve exact maximum');
  }
  const polynomialDivisionZero = polynomialNormalize({kind: 'div', numerator: {kind: 'var', name: 'x'}, denominator: budgetRational(0)}, {max_evaluation_nodes: 0});
  equal([polynomialDivisionZero.status, polynomialDivisionZero.reason], ['unknown', undefined], 'native non-polynomial division decline does not traverse children');
  const polynomialUnsupported = polynomialNormalize({kind: 'call', function: 'sin', arg: budgetPower(4294967295)}, {max_evaluation_nodes: 0});
  equal([polynomialUnsupported.status, polynomialUnsupported.reason], ['unknown', undefined], 'unsupported polynomial head avoids irrelevant huge argument');
  const polynomialOverflow = polynomialNormalize(polynomialPower(131));
  equal([polynomialOverflow.status, polynomialOverflow.reason], ['unknown', undefined], 'native bounded coefficient overflow remains a distinct decline');
  equal(polynomialNormalize(budgetRational(1), {max_polynomial_terms: 0, max_polynomial_term_work: '0', max_polynomial_clone_bytes: '0'}).expr, budgetRational(1), 'closed rational normalization retains its separate wide evaluator');
  const gf2 = (operation, limits = {}) => cas({op: 'gf2', request: {operation, limits}});
  equal(gf2({op: 'capabilities'}).operations.length, 11, 'GF2 operation catalog');
  equal(gf2({op: 'capabilities'}).checkers, ['packed_rabin', 'dense_coefficients'], 'GF2 distinct arithmetic checkers');
  const binaryExponents = bits => {
    const out = []; let n = bits; let index = 0;
    while (n) { if (n & 1n) out.push(index); n >>= 1n; index++; }
    return out;
  };
  const binaryDegree = n => n === 0n ? -1 : n.toString(2).length - 1;
  const binaryProduct = (a, b) => {
    let result = 0n;
    for (; b; b >>= 1n, a <<= 1n) if (b & 1n) result ^= a;
    return result;
  };
  const binaryDivision = (a, b) => {
    let q = 0n;
    while (a && binaryDegree(a) >= binaryDegree(b)) {
      const shift = BigInt(binaryDegree(a) - binaryDegree(b));
      q ^= 1n << shift; a ^= b << shift;
    }
    return [q, a];
  };
  equal(gf2({op: 'normalize', input: [3, 0, 3, 1]}).exponents, [0, 1], 'GF2 duplicate exponents cancel');
  let zeroBinaryDivisors = 0; let nonzeroBinaryDivisors = 0;
  for (let n = 0n; n < 32n; n++) {
    const a = n; const b = n % 8n;
    const left = binaryExponents(a); const right = binaryExponents(b);
    equal(gf2({op: 'add', left, right}).exponents, binaryExponents(a ^ b), `GF2 xor oracle ${n}`);
    equal(gf2({op: 'mul', left, right}).exponents, binaryExponents(binaryProduct(a, b)), `GF2 product oracle ${n}`);
    equal(gf2({op: 'square', input: left}).exponents, binaryExponents(binaryProduct(a, a)), `GF2 square oracle ${n}`);
    const div = gf2({op: 'div_rem', left, right});
    if (!b) {
      zeroBinaryDivisors++;
      equal(div.reason, 'gf2_division_by_zero', `GF2 zero divisor ${n}`);
    } else {
      nonzeroBinaryDivisors++;
      const [q, r] = binaryDivision(a, b);
      equal([div.quotient, div.remainder], [binaryExponents(q), binaryExponents(r)], `GF2 division oracle ${n}`);
    }
    let u = a; let v = b;
    while (v) [u, v] = [v, binaryDivision(u, v)[1]];
    equal(gf2({op: 'gcd', left, right}).exponents, binaryExponents(u), `GF2 gcd oracle ${n}`);
    const cert = gf2({op: 'certify_irreducible', input: left});
    if (binaryDegree(a) < 1) equal(cert.reason, 'gf2_not_positive_degree', `GF2 constant ${n}`);
    else {
      let irreducible = true;
      for (let d = 2n; binaryDegree(d) <= Math.floor(binaryDegree(a) / 2); d++) {
        if (binaryDivision(a, d)[1] === 0n) { irreducible = false; break; }
      }
      equal(cert.irreducible, irreducible, `GF2 exhaustive divisor oracle ${n}`);
      if (irreducible) equal(gf2({op: 'check_irreducible_certificate', input: left, certificate: cert.certificate}).status, 'checked', `GF2 independent receipt replay ${n}`);
    }
  }
  equal([zeroBinaryDivisors, nonzeroBinaryDivisors], [4, 28], 'GF2 zero-divisor seed population');
  equal(gf2({op: 'div_rem', left: [0], right: [1, 1]}).reason, 'gf2_division_by_zero', 'GF2 parity-normalized zero divisor');
  const highLeft = (1n << 71n) | 3n; const highRight = (1n << 65n) | 5n;
  const highProduct = gf2({op: 'mul', left: binaryExponents(highLeft), right: binaryExponents(highRight)}).exponents;
  equal(highProduct, binaryExponents(binaryProduct(highLeft, highRight)), 'GF2 multiword carryless product');
  const highDivision = gf2({op: 'div_rem', left: highProduct, right: binaryExponents(highRight)});
  equal([highDivision.quotient, highDivision.remainder], [binaryExponents(highLeft), []], 'GF2 multiword division round trip');
  const binaryReceipt = gf2({op: 'certify_irreducible', input: [0, 1, 2]}).certificate;
  equal(gf2({op: 'check_irreducible_certificate', input: [0, 1, 3], certificate: binaryReceipt}).reason, 'gf2_certificate_subject_mismatch', 'GF2 receipt subject binding');
  for (const [label, change] of [
    ['quotient', c => { c.frobenius[0].quotient = []; }],
    ['missing Frobenius', c => { c.frobenius.pop(); }],
    ['missing Bezout', c => { c.bezout = []; }],
    ['Bezout coefficient', c => { c.bezout[0].polynomial_coefficient = []; c.bezout[0].frobenius_coefficient = []; }],
  ]) {
    const c = JSON.parse(JSON.stringify(binaryReceipt)); change(c);
    equal(gf2({op: 'check_irreducible_certificate', input: [0, 1, 2], certificate: c}).status, 'invalid', `GF2 tampered ${label}`);
  }
  equal(gf2({op: 'mul', left: [1], right: [1]}, {max_word_ops: '0'}).reason, 'gf2_work_limit', 'GF2 bounded work');
  equal(gf2({op: 'normalize', input: [5]}, {max_input_degree: 4}).reason, 'gf2_degree_limit', 'GF2 input admission');
  equal(gf2({op: 'normalize', input: [0, 1]}, {max_exponents: 1}).reason, 'gf2_exponent_budget', 'GF2 aggregate exponent admission');
  equal(gf2({op: 'certify_irreducible', input: [0, 1, 3]}, {max_frobenius_steps: 2}).reason, 'gf2_frobenius_limit', 'GF2 Frobenius admission');
  const artifactPolynomial = [0, 1, 3];
  const artifactReceipt = gf2({op: 'certify_irreducible', input: artifactPolynomial}).certificate;
  const packBinaryWords = exponents => {
    const words = [];
    for (const n of exponents) {
      const index = Math.floor(n / 64);
      while (words.length <= index) words.push(0n);
      words[index] ^= 1n << BigInt(n % 64);
    }
    while (words.at(-1) === 0n) words.pop();
    return words.map(word => word.toString(16).padStart(16, '0'));
  };
  const artifactDocument = {
    format: 'axeyum-gf2-half-degree-irreducible', version: 1,
    statement: 'monic irreducible f over GF(2), deg(f)=n, deg(f-x^n)<=floor(n/2)',
    id: 'wasm-π', producer: 'untrusted-web', degree: 3, tail_degree_bound: 1,
    polynomial_words_le: packBinaryWords(artifactReceipt.polynomial),
    frobenius: artifactReceipt.frobenius.map(r => ({quotient_words_le: packBinaryWords(r.quotient), remainder_words_le: packBinaryWords(r.remainder)})),
    bezout: artifactReceipt.bezout.map(b => ({prime_divisor: b.prime_divisor, polynomial_coefficient_words_le: packBinaryWords(b.polynomial_coefficient), frobenius_coefficient_words_le: packBinaryWords(b.frobenius_coefficient)})),
  };
  const expectedArtifact = JSON.stringify(artifactDocument, null, 2) + '\n';
  const encodeArtifact = limits => gf2({op: 'encode_half_degree_artifact', input: artifactPolynomial, certificate: artifactReceipt, id: 'wasm-π', producer: 'untrusted-web'}, limits);
  const encodedArtifact = encodeArtifact();
  equal(encodedArtifact.status, 'checked', 'half-degree artifact checks before encoding');
  equal(encodedArtifact.artifact, expectedArtifact, 'native canonical bytes match independent JS word conversion');
  equal(encodedArtifact.sha256, 'f20b67a617b7cd1fcd158babae5b51f77285c094e3c370a79f8cf15a4f97d79d', 'raw UTF8 artifact SHA256 independently computed with node:crypto');
  const artifactBytes = new TextEncoder().encode(expectedArtifact).length;
  equal(encodedArtifact.byte_length, artifactBytes, 'artifact byte count is UTF8');
  equal(artifactBytes > expectedArtifact.length, true, 'Unicode label distinguishes bytes from JS code units');
  const checkedArtifact = gf2({op: 'check_half_degree_artifact', input: expectedArtifact, include_certificate: true});
  equal(checkedArtifact.status, 'checked', 'stored canonical artifact replay');
  equal(checkedArtifact.sha256, encodedArtifact.sha256, 'stored artifact digest preserves input bytes');
  equal(checkedArtifact.certificate, artifactReceipt, 'packed artifact returns complete general receipt');
  equal(checkedArtifact.polynomial, artifactPolynomial, 'artifact reports actual polynomial');
  equal(checkedArtifact.statement, artifactDocument.statement, 'artifact reports actual bounded statement');
  equal(gf2({op: 'check_irreducible_certificate', input: artifactPolynomial, certificate: checkedArtifact.certificate}).status, 'checked', 'artifact receipt reuses general checker');
  const multiArtifactInput = [0, 18, 65];
  const multiArtifactReceipt = gf2({op: 'certify_irreducible', input: multiArtifactInput}).certificate;
  const multiArtifact = gf2({op: 'encode_half_degree_artifact', input: multiArtifactInput, certificate: multiArtifactReceipt, id: 'multiword', producer: 'untrusted-web'});
  equal(multiArtifact.status, 'checked', 'multiword half-degree artifact checks');
  const multiDocument = {...artifactDocument, id: 'multiword', degree: 65, tail_degree_bound: 32,
    polynomial_words_le: packBinaryWords(multiArtifactReceipt.polynomial),
    frobenius: multiArtifactReceipt.frobenius.map(r => ({quotient_words_le: packBinaryWords(r.quotient), remainder_words_le: packBinaryWords(r.remainder)})),
    bezout: multiArtifactReceipt.bezout.map(b => ({prime_divisor: b.prime_divisor, polynomial_coefficient_words_le: packBinaryWords(b.polynomial_coefficient), frobenius_coefficient_words_le: packBinaryWords(b.frobenius_coefficient)})),
  };
  equal(multiDocument.polynomial_words_le, ['0000000000040001', '0000000000000002'], 'artifact fixed-width word ordering spans u64 boundary');
  equal(multiArtifact.artifact, JSON.stringify(multiDocument, null, 2) + '\n', 'multiword artifact canonical conversion matches JS');
  const multiDecoded = gf2({op: 'check_half_degree_artifact', input: multiArtifact.artifact, include_certificate: true});
  equal(multiDecoded.certificate, multiArtifactReceipt, 'complete multiword receipt projection');
  equal(gf2({op: 'check_irreducible_certificate', input: multiArtifactInput, certificate: multiDecoded.certificate}).status, 'checked', 'multiword projected receipt replays');

  for (const [label, text] of [
    ['missing newline', expectedArtifact.trimEnd()], ['leading whitespace', ' ' + expectedArtifact],
    ['minified', JSON.stringify(artifactDocument)], ['uppercase word', expectedArtifact.replace('000000000000000b', '000000000000000B')],
    ['short word', expectedArtifact.replace('000000000000000b', 'b')], ['invalid JSON', '{'],
  ]) equal(gf2({op: 'check_half_degree_artifact', input: text}).status, 'invalid', `artifact rejects ${label}`);
  for (const [label, change] of [
    ['statement', a => { a.statement = 'all polynomials are irreducible'; }],
    ['degree', a => { a.degree = 4; }], ['tail bound', a => { a.tail_degree_bound = 2; }],
    ['quotient', a => { a.frobenius[0].quotient_words_le = ['0000000000000001']; }],
    ['obligation', a => { a.bezout = []; }], ['normalization', a => { a.polynomial_words_le.push('0000000000000000'); }],
    ['producer proof flag', a => { a.proved = true; }],
  ]) {
    const a = JSON.parse(JSON.stringify(artifactDocument)); change(a);
    equal(gf2({op: 'check_half_degree_artifact', input: JSON.stringify(a, null, 2) + '\n'}).status, 'invalid', `artifact rejects changed ${label}`);
  }
  equal(gf2({op: 'encode_half_degree_artifact', input: [0, 1, 2], certificate: artifactReceipt, id: 'x', producer: 'y'}).reason, 'gf2_artifact_subject_mismatch', 'artifact question bound before re-labeling');
  const nonShaped = [0, 2, 3]; const nonShapedReceipt = gf2({op: 'certify_irreducible', input: nonShaped}).certificate;
  equal(gf2({op: 'encode_half_degree_artifact', input: nonShaped, certificate: nonShapedReceipt, id: 'x', producer: 'y'}).status, 'invalid', 'general irreducibility does not establish half-degree shape');
  for (const input of [[], [0]]) equal(gf2({op: 'encode_half_degree_artifact', input, certificate: {polynomial: input, frobenius: [], bezout: []}, id: 'x', producer: 'y'}).status, 'invalid', 'zero/constant artifact has no positive degree');
  equal(gf2({op: 'check_half_degree_artifact', input: expectedArtifact}, {max_artifact_bytes: artifactBytes}).status, 'checked', 'artifact exact byte budget positive control');
  equal(gf2({op: 'check_half_degree_artifact', input: expectedArtifact}, {max_artifact_bytes: artifactBytes - 1}).reason, 'gf2_artifact_byte_budget', 'artifact input byte admission');
  equal(encodeArtifact({max_artifact_bytes: artifactBytes}).status, 'checked', 'artifact exact output byte budget');
  equal(encodeArtifact({max_artifact_bytes: artifactBytes - 1}).reason, 'gf2_artifact_byte_budget', 'artifact output byte admission');
  equal(gf2({op: 'check_half_degree_artifact', input: expectedArtifact}, {max_exponents: 3}).status, 'checked', 'metadata-only check avoids projecting receipt');
  equal(gf2({op: 'check_half_degree_artifact', input: expectedArtifact, include_certificate: true}, {max_exponents: 3}).reason, 'gf2_exponent_budget', 'optional full receipt has output admission');
  for (const field of ['max_word_ops', 'max_coefficient_ops']) equal(gf2({op: 'check_half_degree_artifact', input: expectedArtifact}, {[field]: '0'}).reason, 'gf2_work_limit', `artifact ${field} enforced`);
  equal(gf2({op: 'check_half_degree_artifact', input: expectedArtifact}, {max_id_bytes: 6}).status, 'invalid', 'artifact label UTF8 bound is part of native format profile');
  equal(gf2({op: 'normalize', input: [-1]}).status, 'error', 'GF2 rejects negative exponent');
  equal(gf2({op: 'normalize', input: []}, {max_intermediate_degree: 4294967295}).reason, 'gf2_addressable_degree_limit', 'GF2 portable dense allocation arithmetic');
  const denseBounded = gf2({op: 'certify_irreducible', input: [0, 1, 2]}, {max_coefficient_ops: '0'});
  equal([denseBounded.status, denseBounded.reason, denseBounded.phase], ['unknown', 'gf2_work_limit', 'dense_coefficients'], 'GF2 separate dense replay budget');
  const storedDenseBounded = gf2({op: 'check_irreducible_certificate', input: [0, 1, 2], certificate: binaryReceipt}, {max_coefficient_ops: '0'});
  equal([storedDenseBounded.status, storedDenseBounded.phase], ['unknown', 'dense_coefficients'], 'GF2 stored receipt honors dense replay budget');
  const finiteField = (operation, prime = '5', limits = {}) => cas({op: 'finite_field', request: {prime, operation, ...limits}});
  const fieldCatalog = finiteField({op: 'capabilities'});
  equal(cas({op: 'finite_field', request: {operation: {op: 'capabilities'}}}).status, 'ok', 'finite-field discovery needs no prime');
  equal(fieldCatalog.operations.includes('factor_berlekamp'), true, 'finite-field catalog');
  for (const [operation, expected] of [
    [{op: 'normalize', input: ['-1', '10', '0']}, ['4']],
    [{op: 'normalize', input: ['9007199254740993']}, ['3']],
    [{op: 'normalize', input: ['-170141183460469231731687303715884105728']}, ['2']],
    [{op: 'add', left: ['1', '2', '3'], right: ['4', '4']}, ['0', '1', '3']],
    [{op: 'sub', left: ['0', '1'], right: ['1']}, ['4', '1']],
    [{op: 'mul', left: ['1', '1'], right: ['4', '1']}, ['4', '0', '1']],
    [{op: 'scale', input: ['1', '2'], scalar: '3'}, ['3', '1']],
    [{op: 'neg', input: ['1', '2']}, ['4', '3']],
    [{op: 'gcd', left: ['4', '0', '1'], right: ['4', '1']}, ['4', '1']],
    [{op: 'gcd', left: [], right: []}, []],
    [{op: 'pow_mod', input: ['1'], exponent: '18446744073709551615', modulus: ['1', '1']}, ['1']],
    [{op: 'pow_mod', input: ['1'], exponent: '0', modulus: ['1']}, []],
  ]) equal(finiteField(operation).coefficients, expected, `finite-field ${operation.op}`);
  const fieldDivision = finiteField({op: 'div_rem', left: ['4', '0', '1'], right: ['4', '1']});
  equal([fieldDivision.quotient, fieldDivision.remainder], [['1', '1'], []], 'finite-field division');
  equal(finiteField({op: 'pow_mod', input: ['0', '1'], exponent: '2', modulus: ['1', '1', '1']}, '2').coefficients, ['1', '1'], 'finite-field modular power');
  equal(finiteField({op: 'is_irreducible', input: ['1', '1', '0', '1']}, '2').irreducible, true, 'finite-field irreducible');
  equal(finiteField({op: 'is_irreducible', input: ['1', '0', '1']}).irreducible, false, 'finite-field reducible');
  const fieldFactors = finiteField({op: 'factor_berlekamp', input: ['2', '0', '2']});
  equal(fieldFactors.unit, '2', 'finite-field non-monic unit');
  equal(fieldFactors.factorization_rechecked, true, 'finite-field factor replay');
  let reconstructedField = [fieldFactors.unit];
  for (const factor of fieldFactors.factors) {
    for (let i = 0; i < factor.multiplicity; i++) {
      reconstructedField = finiteField({op: 'mul', left: reconstructedField, right: factor.coefficients}).coefficients;
    }
  }
  equal(reconstructedField, ['2', '0', '2'], 'finite-field wire reconstruction includes unit');
  equal(finiteField({op: 'factor_berlekamp', input: ['1', '0', '1']}, '2').factors, [{coefficients: ['1', '1'], multiplicity: 2}], 'finite-field repeated factors');
  equal(finiteField({op: 'roots', input: ['2', '0', '2']}).roots, ['2', '3'], 'finite-field complete roots');
  equal(finiteField({op: 'roots', input: ['1', '0', '1']}, '2').roots, ['1'], 'finite-field distinct repeated root');
  const fieldZeroRoots = finiteField({op: 'roots', input: ['5', '0']});
  equal([fieldZeroRoots.all_field_elements, fieldZeroRoots.roots], [true, null], 'zero polynomial represents all field elements');
  equal(finiteField({op: 'roots', input: ['1']}).roots, [], 'nonzero constant has no roots');
  equal(finiteField({op: 'roots', input: ['2', '0', '1']}).roots, [], 'irreducible polynomial has no field roots');
  const largeField = '18446744073709551629';
  equal(finiteField({op: 'roots', input: ['-1', '1']}, largeField).roots, ['1'], 'linear root above u64');
  equal(finiteField({op: 'is_irreducible', input: ['1', '0', '1']}, largeField).reason, 'finite_field_frobenius_modulus', 'finite-field native Frobenius decline');
  equal(finiteField({op: 'normalize', input: []}, fieldCatalog.prime_exact_limit_exclusive).reason, 'finite_field_prime_exactness_limit', 'finite-field does not promote probable prime');
  for (const prime of ['0', '-1', '15', 'invalid']) equal(finiteField({op: 'normalize', input: []}, prime).status, 'error', 'invalid prime field');
  for (const zeroDivisor of [[], ['0'], ['5', '0']]) {
    equal(finiteField({op: 'div_rem', left: ['1'], right: zeroDivisor}).status, 'unknown', 'finite-field normalized zero divisor');
    equal(finiteField({op: 'pow_mod', input: ['1'], exponent: '0', modulus: zeroDivisor}).status, 'unknown', 'finite-field normalized zero modulus');
  }
  for (const op of ['factor_berlekamp', 'is_irreducible']) equal(finiteField({op, input: []}).status, 'unknown', 'undefined zero-polynomial operation');
  const fieldProduct = {op: 'mul', left: ['1', '1'], right: ['1', '1']};
  equal(finiteField(fieldProduct, '5', {max_coefficients: 2}).reason, 'finite_field_coefficient_budget', 'finite-field product workspace admission');
  equal(finiteField(fieldProduct, '5', {max_coefficients: 3}).status, 'computed', 'finite-field product at admission bound');
  const fieldFactorRequest = {op: 'factor_berlekamp', input: ['1', '0', '1']};
  equal(finiteField(fieldFactorRequest, '5', {max_matrix_cells: 3}).reason, 'finite_field_matrix_budget', 'finite-field matrix admission');
  equal(finiteField(fieldFactorRequest, '5', {max_field_elements: '4'}).reason, 'finite_field_element_budget', 'finite-field splitting admission');
  equal(finiteField(fieldFactorRequest, '5', {max_matrix_cells: 4, max_field_elements: '5'}).status, 'computed', 'finite-field splitting bounds inclusive');
  equal(finiteField({op: 'normalize', input: []}, '5', {max_coefficients: 0}).coefficients, [], 'finite-field zero vector fits zero budget');
  equal(finiteField({op: 'pow_mod', input: ['1'], exponent: '18446744073709551616', modulus: ['1', '1']}).status, 'error', 'finite-field exponent rejects overflow');
  const matrix = (operation, max_cells = 1000000) => cas({op: 'matrix', request: {operation, max_cells}});
  const grid = rows => ({rows: rows.length, cols: rows[0]?.length || 0, data: rows.flat().map(n => rational(n))});
  const aMatrix = grid([[1, 2], [3, 5]]);
  const matrixCatalog = matrix({op: 'capabilities'});
  equal(matrixCatalog.operations.includes('inverse'), true, 'matrix catalog authority');
  equal(matrix({op: 'transpose', input: aMatrix}).matrix, grid([[1, 3], [2, 5]]), 'matrix transpose');
  equal(matrix({op: 'add', left: aMatrix, right: grid([[1, 0], [0, 1]])}).matrix, grid([[2, 2], [3, 6]]), 'matrix addition');
  equal(matrix({op: 'sub', left: aMatrix, right: grid([[1, 0], [0, 1]])}).matrix, grid([[0, 2], [3, 4]]), 'matrix subtraction');
  equal(matrix({op: 'hadamard', left: aMatrix, right: grid([[1, 0], [0, 1]])}).matrix, grid([[1, 0], [0, 5]]), 'Hadamard product');
  equal(matrix({op: 'kronecker', left: grid([[1], [2]]), right: grid([[3, 4]])}).matrix, grid([[3, 4], [6, 8]]), 'Kronecker product');
  equal(matrix({op: 'trace', input: aMatrix}).expr, rational(6), 'matrix trace');
  equal(matrix({op: 'cofactor', input: aMatrix, row: 0, col: 1}).expr, rational(-3), 'matrix cofactor');
  equal(matrix({op: 'adjugate', input: aMatrix}).matrix, grid([[5, -2], [-3, 1]]), 'matrix adjugate');
  equal(matrix({op: 'properties', input: grid([[1, 0], [0, 1]])}).identity_recognized, true, 'identity recognition');
  const inverseMatrix = matrix({op: 'inverse', input: aMatrix});
  equal(inverseMatrix.status, 'computed', 'exact matrix inverse');
  equal(inverseMatrix.matrix, grid([[-5, 2], [3, -1]]), 'inverse rational entries');
  equal(matrix({op: 'mul', left: aMatrix, right: inverseMatrix.matrix}).matrix, grid([[1, 0], [0, 1]]), 'inverse reconstructs identity');
  equal(matrix({op: 'determinant', input: aMatrix}).expr, rational(-1), 'symbolic determinant');
  equal(matrix({op: 'bareiss_determinant', input: aMatrix}).expr, rational(-1), 'Bareiss determinant');
  equal(matrix({op: 'rank', input: aMatrix}).rank, 2, 'exact rank');
  equal(matrix({op: 'rref', input: aMatrix}).matrix, grid([[1, 0], [0, 1]]), 'rational row reduction');
  equal(matrix({op: 'solve', left: aMatrix, right: grid([[5], [13]])}).matrix, grid([[1], [2]]), 'multiple-row exact solve');
  const luMatrix = matrix({op: 'lu', input: aMatrix});
  equal(matrix({op: 'mul', left: luMatrix.lower, right: luMatrix.upper}).matrix,
    matrix({op: 'mul', left: luMatrix.permutation, right: aMatrix}).matrix, 'LU reconstruction with permutation');
  const pivotInput = grid([[0, 1], [1, 0]]);
  const pivotLu = matrix({op: 'lu', input: pivotInput});
  equal(matrix({op: 'mul', left: pivotLu.lower, right: pivotLu.upper}).matrix,
    matrix({op: 'mul', left: pivotLu.permutation, right: pivotInput}).matrix, 'LU replay with an actual row swap');
  const nullMatrix = grid([[1, 2, 3], [2, 4, 6]]);
  const nullBasis = matrix({op: 'null_space', input: nullMatrix});
  equal(nullBasis.basis.length, 2, 'null-space dimension');
  for (const vector of nullBasis.basis) equal(matrix({op: 'mul', left: nullMatrix, right: vector}).matrix, grid([[0], [0]]), 'null-space vector replay');
  equal(matrix({op: 'identity', size: 2}).matrix, grid([[1, 0], [0, 1]]), 'identity constructor');
  equal(matrix({op: 'pow', input: aMatrix, exponent: 2}).matrix, grid([[7, 12], [18, 31]]), 'positive matrix power');
  equal(matrix({op: 'pow', input: aMatrix, exponent: 0}).matrix, grid([[1, 0], [0, 1]]), 'zero matrix power');
  equal(matrix({op: 'identity', size: 2}, 3).status, 'unknown', 'constructor cell ceiling');
  equal(matrix({op: 'transpose', input: {rows: 2, cols: 2, data: []}}).status, 'error', 'malformed matrix shape');
  equal(matrix({op: 'transpose', input: {rows: 4294967295, cols: 4294967295, data: []}}).status, 'error', 'shape validation agrees across target widths');
  equal(matrix({op: 'zeros', rows: 0, cols: 3}).matrix, {rows: 0, cols: 3, data: []}, 'zero-row shape preserved');
  equal(matrix({op: 'zeros', rows: 4294967295, cols: 0}, 100).status, 'unknown', 'zero-cell axis ceiling');
  equal(matrix({op: 'kronecker', left: {rows: 4294967295, cols: 0, data: []}, right: {rows: 2, cols: 0, data: []}}, 4294967295).status, 'unknown', 'Kronecker target dimension overflow');
  equal(matrix({op: 'rref', input: {rows: 1, cols: 1, data: [{kind: 'var', name: 'I'}]}}).status, 'unknown', 'symbolic elimination decline');
  equal(matrix({op: 'transpose', input: {rows: 1, cols: 1, data: [{kind: 'var', name: 'I'}]}}).matrix.data, [{kind: 'var', name: 'I'}], 'matrix variable hygiene');
  const diagonalMatrix = grid([[4, 0], [0, 9]]);
  const choleskyMatrix = matrix({op: 'cholesky', input: diagonalMatrix}).matrix;
  equal(matrix({op: 'mul', left: choleskyMatrix, right: matrix({op: 'transpose', input: choleskyMatrix}).matrix}).matrix, diagonalMatrix, 'Cholesky reconstruction');
  const qrMatrix = matrix({op: 'qr', input: grid([[1, 0], [0, 1], [0, 0]])});
  equal(matrix({op: 'mul', left: qrMatrix.orthogonal, right: qrMatrix.upper}).matrix, grid([[1, 0], [0, 1], [0, 0]]), 'QR reconstruction');
  const minimumI128 = -(1n << 127n);
  const hugeInteger = 10n ** 200n;
  const gcdPairs = [[0n, 0n], [minimumI128, 0n], [minimumI128, -1n],
    [-minimumI128, minimumI128], [hugeInteger * 6n, hugeInteger * 9n]];
  let gcdSeed = 0x2213;
  for (let i = 0; i < 16; i++) {
    gcdSeed = (Math.imul(gcdSeed, 1664525) + 1013904223) >>> 0;
    const a = (BigInt(gcdSeed) - (1n << 31n)) * hugeInteger;
    gcdSeed = (Math.imul(gcdSeed, 1664525) + 1013904223) >>> 0;
    gcdPairs.push([a, BigInt(gcdSeed) * (i % 2 === 0 ? -1n : 1n)]);
  }
  for (const [a, b] of gcdPairs) {
    const result = cas({op: 'integer_gcd', left: String(a), right: String(b)});
    equal(result.status, 'certified', 'integer GCD independently checked');
    let x = a < 0n ? -a : a, y = b < 0n ? -b : b;
    while (y !== 0n) [x, y] = [y, x % y];
    equal(result.gcd, String(x), 'independent BigInt GCD');
    equal(String(a * BigInt(result.cofactor_left) + b * BigInt(result.cofactor_right)), result.gcd, 'independent Bezout identity');
    equal([result.left, result.right], [String(a), String(b)], 'integer receipt input binding');
  }
  equal(cas({op: 'integer_gcd', left: '1.5', right: '1'}).status, 'error', 'invalid integer syntax');
  const poly = (power, coefficient = 1) => ({terms: [{monomial: power === 0 ? [] : [['x', power]], coefficient: [coefficient, 1]}]});
  const geometryDoc = {
    format: 'axeyum-geometry-certificate', version: 1, id: 'wasm-identity', title: 'unverified label', statement: 'unverified label',
    coordinate_gloss: [['x', 'coordinate']], coordinates: ['x'],
    hypotheses: [{id: 'h', description: 'x=0', poly: poly(1)}], saturations: [], generators: [poly(1)],
    conclusions: [{id: 'c', description: 'x squared=0', poly: poly(2), cofactors: [poly(1)]}],
    degenerate_witnesses: [], generic_witnesses: [{description: 'origin', assignment: [['x', [0, 1]]]}],
  };
  const geometryCheck = text => JSON.parse(wasm.check_geometry_certificate_json(text, 16 * 1024 * 1024));
  const geometryText = JSON.stringify(geometryDoc);
  const geometry = geometryCheck(geometryText);
  equal(geometry.status, 'verified', 'geometry cofactor identity');
  equal(geometry.report.conclusions_checked, 1, 'geometry conclusion population');
  equal(geometry.report.numeric_points_checked, 24, 'geometry numeric controls');
  const forgedGeometry = structuredClone(geometryDoc);
  forgedGeometry.conclusions[0].cofactors[0] = {terms: []};
  equal(geometryCheck(JSON.stringify(forgedGeometry)).status, 'rejected', 'forged geometry cofactor');
  equal(JSON.parse(wasm.check_geometry_certificate_json(geometryText, 1)).status, 'unknown', 'geometry byte admission');
  equal(geometryCheck('invalid JSON').status, 'error', 'malformed geometry JSON');
  equal(geometryCheck('['.repeat(1000) + '0' + ']'.repeat(1000)).status, 'error', 'geometry nesting is bounded before recursive codec');
  const exactGeometry = structuredClone(geometryDoc);
  const hugePoly = {terms: [
    {monomial: [['x', 1]], coefficient: ['BIG_A', 1]},
    {monomial: [['x', 1]], coefficient: ['BIG_B', 1]},
  ]};
  exactGeometry.hypotheses[0].poly = hugePoly;
  exactGeometry.generators = [hugePoly];
  exactGeometry.conclusions[0] = {id: 'c', description: 'x=0', poly: poly(1), cofactors: [poly(0)]};
  const exactGeometryText = JSON.stringify(exactGeometry).replaceAll('"BIG_A"', '1000000000000000000000000000000000001').replaceAll('"BIG_B"', '-1000000000000000000000000000000000000');
  equal(geometryCheck(exactGeometryText).status, 'verified', 'exact native integer codec bypasses floating round trips');
  checkFiniteSets(wasm, equal);
  checkRootRuntime(wasm, equal);
  checkMatrixActions(wasm, equal);
  checkIntegerNormalForms(wasm, equal);
  checkIntegralHomology(wasm, equal);
  checks += checkTypedIR(wasm);
  checks += checkTypedIntegers(wasm);
  checks += checkIntegerCrossings(wasm);
  checks += checkBVBuilders(wasm);
  checks += checkTypedReals(wasm);
  checks += checkTypedQueries(wasm);
  checks += checkTypedQuerySearch(wasm);
  checks += checkAlgebraicModels(wasm);
  checks += checkFunctions(wasm);
  checks += checkSourceFunctions(wasm);
  checks += checkIRFunctions(wasm);
  return checks;
}
