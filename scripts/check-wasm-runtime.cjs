/* Execute against wasm-bindgen --target nodejs output, never a host mock. */
const assert = require('node:assert/strict');
const path = require('node:path');
if (!process.argv[2]) throw new Error('usage: node scripts/check-wasm-runtime.cjs <node-module.js>');
const wasm = require(path.resolve(process.argv[2]));
let checks = 0;
function solve(script, expected) {
  const result = JSON.parse(wasm.solve_smtlib_json(script, 2000));
  assert.equal(result.status, expected, JSON.stringify(result));
  checks++;
}
for (const [logic, declaration, predicate] of [
  ['QF_BV', '(declare-const x (_ BitVec 8))', '(= x #x2a)'],
  ['QF_LIA', '(declare-const x Int)', '(= x 42)'],
  ['QF_LRA', '(declare-const x Real)', '(= x (/ 1 2))'],
  ['QF_UF', '(declare-sort U 0) (declare-const x U)', '(= x x)'],
]) {
  solve(`(set-logic ${logic}) ${declaration} (assert ${predicate}) (check-sat)`, 'sat');
  solve(`(set-logic ${logic}) ${declaration} (assert ${predicate}) (assert (not ${predicate})) (check-sat)`, 'unsat');
}
solve('(assert', 'error');
const session = JSON.parse(wasm.solve_smtlib_session_json(`
  (declare-const x Int) (assert (= x 42)) (check-sat) (get-value (x))
  (push 1) (assert (= x 43)) (check-sat) (pop 1) (check-sat) (get-model)
  (echo "done")`, 2000));
assert.equal(session.status, 'ok', JSON.stringify(session));
const r = session.responses;
assert.deepEqual(r.filter(x => x.kind === 'check-sat').map(x => x.status), ['sat', 'unsat', 'sat']);
assert.deepEqual(r.find(x => x.kind === 'values').values, [['x', '42']]);
assert.ok(r.find(x => x.kind === 'model').text.includes('define-fun'));
checks++;
const proof = JSON.parse(wasm.solve_smtlib_session_json(`
  (set-logic QF_LIA) (set-option :produce-proofs true)
  (declare-const x Int) (assert (> x 5)) (assert (< x 3))
  (check-sat) (get-proof)`, 2000));
assert.equal(proof.responses[0].status, 'unsat', JSON.stringify(proof));
assert.equal(proof.responses[1].kind, 'proof', JSON.stringify(proof));
assert.ok(proof.responses[1].text.includes('(cl)'));
checks++;
console.log(`WASM runtime: ${checks} checks passed`);
