/* Existing SMT-LIB array routes must replay finite-domain equalities faithfully. */
export function checkGroundArrays(wasm) {
  let checks=0;
  const sort='(Array (_ BitVec 1) (_ BitVec 8))';
  const zero=`((as const ${sort}) #x00)`,one=`((as const ${sort}) #x01)`;
  const partial=`(store ${zero} #b0 #x01)`,complete=`(store ${partial} #b1 #x01)`;
  for(const [left,equal] of [[complete,true],[partial,false]])for(const negative of [false,true]) {
    const equality=`(= ${left} ${one})`,assertion=negative?`(not ${equality})`:equality;
    const result=JSON.parse(wasm.solve_smtlib_json(`(set-logic QF_ABV)(assert ${assertion})(check-sat)`,3000));
    checks++;
    if(result.status!==(equal!==negative?'sat':'unsat'))throw new Error(`finite-array replay: ${JSON.stringify(result)}`);
  }
  if(checks!==4)throw new Error('finite-array runtime population changed');
  return checks;
}
