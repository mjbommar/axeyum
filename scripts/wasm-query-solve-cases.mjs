/* Ordinary scalar search with independently expected models and original replay. */
const policies = [{kind:'full'},{kind:'support',targets:[4,5]},{kind:'exact',targets:[4,5]}];
const widths = [1,7,128,129,257];
const integers = [-7n,-1n,0n,1n,7n];
const rationals = [['-1','3'],['0','1'],['1','3'],['7','1']];
const boundaries = [
  [{timeout_ms:0},'error'],[{timeout_ms:60001},'error'],[{conflicts:1000001},'error'],
  [{native_nodes:16385},'error'],[{cnf_variables:262145},'error'],[{cnf_clauses:1000001},'error'],
  [{unexpected:true},'error'],[{native_nodes:0},'unknown'],
];
export const expectedQuerySolveChecks = 4 + 4*policies.length*10 + widths.length*3*6 + integers.length*6 + rationals.length*6 + 16 + 6 + boundaries.length + 2;
export function checkTypedQuerySearch(wasm) {
  let checks=0;
  const canonical=value=>Array.isArray(value)?value.map(canonical):value!==null&&typeof value==='object'?Object.fromEntries(Object.keys(value).sort().map(key=>[key,canonical(value[key])])):value;
  const equal=(actual,expected,label)=>{if(JSON.stringify(canonical(actual))!==JSON.stringify(canonical(expected)))throw new Error(`${label}: expected ${JSON.stringify(expected)}, got ${JSON.stringify(actual)}`);checks++;};
  const call=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const caps=call({op:'capabilities'});
  equal(caps.methods.includes('solve'),true,'search advertised');
  equal(caps.search_limits.native_nodes_max,16384,'native construction ceiling');
  equal(caps.search_limits.projected_value_bits_max,4096,'model precision ceiling');
  equal(caps.search_semantics.includes('SAT requires admitted original model replay'),true,'search assurance explicit');
  for(const p of [false,true])for(const q of [false,true])for(const plan of policies) {
    const source={nodes:[{op:'bool_variable',name:'p'},{op:'bool_variable',name:'q'},{op:'bool',value:p},{op:'bool',value:q},{op:'binary',kind:'eq',lhs:0,rhs:2},{op:'binary',kind:'eq',lhs:1,rhs:3}],scopes:[{parent:0,label:'origin'}],assertions:[{node:4,scope:1,label:'p'}],assumptions:[{node:5,label:'q'}]};
    const result=call({op:'solve',source,plan});
    equal(result.status,'sat','Boolean native search');
    equal(result.model?.bindings.map(b=>[b.node,b.value.value]),[[0,p],[1,q]],'independent Boolean model');
    equal(result.model_replay?.status,'verified','original replay');
    equal(result.original_terms_checked,2,'all originals checked');
    equal(result.plan.planned_terms.map(t=>t.role),['assertion','assumption'],'roles preserved');
    equal(result.plan.planned_terms[0].scope,1,'scope preserved');
    equal(result.kernel_admitted,false,'no theorem admission');
    equal(result.proof_exported,false,'no exported proof claim');
    equal(result.source_sha256,result.model_replay.source_sha256,'projection source association');
    equal(call({op:'replay',source,plan,bindings:result.model.bindings.map(({node,value})=>({node,value})),real_div_zero:result.model.real_div_zero,expected_source_sha256:result.source_sha256}).status,'verified','wire model independently replayable');
  }
  const scalar=(symbol,constant,expected)=>{
    const source={nodes:[symbol,constant,{op:'binary',kind:'eq',lhs:0,rhs:1}],assertions:[{node:2,label:'value'}]};
    const result=call({op:'solve',source});
    equal(result.status,'sat','scalar native search');
    equal(result.model?.bindings[0]?.node,0,'source variable index');
    equal(result.model?.bindings[0]?.value,expected,'exact scalar projection');
    equal(result.original_terms_checked,1,'scalar original checked');
    equal(result.model_replay?.status,'verified','scalar original replay');
    equal(result.kernel_admitted,false,'scalar native assurance');
  };
  for(const width of widths)for(const x of [0n,1n,1n<<BigInt(width-1)]) {
    const bits=x.toString(2).padStart(width,'0');
    scalar({op:'bit_vector_variable',name:'x',width},{op:'bit_vector',bits},{kind:'bit_vector',bits});
  }
  for(const x of integers)scalar({op:'integer_variable',name:'x'},{op:'integer',value:String(x)},{kind:'integer',value:String(x)});
  for(const [numerator,denominator] of rationals)scalar({op:'real_variable',name:'r'},{op:'real',numerator,denominator},{kind:'real',numerator,denominator});
  const divisionSource={nodes:[{op:'real',numerator:'1',denominator:'2'},{op:'real',numerator:'0',denominator:'1'},{op:'binary',kind:'real_div',lhs:0,rhs:1},{op:'real',numerator:'7',denominator:'1'},{op:'binary',kind:'eq',lhs:2,rhs:3}],assertions:[{node:4}]};
  const division=call({op:'solve',source:divisionSource});
  equal(division.status,'sat','native real division interpretation search');
  equal(division.model_replay?.status,'verified','native division interpretation replay');
  equal(division.model?.real_div_zero.some(v=>v.numerator.numerator==='1'&&v.numerator.denominator==='2'&&v.quotient.numerator==='7'&&v.quotient.denominator==='1'),true,'native interpretation preserved');
  equal(division.original_terms_checked,1,'division original checked');
  equal(division.proof_exported,false,'division native assurance');
  equal(call({op:'replay',source:divisionSource,real_div_zero:division.model.real_div_zero,expected_source_sha256:division.source_sha256}).status,'verified','division interpretation wire replay');
  const inconsistent={nodes:[{op:'bool_variable',name:'p'},{op:'unary',kind:'not',arg:0}],assertions:[{node:0}],assumptions:[{node:1}]};
  const unsat=call({op:'solve',source:inconsistent});
  equal(unsat.status,'unsat','original contradiction');equal(unsat.submitted_terms,2,'both contradictory conjuncts submitted');equal(unsat.proof_exported,false,'native verdict is not proof export');equal(unsat.model,undefined,'unsat publishes no model');
  const falseSource={nodes:[{op:'bool',value:false},{op:'bool',value:true}],assertions:[{node:0}]};
  const full=call({op:'solve',source:falseSource,plan:{kind:'exact',targets:[]}});
  equal(full.status,'unsat','empty targets preserve native full-plan policy');equal(full.plan.is_sliced,false,'empty targets do not slice');
  const sliced=call({op:'solve',source:falseSource,plan:{kind:'exact',targets:[1]}});
  equal(sliced.plan.planned_terms.length,0,'a nonempty unmatched target genuinely submits no conjuncts');equal(sliced.plan.dropped_terms[0].node,0,'original false term is explicitly dropped');
  equal(sliced.status,'unknown','subset candidate cannot prove original SAT');equal(sliced.reason,'projected_original_model_not_verified','original model rejection explicit');equal(sliced.model_replay?.status,'rejected','full original replay rejected');equal(sliced.model,undefined,'rejected candidate model withheld');
  const alias={nodes:[{op:'bool_variable',name:'p'},{op:'bool_variable',name:'p'}],assertions:[{node:0},{node:1}]};
  const aliased=call({op:'solve',source:alias});
  equal(aliased.status,'sat','alias search');equal(aliased.model?.bindings.length,1,'aliases share native identity');equal(aliased.model?.bindings[0]?.node,0,'first source variable owns projection');equal(aliased.original_terms_checked,2,'both alias originals replayed');
  const source={nodes:[{op:'bool',value:true}],assertions:[{node:0}]};
  for(const [limits,status] of boundaries)equal(call({op:'solve',source,limits}).status,status,'bounded search admission');
  const planned=call({op:'plan',source});
  equal(call({op:'solve',source,expected_source_sha256:planned.source_sha256}).status,'sat','expected source accepted');
  equal(call({op:'solve',source,expected_source_sha256:'bad'}).status,'error','changed source rejected before search');
  if(checks!==expectedQuerySolveChecks)throw new Error(`query search population: ${checks} != ${expectedQuerySolveChecks}`);
  return checks;
}
