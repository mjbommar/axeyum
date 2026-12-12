/* Finite genuine algebraic models, exact original-query replay and source binding. */
const roots = [[2,1,2],[3,1,2],[5,2,3],[6,2,3],[7,2,3],[10,3,4]];
const policies = [{kind:'full'},{kind:'support',targets:[0]},{kind:'exact',targets:[3]}];
const fraction = value => ({numerator:String(value),denominator:'1'});
export const expectedAlgebraicModelChecks = 3 + roots.length*(2 + policies.length*(8+10) + 2);
export function checkAlgebraicModels(wasm) {
  let checks=0;
  const canonical=value=>Array.isArray(value)?value.map(canonical):value!==null&&typeof value==='object'?Object.fromEntries(Object.keys(value).sort().map(key=>[key,canonical(value[key])])):value;
  const equal=(actual,expected,label)=>{checks++;if(JSON.stringify(canonical(actual))!==JSON.stringify(canonical(expected)))throw new Error(`${label}: expected ${JSON.stringify(expected)}, got ${JSON.stringify(actual)}`);};
  const call=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const caps=call({op:'capabilities'});
  equal(caps.binding_kinds.slice().sort(),['algebraic_real','array','bit_vector','bool','integer','real','sequence','string'],'complete advertised binding kinds');
  equal(caps.algebraic_semantics.includes('independent unique-root'),true,'independent algebraic isolation advertised');
  equal(caps.evaluation_limits.work,'100000000','cumulative native work ceiling');
  for(const [n,lower,upper] of roots) {
    const source={nodes:[{op:'real_variable',name:'x'},{op:'binary',kind:'real_mul',lhs:0,rhs:0},{op:'real',...fraction(n)},{op:'binary',kind:'eq',lhs:1,rhs:2}],assertions:[{node:3,label:'square'}]};
    const value={kind:'algebraic_real',polynomial:[String(-n),'0','1'],lower:fraction(lower),upper:fraction(upper)};
    const reference=call({op:'plan',source});
    equal(reference.status,'ok','algebraic source planning');
    equal(reference.source_sha256.length,64,'algebraic source digest');
    for(const plan of policies) {
      const manual=call({op:'replay',source,plan,bindings:[{node:0,value}],expected_source_sha256:reference.source_sha256});
      equal(manual.status,'verified','genuine positive square root satisfies original query');
      equal(manual.original_terms_checked,1,'algebraic original term checked');
      equal(manual.kernel_admitted,false,'computed algebraic replay is not theorem admission');
      equal(manual.deferred_algebraic_nodes>0,true,'algebraic arithmetic uses native admission');
      equal(BigInt(manual.evaluation_admission.work)>0n,true,'root replay consumes work');
      equal(BigInt(manual.evaluation_admission.nominal_bytes)>0n,true,'root replay consumes nominal storage');
      equal(manual.source_sha256,reference.source_sha256,'manual root bound to original source');
      equal(manual.assurance,'native_original_query_assignment_replay','exact native replay assurance');
      const searched=call({op:'solve',source,plan,expected_source_sha256:reference.source_sha256});
      equal(searched.status,'sat','native exact square-root search');
      equal(searched.model?.bindings[0]?.node,0,'root model names source variable');
      equal(searched.model?.bindings[0]?.value.kind,'algebraic_real','root model uses exact descriptor');
      equal(searched.model_replay?.status,'verified','projected root satisfies original query');
      equal(searched.original_terms_checked,1,'searched original term checked');
      equal(searched.source_sha256,searched.model_replay.source_sha256,'projection retains source association');
      equal(searched.proof_exported,false,'SAT model is not an exported UNSAT proof');
      equal(searched.kernel_admitted,false,'no kernel admission claim');
      const replay=call({op:'replay',source,plan,bindings:searched.model.bindings.map(({node,value})=>({node,value})),real_div_zero:searched.model.real_div_zero,expected_source_sha256:searched.source_sha256});
      equal(replay.status,'verified','serialized native root independently replayable');
      equal(replay.deferred_algebraic_nodes>0,true,'wire roundtrip retains algebraic admission');
    }
    const ordinary=call({op:'replay',source,bindings:[{node:0,value:{kind:'real',...fraction(lower)}}]});
    equal(ordinary.status,'rejected','ordinary unequal rational assignment fails square equation');
    equal(ordinary.failure.node,3,'ordinary rejection retains original node');
  }
  if(checks!==expectedAlgebraicModelChecks)throw new Error(`Algebraic model population mismatch ${checks}/${expectedAlgebraicModelChecks}`);
  return checks;
}
