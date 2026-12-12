/* Owning-sort sequence literals and complete original assignment replay. */
export const expectedSequenceModelChecks = 2 + 6 * 2 * 4 + 1 + 3 + 2 + 1 + 2 + 2 * 4;
export function checkSequenceModels(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const ir=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const caps=ir({op:'capabilities'});
  assert(['sequence','sequence_variable'].every(op=>caps.nodes.includes(op)),'sequence literal and symbol capabilities');
  assert(query({op:'capabilities'}).binding_kinds.includes('sequence'),'generic assignment capability');
  const cases=[
    [{kind:'bool'},{kind:'bool',value:true}],
    [{kind:'integer'},{kind:'integer',value:'-170141183460469231731687303715884105729'}],
    [{kind:'real'},{kind:'real',numerator:'170141183460469231731687303715884105728',denominator:'3'}],
    [{kind:'bit_vector',width:18},{kind:'bit_vector',bits:'1'.repeat(18)}],
    [{kind:'float',exp:8,sig:24},{kind:'bit_vector',bits:'00111111100000000000000000000000'}],
    [{kind:'rounding_mode'},{kind:'bit_vector',bits:'000'}]
  ];
  for(const [element,value] of cases)for(const elements of [[],[value,value]]) {
    const nodes=[{op:'sequence_variable',name:'xs',element},{op:'sequence',element,elements},
      {op:'binary',kind:'eq',lhs:0,rhs:1},{op:'sequence_length',arg:1}];
    const built=ir({op:'build',nodes});
    assert(built.status==='ok','typed literal construction');
    assert(built.nodes[1].evaluation.value.elements.length===elements.length,'literal exact length');
    const source={nodes,assertions:[{node:2}]};
    const replay=query({op:'replay',source,bindings:[{node:0,value:{kind:'sequence',element,elements}}]});
    assert(replay.status==='verified','owning-sort assignment replay');
    assert(query({op:'replay',source,bindings:[]}).reason==='unassigned_query_dependency','missing sequence dependency');
  }
  const element={kind:'integer'},a={kind:'integer',value:'-17'},b={kind:'integer',value:'23'};
  const source={nodes:[{op:'sequence_variable',name:'xs',element},{op:'sequence',element,elements:[a,b]},
    {op:'binary',kind:'eq',lhs:0,rhs:1}],assertions:[{node:2}]};
  assert(query({op:'replay',source,bindings:[{node:0,value:{kind:'sequence',element,elements:[b,a]}}]}).status==='rejected','assignment order is discriminating');
  for(const value of [
    {kind:'sequence',element:{kind:'bool'},elements:[]},
    {kind:'sequence',element,elements:[{kind:'bool',value:true}]},
    {kind:'sequence',element,elements:[{kind:'sequence',element,elements:[]}]}
  ])assert(query({op:'replay',source,bindings:[{node:0,value}]}).status==='error','invalid scalar sequence binding');
  const literal={op:'sequence',element:{kind:'bool'},elements:[{kind:'bool',value:true},{kind:'bool',value:false}]};
  assert(ir({op:'build',nodes:[literal],limits:{cumulative_bits:100}}).reason==='ir_cumulative_bit_limit','compound vector reservation');
  assert(ir({op:'build',nodes:[literal],limits:{native_nodes:3}}).reason==='ir_native_node_limit','expanded native helper reservation');
  assert(ir({op:'build',nodes:[{...literal,elements:Array.from({length:2048},()=>({kind:'bool',value:true}))}]}).reason==='ir_node_limit','compound elements count toward input node ceiling');
  const exported=query({op:'export_smtlib',source});
  assert(exported.status==='ok','generic symbol query export');
  assert(exported.smtlib.includes('(Seq Int)'),'export preserves owning sequence sort');
  for(const elements of [[],[{kind:'bit_vector',bits:'000000000001000001'}]]) {
    const element={kind:'bit_vector',width:18};
    const source={nodes:[{op:'sequence_variable',name:'xs',element},
      {op:'sequence',element,elements},{op:'binary',kind:'eq',lhs:0,rhs:1}],assertions:[{node:2}]};
    const solved=query({op:'solve',source});
    assert(solved.status==='sat','native generic sequence search');
    assert(solved.model.bindings[0].value.kind==='sequence','source-owned model encoding');
    assert(solved.model.bindings[0].value.elements.length===elements.length,'model retains exact length');
    assert(query({op:'replay',source,bindings:solved.model.bindings.map(({node,value})=>({node,value})),expected_source_sha256:solved.source_sha256}).status==='verified','projected model re-import');
  }
  if(checks!==expectedSequenceModelChecks)throw new Error(`sequence model population: ${checks} != ${expectedSequenceModelChecks}`);
  return checks;
}
