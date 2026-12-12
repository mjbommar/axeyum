/* Construction policy admission, independent of numeric/search allowances. */
export function checkConstructionLimits(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const ir=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const caps=ir({op:'capabilities'}).construction_limits;
  assert(caps.defaults.depth===128,'default depth preserved');
  assert(caps.ceilings.depth===4096,'explicit hard depth ceiling');
  const nodes=[{op:'bool',value:true}];
  for(let arg=0;arg<150;arg++)nodes.push({op:'unary',kind:'not',arg});
  assert(ir({op:'build',nodes}).reason==='ir_depth_limit','default deeper build refusal');
  const built=ir({op:'build',nodes,limits:{depth:200}});
  assert(built.status==='ok','explicit deeper build');
  assert(built.nodes[150].evaluation.value.value===true,'deeper ground evaluation');
  const source={nodes,assertions:[{node:150}],construction_limits:{depth:200}};
  assert(query({op:'replay',source,bindings:[]}).status==='verified','deeper original replay');
  for(const [limits,reason] of [
    [{native_nodes:0},'ir_native_node_limit'],[{depth:0},'ir_depth_limit'],
    [{cumulative_bits:0},'ir_cumulative_bit_limit'],[{work:0},'ir_work_limit']]) {
    const refused=ir({op:'build',nodes:[{op:'bool',value:true}],limits});
    assert(refused.status==='unknown','zero account is resource refusal');
    assert(refused.reason===reason,'zero account classified');
  }
  for(const limits of [{native_nodes:131073},{depth:4097},{cumulative_bits:67108865},{work:10000000001}]) {
    assert(ir({op:'build',nodes:[],limits}).status==='error','hard ceiling enforced');
  }
  const plain={nodes:[{op:'bool',value:true}],assertions:[{node:0}]};
  const before=query({op:'plan',source:plain});
  const explicit=query({op:'plan',source:{...plain,construction_limits:{}}});
  assert(before.status==='ok'&&explicit.status==='ok','both default policy spellings admit');
  assert(before.source_sha256!==explicit.source_sha256,'explicit source policy participates in digest');
  const bindingRefusal=query({op:'replay',source:{nodes:[{op:'bool_variable',name:'p'}],
    assertions:[{node:0}],construction_limits:{native_nodes:1}},
    bindings:[{node:0,value:{kind:'bool',value:true}}]});
  assert(bindingRefusal.reason==='ir_native_node_limit','source and binding preflight share account');
  return checks;
}
