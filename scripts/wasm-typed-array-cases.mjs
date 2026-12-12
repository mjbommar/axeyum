/* Typed total maps: owning scalar sorts, native evaluation and original replay. */
export const expectedTypedArrayChecks = 2 + 36 * 6 + 2 * 3 + 3 + 1 + 1;
export function checkTypedArrays(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const ir=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  assert(['array_variable','const_array','array_select','array_store'].every(op=>ir({op:'capabilities'}).nodes.includes(op)),'typed array construction catalog');
  assert(query({op:'capabilities'}).binding_kinds.includes('array'),'array model catalog');
  const cases=[
    [{kind:'bool'},{kind:'bool',value:false},{kind:'bool',value:true}],
    [{kind:'integer'},{kind:'integer',value:'0'},{kind:'integer',value:'7'}],
    [{kind:'real'},{kind:'real',numerator:'0',denominator:'1'},{kind:'real',numerator:'1',denominator:'3'}],
    [{kind:'bit_vector',width:257},{kind:'bit_vector',bits:'0'.repeat(257)},{kind:'bit_vector',bits:'0'.repeat(256)+'1'}],
    [{kind:'float',exp:8,sig:24},{kind:'bit_vector',bits:'0'.repeat(32)},{kind:'bit_vector',bits:'00111111100000000000000000000000'}],
    [{kind:'rounding_mode'},{kind:'bit_vector',bits:'000'},{kind:'bit_vector',bits:'010'}]
  ];
  const scalar=(nodes,sort,value)=>{
    const index=nodes.length;
    if(sort.kind==='float'||sort.kind==='rounding_mode') {
      nodes.push({op:'bit_vector',bits:value.bits});
      nodes.push(sort.kind==='float'?{op:'float_from_bits',arg:index,exp:sort.exp,sig:sort.sig}:{op:'rounding_mode_from_bits',arg:index});
      return index+1;
    }
    const {kind,...fields}=value;nodes.push({op:kind,...fields});return index;
  };
  for(const [index,,key] of cases)for(const [element,defaultValue,value] of cases) {
    const nodes=[];
    const k=scalar(nodes,index,key),d=scalar(nodes,element,defaultValue),v=scalar(nodes,element,value);
    const c=nodes.length;nodes.push({op:'const_array',index,value:d});
    const stored=nodes.length;nodes.push({op:'array_store',array:c,index:k,value:v});
    const selected=nodes.length;nodes.push({op:'array_select',array:stored,index:k});
    const variable=nodes.length;nodes.push({op:'array_variable',name:'a',index,element});
    const equal=nodes.length;nodes.push({op:'binary',kind:'eq',lhs:variable,rhs:stored});
    const built=ir({op:'build',nodes});
    assert(built.status==='ok',`array construction ${JSON.stringify(built)}`);
    assert(Object.entries(value).every(([key,expected])=>built.nodes[selected].evaluation.value[key]===expected),'selected scalar is exact');
    assert(built.nodes[stored].sort.index.kind===index.kind&&built.nodes[stored].sort.element.kind===element.kind,'owning array sort survives physical payloads');
    const source={nodes,assertions:[{node:equal}]};
    const binding={node:variable,value:{kind:'array',index,element,default:defaultValue,entries:[{index:key,value}]}};
    assert(query({op:'replay',source,bindings:[binding]}).status==='verified','original typed array assignment');
    assert(query({op:'replay',source,bindings:[]}).reason==='unassigned_query_dependency','missing original array assignment');
    const bad={...binding,value:{...binding.value,entries:[]}};
    assert(query({op:'replay',source,bindings:[bad]}).status==='rejected','incorrect array assignment is rejected');
  }
  for(const index of [{kind:'bool'},{kind:'bit_vector',width:2}]) {
    const source={nodes:[{op:'array_variable',name:'a',index,element:{kind:'integer'}},{op:'integer',value:'7'},{op:'const_array',index,value:1},{op:'binary',kind:'eq',lhs:0,rhs:2}],assertions:[{node:3}]};
    const solved=query({op:'solve',source});
    assert(solved.status==='sat',`array solve ${JSON.stringify(solved)}`);
    assert(solved.model.bindings[0].value.kind==='array','native model projection uses array wire values');
    const bindings=solved.model.bindings.map(({node,value})=>({node,value}));
    assert(query({op:'replay',source,bindings,expected_source_sha256:solved.source_sha256}).status==='verified','projected array model replays');
  }
  const source={nodes:[{op:'array_variable',name:'a',index:{kind:'bool'},element:{kind:'integer'}},{op:'binary',kind:'eq',lhs:0,rhs:0}],assertions:[{node:1}]};
  const value={kind:'array',index:{kind:'bool'},element:{kind:'integer'},default:{kind:'integer',value:'0'},entries:[]};
  for(const bad of [
    {...value,index:{kind:'bit_vector',width:1}},
    {...value,default:{kind:'bool',value:false}},
    {...value,default:value}
  ])assert(query({op:'replay',source,bindings:[{node:0,value:bad}]}).status==='error','malformed array sort or scalar payload');
  assert(ir({op:'build',nodes:[{op:'bool',value:true},{op:'const_array',index:{kind:'bool'},value:0}],limits:{cumulative_bits:100}}).reason==='ir_cumulative_bit_limit','retained array storage reservation');
  assert(query({op:'replay',source,bindings:[{node:0,value}],expected_source_sha256:'0'.repeat(64)}).status==='error','array assignments remain source-bound');
  if(checks!==expectedTypedArrayChecks)throw new Error(`typed array population ${checks} != ${expectedTypedArrayChecks}`);
  return checks;
}
