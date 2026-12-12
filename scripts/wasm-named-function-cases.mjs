// Native function discovery and named model bindings, shared by both runtimes.
export function checkNamedFunctions(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const ir=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const signature={name:'f',params:[{kind:'bool'}],result:{kind:'bool'}};
  const source={functions:[signature],nodes:[{op:'bool_variable',name:'p'},
    {op:'apply',function:0,arguments:[0]}],assertions:[{node:1}]};
  const interpretation=value=>({params:signature.params,result:signature.result,default:{kind:'bool',value}});
  const binding=(value,selector={function_name:'f'})=>({...selector,interpretation:interpretation(value)});
  const variables=[{node:0,value:{kind:'bool',value:true}}];
  const expected=[{function:0,...signature}];
  assert(JSON.stringify(query({op:'capabilities'}).function_binding_targets)===JSON.stringify(['function','function_name']),'function target selectors');
  const built=ir({op:'build',nodes:source.nodes,functions:source.functions});
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  // Compare fields explicitly: response object key order is not part of the API.
  const signaturesMatch=rows=>rows?.length===1&&rows[0].function===0&&rows[0].name==='f'&&
    equal(rows[0].params,expected[0].params)&&equal(rows[0].result,expected[0].result);
  assert(built.status==='ok'&&signaturesMatch(built.function_signatures),'build native function signatures');
  const planned=query({op:'plan',source});
  assert(planned.status==='ok'&&signaturesMatch(planned.function_signatures),'plan native function signatures');
  for(const plan of [{kind:'full'},{kind:'support',targets:[1]},{kind:'exact',targets:[1]}]) {
    const positive=query({op:'replay',source,plan,bindings:variables,functions:[binding(true)]});
    assert(positive.status==='verified','named original replay');
    assert(positive.original_terms_checked===1,'named replay checks original assertion');
    const negative=query({op:'replay',source,plan,bindings:variables,functions:[binding(false)]});
    assert(negative.status==='rejected','false named interpretation rejected');
    assert(negative.reason==='unsatisfied_original_term','named rejection classified');
  }
  for(const selector of [{},{function:0,function_name:'f'},{function_name:'absent'},{function_name:''}])
    assert(query({op:'replay',source,bindings:variables,functions:[binding(true,selector)]}).status==='error','invalid function selector rejected');
  assert(query({op:'replay',source,bindings:variables,functions:[binding(true,{function:0}),binding(true)]}).status==='error','index/name duplicate rejected');
  const mismatch={...interpretation(true),result:{kind:'integer'},default:{kind:'integer',value:'1'}};
  assert(query({op:'replay',source,bindings:variables,functions:[{function_name:'f',interpretation:mismatch}]}).status==='error','named signature mismatch rejected');
  const bound=query({op:'replay',source,bindings:variables,functions:[binding(true)],expected_source_sha256:planned.source_sha256});
  assert(bound.status==='verified'&&bound.source_sha256===planned.source_sha256,'named model preserves source digest');
  return checks;
}
