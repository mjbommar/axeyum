/* Independent exact code-point arrays; no host Unicode conversion. */
export function checkStrings(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const ir=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const caps=ir({op:'capabilities'}),limits=caps.construction_limits.ceilings;
  const build=nodes=>ir({op:'build',limits,nodes});
  const equal=(left,right)=>JSON.stringify(left)===JSON.stringify(right);
  assert(caps.sorts.includes('string'),'string sort capability');
  assert(['string','string_variable','string_concat','string_length'].every(kind=>caps.nodes.includes(kind)),'string node population');
  assert(caps.string_elements_max===4096,'string materialization ceiling');
  for(const code_points of [[],[0],[0xd800],[0x10000,0x2ffff],[65,66,67]]) {
    const result=build([{op:'string',code_points},{op:'string',code_points:[]},
      {op:'string_concat',lhs:0,rhs:1},{op:'string_length',arg:2}]);
    assert(result.status==='ok','exact string construction');
    assert(result.nodes[0].sort.kind==='string','string sort');
    assert(equal(result.nodes[2].evaluation.value.code_points,code_points),'exact concat code points');
    assert(result.nodes[3].evaluation.value.value===String(code_points.length),'string integer length');
  }
  const long=Array.from({length:1000},(_,i)=>i);
  const balanced=build([{op:'string',code_points:long}]);
  assert(balanced.status==='ok','balanced literal admitted');
  assert(equal(balanced.nodes[0].evaluation.value.code_points,long),'balanced literal order');
  assert(balanced.native_nodes<=3001,'literal node reservation');
  const source={construction_limits:limits,nodes:[{op:'string_variable',name:'x'},
    {op:'string',code_points:[0,55296]},{op:'string_concat',lhs:0,rhs:1},
    {op:'string',code_points:[65,0,55296]},{op:'binary',kind:'eq',lhs:2,rhs:3}],assertions:[{node:4}]};
  for(const [value,status] of [[[65],'verified'],[[66],'rejected'],[null,'unknown']]) {
    const result=query({op:'replay',source,bindings:value===null?[]:[{node:0,value:{kind:'string',code_points:value}}]});
    assert(result.status===status,'assigned string original replay');
    assert(typeof result.source_sha256==='string','string replay source digest');
  }
  for(const code_points of [[],[0,65,55296,196607]]) {
    const searched=query({op:'solve',source:{construction_limits:limits,nodes:[
      {op:'string_variable',name:'text'},{op:'string',code_points},
      {op:'binary',kind:'eq',lhs:0,rhs:1}],assertions:[{node:2}]}});
    assert(searched.status==='sat','native string search');
    assert(searched.model.bindings[0].value.kind==='string'&&equal(searched.model.bindings[0].value.code_points,code_points),'exact string model projection');
    assert(searched.model_replay.status==='verified','searched string model replay');
    assert(searched.original_terms_checked===1,'original string assertion checked');
  }
  const oversized=build([{op:'string',code_points:Array(4097).fill(0)}]);
  assert(oversized.status==='unknown','oversized string declined');
  assert(oversized.reason==='ir_string_length_limit','string length reason');
  assert(build([{op:'string',code_points:[196608]}]).status==='error','SMT alphabet bound');
  assert(build([{op:'string',code_points:[-1]}]).status==='error','unsigned code point codec');
  const nodes=[{op:'string',code_points:[65]}];
  for(let i=0;i<13;i++)nodes.push({op:'string_concat',lhs:i,rhs:i});
  const doubled=build(nodes);
  assert(doubled.status==='unknown','shared doubling length admitted');
  assert(doubled.reason==='ir_string_length_limit','doubling materialization reason');
  for(const field of ['depth','native_nodes','cumulative_bits','work']) {
    assert(ir({op:'build',limits:{...limits,[field]:1},nodes:[{op:'string',code_points:[65]}]}).status==='unknown','string preconstruction account');
  }
  const selected=build([{op:'string',code_points:[65]},{op:'string',code_points:[]},
    {op:'bool',value:false},{op:'ite',condition:2,then_node:1,else_node:0}]);
  assert(selected.status==='ok','string ITE construction');
  assert(equal(selected.nodes[3].evaluation.value.code_points,[65]),'string ITE preserves points');
  let state=0x12345678;
  const point=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%196608;};
  for(let i=0;i<32;i++) {
    const left=Array.from({length:i},point),right=Array.from({length:31-i},point),expected=left.concat(right);
    const result=build([{op:'string',code_points:left},{op:'string',code_points:right},
      {op:'string_concat',lhs:0,rhs:1},{op:'string_length',arg:2}]);
    assert(result.status==='ok','deterministic string construction');
    assert(equal(result.nodes[2].evaluation.value.code_points,expected),'independent concat reference');
    assert(result.nodes[3].evaluation.value.value===String(expected.length),'independent length reference');
  }
  return checks;
}
