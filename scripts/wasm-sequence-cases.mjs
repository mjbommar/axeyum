/* Native flat sequence values; independent element lists and exact bit patterns. */
export function checkSequences(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const normalize=value=>Array.isArray(value)?value.map(normalize):value&&typeof value==='object'?Object.fromEntries(Object.entries(value).sort(([a],[b])=>a<b?-1:a>b?1:0).map(([k,v])=>[k,normalize(v)])):value;
  const equal=(a,b)=>JSON.stringify(normalize(a))===JSON.stringify(normalize(b));
  const ir=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const build=(nodes,limits)=>ir({op:'build',nodes,...(limits?{limits}:{})});
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const caps=ir({op:'capabilities'});
  assert(caps.sorts.includes('sequence'),'generic sequence sort');
  assert(['sequence_empty','sequence_unit','sequence_concat','sequence_length'].every(name=>caps.nodes.includes(name)),'native sequence constructors');
  assert(caps.sequence_elements_max===4096,'sequence materialization bound');
  const cases=[
    [{kind:'bool'},[{op:'bool',value:true}],0,{kind:'bool',value:true}],
    [{kind:'integer'},[{op:'integer',value:'-170141183460469231731687303715884105729'}],0,{kind:'integer',value:'-170141183460469231731687303715884105729'}],
    [{kind:'real'},[{op:'real',numerator:'170141183460469231731687303715884105728',denominator:'3'}],0,{kind:'real',numerator:'170141183460469231731687303715884105728',denominator:'3'}],
    [{kind:'bit_vector',width:18},[{op:'bit_vector',bits:'1'.repeat(18)}],0,{kind:'bit_vector',bits:'1'.repeat(18)}],
    [{kind:'float',exp:8,sig:24},[{op:'bit_vector',bits:'00111111100000000000000000000000'},{op:'float_from_bits',arg:0,exp:8,sig:24}],1,{kind:'bit_vector',bits:'00111111100000000000000000000000'}],
    [{kind:'rounding_mode'},[{op:'bit_vector',bits:'000'},{op:'rounding_mode_from_bits',arg:0}],1,{kind:'bit_vector',bits:'000'}]
  ];
  for(const [element,prefix,arg,expected] of cases) {
    const start=prefix.length,nodes=[...prefix,{op:'sequence_empty',element},{op:'sequence_unit',arg},
      {op:'sequence_concat',lhs:start,rhs:start+1},{op:'sequence_concat',lhs:start+2,rhs:start+1},
      {op:'sequence_length',arg:start+3}];
    const result=build(nodes);
    assert(result.status==='ok','scalar sequence construction');
    assert(equal(result.nodes[start].sort,{kind:'sequence',element}),'owning element sort');
    assert(equal(result.nodes[start].evaluation.value.elements,[]),'typed empty sequence');
    assert(equal(result.nodes[start+3].evaluation.value.elements,[expected,expected]),'native concat elements');
    assert(result.nodes[start+4].evaluation.value.value==='2','native sequence length');
    assert(result.nodes[start+3].evaluation.value.kind==='sequence','generic value tag');
  }
  const aliases=build([{op:'sequence_empty',element:{kind:'bit_vector',width:18}},
    {op:'string',code_points:[]},{op:'bool',value:true},{op:'ite',condition:2,then_node:1,else_node:0}]);
  assert(aliases.status==='ok','wire alias construction');
  assert(aliases.nodes[0].native_index===aliases.nodes[1].native_index,'native interning alias');
  assert(aliases.nodes[0].evaluation.value.kind==='sequence'&&aliases.nodes[1].evaluation.value.kind==='string','request-owned wire modes');
  assert(aliases.nodes[3].sort.kind==='sequence'&&equal(aliases.nodes[3].evaluation.value.elements,[]),'ITE generic encoding');
  const ordered=build([{op:'integer',value:'-17'},{op:'integer',value:'23'},
    {op:'sequence_unit',arg:0},{op:'sequence_unit',arg:1},{op:'sequence_concat',lhs:2,rhs:3},
    {op:'sequence_concat',lhs:3,rhs:2},{op:'binary',kind:'eq',lhs:4,rhs:5},
    {op:'bool',value:false},{op:'ite',condition:7,then_node:4,else_node:5}]);
  assert(ordered.status==='ok','discriminating order construction');
  assert(equal(ordered.nodes[4].evaluation.value.elements.map(v=>v.value),['-17','23']),'concat left-to-right order');
  assert(ordered.nodes[6].evaluation.value.value===false,'sequence equality distinguishes order');
  assert(ordered.nodes[8].sort.kind==='sequence','conditional sequence sort');
  assert(equal(ordered.nodes[8].evaluation.value,ordered.nodes[5].evaluation.value),'conditional sequence value');
  for(let seed=0;seed<32;seed++) {
    const expected=Array.from({length:seed%8+1},(_,i)=>(seed*13+i*7)%23-11),nodes=[];
    const units=expected.map(value=>{const arg=nodes.length;nodes.push({op:'integer',value:String(value)});nodes.push({op:'sequence_unit',arg});return arg+1;});
    let root=units[0];for(const rhs of units.slice(1)){const lhs=root;root=nodes.length;nodes.push({op:'sequence_concat',lhs,rhs});}
    nodes.push({op:'sequence_length',arg:root});const result=build(nodes);
    assert(result.status==='ok','deterministic sequence reference construction');
    assert(equal(result.nodes[root].evaluation.value.elements.map(v=>v.value),expected.map(String)),'independent element-list reference');
    assert(result.nodes.at(-1).evaluation.value.value===String(expected.length),'independent sequence length');
  }
  const simple=[{op:'bool',value:true},{op:'sequence_unit',arg:0}];
  assert(build(simple,{cumulative_bits:100}).reason==='ir_cumulative_bit_limit','vector slot reservation');
  assert(build(simple,{cumulative_bits:2000}).status==='ok','vector slot positive control');
  for(const nodes of [
    [{op:'sequence_empty',element:{kind:'bool'}},{op:'sequence_unit',arg:0}],
    [{op:'sequence_empty',element:{kind:'bool'}},{op:'sequence_empty',element:{kind:'integer'}},{op:'sequence_concat',lhs:0,rhs:1}],
    [{op:'bool',value:true},{op:'sequence_length',arg:0}],
    [{op:'sequence_empty',element:{kind:'bool'}},{op:'string_length',arg:0}]
  ])assert(build(nodes).status==='error','invalid sequence shape rejected');
  const growth=[...simple];for(let index=1;index<=13;index++)growth.push({op:'sequence_concat',lhs:index,rhs:index});
  const declined=build(growth,caps.construction_limits.ceilings);
  assert(declined.status==='unknown','oversized materialization declined');
  assert(declined.reason==='ir_sequence_length_limit','length admission before growth');
  const source={nodes:[{op:'bool_variable',name:'p'},{op:'sequence_unit',arg:0},
    {op:'bool',value:true},{op:'sequence_unit',arg:2},{op:'binary',kind:'eq',lhs:1,rhs:3}],assertions:[{node:4}]};
  for(const [value,status] of [[true,'verified'],[false,'rejected']]) {
    const result=query({op:'replay',source,bindings:[{node:0,value:{kind:'bool',value}}]});
    assert(result.status===status,'scalar assignment sequence replay');
    assert(typeof result.source_sha256==='string','sequence replay source binding');
  }
  const exported=query({op:'export_smtlib',source});
  assert(exported.status==='ok','original sequence query export');
  assert(exported.smtlib.includes('(seq.unit'),'native sequence syntax');
  assert(equal(exported.symbol_map[0].source_nodes,[0]),'sequence scalar dependency mapping');
  return checks;
}
