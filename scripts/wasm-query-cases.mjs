/* Finite native-query planning/provenance and independently expected assignment checks. */
const boolSource = () => ({nodes:[{op:'bool_variable',name:'p'},{op:'bool_variable',name:'q'}],scopes:[{parent:0,label:'branch'}],assertions:[{node:0,scope:1,label:'required'}],assumptions:[{node:1,label:'assumed'}]});
const boolBinding = (node,value) => ({node,value:{kind:'bool',value}});
const fraction = (numerator,denominator='1') => ({numerator,denominator});
const divisionSource = () => ({nodes:[{op:'real',...fraction('1','2')},{op:'real',...fraction('0')},{op:'binary',kind:'real_div',lhs:0,rhs:1},{op:'real',...fraction('7')},{op:'binary',kind:'eq',lhs:2,rhs:3}],assertions:[{node:4}]});
const choice = (n,d,q) => ({numerator:fraction(n,d),quotient:fraction(q)});
const growthSource = root => ({nodes:[{op:'integer_variable',name:'x'},...Array.from({length:6},(_,i)=>({op:'binary',kind:'int_mul',lhs:i,rhs:i})),{op:'integer',value:'0'},{op:'binary',kind:'int_ge',lhs:6,rhs:7},{op:'bool',value:true}],assertions:[{node:root}]});
const wideBinding = {node:0,value:{kind:'integer',value:'340282366920938463463374607431768211457'}};
const boundaries = [
  ['exact targets use native canonical identity',()=>({op:'plan',source:{nodes:[{op:'bool_variable',name:'p'},{op:'bool_variable',name:'p'}],assertions:[{node:0},{node:1}]},plan:{kind:'exact',targets:[0]}}),result=>result.plan.planned_terms.length,2],
  ['missing assignment',()=>({op:'replay',source:boolSource(),bindings:[boolBinding(0,true)]}),'reason','unassigned_query_dependency'],
  ['duplicate source alias',()=>({op:'replay',source:{nodes:[{op:'bool_variable',name:'p'},{op:'bool_variable',name:'p'}],assertions:[{node:0}]},bindings:[boolBinding(0,true),boolBinding(1,false)]}),'status','error'],
  ['binding sort',()=>({op:'replay',source:boolSource(),bindings:[{node:0,value:{kind:'integer',value:'1'}}]}),'status','error'],
  ['binding target',()=>({op:'replay',source:{nodes:[{op:'bool',value:true}],assertions:[{node:0}]},bindings:[boolBinding(0,true)]}),'status','error'],
  ['source digest',state=>{const source=boolSource();source.assertions[0].label='changed';return {op:'replay',source,expected_source_sha256:state.digest};},'status','error'],
  ['forward scope',()=>({op:'plan',source:{nodes:[],scopes:[{parent:1}]}}),'status','error'],
  ['nonBoolean query entry',()=>({op:'plan',source:{nodes:[{op:'integer',value:'1'}],assertions:[{node:0}]}}),'status','error'],
  ['query entry reference',()=>({op:'plan',source:{nodes:[],assertions:[{node:0}]}}),'status','error'],
  ['label size',()=>({op:'plan',source:{nodes:[{op:'bool',value:true}],assertions:[{node:0,label:'x'.repeat(257)}]}}),'status','error'],
  ['scope count',()=>({op:'plan',source:{nodes:[],scopes:Array.from({length:256},()=>({parent:0}))}}),'reason','query_scope_limit'],
  ['planning work',()=>({op:'plan',source:{nodes:[{op:'bit_vector',bits:'1'.repeat(4096)},{op:'binary',kind:'eq',lhs:0,rhs:0}],assertions:Array.from({length:2048},()=>({node:1}))}}),'reason','query_work_limit'],
  ['assigned precision',()=>({op:'replay',source:growthSource(8),bindings:[wideBinding]}),'reason','ir_width_limit'],
  ['unused assigned expression',()=>({op:'replay',source:growthSource(9),bindings:[wideBinding]}),'status','verified'],
  ['division interpretation',()=>({op:'replay',source:divisionSource(),real_div_zero:[choice('1','2','7')]}),'status','verified'],
  ['native default division completion',()=>({op:'replay',source:divisionSource()}),'status','rejected'],
  ['normalized division key duplicate',()=>({op:'replay',source:divisionSource(),real_div_zero:[choice('1','2','7'),choice('2','4','8')]}),'status','error'],
  ['nonzero denominator ignores zero-division interpretation',()=>{const source=divisionSource();source.nodes[1]={op:'real',...fraction('1')};source.nodes[3]={op:'real',...fraction('1','2')};return {op:'replay',source,real_div_zero:[choice('1','2','7')]};},'status','verified'],
  ['division quotient precision',()=>{const source=divisionSource();source.nodes.push({op:'unary',kind:'real_to_int',arg:2},{op:'binary',kind:'int_mul',lhs:5,rhs:5},{op:'binary',kind:'int_ge',lhs:6,rhs:5});source.assertions=[{node:7}];return {op:'replay',source,real_div_zero:[choice('1','2','9'.repeat(600))]};},'reason','ir_width_limit'],
  ['ground query positive control',()=>({op:'replay',source:{nodes:[{op:'bool',value:true}],assertions:[{node:0}]}}),'status','verified'],
  ['dropped ground query remains enforced',()=>({op:'replay',source:{nodes:[{op:'bool',value:false}],assertions:[{node:0}]},plan:{kind:'exact',targets:[]}}),'status','rejected'],
  ['oversized input',()=> ' '.repeat(1048577),'reason','ir_input_byte_limit'],
];
export const expectedQueryChecks = 4 + 12*16 + 20*6 + 7*5 + 4*6 + 2 + boundaries.length + 3;
export function checkTypedQueries(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  assert(typeof wasm.query_json==='function','native query export exists');
  const call=request=>JSON.parse(wasm.query_json(typeof request==='string'?request:JSON.stringify(request)));
  const caps=call({op:'capabilities'});
  assert(JSON.stringify(caps.methods)===JSON.stringify(['plan','replay','solve','apply_function','export_smtlib']),'explicit query methods');
  assert(JSON.stringify(caps.plans)===JSON.stringify(['full','support','exact']),'explicit native plan policies');
  assert(caps.scope_semantics.includes('every assertion and assumption'),'scope provenance keeps all query terms active');
  for(const p of [false,true])for(const q of [false,true])for(const kind of ['full','support','exact']) {
    const source=boolSource(),plan=kind==='full'?{kind}:{kind,targets:[0]},bindings=[boolBinding(0,p),boolBinding(1,q)];
    const result=call({op:'replay',source,plan,bindings}),valid=p&&q;
    assert(result.status===(valid?'verified':'rejected'),'independent Boolean assignment truth');
    assert(result.schema==='axeyum.query.v1','query schema');
    assert(result.kernel_admitted===false&&result.assurance==='native_original_query_assignment_replay','native replay assurance');
    assert(result.source_sha256.length===64&&result.input_sha256.length===64,'query and request source association');
    assert(result.plan.original_terms===2,'both original query terms retained');
    assert(result.plan.scopes[1].parent===0,'scope parent retained');
    assert(result.plan.original_key.assertions==='1'&&result.plan.original_key.assumptions==='1','cache-key role counts');
    assert(result.plan.planned_terms.length===(kind==='full'?2:1),'native submitted population');
    assert(result.plan.dropped_terms.length===(kind==='full'?0:1),'native dropped population');
    assert(result.plan.is_sliced===(kind!=='full'),'native slice classification');
    assert(valid?result.original_terms_checked===2:result.failure.role===(p?'assumption':'assertion'),'complete original-query outcome');
    assert(result.plan.planned_terms[0].role==='assertion'&&result.plan.planned_terms[0].node===0&&result.plan.planned_terms[0].scope===1,'stable source provenance');
    const planned=call({op:'plan',source,plan});
    assert(planned.status==='ok','planning has no solver verdict');
    assert(planned.source_sha256===result.source_sha256,'plan/replay original source identity');
    assert(JSON.stringify(planned.plan.original_key)===JSON.stringify(result.plan.original_key),'native structural key agrees');
    assert(call({op:'replay',source,plan,bindings,expected_source_sha256:planned.source_sha256}).status===result.status,'explicit source binding replay');
  }
  for(const width of [1,7,128,129,257])for(const x of [0n,1n,1n<<BigInt(width-1),(1n<<BigInt(width))-1n]) {
    const bits=x.toString(2).padStart(width,'0'),source={nodes:[{op:'bit_vector_variable',name:'x',width},{op:'bit_vector',bits},{op:'binary',kind:'eq',lhs:0,rhs:1}],assertions:[{node:2}]};
    const good=call({op:'replay',source,bindings:[{node:0,value:{kind:'bit_vector',bits}}]});
    assert(good.status==='verified','exact BV assignment accepted');
    assert(good.original_terms_checked===1,'BV original term checked');
    assert(good.plan.planned_terms[0].node===2,'BV source node retained');
    assert(good.plan.original_key.digest.length===16,'native structural key encoding');
    assert(good.source_sha256.length===64,'BV source digest');
    const other=((~x)&((1n<<BigInt(width))-1n)).toString(2).padStart(width,'0');
    assert(call({op:'replay',source,bindings:[{node:0,value:{kind:'bit_vector',bits:other}}]}).status==='rejected','different BV assignment rejected');
  }
  for(const x of [-(1n<<127n),-7n,0n,7n,(1n<<127n)-1n,1n<<128n,-(1n<<128n)]) {
    const source={nodes:[{op:'integer_variable',name:'x'},{op:'integer',value:String(x)},{op:'binary',kind:'eq',lhs:0,rhs:1}],assertions:[{node:2}]};
    const good=call({op:'replay',source,bindings:[{node:0,value:{kind:'integer',value:String(x)}}]});
    const bad=call({op:'replay',source,bindings:[{node:0,value:{kind:'integer',value:String(x+1n)}}]});
    assert(good.status==='verified','exact integer assignment accepted');assert(good.original_terms_checked===1,'integer original checked');
    assert(good.plan.planned_terms[0].node===2,'integer provenance');assert(bad.status==='rejected','different integer rejected');assert(good.source_sha256===bad.source_sha256,'integer source independent of proposed assignment');
  }
  const huge=(1n<<223n)+17n;
  for(const [n,d] of [[1n,2n],[-7n,3n],[huge,1n],[1n,huge]]) {
    const source={nodes:[{op:'real_variable',name:'x'},{op:'real',numerator:String(n),denominator:String(d)},{op:'binary',kind:'eq',lhs:0,rhs:1}],assertions:[{node:2}]};
    const good=call({op:'replay',source,bindings:[{node:0,value:{kind:'real',numerator:String(2n*n),denominator:String(2n*d)}}]});
    const bad=call({op:'replay',source,bindings:[{node:0,value:{kind:'real',numerator:String(n+d),denominator:String(d)}}]});
    assert(good.status==='verified','normalized rational assignment accepted');assert(good.original_terms_checked===1,'rational original checked');assert(bad.status==='rejected','different rational rejected');
    assert(good.source_sha256===bad.source_sha256,'rational query source retained');assert(JSON.stringify(good.plan.original_key)===JSON.stringify(bad.plan.original_key),'rational source key ignores model proposal');assert(good.input_sha256!==bad.input_sha256,'request digest distinguishes proposed assignments');
  }
  const reference=call({op:'plan',source:boolSource()});assert(reference.status==='ok','boundary source positive control');assert(reference.source_sha256.length===64,'boundary source digest established');
  for(const [name,make,field,expected] of boundaries){const result=call(make({digest:reference.source_sha256}));assert((typeof field==='function'?field(result):result[field])===expected,name);}
  const relabeled=boolSource();relabeled.assertions[0].label='renamed';const changed=call({op:'plan',source:relabeled});
  assert(JSON.stringify(changed.plan.original_key)===JSON.stringify(reference.plan.original_key),'native key ignores labels');assert(changed.source_sha256!==reference.source_sha256,'source digest includes labels');
  const whitespace=JSON.parse(wasm.query_json(' '+JSON.stringify({op:'plan',source:boolSource()})+' '));assert(whitespace.source_sha256===reference.source_sha256&&whitespace.input_sha256!==reference.input_sha256,'canonical source and raw request identities');
  if(checks!==expectedQueryChecks)throw new Error(`Query population mismatch ${checks}/${expectedQueryChecks}`);
  return checks;
}
