/* Complete original queries, canonical declaration identities and resource refusal. */
export function checkQueryExport(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const caps=query({op:'capabilities'});
  assert(caps.methods.includes('export_smtlib'),'query export capability');
  assert(caps.export_limits.ceilings.result_bytes===4194304,'export response ceiling');
  const source={functions:[{name:'same name',params:[{kind:'bool'}],result:{kind:'bool'}}],nodes:[
    {op:'bool_variable',name:'same name'},{op:'bool_variable',name:'same name'},
    {op:'apply',function:0,arguments:[0]},{op:'binary',kind:'eq',lhs:1,rhs:2}],
    assertions:[{node:3,label:'original'}],assumptions:[{node:0,label:'assumed'}]};
  const result=query({op:'export_smtlib',source}),planned=query({op:'plan',source});
  assert(result.status==='ok','complete query export');
  assert(result.assurance==='native_smtlib_serialization','serialization assurance');
  assert(result.kernel_admitted===false&&!('verdict' in result),'export is not a verdict or theorem');
  assert(result.smtlib.startsWith('(set-logic ALL)\n'),'explicit broad logic');
  assert(result.source_sha256===planned.source_sha256,'original source digest');
  assert(equal(result.plan,planned.plan),'complete original planning metadata');
  assert(result.plan.planned_terms.length===2,'assertion and assumption active');
  assert(result.symbol_map.length===1,'aliased variable identity');
  assert(equal(result.symbol_map[0].source_nodes,[0,1]),'source node aliases');
  assert(equal(result.function_map[0].declarations,[0]),'function declaration linkage');
  assert(result.symbol_map[0].exported_name!==result.function_map[0].exported_name,'disjoint variable/function namespaces');
  assert(result.symbol_map[0].source_name==='same name'&&result.function_map[0].source_name==='same name','source names retained');
  assert(result.smtlib.includes(`(declare-const ${result.symbol_map[0].exported_name} Bool)`),'mapped variable declaration');
  assert(result.smtlib.includes(`(declare-fun ${result.function_map[0].exported_name} (Bool) Bool)`),'mapped function declaration');
  const bound=query({op:'export_smtlib',source,expected_source_sha256:result.source_sha256});
  assert(bound.status==='ok'&&bound.smtlib===result.smtlib,'digest-bound deterministic export');
  assert(query({op:'export_smtlib',source,expected_source_sha256:'0'.repeat(64)}).status==='error','mismatched export source digest');
  assert(query({op:'export_smtlib',source,plan:{kind:'support',targets:[0]}}).status==='error','export requires the complete original query');
  const escaped=JSON.parse(JSON.stringify(source)),name='quoted " backslash \\ name';
  escaped.functions[0].name=name;escaped.nodes[0].name=name;escaped.nodes[1].name=name;
  const mapped=query({op:'export_smtlib',source:escaped});
  assert(mapped.status==='ok'&&mapped.symbol_map[0].source_name===name,'escaped source-name mapping');
  const result_bytes=Math.floor(new TextEncoder().encode(JSON.stringify(mapped)).length/2);
  const responseRefusal=query({op:'export_smtlib',source:escaped,limits:{result_bytes}});
  assert(responseRefusal.status==='unknown'&&responseRefusal.reason==='smtlib_export_result_byte_limit'&&!('smtlib' in responseRefusal),'serialized response sink refusal');
  const contradiction={nodes:[{op:'bool_variable',name:'p'},{op:'unary',kind:'not',arg:0}],assertions:[{node:0},{node:1}]};
  const exported=query({op:'export_smtlib',source:contradiction});
  assert(exported.status==='ok','Boolean contradiction export');
  const checked=JSON.parse(wasm.solve_smtlib_json(exported.smtlib,1000));
  assert(checked.status==='unsat','exported Boolean query preserves unsatisfiability');
  const huge='170141183460469231731687303715884105728';
  const wide={nodes:[{op:'real_variable',name:'r'},{op:'real',numerator:huge,denominator:'3'},
    {op:'binary',kind:'eq',lhs:0,rhs:1}],assertions:[{node:2}]};
  const rational=query({op:'export_smtlib',source:wide});
  assert(rational.status==='ok','promoted rational export');
  assert(rational.smtlib.includes(`(/ ${huge}.0 3.0)`),'exact promoted rational components');
  assert(equal(rational.symbol_map[0].source_nodes,[0]),'wide source identity');
  const declined=query({op:'export_smtlib',source:wide,limits:{numeric_bits:127}});
  assert(declined.status==='unknown'&&declined.reason==='smtlib_export_precision_limit','wide precision admission');
  for(const code_points of [[],[0,55296,196607]]) {
    const strings=query({op:'export_smtlib',source:{nodes:[{op:'string_variable',name:'s'},
      {op:'string',code_points},{op:'binary',kind:'eq',lhs:0,rhs:1}],assertions:[{node:2}]}});
    assert(strings.status==='ok','exact string export');
    assert(strings.smtlib.includes('(Seq (_ BitVec 18))'),'owning exact-code-point sort');
    if(code_points.length===0)assert(strings.smtlib.includes('(as seq.empty (Seq (_ BitVec 18)))'),'qualified empty sequence');
  }
  for(const [field,reason] of Object.entries({nodes:'node_limit',edges:'edge_limit',name_bytes:'name_byte_limit',sort_components:'sort_limit',work:'work_limit',storage:'storage_limit',output_bytes:'output_byte_limit',result_bytes:'result_byte_limit'})) {
    const refused=query({op:'export_smtlib',source,limits:{[field]:0}});
    assert(refused.status==='unknown','export allowance refusal');
    assert(refused.reason===`smtlib_export_${reason}`,'specific export allowance');
    assert(!('smtlib' in refused)&&!('symbol_map' in refused),'no partial export receipt');
  }
  for(const [field,ceiling] of Object.entries(caps.export_limits.ceilings)) {
    assert(query({op:'export_smtlib',source,limits:{[field]:ceiling+1}}).status==='error','export ceiling enforcement');
  }
  return checks;
}
