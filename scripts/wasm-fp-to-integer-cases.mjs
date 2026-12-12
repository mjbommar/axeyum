/* Exact integer encodings and explicit completion models; no host FP oracle. */
export function checkFPToInteger(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const ir=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const caps=ir({op:'capabilities'}),limits=caps.construction_limits.ceilings;
  const bits=(value,width)=>value.toString(2).padStart(width,'0');
  const convert=(value,exp=8,sig=24,width=8,signed=false,rounding='nearest_even')=>
    ir({op:'build',limits,nodes:[{op:'bit_vector',bits:bits(value,exp+sig)},
      {op:'fp_to_bit_vector',arg:0,exp,sig,width,signed,rounding}]});
  const modes=[['nearest_even',2n,254n],['nearest_away',2n,254n],['toward_zero',1n,255n],
    ['toward_positive',2n,255n],['toward_negative',1n,254n]];
  assert(caps.nodes.includes('fp_to_bit_vector'),'FP-to-integer capability');
  for(const [value,signed,expected] of [[0x3fc00000n,false,2n],[0xbfc00000n,true,254n],
    [0xc3000000n,true,128n],[0x80000000n,false,0n]]) {
    const result=convert(value,8,24,8,signed),row=result.nodes?.[1];
    assert(result.status==='ok','defined FP-to-integer construction');
    assert(row.sort.kind==='bit_vector'&&row.sort.width===8,'integer output sort');
    assert(row.evaluation.value.bits===bits(expected,8),'defined integer bits');
  }
  for(const [mode,positive,negative] of modes) {
    for(const [value,signed,expected] of [[0x3fc00000n,false,positive],[0xbfc00000n,true,negative]]) {
      const result=convert(value,8,24,8,signed,mode);
      assert(result.status==='ok','rounded FP-to-integer construction');
      assert(result.nodes[1].evaluation.value.bits===bits(expected,8),'rounded signed integer bits');
    }
  }
  const source={construction_limits:limits,nodes:[
    {op:'bit_vector',bits:bits(0x7fc00000n,32)},{op:'fp_to_bit_vector',arg:0,exp:8,sig:24,width:8},
    {op:'bit_vector',bits:bits(0xffc01234n,32)},{op:'fp_to_bit_vector',arg:2,exp:8,sig:24,width:8},
    {op:'binary',kind:'eq',lhs:1,rhs:3},{op:'bit_vector',bits:bits(42n,8)},
    {op:'binary',kind:'eq',lhs:1,rhs:5}],assertions:[{node:4},{node:6}]};
  const planned=query({op:'plan',source}),signature=planned.function_signatures?.[0];
  assert(planned.status==='ok','completion discovery plan');
  assert(planned.function_signatures.length===1&&signature.completion===true&&signature.params[0].kind==='float'&&signature.result.width===8,'one shared typed completion');
  const model=value=>[{function_name:signature.name,interpretation:{params:signature.params,result:signature.result,
    default:{kind:'bit_vector',bits:bits(0n,8)},entries:[{arguments:[{kind:'bit_vector',bits:bits(0x7fc00000n,32)}],value:{kind:'bit_vector',bits:bits(value,8)}}]}}];
  let last;
  for(const plan of [{kind:'full'},{kind:'support',targets:[6]},{kind:'exact',targets:[6]}]) {
    last=query({op:'replay',source,plan,functions:model(42n),expected_source_sha256:planned.source_sha256});
    assert(last.status==='verified','shared NaN completion replay');
    assert(last.original_terms_checked===2,'every original completion assertion checked');
    assert(query({op:'replay',source,plan}).status==='unknown','missing completion stays unknown');
    const wrong=query({op:'replay',source,plan,functions:model(7n)});
    assert(wrong.status==='rejected'&&wrong.reason==='unsatisfied_original_term','incorrect completion model rejected');
  }
  assert(last.source_sha256===planned.source_sha256,'generated functions preserve source digest');
  const half=(((1n<<62n)-1n)<<2n)|2n;
  for(const [mode,positive,negative] of modes) {
    for(const [value,expected] of [[half,positive],[half|(1n<<65n),negative]]) {
      const wide={construction_limits:limits,nodes:[{op:'float_variable',name:'x',exp:63,sig:3},
        {op:'fp_to_bit_vector',arg:0,exp:63,sig:3,width:8,signed:true,rounding:mode},
        {op:'bit_vector',bits:bits(expected,8)},{op:'binary',kind:'eq',lhs:1,rhs:2}],assertions:[{node:3}]};
      const discovered=query({op:'plan',source:wide}).function_signatures[0];
      const replay=query({op:'replay',source:wide,bindings:[{node:0,value:{kind:'bit_vector',bits:bits(value,66)}}],
        functions:[{function_name:discovered.name,interpretation:{params:discovered.params,result:discovered.result,default:{kind:'bit_vector',bits:bits(99n,8)}}}]});
      assert(replay.status==='verified','source exponent63 conversion replay');
      assert(replay.original_terms_checked===1,'wide exponent original assertion checked');
    }
  }
  const invalid=fields=>ir({op:'build',limits,nodes:[{op:'bit_vector',bits:bits(0n,32)},
    {op:'fp_to_bit_vector',arg:0,exp:8,sig:24,width:8,...fields}]});
  for(const fields of [{width:0},{sig:1},{exp:5,sig:11},{rounding:'invalid'}])
    assert(invalid(fields).status==='error','invalid FP-to-integer request rejected');
  for(const [exp,sig,width,reason] of [[8,24,128,'native_fp_to_integer_conversion_declined'],
    [64,3,8,'native_fp_to_integer_exponent_limit']]) {
    const result=convert(0n,exp,sig,width);
    assert(result.status==='unknown','conversion resource range declined');
    assert(result.reason===reason,'conversion resource decline classified');
  }
  const registry=ir({op:'build',limits,functions:[{name:'f',params:[{kind:'bool'}],result:{kind:'bool'}}],
    nodes:[{op:'bit_vector',bits:bits(0n,32)},
      {op:'fp_to_bit_vector',arg:0,exp:8,sig:24,width:8},
      {op:'fp_to_bit_vector',arg:0,exp:8,sig:24,width:8},
      {op:'fp_to_bit_vector',arg:0,exp:8,sig:24,width:8,signed:true},
      {op:'fp_to_bit_vector',arg:0,exp:8,sig:24,width:8,rounding:'toward_zero'}]});
  const rows=registry.function_signatures,names=rows.slice(1).map(row=>row.name);
  assert(registry.status==='ok'&&rows.length===4&&rows[0].name==='f'&&rows[0].function===0&&rows.slice(1).every(row=>row.completion===true),'user indices preserved and completion distinctions retained');
  assert(names.every((name,index)=>index===0||names[index-1]<name),'completion names sorted and unique');
  assert(ir({op:'build',nodes:[{op:'bit_vector',bits:bits(0n,32)},
    {op:'fp_to_bit_vector',arg:0,exp:8,sig:24,width:8}]}).reason==='ir_depth_limit','conversion admission precedes native terms');
  assert(ir({op:'build',limits,functions:[{name:signature.name,params:signature.params,result:signature.result}],
    nodes:source.nodes}).status==='error','completion namespace collision rejected');
  return checks;
}
