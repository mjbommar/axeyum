/* Exact rational expectations and explicit Real-valued completion models. */
export function checkFPToReal(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const ir=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const caps=ir({op:'capabilities'}),limits=caps.construction_limits.ceilings;
  const bits=(value,width)=>value.toString(2).padStart(width,'0');
  const real=(numerator,denominator=1n)=>({kind:'real',numerator:String(numerator),denominator:String(denominator)});
  const convert=(value,exp=8,sig=24)=>ir({op:'build',limits,nodes:[{op:'bit_vector',bits:bits(value,exp+sig)},
    {op:'fp_to_real',arg:0,exp,sig}]});
  assert(caps.nodes.includes('fp_to_real'),'FP-to-Real capability');
  for(const [value,exp,sig,n,d] of [[0x3fc00000n,8,24,3n,2n],[0xbfc00000n,8,24,-3n,2n],
    [0x80000000n,8,24,0n,1n],[16368n<<112n,15,113,1n,32768n],[1n<<23n,8,24,1n,1n<<126n]]) {
    const result=convert(value,exp,sig),row=result.nodes?.[1];
    assert(result.status==='ok','exact FP Real construction');
    assert(row.sort.kind==='real','Real result sort');
    assert(row.evaluation.value.numerator===String(n)&&row.evaluation.value.denominator===String(d),'exact reduced Real components');
  }
  const customHalf=(((1n<<61n)-1n)<<2n)|2n|(1n<<64n);
  const assigned=[[0n,8,24,0n,1n,'verified'],[0x8000000000000000n,11,53,0n,1n,'verified'],
    [(16383n<<112n)|1n,15,113,(1n<<112n)+1n,1n<<112n,'verified'],
    [0x3ff8000000000000n,11,53,3n,2n,'verified'],[16368n<<112n,15,113,1n,32768n,'verified'],
    [customHalf,62,3,-3n,2n,'verified'],[0x7f800000n,8,24,7n,1n,'verified'],
    [0xff800000n,8,24,7n,1n,'verified'],[0x7fc00000n,8,24,7n,1n,'verified'],
    [1n,15,113,7n,1n,'unknown']];
  for(const [value,exp,sig,n,d,status] of assigned) {
    const source={construction_limits:limits,nodes:[{op:'float_variable',name:'x',exp,sig},
      {op:'fp_to_real',arg:0,exp,sig},{op:'real',numerator:String(n),denominator:String(d)},
      {op:'binary',kind:'eq',lhs:1,rhs:2}],assertions:[{node:3}]};
    const planned=query({op:'plan',source}),signature=planned.function_signatures?.[0];
    assert(planned.status==='ok','assigned Real bridge plan');
    assert(signature.completion===true&&signature.params[0].exp===exp&&signature.params[0].sig===sig&&signature.result.kind==='real','typed Real completion signature');
    const result=query({op:'replay',source,bindings:[{node:0,value:{kind:'bit_vector',bits:bits(value,exp+sig)}}],
      functions:[{function_name:signature.name,interpretation:{params:signature.params,result:signature.result,default:real(7n)}}]});
    assert(result.status===status,'assigned FP Real replay or numeric decline');
    assert(status==='verified'?result.original_terms_checked===1:result.reason==='native_evaluation_declined','original assertion checked or finite numeric decline preserved');
  }
  const source={construction_limits:limits,nodes:[{op:'bit_vector',bits:bits(0x7fc00000n,32)},
    {op:'fp_to_real',arg:0,exp:8,sig:24},{op:'bit_vector',bits:bits(0xffc01234n,32)},
    {op:'fp_to_real',arg:2,exp:8,sig:24},{op:'binary',kind:'eq',lhs:1,rhs:3},
    {op:'real',numerator:'7',denominator:'1'},{op:'binary',kind:'eq',lhs:1,rhs:5}],assertions:[{node:4},{node:6}]};
  const planned=query({op:'plan',source}),signature=planned.function_signatures[0];
  assert(planned.status==='ok'&&planned.function_signatures.length===1,'NaN Real completion deduplicated');
  const model=value=>[{function_name:signature.name,interpretation:{params:signature.params,result:signature.result,default:real(0n),
    entries:[{arguments:[{kind:'bit_vector',bits:bits(0x7fc00000n,32)}],value:real(value)}]}}];
  let last;
  for(const plan of [{kind:'full'},{kind:'support',targets:[6]},{kind:'exact',targets:[6]}]) {
    last=query({op:'replay',source,plan,functions:model(7n),expected_source_sha256:planned.source_sha256});
    assert(last.status==='verified','shared NaN Real model replay');
    assert(last.original_terms_checked===2,'all original Real assertions checked');
    assert(query({op:'replay',source,plan}).status==='unknown','missing Real completion remains unknown');
    const wrong=query({op:'replay',source,plan,functions:model(9n)});
    assert(wrong.status==='rejected'&&wrong.reason==='unsatisfied_original_term','incorrect Real completion rejected');
  }
  const invalid=fields=>ir({op:'build',limits,nodes:[{op:'bit_vector',bits:bits(0n,32)},{op:'fp_to_real',arg:0,exp:8,sig:24,...fields}]});
  for(const fields of [{sig:1},{exp:5,sig:11},{exp:1}])
    assert(invalid(fields).status==='error','invalid Real bridge input rejected');
  for(const [exp,sig,reason] of [[63,3,'native_fp_to_real_exponent_limit'],[4,4,'native_fp_to_real_format_declined']]) {
    const result=convert(0n,exp,sig);
    assert(result.status==='unknown','unsupported Real bridge format declined');
    assert(result.reason===reason,'Real bridge decline classified');
  }
  assert(ir({op:'build',nodes:[{op:'bit_vector',bits:bits(0n,32)},{op:'fp_to_real',arg:0,exp:8,sig:24}]}).reason==='ir_depth_limit','Real bridge admission precedes construction');
  const mixed={construction_limits:limits,nodes:[{op:'bit_vector',bits:bits(0x7fc00000n,32)},
    {op:'fp_to_real',arg:0,exp:8,sig:24},{op:'real',numerator:'7',denominator:'1'},
    {op:'binary',kind:'eq',lhs:1,rhs:2},{op:'fp_to_bit_vector',arg:0,exp:8,sig:24,width:8},
    {op:'bit_vector',bits:bits(42n,8)},{op:'binary',kind:'eq',lhs:4,rhs:5}],assertions:[{node:3},{node:6}]};
  const discovered=query({op:'plan',source:mixed}).function_signatures;
  assert(discovered.length===2&&discovered.every(row=>row.completion===true),'mixed completion signatures');
  const result=query({op:'replay',source:mixed,functions:discovered.map(row=>({function_name:row.name,
    interpretation:{params:row.params,result:row.result,default:row.result.kind==='real'?real(7n):{kind:'bit_vector',bits:bits(42n,8)}}}))});
  assert(result.status==='verified','mixed Real/BV completion replay');
  assert(result.original_terms_checked===2,'mixed original assertions checked');
  assert(ir({op:'build',limits,functions:[{name:signature.name,params:signature.params,result:signature.result}],nodes:source.nodes}).status==='error','Real completion namespace collision rejected');
  assert(last.source_sha256===planned.source_sha256,'Real completion preserves source digest');
  return checks;
}
