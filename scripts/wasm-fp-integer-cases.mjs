/* Numeric BV-to-FP conversion; integer encodings avoid host float oracles. */
export function checkFPInteger(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const ir=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const caps=ir({op:'capabilities'}),limits=caps.construction_limits.ceilings;
  const bits=(value,width)=>value.toString(2).padStart(width,'0');
  const convert=(value,width,exp,sig,signed=false,rounding='nearest_even')=>
    ir({op:'build',limits,nodes:[{op:'bit_vector',bits:bits(value,width)},
      {op:'fp_from_bit_vector',arg:0,width,exp,sig,signed,rounding}]});
  assert(caps.nodes.includes('fp_from_bit_vector'),'integer conversion capability');
  for(const [value,signed,expected] of [[5n,false,0x40a00000n],[251n,true,0xc0a00000n],
    [128n,true,0xc3000000n],[255n,false,0x437f0000n],[0n,true,0n]]) {
    const result=convert(value,8,8,24,signed),row=result.nodes?.at(-1);
    assert(result.status==='ok','integer conversion construction');
    assert(row.sort.kind==='float'&&row.sort.exp===8&&row.sort.sig===24,'integer conversion destination');
    assert(row.evaluation.value.bits===bits(expected,32),'integer conversion exact bits');
  }
  for(const [mode,positiveUp,negativeUp] of [['nearest_even',false,false],
    ['nearest_away',true,true],['toward_zero',false,false],['toward_positive',true,false],
    ['toward_negative',false,true]]) {
    for(const [value,signed,up] of [[5n,false,positiveUp],[251n,true,negativeUp]]) {
      const result=convert(value,8,15,2,signed,mode);
      const expected=((16383n+2n)<<1n)|(up?1n:0n)|(signed?1n<<16n:0n);
      assert(result.status==='ok',`integer signed tie ${mode}`);
      assert(result.nodes.at(-1).evaluation.value.bits===bits(expected,17),`integer tie bits ${mode}`);
    }
  }
  for(const [mode,expected] of [['nearest_even',12n],['toward_zero',11n]]) {
    const result=convert(255n,8,2,3,false,mode);
    assert(result.status==='ok','integer overflow conversion');
    assert(result.nodes.at(-1).evaluation.value.bits===bits(expected,5),'directed overflow bits');
  }
  const source={construction_limits:limits,nodes:[{op:'bit_vector_variable',name:'x',width:8},
    {op:'fp_from_bit_vector',arg:0,width:8,exp:8,sig:24,signed:true},
    {op:'bit_vector',bits:bits(0xc0a00000n,32)},{op:'float_from_bits',arg:2,exp:8,sig:24},
    {op:'binary',kind:'eq',lhs:1,rhs:3}],assertions:[{node:4}]};
  const replay=value=>query({op:'replay',source,bindings:[{node:0,value:{kind:'bit_vector',bits:bits(value,8)}}]});
  const positive=replay(251n);
  assert(positive.status==='verified','original integer conversion replay');
  assert(positive.original_terms_checked===1,'original integer assertion checked');
  const negative=replay(5n);
  assert(negative.status==='rejected'&&negative.reason==='unsatisfied_original_term','false signed assignment rejected');
  const invalid=fields=>ir({op:'build',limits,nodes:[{op:'bit_vector',bits:'00000101'},
    {op:'fp_from_bit_vector',arg:0,width:8,exp:8,sig:24,...fields}]});
  for(const fields of [{width:0},{width:7},{sig:1},{rounding:'invalid'}])
    assert(invalid(fields).status==='error','invalid integer conversion rejected');
  for(const [width,exp,sig,reason] of [[8,63,2,'native_fp_integer_exponent_limit'],
    [128,8,24,'native_fp_integer_conversion_declined']]) {
    const result=convert(0n,width,exp,sig);
    assert(result.status==='unknown','integer conversion resource decline');
    assert(result.reason===reason,'integer conversion decline classified');
  }
  assert(ir({op:'build',nodes:[{op:'bit_vector',bits:'00000101'},
    {op:'fp_from_bit_vector',arg:0,width:8,exp:8,sig:24}]}).reason==='ir_depth_limit','integer conversion admission precedes construction');
  return checks;
}
