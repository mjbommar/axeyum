/* Encoded conversion examples use integer bit patterns, never host float rounding. */
export function checkFPConversion(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const ir=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const caps=ir({op:'capabilities'}),limits=caps.construction_limits.ceilings;
  const bits=(value,width)=>value.toString(2).padStart(width,'0');
  const convert=(se,ss,e,s,value,rounding='nearest_even',typed=false)=>{
    const nodes=[{op:'bit_vector',bits:bits(value,se+ss)}];
    if(typed)nodes.push({op:'float_from_bits',arg:0,exp:se,sig:ss});
    nodes.push({op:'fp_convert',arg:nodes.length-1,source_exp:se,source_sig:ss,exp:e,sig:s,rounding});
    return ir({op:'build',limits,nodes});
  };
  assert(caps.nodes.includes('fp_convert'),'conversion capability');
  for(const [se,ss,e,s,input,expected] of [
    [8,24,11,53,0x3fc00000n,0x3ff8000000000000n],
    [11,53,8,24,0x3ff8000000000000n,0x3fc00000n],
    [15,113,11,53,16383n<<112n,0x3ff0000000000000n],
    [63,3,10,2,(((1n<<62n)-1n)<<2n)|1n,511n<<1n]]) {
    const result=convert(se,ss,e,s,input),row=result.nodes?.at(-1);
    assert(result.status==='ok','exact conversion construction');
    assert(row.sort.kind==='float'&&row.sort.exp===e&&row.sort.sig===s,'destination format');
    assert(row.evaluation.value.bits===bits(expected,e+s),'exact converted bits');
  }
  for(const [mode,positiveUp,negativeUp] of [
    ['nearest_even',false,false],['nearest_away',true,true],['toward_zero',false,false],
    ['toward_positive',true,false],['toward_negative',false,true]]) {
    for(const [negative,up] of [[false,positiveUp],[true,negativeUp]]) {
      const input=(511n<<2n)|1n|(negative?1n<<12n:0n);
      const expected=(16383n<<1n)|(up?1n:0n)|(negative?1n<<16n:0n);
      const result=convert(10,3,15,2,input,mode);
      assert(result.status==='ok',`signed quarter conversion ${mode}`);
      assert(result.nodes.at(-1).evaluation.value.bits===bits(expected,17),`signed quarter rounding ${mode}`);
    }
  }
  for(const [input,expected] of [[0n,0n],[0x80000000n,0x8000000000000000n],
    [0x7f800000n,0x7ff0000000000000n],[0xff800000n,0xfff0000000000000n],
    [0xffc01234n,0x7ff8000000000000n]]) {
    const result=convert(8,24,11,53,input,'nearest_even',true);
    assert(result.status==='ok','typed special-value conversion');
    assert(result.nodes.at(-1).evaluation.value.bits===bits(expected,64),'typed special-value bits');
  }
  const source={construction_limits:limits,nodes:[{op:'float_variable',name:'x',exp:8,sig:24},
    {op:'fp_convert',arg:0,source_exp:8,source_sig:24,exp:11,sig:53},
    {op:'bit_vector',bits:bits(0x3ff8000000000000n,64)},
    {op:'float_from_bits',arg:2,exp:11,sig:53},
    {op:'binary',kind:'eq',lhs:1,rhs:3}],assertions:[{node:4}]};
  const replay=value=>query({op:'replay',source,bindings:[{node:0,value:{kind:'bit_vector',bits:bits(value,32)}}]});
  const positive=replay(0x3fc00000n);
  assert(positive.status==='verified','original conversion replay');
  assert(positive.original_terms_checked===1,'original conversion assertion checked');
  const negative=replay(0x40000000n);
  assert(negative.status==='rejected'&&negative.reason==='unsatisfied_original_term','false conversion assignment rejected');
  for(const [se,ss,e,s] of [[64,3,10,2],[10,3,63,2]]) {
    const result=convert(se,ss,e,s,0n);
    assert(result.status==='unknown','exponent resource decline');
    assert(result.reason==='native_fp_conversion_exponent_limit','exponent decline classified');
  }
  assert(convert(8,24,11,1,0n).status==='error','invalid format rejected');
  assert(ir({op:'build',limits,nodes:[{op:'bit_vector',bits:'0000'},
    {op:'fp_convert',arg:0,source_exp:8,source_sig:24,exp:11,sig:53}]}).status==='error','operand width mismatch rejected');
  const wide=convert(2,126,11,53,0n);
  assert(wide.status==='unknown','working-width resource decline');
  assert(wide.reason==='native_fp_conversion_declined','working-width decline classified');
  assert(ir({op:'build',nodes:[{op:'bit_vector',bits:bits(0n,32)},
    {op:'fp_convert',arg:0,source_exp:8,source_sig:24,exp:11,sig:53}]}).reason==='ir_depth_limit','conversion admission precedes construction');
  return checks;
}
