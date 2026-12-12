/* Exact rational inputs and encoded expected results; no host float parser. */
export function checkFPRational(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const ir=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const caps=ir({op:'capabilities'}),limits=caps.construction_limits.ceilings;
  const bits=(value,width)=>value.toString(2).padStart(width,'0');
  const node=(numerator,denominator,exp=8,sig=24,rounding='nearest_even')=>
    ({op:'fp_from_rational',numerator:String(numerator),denominator:String(denominator),exp,sig,rounding});
  const convert=(...args)=>ir({op:'build',limits,nodes:[node(...args)]});
  const huge=1n<<200n;
  assert(caps.nodes.includes('fp_from_rational'),'rational conversion capability');
  for(const [num,den,exp,sig,expected] of [[1n,3n,8,24,0x3eaaaaabn],
    [-2n,-6n,8,24,0x3eaaaaabn],[0n,huge,8,24,0n],
    [huge,1n,11,53,1223n<<52n],[1n,huge,8,24,0n]]) {
    const result=convert(num,den,exp,sig),row=result.nodes?.[0];
    assert(result.status==='ok','rational conversion construction');
    assert(row.sort.kind==='float'&&row.sort.exp===exp&&row.sort.sig===sig,'rational destination format');
    assert(row.evaluation.value.bits===bits(expected,exp+sig),'rational exact rounded bits');
  }
  for(const [mode,positiveOutward,negativeOutward] of [['nearest_even',false,false],
    ['nearest_away',false,false],['toward_zero',false,false],['toward_positive',true,false],
    ['toward_negative',false,true]]) {
    for(const [negative,outward] of [[false,positiveOutward],[true,negativeOutward]]) {
      for(const [numerator,expectedMagnitude] of [[1n,outward?1n:0n],
        [huge+1n,0x3f800000n|(outward?1n:0n)]]) {
        const result=convert(negative?-numerator:numerator,huge,8,24,mode);
        const expected=expectedMagnitude|(negative?0x80000000n:0n);
        assert(result.status==='ok',`promoted rational ${mode}`);
        assert(result.nodes[0].evaluation.value.bits===bits(expected,32),`signed promoted rounding ${mode}`);
      }
    }
  }
  const source={construction_limits:limits,nodes:[node(1n,3n),
    {op:'float_variable',name:'x',exp:8,sig:24},{op:'binary',kind:'eq',lhs:0,rhs:1}],
    assertions:[{node:2}]};
  const replay=value=>query({op:'replay',source,bindings:[{node:1,value:{kind:'bit_vector',bits:bits(value,32)}}]});
  const positive=replay(0x3eaaaaabn);
  assert(positive.status==='verified','original rational conversion replay');
  assert(positive.original_terms_checked===1,'original rational assertion checked');
  const negative=replay(0n);
  assert(negative.status==='rejected'&&negative.reason==='unsatisfied_original_term','false rounded value rejected');
  for(const args of [['x','3'],['1','0'],['1','+3'],['1','3',8,1]])
    assert(convert(...args).status==='error','invalid rational conversion rejected');
  const declined=convert(1n,3n,63,2);
  assert(declined.status==='unknown','rational exponent decline');
  assert(declined.reason==='native_fp_rational_exponent_limit','rational exponent decline classified');
  assert(ir({op:'build',limits:{work:0},nodes:[node(1n,3n)]}).reason==='ir_work_limit','rational admission precedes conversion');
  const normalized=ir({op:'build',limits,nodes:[node(1n,3n),node(-2n,-6n)]});
  assert(normalized.status==='ok'&&normalized.nodes[0].evaluation.value.bits===normalized.nodes[1].evaluation.value.bits,'normalized rational conversions agree');
  return checks;
}
