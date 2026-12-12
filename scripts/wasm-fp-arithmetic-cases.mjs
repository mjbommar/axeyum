/* Exact encoded examples; no host floating-point parser or rounding oracle. */
export function checkFPArithmetic(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const ir=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const caps=ir({op:'capabilities'}),limits=caps.construction_limits.ceilings;
  const kinds=['add','sub','mul','div','sqrt','fma','round_to_integral'];
  const modes=['nearest_even','nearest_away','toward_zero','toward_positive','toward_negative'];
  const bits=value=>value.toString(2).padStart(32,'0');
  assert(JSON.stringify(caps.fp_arithmetic)===JSON.stringify(kinds),'arithmetic kind population');
  assert(JSON.stringify(caps.fp_rounding)===JSON.stringify(modes),'rounding population');
  const cases=[['add',[0x3f800000,0x3f800000],0x40000000],
    ['sub',[0x40000000,0x3f800000],0x3f800000],
    ['mul',[0x40000000,0x40000000],0x40800000],
    ['div',[0x40000000,0x40000000],0x3f800000],
    ['sqrt',[0x40800000],0x40000000],
    ['fma',[0x40000000,0x40000000,0x3f800000],0x40a00000],
    ['round_to_integral',[0x3fc00000],0x40000000]];
  for(const [kind,values,expected] of cases) {
    const nodes=values.map(value=>({op:'bit_vector',bits:bits(value)}));
    nodes.push({op:'fp_arithmetic',kind,exp:8,sig:24,arguments:values.map((_,i)=>i)});
    const result=ir({op:'build',nodes,limits}),row=result.nodes?.at(-1);
    assert(result.status==='ok',`arithmetic ${kind} construction`);
    assert(row.sort.kind==='float'&&row.sort.exp===8&&row.sort.sig===24,`arithmetic ${kind} sort`);
    assert(row.evaluation.value.bits===bits(expected),`arithmetic ${kind} exact value`);
  }
  for(const [rounding,positive,negative] of [
    ['nearest_even',0x40000000,0xc0000000],['nearest_away',0x40000000,0xc0000000],
    ['toward_zero',0x3f800000,0xbf800000],['toward_positive',0x40000000,0xbf800000],
    ['toward_negative',0x3f800000,0xc0000000]]) {
    for(const [input,expected] of [[0x3fc00000,positive],[0xbfc00000,negative]]) {
      const result=ir({op:'build',limits,nodes:[{op:'bit_vector',bits:bits(input)},
        {op:'fp_arithmetic',kind:'round_to_integral',exp:8,sig:24,arguments:[0],rounding}]});
      assert(result.status==='ok',`rounding ${rounding} construction`);
      assert(result.nodes[1].evaluation.value.bits===bits(expected),`rounding ${rounding} signed value`);
    }
  }
  {
    const one=(2047*4).toString(2).padStart(15,'0');
    const result=ir({op:'build',limits,nodes:[{op:'bit_vector',bits:one},
      {op:'float_from_bits',arg:0,exp:12,sig:3},
      {op:'fp_arithmetic',kind:'div',exp:12,sig:3,arguments:[1,1]}]});
    assert(result.status==='ok','typed exact division fallback');
    assert(result.nodes[2].sort.kind==='float','typed division result');
    assert(result.nodes[2].evaluation.value.bits===one,'typed exact division value');
  }
  const source={construction_limits:limits,nodes:[{op:'float_variable',name:'x',exp:8,sig:24},
    {op:'bit_vector',bits:bits(0x3f800000)},
    {op:'fp_arithmetic',kind:'add',exp:8,sig:24,arguments:[0,1]},
    {op:'bit_vector',bits:bits(0x40000000)},{op:'float_from_bits',arg:3,exp:8,sig:24},
    {op:'binary',kind:'eq',lhs:2,rhs:4}],assertions:[{node:5}]};
  const replay=query({op:'replay',source,bindings:[{node:0,value:{kind:'bit_vector',bits:bits(0x3f800000)}}]});
  assert(replay.status==='verified','arithmetic original replay');
  assert(replay.original_terms_checked===1,'original arithmetic assertion checked');
  const rejected=query({op:'replay',source,bindings:[{node:0,value:{kind:'bit_vector',bits:bits(0)}}]});
  assert(rejected.status==='rejected'&&rejected.reason==='unsatisfied_original_term','false arithmetic assignment explicitly rejected');
  assert(ir({op:'build',nodes:[{op:'bit_vector',bits:bits(0x3f800000)},
    {op:'fp_arithmetic',kind:'add',exp:8,sig:24,arguments:[0,0]}]}).reason==='ir_depth_limit','arithmetic expansion admitted before construction');
  assert(ir({op:'build',limits,nodes:[{op:'fp_arithmetic',kind:'add',exp:8,sig:24,arguments:[]}]}).status==='error','arithmetic arity rejected');
  const declined=ir({op:'build',limits,nodes:[{op:'bit_vector_variable',name:'x',width:15},
    {op:'fp_arithmetic',kind:'add',exp:12,sig:3,arguments:[0,0]}]});
  assert(declined.status==='unknown','native format decline retained');
  assert(declined.reason==='native_fp_arithmetic_declined','native arithmetic decline classified');
  assert(ir({op:'build',limits,nodes:[{op:'fp_arithmetic',kind:'sqrt',exp:8,sig:24,arguments:[0],rounding:'invalid'}]}).status==='error','unknown rounding mode rejected');
  return checks;
}
