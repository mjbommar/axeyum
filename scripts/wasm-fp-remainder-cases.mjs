/* Exact encoded expectations, including quotient ties and exceptional values. */
export function checkFPRemainder(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const ir=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const caps=ir({op:'capabilities'}),limits=caps.construction_limits.ceilings;
  const bits=(value,width)=>value.toString(2).padStart(width,'0');
  assert(caps.nodes.includes('fp_remainder'),'remainder capability');
  for(const [exp,sig] of [[5,11],[8,24],[11,53]]) {
    const e=BigInt(exp),s=BigInt(sig),bias=(1n<<(e-1n))-1n;
    const one=bias<<(s-1n),two=(bias+1n)<<(s-1n);
    const five=((bias+2n)<<(s-1n))|(1n<<(s-3n));
    const seven=((bias+2n)<<(s-1n))|(3n<<(s-3n));
    const sign=1n<<(e+s-1n),inf=((1n<<e)-1n)<<(s-1n),nan=inf|(1n<<(s-2n));
    for(const [x,y,want] of [[seven,two,sign|one],[five,two,one],[sign|seven,two,one],
      [sign,two,sign],[one,inf,one],[inf,two,nan],[one,0n,nan]]) {
      const result=ir({op:'build',limits,nodes:[{op:'bit_vector',bits:bits(x,exp+sig)},
        {op:'bit_vector',bits:bits(y,exp+sig)},{op:'fp_remainder',lhs:0,rhs:1,exp,sig}]});
      const row=result.nodes?.[2];
      assert(result.status==='ok','remainder construction');
      assert(row.sort.kind==='float'&&row.sort.exp===exp&&row.sort.sig===sig,'remainder sort');
      assert(row.evaluation.value.bits===bits(want,exp+sig),'exact remainder bits');
    }
  }
  const source={construction_limits:limits,nodes:[{op:'float_variable',name:'x',exp:8,sig:24},
    {op:'bit_vector',bits:bits(0x40000000n,32)},{op:'fp_remainder',lhs:0,rhs:1,exp:8,sig:24},
    {op:'bit_vector',bits:bits(0xbf800000n,32)},{op:'float_from_bits',arg:3,exp:8,sig:24},
    {op:'binary',kind:'eq',lhs:2,rhs:4}],assertions:[{node:5}]};
  for(const [value,status] of [[0x40e00000n,'verified'],[0x40a00000n,'rejected']]) {
    const result=query({op:'replay',source,bindings:[{node:0,value:{kind:'bit_vector',bits:bits(value,32)}}]});
    assert(result.status===status,'original remainder assertion replay');
    assert(typeof result.source_sha256==='string','remainder source digest');
  }
  for(const [exp,sig] of [[2,3],[8,8],[15,113],[63,3]]) {
    const result=ir({op:'build',limits,nodes:[{op:'bit_vector',bits:bits(0n,exp+sig)},
      {op:'fp_remainder',lhs:0,rhs:0,exp,sig}]});
    assert(result.status==='unknown','unvalidated format decline');
    assert(result.reason==='native_fp_remainder_format_declined','format decline reason');
  }
  for(const field of ['depth','native_nodes','cumulative_bits','work']) {
    const result=ir({op:'build',limits:{...limits,[field]:1},nodes:[
      {op:'bit_vector_variable',name:'x',width:64},{op:'fp_remainder',lhs:0,rhs:0,exp:11,sig:53}]});
    assert(result.status==='unknown','remainder construction reservation');
  }
  return checks;
}
