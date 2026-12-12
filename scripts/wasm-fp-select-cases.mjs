/* Exact ordering and explicit SMT-LIB opposite-zero completion choices. */
export function checkFPSelect(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const ir=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const query=request=>JSON.parse(wasm.query_json(JSON.stringify(request)));
  const caps=ir({op:'capabilities'}),limits=caps.construction_limits.ceilings;
  const bits=(value,width)=>value.toString(2).padStart(width,'0');
  assert(caps.nodes.includes('fp_select'),'selection capability');
  let lastSource,lastSignatures;
  for(const [exp,sig] of [[5,11],[8,24],[11,53]]) {
    const e=BigInt(exp),s=BigInt(sig),bias=(1n<<(e-1n))-1n;
    const one=bias<<(s-1n),two=(bias+1n)<<(s-1n),sign=1n<<(e+s-1n);
    const inf=((1n<<e)-1n)<<(s-1n),nan=inf|(1n<<(s-2n));
    for(const kind of ['min','max'])for(const [x,y,lo,hi] of [
      [one,two,one,two],[sign|one,one,sign|one,one],[nan,one,one,one],[inf,two,two,inf]]) {
      const result=ir({op:'build',limits,nodes:[{op:'bit_vector',bits:bits(x,exp+sig)},
        {op:'bit_vector',bits:bits(y,exp+sig)},{op:'fp_select',kind,lhs:0,rhs:1,exp,sig}]});
      const row=result.nodes?.[2];
      assert(result.status==='ok','selection ground construction');
      assert(row.sort.kind==='float'&&row.sort.exp===exp&&row.sort.sig===sig,'selection result sort');
      assert(row.evaluation.value.bits===bits(kind==='min'?lo:hi,exp+sig),'selection exact bits');
    }
    const source={construction_limits:limits,nodes:[
      {op:'bit_vector',bits:bits(0n,exp+sig)},{op:'bit_vector',bits:bits(sign,exp+sig)},
      {op:'fp_select',kind:'min',lhs:0,rhs:1,exp,sig},{op:'fp_select',kind:'min',lhs:1,rhs:0,exp,sig},
      {op:'fp_select',kind:'max',lhs:0,rhs:1,exp,sig},
      {op:'float_from_bits',arg:0,exp,sig},{op:'float_from_bits',arg:1,exp,sig},
      {op:'binary',kind:'eq',lhs:2,rhs:6},{op:'binary',kind:'eq',lhs:3,rhs:5},
      {op:'binary',kind:'eq',lhs:4,rhs:5},{op:'fp_select',kind:'min',lhs:0,rhs:1,exp,sig},
      {op:'binary',kind:'eq',lhs:2,rhs:10}],assertions:[{node:7},{node:8},{node:9},{node:11}]};
    const plan=query({op:'plan',source}),signatures=plan.function_signatures;
    assert(plan.status==='ok','selection plan');
    assert(signatures.length===4,'deduplicated ordered-pair and flavor signatures');
    assert(signatures.every(row=>row.completion===true&&row.params.length===0&&row.result.kind==='bit_vector'&&row.result.width===1),'nullary BV1 completion sorts');
    for(const [correct,status] of [[true,'verified'],[false,'rejected']]) {
      const functions=signatures.map(row=>({function_name:row.name,interpretation:{params:[],result:row.result,
        default:{kind:'bit_vector',bits:correct&&row.name.includes('.min.')&&row.name.endsWith('.pos_neg')?'1':'0'}}}));
      const replay=query({op:'replay',source,functions});
      assert(replay.status===status,'zero choices preserve ordered pairs and operator independence');
      assert(replay.source_sha256===plan.source_sha256,'selection source digest');
    }
    lastSource=source;lastSignatures=signatures;
  }
  for(const [exp,sig] of [[4,4],[2,2]]) {
    const result=ir({op:'build',limits,nodes:[{op:'bit_vector',bits:bits(0n,exp+sig)},
      {op:'fp_select',kind:'min',lhs:0,rhs:0,exp,sig}]});
    assert(result.status==='unknown','non-IEEE selection decline');
    assert(result.reason==='native_fp_select_format_declined','selection format reason');
  }
  const row=lastSignatures[0];
  assert(ir({op:'build',limits,functions:[{name:row.name,params:[],result:row.result}],nodes:lastSource.nodes}).status==='error','selection completion collision');
  assert(query({op:'replay',source:lastSource}).status==='unknown','missing zero choices remain unknown');
  for(const field of ['depth','native_nodes']) {
    assert(ir({op:'build',limits:{...limits,[field]:1},nodes:lastSource.nodes}).status==='unknown','selection preconstruction account');
  }
  return checks;
}
