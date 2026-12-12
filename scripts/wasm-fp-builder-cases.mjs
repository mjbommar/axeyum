/* Finite IEEE checks over every encoding of format (2,3). */
export function checkFPBuilders(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const call=nodes=>JSON.parse(wasm.ir_json(JSON.stringify({op:'build',nodes})));
  const unary=['is_nan','is_infinite','is_zero','is_subnormal','is_normal','is_negative','is_positive','abs','neg'];
  const binary=['eq','lt','leq','gt','geq'];
  const caps=JSON.parse(wasm.ir_json('{"op":"capabilities"}'));
  assert(JSON.stringify(caps.fp_unary)===JSON.stringify(unary),'FP unary population');
  assert(JSON.stringify(caps.fp_binary)===JSON.stringify(binary),'FP binary population');
  const bits=n=>n.toString(2).padStart(5,'0');
  const value=n=>{
    const e=(n>>2)&3,f=n&3;
    const magnitude=e===3?(f===0?Infinity:NaN):e===0?f:(4+f)*2**(e-1);
    return (n&16)?-magnitude:magnitude;
  };
  for(let n=0;n<32;n++) {
    const e=(n>>2)&3,f=n&3,nan=e===3&&f!==0;
    const expected=[nan,e===3&&f===0,e===0&&f===0,e===0&&f!==0,e!==0&&e!==3,
      !!(n&16)&&!nan,!(n&16)&&!nan,bits(nan?14:n&15),bits(nan?14:n^16)];
    const result=call([{op:'bit_vector',bits:bits(n)},
      ...unary.map(kind=>({op:'fp_unary',kind,exp:2,sig:3,arg:0}))]);
    assert(result.status==='ok','FP unary construction');
    unary.forEach((kind,i)=>{
      const row=result.nodes[i+1];
      assert(row.evaluation.status==='ok',`FP unary evaluation ${kind}`);
      assert(i<7?row.evaluation.value.value===expected[i]:row.evaluation.value.bits===expected[i],`FP unary ${kind} ${n}`);
    });
  }
  for(let a=0;a<32;a++)for(let b=0;b<32;b++) {
    const x=value(a),y=value(b),expected=[x===y,x<y,x<=y,x>y,x>=y];
    const result=call([{op:'bit_vector',bits:bits(a)},{op:'bit_vector',bits:bits(b)},
      ...binary.map(kind=>({op:'fp_binary',kind,exp:2,sig:3,lhs:0,rhs:1}))]);
    assert(result.status==='ok','FP comparison construction');
    binary.forEach((kind,i)=>assert(result.nodes[i+2].evaluation.value.value===expected[i],`FP ${kind} ${a} ${b}`));
  }
  return checks;
}
