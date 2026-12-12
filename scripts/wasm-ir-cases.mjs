/* Finite independent BigInt comparisons for the request-owned native IR slice. */
export function checkTypedIR(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const call=nodes=>JSON.parse(wasm.ir_json(JSON.stringify({op:'build',nodes})));
  const capabilities=JSON.parse(wasm.ir_json('{"op":"capabilities"}'));
  const kinds=['and','or','xor','implies','eq','bv_and','bv_or','bv_xor','bv_nand','bv_nor','bv_xnor','bv_add','bv_sub','bv_mul','bv_udiv','bv_urem','bv_sdiv','bv_srem','bv_smod','bv_shl','bv_lshr','bv_ashr','bv_ult','bv_ule','bv_ugt','bv_uge','bv_slt','bv_sle','bv_sgt','bv_sge','bv_comp','int_add','int_sub','int_mul','int_div','int_mod','int_lt','int_le','int_gt','int_ge','bv_uaddo','bv_saddo','bv_usubo','bv_ssubo','bv_umulo','bv_smulo','real_add','real_sub','real_mul','real_div','real_lt','real_le','real_gt','real_ge'];
  assert(capabilities.status==='ok','IR capability status');
  assert(JSON.stringify(capabilities.binary)===JSON.stringify(kinds),'explicit primitive operation population');
  assert(JSON.stringify(capabilities.unary)===JSON.stringify(['not','bv_not','bv_neg','int_neg','int_abs','int_pow2','bv_nego','real_neg','int_to_real','real_to_int','real_is_int']),'explicit unary population');
  assert(JSON.stringify(capabilities.nodes)===JSON.stringify(['integer','integer_variable','bool','bit_vector','bool_variable','bit_vector_variable','unary','binary','ite','extract','concat','int_to_bit_vector','bit_vector_to_integer','zero_extend','sign_extend','rotate_left','rotate_right','repeat','coerce_bit_vector','real','real_variable','apply','float_from_bits','rounding_mode_from_bits','float_variable','rounding_mode_variable','fp_unary','fp_binary','fp_arithmetic','fp_convert','fp_from_bit_vector','fp_from_rational','fp_to_bit_vector','fp_to_real','fp_remainder','fp_select','string','string_variable','string_concat','string_length','sequence','sequence_variable','sequence_empty','sequence_unit','sequence_concat','sequence_length','array_variable','const_array','array_select','array_store']),'explicit node population');
  for(const a of [false,true])for(const b of [false,true]) {
    const ops=['and','or','xor','implies','eq'];
    const expected=[a&&b,a||b,a!==b,!a||b,a===b];
    const result=call([{op:'bool',value:a},{op:'bool',value:b},...ops.map(kind=>({op:'binary',kind,lhs:0,rhs:1})),{op:'unary',kind:'not',arg:0}]);
    assert(result.status==='ok','Boolean construction');
    for(let i=0;i<ops.length;i++)assert(result.nodes[i+2].evaluation.value.value===expected[i],`Boolean ${ops[i]}`);
    assert(result.nodes.at(-1).evaluation.value.value===!a,'Boolean negation');
  }
  for(const width of [1,7,128,129,257]) {
    const w=BigInt(width),modulus=1n<<w,mask=modulus-1n,sign=1n<<(w-1n);
    const signed=x=>x>=sign?x-modulus:x;
    const bits=x=>(x&mask).toString(2).padStart(width,'0');
    for(const x of [0n,1n,sign,mask])for(const y of [0n,1n,mask]) {
      const sx=signed(x),sy=signed(y),r=sy===0n?sx:sx%sy;
      const expected={
        eq:x===y,bv_and:x&y,bv_or:x|y,bv_xor:x^y,
        bv_nand:~(x&y),bv_nor:~(x|y),bv_xnor:~(x^y),
        bv_add:x+y,bv_sub:x-y,bv_mul:x*y,
        bv_udiv:y===0n?mask:x/y,bv_urem:y===0n?x:x%y,
        bv_sdiv:sy===0n?(sx<0n?1n:mask):sx/sy,
        bv_srem:r,bv_smod:sy===0n?r:(r===0n?0n:(r<0n)===(sy<0n)?r:r+sy),
        bv_shl:y>=w?0n:x<<y,bv_lshr:y>=w?0n:x>>y,
        bv_ashr:y>=w?(sx<0n?mask:0n):sx>>y,
        bv_ult:x<y,bv_ule:x<=y,bv_ugt:x>y,bv_uge:x>=y,
        bv_slt:sx<sy,bv_sle:sx<=sy,bv_sgt:sx>sy,bv_sge:sx>=sy,
        bv_comp:x===y?1n:0n
      };
      const operations=Object.keys(expected);
      const result=call([{op:'bit_vector',bits:bits(x)},{op:'bit_vector',bits:bits(y)},...operations.map(kind=>({op:'binary',kind,lhs:0,rhs:1})),{op:'unary',kind:'bv_not',arg:0},{op:'unary',kind:'bv_neg',arg:0}]);
      assert(result.status==='ok',`BV${width} construction ${x}/${y}`);
      operations.forEach((op,i)=>{
        const row=result.nodes[i+2],wanted=expected[op];
        assert(row.evaluation.status==='ok',`${op} evaluated`);
        if(typeof wanted==='boolean')assert(row.evaluation.value.value===wanted,`${op} Boolean result`);
        else assert(row.evaluation.value.bits===(op==='bv_comp'?wanted.toString():bits(wanted)),`${op} exact bits width${width} ${x}/${y}`);
      });
      assert(result.nodes.at(-2).evaluation.value.bits===bits(~x),'wide bitwise negation');
      assert(result.nodes.at(-1).evaluation.value.bits===bits(-x),'wide arithmetic negation');
    }
  }
  const sliced=call([{op:'bit_vector',bits:'101100'},{op:'extract',arg:0,high:4,low:2},{op:'concat',high:1,low:0}]);
  assert(sliced.nodes[2].evaluation.value.bits==='011101100','slice and concatenation order');
  const variable=call([{op:'bool_variable',name:'p'},{op:'unary',kind:'not',arg:0}]);
  assert(variable.nodes[1].evaluation.reason==='unassigned_symbol_dependency','symbolic evaluation remains unknown');
  assert(call([{op:'unary',kind:'not',arg:0}]).status==='error','forward reference rejected');
  assert(call([{op:'bit_vector_variable',name:'x',width:4097}]).reason==='ir_width_limit','width admission');
  const conditional=call([{op:'bool',value:true},{op:'bool',value:false},{op:'bit_vector',bits:'101100'},{op:'bit_vector',bits:'000111'},{op:'ite',condition:0,then_node:2,else_node:3},{op:'ite',condition:1,then_node:2,else_node:3}]);
  assert(conditional.status==='ok','typed conditional construction');
  assert(conditional.nodes[4].evaluation.value.bits==='101100','true conditional branch');
  assert(conditional.nodes[5].evaluation.value.bits==='000111','false conditional branch');
  const conditionalUnknown=call([{op:'bool',value:false},{op:'bool_variable',name:'p'},{op:'bool',value:true},{op:'ite',condition:0,then_node:1,else_node:2}]);
  assert(conditionalUnknown.nodes[3].evaluation.reason==='unassigned_symbol_dependency','conservative dependency policy remains explicit');
  { const result=JSON.parse(wasm.ir_json("{\"op\":\"build\",\"nodes\":[]}"));assert(result.status==='ok','fixed source parsed');assert(result.input_sha256==='a8d836c9bf6fc8662f3ca54908ed2b65944b44e0737a5be36ec4937f7d385815','byte-exact independent SHA256'); }
  { const result=JSON.parse(wasm.ir_json("{\"op\":\"build\",\"nodes\":[]}\n"));assert(result.status==='ok','fixed source parsed');assert(result.input_sha256==='62ec9c000f44ecbb9e847e0e1db2ddf481c6166cbb48db7b15f1d1ae78ed2574','byte-exact independent SHA256'); }
  {
    const result=call([{op:'bit_vector',bits:'01101'},
      {op:'float_from_bits',arg:0,exp:2,sig:3},
      {op:'bit_vector',bits:'11111'},{op:'float_from_bits',arg:2,exp:2,sig:3},
      {op:'binary',kind:'eq',lhs:1,rhs:3},
      {op:'bit_vector',bits:'111'},{op:'rounding_mode_from_bits',arg:5}]);
    assert(result.status==='ok','native FP and rounding construction');
    assert(result.nodes[1].sort.kind==='float','FP owning sort');
    assert(result.nodes[4].evaluation.value.value===true,'native NaN theory equality');
    assert(result.nodes[6].sort.kind==='rounding_mode','rounding owning sort');
    assert(result.nodes[6].evaluation.value.bits==='100','native rounding completion');
    const bad=call([{op:'bit_vector',bits:'01101'},{op:'float_from_bits',arg:0,exp:1,sig:4}]);
    assert(bad.status==='error','invalid FP format rejected');
  }
  {
    const source={nodes:[{op:'float_variable',name:'f',exp:2,sig:3},
      {op:'bit_vector',bits:'01101'},{op:'float_from_bits',arg:1,exp:2,sig:3},
      {op:'binary',kind:'eq',lhs:0,rhs:2},
      {op:'rounding_mode_variable',name:'r'},{op:'bit_vector',bits:'100'},
      {op:'rounding_mode_from_bits',arg:5},{op:'binary',kind:'eq',lhs:4,rhs:6}],
      assertions:[{node:3},{node:7}]};
    const bindings=[{node:0,value:{kind:'bit_vector',bits:'11111'}},
      {node:4,value:{kind:'bit_vector',bits:'111'}}];
    const replay=JSON.parse(wasm.query_json(JSON.stringify({op:'replay',source,bindings})));
    assert(replay.status==='verified','FP and rounding variable replay');
    assert(replay.original_terms_checked===2,'both original assertions checked');
    bindings[0].value.bits='00000';
    const wrong=JSON.parse(wasm.query_json(JSON.stringify({op:'replay',source,bindings})));
    assert(wrong.status!=='verified','different FP assignment rejected');
  }
  return checks;
}
