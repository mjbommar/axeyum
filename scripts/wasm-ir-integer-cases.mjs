/* Finite BigInt comparisons; native checked declines stay observable. */
export function checkTypedIntegers(wasm) {
  let checks=0;
  const assert=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const call=nodes=>JSON.parse(wasm.ir_json(JSON.stringify({op:'build',nodes})));
  const minimum=-(1n<<127n),maximum=(1n<<127n)-1n;
  const narrow=x=>x>=minimum&&x<=maximum;
  const caps=JSON.parse(wasm.ir_json('{"op":"capabilities"}'));
  assert(caps.sorts.includes('integer'),'integer sort advertised');
  const values=[minimum,-7n,-1n,0n,1n,7n,maximum,1n<<128n,-(1n<<128n)];
  for(const x of values)for(const y of [-3n,-1n,0n,3n]) {
    const rawRemainder=y===0n?x:x%y;
    const remainder=y!==0n&&rawRemainder<0n?rawRemainder+(y<0n?-y:y):rawRemainder;
    const expected={int_add:x+y,int_sub:x-y,int_mul:x*y,int_div:y===0n?0n:(x-remainder)/y,int_mod:remainder,int_lt:x<y,int_le:x<=y,int_gt:x>y,int_ge:x>=y,eq:x===y};
    const ops=Object.keys(expected);
    const result=call([{op:'integer',value:String(x)},{op:'integer',value:String(y)},...ops.map(kind=>({op:'binary',kind,lhs:0,rhs:1}))]);
    assert(result.status==='ok','integer DAG constructed');
    for(const [index,value] of [[0,x],[1,y]]) {
      assert(result.nodes[index].sort.kind==='integer','integer literal sort');
      assert(result.nodes[index].evaluation.value.value===String(value),'exact canonical decimal literal');
    }
    ops.forEach((op,i)=>{
      const row=result.nodes[i+2],wanted=expected[op],boolean=typeof wanted==='boolean';
      const decline=!boolean&&narrow(x)&&narrow(y)&&!narrow(wanted);
      assert(row.sort.kind===(boolean?'bool':'integer'),`${op} sort`);
      assert(row.evaluation.status===(decline?'unknown':'ok'),`${op} native checked status`);
      if(decline)assert(row.evaluation.reason==='native_evaluation_declined',`${op} preserves range decline`);
      else assert(row.evaluation.value.value===(boolean?wanted:String(wanted)),`${op} exact Euclidean value`);
    });
  }
  for(const x of [...values,126n,127n]) {
    const expected=[-x,x<0n?-x:x,x<0n?0n:(x<=126n?1n<<x:null)];
    const ops=['int_neg','int_abs','int_pow2'];
    const result=call([{op:'integer',value:String(x)},...ops.map(kind=>({op:'unary',kind,arg:0}))]);
    assert(result.status==='ok','integer unary DAG constructed');
    ops.forEach((op,i)=>{
      const row=result.nodes[i+1],wanted=expected[i];
      const decline=i===2?(!narrow(x)||wanted===null):(narrow(x)&&!narrow(wanted));
      assert(row.sort.kind==='integer',`${op} integer sort`);
      assert(row.evaluation.status===(decline?'unknown':'ok'),`${op} unary checked status`);
      assert(decline?row.evaluation.reason==='native_evaluation_declined':row.evaluation.value.value===String(wanted),`${op} exact value or explicit decline`);
    });
  }
  const symbolic=call([{op:'integer_variable',name:'x'},{op:'unary',kind:'int_neg',arg:0}]);
  assert(symbolic.nodes[1].evaluation.reason==='unassigned_symbol_dependency','integer domain stays unassigned');
  assert(call([{op:'integer',value:'+1'}]).status==='error','malformed integer encoding rejected');
  assert(call([{op:'integer',value:'1'.repeat(400)},{op:'binary',kind:'int_mul',lhs:0,rhs:0},{op:'binary',kind:'int_mul',lhs:1,rhs:1}]).reason==='ir_width_limit','multiplication growth admitted before evaluation');
  assert(call([{op:'integer',value:'0001'},{op:'integer',value:'1'}]).native_nodes===1,'integer canonical sharing');
  assert(call([{op:'integer',value:'1'},{op:'bool',value:true},{op:'binary',kind:'eq',lhs:0,rhs:1}]).status==='error','mixed sorts remain rejected');
  return checks;
}
