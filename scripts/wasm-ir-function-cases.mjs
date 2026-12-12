// Typed function construction/inspection without inventing interpretations.
const wide=(1n<<200n)+17n;
const cases=[
  {sort:{kind:'bool'},node:{op:'bool',value:true}},
  {sort:{kind:'integer'},node:{op:'integer',value:String(wide)}},
  {sort:{kind:'real'},node:{op:'real',numerator:'2',denominator:'1'}},
  {sort:{kind:'bit_vector',width:129},node:{op:'bit_vector',bits:'1'+'0'.repeat(128)}},
];
export const expectedIRFunctionChecks=2+cases.length*8+3+5;
export function checkIRFunctions(wasm) {
  let checks=0;
  const canonical=value=>Array.isArray(value)?value.map(canonical):value!==null&&typeof value==='object'?Object.fromEntries(Object.keys(value).sort().map(key=>[key,canonical(value[key])])):value;
  const equal=(actual,expected,label)=>{checks++;if(JSON.stringify(canonical(actual))!==JSON.stringify(canonical(expected)))throw new Error(`${label}: ${JSON.stringify(actual)}`);};
  const call=request=>JSON.parse(wasm.ir_json(JSON.stringify(request)));
  const caps=call({op:'capabilities'});
  equal(caps.nodes.includes('apply'),true,'application builder advertised');
  equal(caps.function_semantics.includes('request-owned typed declarations'),true,'declaration semantics advertised');
  for(const item of cases) {
    const declaration={name:'f',params:[item.sort],result:item.sort};
    const result=call({op:'build',functions:[declaration,declaration],nodes:[item.node,{op:'apply',function:0,arguments:[0]},{op:'apply',function:1,arguments:[0]}]});
    equal(result.status,'ok','direct function construction');
    equal(result.native_functions,1,'native signature interning');
    equal(result.function_declarations,[0,0],'declaration mapping');
    equal(result.nodes[1].sort,item.sort,'application result sort');
    equal(result.nodes[1].native_index,result.nodes[2].native_index,'aliased applications share term identity');
    equal(result.nodes[0].evaluation.status,'ok','ordinary constant evaluation retained');
    equal(result.nodes[1].evaluation.status,'unknown','application needs interpretation');
    equal(result.nodes[2].evaluation.status,'unknown','alias needs interpretation');
  }
  const nullary=call({op:'build',functions:[{name:'c',params:[],result:{kind:'bool'}}],nodes:[{op:'apply',function:0,arguments:[]}]});
  equal(nullary.status,'ok','nullary construction');
  equal(nullary.nodes[0].sort,{kind:'bool'},'nullary result sort');
  equal(nullary.nodes[0].evaluation.status,'unknown','nullary calls are not implicitly closed');
  const request=()=>({op:'build',functions:[{name:'f',params:[{kind:'bool'}],result:{kind:'bool'}}],nodes:[{op:'bool',value:true},{op:'apply',function:0,arguments:[0]}]});
  const invalid=[];
  let value=request();value.nodes[1].function=1;invalid.push(value);
  value=request();value.nodes[1].arguments=[];invalid.push(value);
  value=request();value.nodes[1].arguments=[1];invalid.push(value);
  value=request();value.nodes[0]={op:'integer',value:'1'};invalid.push(value);
  value=request();value.functions.push({name:'f',params:[{kind:'bool'}],result:{kind:'integer'}});invalid.push(value);
  for(const input of invalid)equal(call(input).status,'error','invalid declaration/application rejected');
  return checks;
}
