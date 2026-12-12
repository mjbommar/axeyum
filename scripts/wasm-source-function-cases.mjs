// Actual-WASM source declarations, interpretation completeness and native models.
const bool = value => ({kind:'bool',value});
const integer = value => ({kind:'integer',value:String(value)});
const real = value => ({kind:'real',numerator:String(value),denominator:'1'});
const signature = {name:'f',params:[{kind:'bool'}],result:{kind:'bool'}};
const source = () => ({functions:[signature],nodes:[{op:'bool',value:true},{op:'apply',function:0,arguments:[0]}],assertions:[{node:1}]});
const interpretation = value => ({function:0,interpretation:{params:signature.params,result:signature.result,default:bool(false),entries:[{arguments:[bool(true)],value:bool(value)}]}});
const plans = target => [{kind:'full'},{kind:'support',targets:[target]},{kind:'exact',targets:[target]}];
const wide = (1n<<200n)+17n;
const high = '1'+'0'.repeat(128), next = '1'+'0'.repeat(127)+'1';
const root = {kind:'algebraic_real',polynomial:['-2','0','1'],lower:{numerator:'1',denominator:'1'},upper:{numerator:'2',denominator:'1'}};
const supplied = [
  {sort:{kind:'integer'},a:integer(wide),b:integer(wide+1n),zero:integer(0),nodes:[{op:'integer',value:String(wide)},{op:'apply',function:0,arguments:[0]},{op:'integer',value:String(wide+1n)},{op:'binary',kind:'eq',lhs:1,rhs:2}],target:3},
  {sort:{kind:'bit_vector',width:129},a:{kind:'bit_vector',bits:high},b:{kind:'bit_vector',bits:next},zero:{kind:'bit_vector',bits:'0'.repeat(129)},nodes:[{op:'bit_vector',bits:high},{op:'apply',function:0,arguments:[0]},{op:'bit_vector',bits:next},{op:'binary',kind:'eq',lhs:1,rhs:2}],target:3},
  {sort:{kind:'real'},a:real(2),b:root,zero:real(0),nodes:[{op:'real',numerator:'2',denominator:'1'},{op:'apply',function:0,arguments:[0]},{op:'binary',kind:'real_mul',lhs:1,rhs:1},{op:'real',numerator:'2',denominator:'1'},{op:'binary',kind:'eq',lhs:2,rhs:3}],target:4},
];
const nativeModels = [
  {sort:{kind:'integer'},a:{op:'integer',value:'2'},b:{op:'integer',value:'3'}},
  {sort:{kind:'real'},a:{op:'real',numerator:'2',denominator:'1'},b:{op:'real',numerator:'3',denominator:'1'}},
  {sort:{kind:'bit_vector',width:129},a:{op:'bit_vector',bits:high},b:{op:'bit_vector',bits:next}},
];
export const expectedSourceFunctionChecks = 3*17 + 3 + 1 + 1 + 1 + 2 + supplied.length*3*5 + nativeModels.length*3*7;
export function checkSourceFunctions(wasm) {
  let checks=0;
  const canonical=value=>Array.isArray(value)?value.map(canonical):value!==null&&typeof value==='object'?Object.fromEntries(Object.keys(value).sort().map(key=>[key,canonical(value[key])])):value;
  const equal=(actual,expected,label)=>{checks++;if(JSON.stringify(canonical(actual))!==JSON.stringify(canonical(expected)))throw new Error(`${label}: ${JSON.stringify(actual)}`);};
  const call=value=>JSON.parse(wasm.query_json(JSON.stringify(value)));
  for(const plan of plans(1)) {
    const original=source(), planned=call({op:'plan',source:original,plan});
    equal(planned.status,'ok','source function planning');
    equal(planned.native_functions,1,'native function identity');
    equal(planned.function_declarations,[0],'source declaration mapping');
    equal(planned.source_sha256.length,64,'source digest');
    const accepted=call({op:'replay',source:original,plan,functions:[interpretation(true)]});
    equal(accepted.status,'verified','supplied function replay');
    equal(accepted.original_terms_checked,1,'original application checked');
    equal(accepted.kernel_admitted,false,'computed replay');
    equal(call({op:'replay',source:original,plan,functions:[interpretation(false)]}).status,'rejected','ordinary unsatisfied function assignment');
    const missing=call({op:'replay',source:original,plan});
    equal(missing.status,'unknown','missing interpretation');
    equal(missing.reason,'unassigned_query_dependency','function completeness');
    const searched=call({op:'solve',source:original,plan});
    equal(searched.status,'sat','native function search');
    equal(searched.model_replay?.status,'verified','native function model original replay');
    equal(searched.model?.functions.length,1,'exported function interpretation');
    equal(searched.source_sha256,planned.source_sha256,'search source association');
    equal(searched.kernel_admitted,false,'model is not theorem admission');
    const restored=call({op:'replay',source:original,plan,bindings:searched.model.bindings,functions:searched.model.functions,real_div_zero:searched.model.real_div_zero,expected_source_sha256:searched.source_sha256});
    equal(restored.status,'verified','serialized function model independently reimported');
    equal(restored.source_sha256,searched.source_sha256,'reimport source association');
  }
  const aliased=source();aliased.functions.push(signature);aliased.nodes[1].function=1;
  equal(call({op:'plan',source:aliased}).function_declarations,[0,0],'declaration aliases');
  equal(call({op:'replay',source:aliased,functions:[interpretation(true)]}).status,'verified','one binding covers native aliases');
  equal(call({op:'replay',source:aliased,functions:[interpretation(true),{...interpretation(true),function:1}]}).status,'error','duplicate native function bindings');
  const dropped=source();dropped.nodes.push({op:'bool',value:false});dropped.assertions.push({node:2});
  equal(call({op:'replay',source:dropped,plan:{kind:'exact',targets:[1]},functions:[interpretation(true)]}).status,'rejected','dropped original assertion remains enforced');
  const plain={nodes:[{op:'bool',value:true}],assertions:[{node:0}]};
  equal(call({op:'plan',source:plain}).source_sha256,call({op:'plan',source:{...plain,functions:[]}}).source_sha256,'empty declaration digest compatibility');
  const wrong={function:0,interpretation:{params:signature.params,result:{kind:'integer'},default:integer(0),entries:[]}};
  equal(call({op:'replay',source:source(),functions:[wrong]}).status,'error','valid interpretation with wrong source signature');
  const nullary={functions:[{name:'c',params:[],result:{kind:'bool'}}],nodes:[{op:'apply',function:0,arguments:[]}],assertions:[{node:0}]};
  equal(call({op:'replay',source:nullary,functions:[{function:0,interpretation:{params:[],result:{kind:'bool'},default:bool(true),entries:[]}}]}).status,'verified','nullary interpretation');
  equal(call({op:'replay',source:nullary}).status,'unknown','nullary application still requires interpretation');
  for(const item of supplied)for(const plan of plans(item.target)) {
    const original={functions:[{name:'g',params:[item.sort],result:item.sort}],nodes:item.nodes,assertions:[{node:item.target}]};
    const result=call({op:'replay',source:original,plan,functions:[{function:0,interpretation:{params:[item.sort],result:item.sort,default:item.zero,entries:[{arguments:[item.a],value:item.b}]}}]});
    equal(result.status,'verified','wide/algebraic supplied function');
    equal(result.original_terms_checked,1,'wide/algebraic original assertion');
    equal(result.kernel_admitted,false,'numeric function replay is computed');
    equal(result.source_sha256.length,64,'numeric source identity');
    equal(result.deferred_algebraic_nodes>0,true,'native dynamic numeric admission');
  }
  for(const item of nativeModels)for(const plan of plans(3)) {
    const original={functions:[{name:'m',params:[item.sort],result:item.sort}],nodes:[item.a,{op:'apply',function:0,arguments:[0]},item.b,{op:'binary',kind:'eq',lhs:1,rhs:2}],assertions:[{node:3}]};
    const searched=call({op:'solve',source:original,plan});
    equal(searched.status,'sat','native full-value function search');
    equal(searched.model_replay?.status,'verified','native full-value model original replay');
    equal(searched.model?.functions.length,1,'native full-value model exported');
    equal(searched.model.functions[0].interpretation.params,[item.sort],'native function parameter signature');
    equal(searched.model.functions[0].interpretation.result,item.sort,'native function result signature');
    const replay=call({op:'replay',source:original,plan,bindings:searched.model.bindings,functions:searched.model.functions,real_div_zero:searched.model.real_div_zero,expected_source_sha256:searched.source_sha256});
    equal(replay.status,'verified','native full-value model serialized reimport');
    equal(replay.source_sha256,searched.source_sha256,'full-value model source association');
  }
  return checks;
}
