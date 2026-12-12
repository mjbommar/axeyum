// Shared actual-WASM checks for admitted scalar interpretation import/application.
const boolean = value => ({kind:'bool',value});
const integer = value => ({kind:'integer',value:String(value)});
const real = value => ({kind:'real',numerator:String(value),denominator:'1'});
const root = {kind:'algebraic_real',polynomial:['-2','0','1'],lower:{numerator:'1',denominator:'1'},upper:{numerator:'2',denominator:'1'}};
const sort = kind => ({kind});
const wide = (1n<<200n)+17n;
const cases = [
  {params:[sort('bool')],result:sort('bool'),default:boolean(false),entries:[{arguments:[boolean(true)],value:boolean(true)}],arguments:[boolean(true)],expected:boolean(true),count:1},
  {params:[sort('integer')],result:sort('integer'),default:integer(0),entries:[{arguments:[integer(wide)],value:integer(wide+1n)}],arguments:[integer(wide)],expected:integer(wide+1n),count:1},
  {params:[{kind:'bit_vector',width:129}],result:sort('bool'),default:boolean(false),entries:[{arguments:[{kind:'bit_vector',bits:'1'+'0'.repeat(128)}],value:boolean(true)}],arguments:[{kind:'bit_vector',bits:'1'+'0'.repeat(128)}],expected:boolean(true),count:1},
  {params:[sort('real')],result:sort('bool'),default:boolean(false),entries:[{arguments:[{kind:'algebraic_real',polynomial:['-2','1'],lower:{numerator:'1',denominator:'1'},upper:{numerator:'3',denominator:'1'}}],value:boolean(true)},{arguments:[real(2)],value:boolean(false)}],arguments:[real(2)],expected:boolean(false),count:0},
  {params:[sort('real')],result:sort('real'),default:real(0),entries:[{arguments:[root],value:root}],arguments:[root],expected:root,count:1},
  {params:[],result:sort('integer'),default:integer(wide),entries:[],arguments:[],expected:integer(wide),count:0},
];
export const expectedFunctionChecks = 1 + cases.length*6;
export function checkFunctions(wasm) {
  let checks=0;
  const canonical=value=>Array.isArray(value)?value.map(canonical):value!==null&&typeof value==='object'?Object.fromEntries(Object.keys(value).sort().map(key=>[key,canonical(value[key])])):value;
  const equal=(actual,expected,label)=>{checks++;if(JSON.stringify(canonical(actual))!==JSON.stringify(canonical(expected)))throw new Error(`${label}: ${JSON.stringify(actual)}`);};
  const call=value=>JSON.parse(wasm.query_json(JSON.stringify(value)));
  equal(call({op:'capabilities'}).methods.includes('apply_function'),true,'function method advertised');
  for(const {arguments:args,expected,count,...interpretation} of cases) {
    const request={op:'apply_function',interpretation,arguments:args};
    const result=call(request);
    equal(result.status,'ok','interpretation accepted');
    equal(result.value,expected,'exact function result');
    equal(result.normalized_entries,count,'numeric row normalization');
    equal(result.schema,'axeyum.query.v1','query schema');
    equal(result.kernel_admitted,false,'computed result does not admit a theorem');
    equal(result.input_sha256.length,64,'request identity');
  }
  return checks;
}
