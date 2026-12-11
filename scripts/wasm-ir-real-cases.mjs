/* Finite independent BigInt fraction expectations for rational Real terms. */
const minimum = -(1n << 127n), maximum = (1n << 127n) - 1n;
const huge = (1n << 223n) + 17n;
const small = [[-7n,3n],[-1n,2n],[0n,1n],[1n,1n],[2n,3n],[7n,3n]];
const wide = [[huge,3n],[-huge,3n],[huge,1n],[-huge,1n],[1n,huge],[-1n,huge],[0n,1n],[1n,1n]];
export const expectedRealChecks = (small.length ** 2 + wide.length ** 2) * 34 + 13 * 10 + 6 * 4 + 12;
const abs = n => n < 0n ? -n : n;
function normalize(n, d) {
  if (d < 0n) { n = -n; d = -d; }
  let a = abs(n), b = d;
  while (b !== 0n) { const r = a % b; a = b; b = r; }
  return [n / a, d / a];
}
const fits = ([n,d]) => n >= minimum && n <= maximum && d > 0n && d <= maximum;
const same = (value, [n,d]) => value.kind === 'real' && value.numerator === String(n) && value.denominator === String(d);
const literal = ([n,d]) => ({op: 'real', numerator: String(n), denominator: String(d)});
export function checkTypedReals(wasm) {
  let checks = 0;
  const assert = (ok, message) => { checks++; if (!ok) throw new Error(message); };
  const call = nodes => JSON.parse(wasm.ir_json(JSON.stringify({op: 'build', nodes})));
  const caps = JSON.parse(wasm.ir_json('{"op":"capabilities"}'));
  assert(caps.sorts.includes('real'), 'rational Real sort advertised');
  assert(caps.rational_pool_capacity === JSON.parse(wasm.cas_json('{"op":"capabilities"}')).rational_pool_capacity, 'native rational pool capacity agrees across consumers');
  for (const population of [small, wide]) for (const x of population) for (const y of population) {
    const [a,b] = x, [c,d] = y;
    const expected = {
      real_add: normalize(a*d+c*b,b*d), real_sub: normalize(a*d-c*b,b*d),
      real_mul: normalize(a*c,b*d), real_div: c === 0n ? [0n,1n] : normalize(a*d,b*c),
      real_lt: a*d < c*b, real_le: a*d <= c*b, real_gt: a*d > c*b, real_ge: a*d >= c*b,
      eq: a === c && b === d,
    };
    const result = call([literal(x), literal(y), ...Object.keys(expected).map(kind => ({op: 'binary', kind, lhs: 0, rhs: 1}))]);
    assert(result.status === 'ok', 'rational Real DAG constructed');
    for (const [i,value] of [[0,x],[1,y]]) {
      const row = result.nodes[i];
      assert(row.sort.kind === 'real', 'literal Real sort');
      assert(row.evaluation.status === 'ok', 'rational literal evaluated');
      assert(same(row.evaluation.value, value), 'exact normalized rational literal');
    }
    Object.values(expected).forEach((value, i) => {
      const row = result.nodes[i + 2], boolean = typeof value === 'boolean';
      const decline = !boolean && !fits(value);
      assert(row.sort.kind === (boolean ? 'bool' : 'real'), 'native rational operation sort');
      assert(row.evaluation.status === (decline ? 'unknown' : 'ok'), 'native checked rational status');
      assert(decline ? row.evaluation.reason === 'native_evaluation_declined' : boolean ? row.evaluation.value.value === value : same(row.evaluation.value, value), 'independent exact result or native range decline');
    });
  }
  const unary = [...small, ...wide.slice(0,6), [1n << 127n,1n]];
  for (const [n,d] of unary) {
    const result = call([literal([n,d]), ...['real_neg','real_to_int','real_is_int'].map(kind => ({op: 'unary', kind, arg: 0}))]);
    assert(result.status === 'ok', 'rational observations constructed');
    const floor = n / d - (n < 0n && n % d !== 0n ? 1n : 0n);
    const expected = [[-n,d], String(floor), d === 1n];
    expected.forEach((value, i) => {
      const row = result.nodes[i + 1], decline = i === 0 && !fits(value);
      assert(row.sort.kind === ['real','integer','bool'][i], 'rational observation sort');
      assert(row.evaluation.status === (decline ? 'unknown' : 'ok'), 'rational observation status');
      assert(decline ? row.evaluation.reason === 'native_evaluation_declined' : i === 0 ? same(row.evaluation.value, value) : row.evaluation.value.value === value, 'exact floor/integrality or checked negation');
    });
  }
  for (const value of [minimum,-7n,0n,7n,maximum,huge]) {
    const result = call([{op: 'integer', value: String(value)}, {op: 'unary', kind: 'int_to_real', arg: 0}]);
    const row = result.nodes[1], decline = value < minimum || value > maximum;
    assert(result.status === 'ok', 'integer-to-real construction');
    assert(row.sort.kind === 'real', 'integer-to-real sort');
    assert(row.evaluation.status === (decline ? 'unknown' : 'ok'), 'integer-to-real native input range');
    assert(decline ? row.evaluation.reason === 'native_evaluation_declined' : same(row.evaluation.value,[value,1n]), 'integer embedding or explicit native decline');
  }
  assert(call([literal([2n,4n]),literal([1n,2n])]).native_nodes === 1, 'rational canonical sharing');
  assert(call([literal([1n,0n])]).status === 'error', 'zero literal denominator rejected');
  assert(call([{op:'real',numerator:'+1',denominator:'1'}]).status === 'error', 'rational decimal grammar checked');
  assert(call([{op:'bool',value:true},{op:'unary',kind:'real_neg',arg:0}]).status === 'error', 'rational sort checked');
  assert(call([{op:'real',numerator:'9'.repeat(900),denominator:'9'.repeat(900)}]).reason === 'ir_width_limit', 'both components admitted before gcd cancellation');
  const nodes = [{op:'real_variable',name:'symbolic_real'}];
  for (let i=0;i<100;i++) nodes.push({op:'binary',kind:'real_add',lhs:i,rhs:i});
  const symbolic = call(nodes);
  assert(symbolic.status === 'ok', 'symbolic rational construction remains bounded metadata');
  assert(symbolic.nodes.at(-1).evaluation.reason === 'unassigned_symbol_dependency', 'unrestricted Real symbol stays unevaluated');
  const boundary = call([literal([minimum,1n]),literal([maximum,1n]),literal([1n,1n]),{op:'unary',kind:'real_neg',arg:0},{op:'binary',kind:'real_add',lhs:1,rhs:2}]);
  for (const i of [3,4]) assert(boundary.nodes[i].evaluation.reason === 'native_evaluation_declined', 'native checked rational overflow preserved');
  const signed = call([{op:'real',numerator:'3',denominator:'-6'}]);
  assert(same(signed.nodes[0].evaluation.value,[-1n,2n]), 'negative denominator normalized without narrowing');
  if (checks !== expectedRealChecks) throw new Error(`Rational Real population mismatch ${checks}/${expectedRealChecks}`);
  return checks;
}
