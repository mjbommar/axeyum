/* Finite independent BigInt expectations for typed integer/BV crossings. */
export const crossingWidths = [1, 7, 64, 127, 128, 129, 257, 4096];
const minimum = -(1n << 127n), maximum = (1n << 127n) - 1n;
const wide = (1n << 128n) + 1n;
const values = [0n, 1n, -1n, 42n, -42n, minimum, maximum, wide, -wide, 1n << 2000n, -(1n << 2000n)];
// Eight checks per width/value pair plus thirteen independent API boundaries.
export const expectedCrossingChecks = crossingWidths.length * values.length * 8 + 13;
export function checkIntegerCrossings(wasm) {
  let checks = 0;
  const assert = (ok, message) => { checks++; if (!ok) throw new Error(message); };
  const call = nodes => JSON.parse(wasm.ir_json(JSON.stringify({op: 'build', nodes})));
  const caps = JSON.parse(wasm.ir_json('{"op":"capabilities"}'));
  assert(caps.nodes.includes('int_to_bit_vector') && caps.nodes.includes('bit_vector_to_integer'), 'crossing nodes advertised');
  assert(caps.bit_vector_to_integer.includes('unknown'), 'checked reverse range advertised');
  for (const width of crossingWidths) for (const value of values) {
    const wanted = BigInt.asUintN(width, value);
    const result = call([
      {op: 'integer', value: String(value)},
      {op: 'int_to_bit_vector', arg: 0, width},
      {op: 'bit_vector_to_integer', arg: 1},
    ]);
    assert(result.status === 'ok', 'crossing DAG constructed');
    const bv = result.nodes[1], integer = result.nodes[2];
    assert(bv.sort.kind === 'bit_vector' && bv.sort.width === width, 'destination width retained');
    assert(bv.evaluation.status === 'ok', 'modular conversion evaluated');
    assert(bv.evaluation.value.kind === 'bit_vector', 'canonical BV value kind');
    assert(bv.evaluation.value.bits === wanted.toString(2).padStart(width, '0'), 'exact independent modular bits');
    assert(integer.sort.kind === 'integer', 'reverse conversion sort');
    const decline = wanted > maximum;
    assert(integer.evaluation.status === (decline ? 'unknown' : 'ok'), 'reverse native checked status');
    assert(decline ? integer.evaluation.reason === 'native_evaluation_declined' : integer.evaluation.value.value === String(wanted), 'exact reverse value or explicit decline');
  }
  const symbolic = call([
    {op: 'integer_variable', name: 'crossing_x'},
    {op: 'int_to_bit_vector', arg: 0, width: 257},
    {op: 'bit_vector_to_integer', arg: 1},
  ]);
  assert(symbolic.status === 'ok', 'symbolic crossing constructed');
  for (const row of symbolic.nodes) assert(row.evaluation.reason === 'unassigned_symbol_dependency', 'unassigned domain is not evaluated');
  for (const nodes of [
    [{op: 'bool', value: true}, {op: 'int_to_bit_vector', arg: 0, width: 8}],
    [{op: 'integer', value: '1'}, {op: 'bit_vector_to_integer', arg: 0}],
    [{op: 'int_to_bit_vector', arg: 0, width: 8}],
  ]) assert(call(nodes).status === 'error', 'typed crossing input rejected');
  for (const width of [0, 4097]) assert(call([{op: 'integer', value: '1'}, {op: 'int_to_bit_vector', arg: 0, width}]).status === (width === 0 ? 'error' : 'unknown'), 'crossing destination width admitted');
  const expensive = [{op: 'integer', value: '9'.repeat(1023)}, ...Array.from({length: 7}, () => ({op: 'int_to_bit_vector', arg: 0, width: 1}))];
  assert(call(expensive).reason === 'ir_work_limit', 'narrow outputs retain wide source work');
  assert(call([{op: 'bit_vector_to_integer', arg: 1}, {op: 'bit_vector', bits: '1'}]).status === 'error', 'crossing references are request-local and earlier');
  if (checks !== expectedCrossingChecks) throw new Error(`Crossing population mismatch: ${checks}/${expectedCrossingChecks}`);
  return checks;
}
