/* Finite independent bit-string/BigInt expectations for native BV builders. */
export const expectedBVBuilderChecks = 20 * (1 + 22 * 3 + 4) + 80 * (1 + 7 * 3) + 16;
export function checkBVBuilders(wasm) {
  let checks = 0;
  const assert = (ok, message) => { checks++; if (!ok) throw new Error(message); };
  const call = nodes => JSON.parse(wasm.ir_json(JSON.stringify({op: 'build', nodes})));
  const caps = JSON.parse(wasm.ir_json('{"op":"capabilities"}'));
  assert(caps.limits.native_nodes === 16384, 'native expansion budget advertised');
  for (const width of [1, 7, 128, 129, 257]) {
    const modulus = 1n << BigInt(width), mask = modulus - 1n, sign = modulus >> 1n;
    const values = [0n, 1n, sign, mask];
    const signed = x => x >= sign ? x - modulus : x;
    const fits = x => x >= -sign && x < sign;
    for (const x of values) {
      const bits = x.toString(2).padStart(width, '0');
      const nodes = [{op: 'bit_vector', bits}], wanted = [];
      const add = (node, expected) => { nodes.push(node); wanted.push(expected); return nodes.length - 1; };
      for (const by of [0, 1, 3]) {
        add({op: 'zero_extend', arg: 0, by}, '0'.repeat(by) + bits);
        add({op: 'sign_extend', arg: 0, by}, bits[0].repeat(by) + bits);
      }
      const rotations = new Map();
      for (const by of [0, 1, width, width + 2, 4294967295]) {
        const k = by % width;
        rotations.set(`left${by}`, add({op: 'rotate_left', arg: 0, by}, bits.slice(k) + bits.slice(0, k)));
        rotations.set(`right${by}`, add({op: 'rotate_right', arg: 0, by}, k === 0 ? bits : bits.slice(-k) + bits.slice(0, -k)));
      }
      const repeats = [];
      for (const count of [1, 2, 3]) repeats.push(add({op: 'repeat', arg: 0, count}, bits.repeat(count)));
      const coerced = [];
      for (const target of [1, width, width + 3]) coerced.push(add({op: 'coerce_bit_vector', arg: 0, width: target}, bits.slice(-target).padStart(target, '0')));
      const result = call(nodes);
      assert(result.status === 'ok', 'structural BV request admitted');
      wanted.forEach((expected, index) => {
        const row = result.nodes[index + 1];
        assert(row.evaluation.status === 'ok', 'structural BV operation evaluated');
        assert(row.sort.kind === 'bit_vector' && row.sort.width === expected.length, 'structural BV output sort');
        assert(row.evaluation.value.bits === expected, 'exact independently rearranged bits');
      });
      const id = i => result.nodes[i].native_index;
      assert(id(repeats[0]) === id(0), 'repeat one shares original term');
      assert(id(coerced[1]) === id(0), 'same-width coercion shares original term');
      assert(id(rotations.get('left0')) === id(rotations.get(`left${width}`)), 'left rotation normalized');
      assert(id(rotations.get('right0')) === id(rotations.get(`right${width}`)), 'right rotation normalized');
    }
    for (const x of values) for (const y of values) {
      const sx = signed(x), sy = signed(y);
      const expected = {bv_uaddo: x + y > mask, bv_saddo: !fits(sx + sy), bv_usubo: x < y, bv_ssubo: !fits(sx - sy), bv_umulo: x * y > mask, bv_smulo: !fits(sx * sy)};
      const result = call([
        {op: 'bit_vector', bits: x.toString(2).padStart(width, '0')},
        {op: 'bit_vector', bits: y.toString(2).padStart(width, '0')},
        ...Object.keys(expected).map(kind => ({op: 'binary', kind, lhs: 0, rhs: 1})),
        {op: 'unary', kind: 'bv_nego', arg: 0},
      ]);
      assert(result.status === 'ok', 'overflow predicate request admitted');
      [...Object.values(expected), x === sign].forEach((wanted, i) => {
        const row = result.nodes[i + 2];
        assert(row.sort.kind === 'bool', 'overflow result is Boolean');
        assert(row.evaluation.status === 'ok', 'overflow predicate evaluated');
        assert(row.evaluation.value.value === wanted, 'independent mathematical overflow comparison');
      });
    }
  }
  const bit = {op: 'bit_vector', bits: '1'};
  assert(call([bit, {op: 'repeat', arg: 0, count: 129}]).reason === 'ir_depth_limit', 'expanded repetition depth admitted');
  const crowded = [{op: 'bit_vector_variable', name: 'left', width: 1}, {op: 'bit_vector_variable', name: 'right', width: 1}, ...Array.from({length: 1840}, () => ({op: 'binary', kind: 'bv_ssubo', lhs: 0, rhs: 1}))];
  assert(call(crowded).reason === 'ir_native_node_limit', 'derived native allocation charged before interning');
  const symbolic = call([{op: 'bit_vector_variable', name: 'x', width: 129}, {op: 'binary', kind: 'bv_smulo', lhs: 0, rhs: 0}]);
  assert(symbolic.status === 'ok', 'symbolic overflow construction');
  assert(symbolic.nodes[1].evaluation.reason === 'unassigned_symbol_dependency', 'symbolic overflow remains unevaluated');
  assert(call([{op: 'bool', value: true}, {op: 'zero_extend', arg: 0, by: 1}]).status === 'error', 'structural BV sort checked');
  for (const op of ['zero_extend', 'sign_extend']) assert(call([bit, {op, arg: 0, by: 4294967295}]).reason === 'ir_width_limit', 'extension width checked before arithmetic expansion');
  assert(call([bit, {op: 'repeat', arg: 0, count: 0}]).status === 'error', 'zero repeat rejected');
  for (const [kind, width] of [['bv_uaddo', 4096], ['bv_smulo', 2049]]) assert(call([{op: 'bit_vector_variable', name: 'large', width}, {op: 'binary', kind, lhs: 0, rhs: 0}]).reason === 'ir_width_limit', 'internal overflow width admitted');
  assert(call([bit, {op: 'repeat', arg: 0, count: 128}]).status === 'ok', 'depth boundary positive control');
  assert(call([bit, {op: 'coerce_bit_vector', arg: 0, width: 0}]).status === 'error', 'coercion width checked');
  assert(call([{op: 'repeat', arg: 0, count: 1}]).status === 'error', 'structural references are earlier request indices');
  const narrowed = call([{op: 'bit_vector', bits: '0'.repeat(4096)}, {op: 'coerce_bit_vector', arg: 0, width: 1}, {op: 'repeat', arg: 1, count: 100}]);
  assert(narrowed.status === 'ok' && narrowed.nodes[2].evaluation.value.bits === '0'.repeat(100), 'narrowed BV consumers use result precision');
  const compared = call([{op: 'bit_vector', bits: '0'.repeat(4096)}, {op: 'bit_vector', bits: '1'}, {op: 'binary', kind: 'eq', lhs: 0, rhs: 0}, {op: 'ite', condition: 2, then_node: 1, else_node: 1}, {op: 'repeat', arg: 3, count: 100}]);
  assert(compared.status === 'ok' && compared.nodes[4].evaluation.value.bits === '1'.repeat(100), 'Boolean results retain their own precision');
  if (checks !== expectedBVBuilderChecks) throw new Error(`BV builder population mismatch ${checks}/${expectedBVBuilderChecks}`);
  return checks;
}
