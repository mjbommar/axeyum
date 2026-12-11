// Ordinary inputs and scalar/quota checks, shared by actual Node and browser runs.
export function checkRootRuntime(wasm, equal) {
  const q = (n, d = 1) => ({numerator: String(n), denominator: String(d)});
  const read = f => [BigInt(f.numerator), BigInt(f.denominator)];
  const compare = (a, b) => { const x = a[0] * b[1] - b[0] * a[1]; return x < 0n ? -1 : x > 0n ? 1 : 0; };
  const diff = (a, b) => [a[0] * b[1] - b[0] * a[1], a[1] * b[1]];
  const absolute = a => [a[0] < 0n ? -a[0] : a[0], a[1]];
  const coefficients = values => ({kind: 'coefficients', values: values.map(n => q(n))});
  const expr = {kind: 'add', args: [{kind: 'pow', base: {kind: 'var', name: 'λ'}, exponent: 2}, {kind: 'rational', ...q(-2)}]};
  const expression = {kind: 'expression', expr, var: 'λ'};
  const call = (input, operation, limits = {}, outer = {}) => JSON.parse(wasm.cas_json_with_limits(JSON.stringify({op: 'root_analysis', request: {input, operation, limits}}), JSON.stringify(outer)));
  const count = {kind: 'count', lower: q(-2), upper: q(2)};
  for (const input of [expression, coefficients([-2, 0, 1])]) {
    const result = call(input, count);
    equal([result.status, result.count, result.multiplicity, result.interval], ['computed', 2, 'distinct', '(lower, upper]'], 'admitted exact count and half-open scope');
    equal(BigInt(result.root_resource_usage.work) > 0n, true, 'count conversion and native work tracked');
    const isolated = call(input, {kind: 'isolate'});
    equal([isolated.status, isolated.value.length], ['computed', 2], 'two isolated sqrt2 roots');
    for (const [lo, hi] of isolated.value) {
      equal(compare(read(lo), read(hi)), -1, 'isolation interval is nonempty');
      equal(call(input, {kind: 'count', lower: lo, upper: hi}).count, 1, 'native interval count remains one');
    }
    const approximate = call(input, {kind: 'approximate', width: q(1, 100)});
    equal([approximate.status, approximate.roots.length], ['computed', 2], 'two complete approximations');
    equal(approximate.absolute_error_at_most, q(1, 100), 'positive rational error bound retained');
    const a = [1414213n, 1000000n], b = [1414214n, 1000000n];
    equal(a[0] * a[0] < 2n * a[1] * a[1] && b[0] * b[0] > 2n * b[1] * b[1], true, 'independent exact sqrt2 enclosure');
    for (let i = 0; i < 2; i++) {
      const bracket = i === 0 ? [[-b[0], b[1]], [-a[0], a[1]]] : [a, b];
      for (const endpoint of bracket) equal(compare(absolute(diff(read(approximate.roots[i]), endpoint)), [1n, 100n]) <= 0, true, 'approximation lies within width of exact reference bracket');
    }
  }
  const admitted = call(expression, {kind: 'isolate'});
  const legacy = JSON.parse(wasm.cas_json(JSON.stringify({op: 'real_root_intervals', expr, var: 'λ'})));
  equal(legacy.value, admitted.value, 'existing isolation entrypoint uses admitted core');
  for (const [limits, reason] of [
    [{max_degree: 1}, 'cas_root_degree_budget'], [{max_work: '0'}, 'cas_root_work_budget'],
    [{max_coefficients: '0'}, 'cas_root_coefficient_budget'], [{max_intervals: '0'}, 'cas_root_interval_budget'],
    [{max_iterations: '0'}, 'cas_root_iteration_budget'], [{max_output_bytes: 0}, 'cas_root_output_budget'],
  ]) {
    const result = call(expression, {kind: 'isolate'}, limits);
    equal([result.status, result.reason], ['unknown', reason], 'root resource refusal stays explicit');
    equal(['value', 'roots', 'count'].some(key => key in result), false, 'refusal publishes no partial result');
  }
  equal(call(coefficients([3]), {kind: 'isolate'}).value, [], 'nonzero constant has no roots');
  equal(call(coefficients([]), {kind: 'isolate'}).reason, 'cas_root_infinite_roots', 'zero polynomial has no finite isolation');
  equal(call(coefficients([]), {kind: 'count', lower: q(1), upper: q(1)}).count, 0, 'empty-domain count is zero');
  equal(call(coefficients([0, 1]), {kind: 'count', lower: q(-1), upper: q(0)}).count, 1, 'right endpoint included');
  equal(call(coefficients([0, 1]), {kind: 'count', lower: q(0), upper: q(1)}).count, 0, 'left endpoint excluded');
  equal(call(expression, {kind: 'approximate', width: q(0)}).reason, 'cas_root_nonpositive_width', 'zero width declines');
  equal(call(coefficients([1n << 128n]), {kind: 'isolate'}).reason, 'cas_root_machine_literal_declined', 'wide values have explicit machine-route scope');
  const scale = 1n << 128n;
  const reducible = {kind: 'coefficients', values: [q(-2n * scale, scale), q(0), q(1)]};
  const reduced = call(reducible, count);
  equal([reduced.status, reduced.count], ['computed', 2], 'large reducible components retain machine-value semantics');
  equal(call(reducible, {kind: 'isolate'}).value, admitted.value, 'component normalization preserves complete intervals');
  equal(call(coefficients([-2, 0, 1]), count, {max_work: '10000'}).status, 'computed', 'canonical input fits fixed work profile');
  equal(call(reducible, count, {max_work: '10000'}).reason, 'cas_root_work_budget', 'temporary normalization work shares root allowance');
  equal(call(reducible, count, {}, {max_estimated_bits: 128}).reason, 'cas_root_literal_bit_budget', 'component bit growth admitted before parsing');
  const canonical = call(expression, count, {max_work: '000100000000'});
  equal(canonical.root_resource_limits.max_work, '100000000', 'effective limits are canonicalized');
  equal(call(expression, count, {}, {max_polynomial_clone_bytes: '0'}).reason, 'cas_root_payload_budget', 'conversion shares outer payload allowance');
}
