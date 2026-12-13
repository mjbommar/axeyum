// Compare the SMT-LIB boundary with an independent explicit finite-set model.
export function checkFiniteSets(wasm, equal) {
  const domains = [
    ['Bool', ['false', 'true']],
    ['(_ BitVec 2)', ['#b00', '#b01', '#b10', '#b11']],
  ];
  const comparisons = [
    ['<', (a, b) => a < b],
    ['<=', (a, b) => a <= b],
    ['=', (a, b) => a === b],
    ['>=', (a, b) => a >= b],
    ['>', (a, b) => a > b],
  ];

  function check(assertion, expected, label) {
    const source = `(assert ${assertion})(check-sat)`;
    const result = JSON.parse(wasm.solve_smtlib_json(source, 2000));
    equal(result.status, expected ? 'sat' : 'unsat', label);
  }

  for (const [sort, elements] of domains) {
    const empty = `(as set.empty (Set ${sort}))`;
    const subsets = Array.from({length: 2 ** elements.length}, (_, mask) =>
      elements.filter((_, index) => mask & (1 << index)));
    const terms = subsets.map(subset => subset.reduce(
      (set, value) => `(set.union ${set} (set.singleton ${value}))`, empty));
    const indices = new Map(subsets.map((subset, index) => [subset.join(','), index]));

    for (const [left, subset] of subsets.entries()) {
      const lhs = terms[left];
      for (const value of elements) {
        const member = `(set.member ${value} ${lhs})`;
        const contains = subset.includes(value);
        check(member, contains, `${sort} membership ${left} ${value}`);
        check(`(not ${member})`, !contains, `${sort} negated membership ${left} ${value}`);
      }
      for (const [op, compare] of comparisons) {
        check(`(${op} (set.card ${lhs}) 2)`, compare(subset.length, 2),
          `${sort} cardinality ${op} 2 for ${left}`);
        check(`(${op} 2 (set.card ${lhs}))`, compare(2, subset.length),
          `${sort} 2 ${op} cardinality for ${left}`);
      }
      for (const [right, other] of subsets.entries()) {
        const rhs = terms[right];
        const operations = [
          ['union', elements.filter(value => subset.includes(value) || other.includes(value))],
          ['inter', subset.filter(value => other.includes(value))],
          ['minus', subset.filter(value => !other.includes(value))],
        ];
        for (const [op, expected] of operations) {
          const literal = terms[indices.get(expected.join(','))];
          const relation = `(= (set.${op} ${lhs} ${rhs}) ${literal})`;
          check(relation, true, `${sort} ${op} ${left} ${right}`);
          check(`(not ${relation})`, false, `${sort} negated ${op} ${left} ${right}`);
        }
        const relation = `(set.subset ${lhs} ${rhs})`;
        const subsetHolds = subset.every(value => other.includes(value));
        check(relation, subsetHolds, `${sort} subset ${left} ${right}`);
        check(`(not ${relation})`, !subsetHolds, `${sort} negated subset ${left} ${right}`);
      }
    }
  }
}
