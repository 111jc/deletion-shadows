"""Independent audit of forced words by edit distance to subsequence avoidance.

This program does not import the original verifier or Lean. A host protects
the target if the least number of deletions needed to avoid it exceeds R.
The dynamic program tracks the number of possible hosts, including hosts
merged into the same cost-vector state. Run with standard Python 3.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import csv
import sys


def canonical(word):
    labels = {}
    return tuple(labels.setdefault(x, len(labels)) for x in word)


@lru_cache(maxsize=None)
def protecting_count(q, target, radius):
    m = len(target)
    host_length = m + 2 * radius
    if m == 0:
        return q ** host_length
    cap = radius + 1

    @lru_cache(maxsize=None)
    def advance(costs, ch):
        # Drop ch, at cost one. Every state with cost > radius is equivalent.
        best = [min(cost + 1, cap) for cost in costs]
        for j, cost in enumerate(costs):
            # Keep ch for free and update greedy prefix matching.
            k = j + int(target[j] == ch)
            if k < m and cost < best[k]:
                best[k] = cost
        return tuple(best)

    start = (0,) + (cap,) * (m - 1)
    population = {start: 1}
    for _ in range(host_length):
        following = Counter()
        for costs, how_many in population.items():
            for ch in range(q):
                following[advance(costs, ch)] += how_many
        population = following
    if sum(population.values()) != q ** host_length:
        raise AssertionError("Host multiplicities do not sum to the layer size")
    answer = population.get((cap,) * m, 0)
    advance.cache_clear()
    return answer


def subsequences(word, length):
    return {tuple(word[i] for i in keep) for keep in combinations(range(len(word)), length)}


def direct_counts(q, m, r):
    # Enumerate actual position subsets at BOTH layers, with no cost states.
    alphabet = range(q)
    shadows = {c: subsequences(c, m) for c in product(alphabet, repeat=m+r)}
    counts = Counter()
    for host in product(alphabet, repeat=m+2*r):
        possible = subsequences(host, m+r)
        required = set.intersection(*(shadows[c] for c in possible))
        counts.update(required)
    for target in product(alphabet, repeat=m):
        want = protecting_count(q, canonical(target), r)
        if counts[target] != want:
            raise AssertionError(("direct", q, m, r, target, counts[target], want))


def run_criterion(word):
    if len(set(word)) > 2:
        return False
    lengths = []
    for i, symbol in enumerate(word):
        if i == 0 or word[i-1] != symbol:
            lengths.append(1)
        else:
            lengths[-1] += 1
    return all(length == 1 for length in lengths[1:-1])


def literal_examples():
    for r in (1, 2):
        n = 4 + r
        words = tuple(product(range(2), repeat=n))
        shadows = {c: subsequences(c, 4) for c in words}
        u, v = (0, 1, 1, 0), (1, 0, 0, 1)
        for omitted in ((u,), (v,), (u, v)):
            code = {c for c, shadow in shadows.items() if shadow.isdisjoint(omitted)}
            missed = [h for h in product(range(2), repeat=n+r)
                      if subsequences(h, n).isdisjoint(code)]
            individual_shadow = set().union(*(shadows[c] for c in code))
            if len(omitted) == 1:
                assert not missed and len(individual_shadow) == 15
            else:
                assert missed and len(individual_shadow) == 14
            print(f"m=4 R={r} omitted={omitted} code_size={len(code)} "
                  f"missing_hosts={len(missed)} shadow={len(individual_shadow)}",
                  file=sys.stderr)
    codeword = (0, 1)
    assert subsequences(codeword, 1) == {(0,), (1,)}
    assert codeword not in subsequences((0, 0, 0), 2)
    print("reverse example: C={01}, both one-bit words covered, host 000 missed",
          file=sys.stderr)


def main():
    grid = [(1, 6, (0, 1, 4, 7)), (2, 7, (0, 1, 2, 4, 5)),
            (3, 5, (0, 1, 3, 4)), (4, 4, (0, 1, 2, 3)),
            (5, 3, (0, 1, 2))]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["q", "m", "r", "targets", "found", "formula"])
    cases = targets = positive_cases = 0
    for q, max_m, radii in grid:
        for m in range(max_m+1):
            for r in radii:
                found = 0
                for word in product(range(q), repeat=m):
                    actual = protecting_count(q, canonical(word), r) > 0
                    expected = r == 0 or run_criterion(word)
                    if actual != expected:
                        raise AssertionError(("criterion", q, m, r, word, actual, expected))
                    found += int(actual)
                formula = q**m if r == 0 else (1 if m == 0 else q+q*(q-1)*m*(m-1)//2)
                if found != formula:
                    raise AssertionError(("cardinality", q, m, r, found, formula))
                writer.writerow([q, m, r, q**m, found, formula])
                cases += 1
                targets += q**m
                positive_cases += int(r > 0)
    direct = [(1,0,2), (2,2,0), (2,3,2), (2,4,1), (2,4,2), (3,3,1), (3,4,1)]
    for q, m, r in direct:
        direct_counts(q, m, r)
    literal_examples()
    print(f"PASS total_triples={cases} positive_radius_triples={positive_cases} "
          f"zero_radius_triples={cases-positive_cases} word_cases={targets} "
          f"position_subset_comparisons={len(direct)}", file=sys.stderr)


if __name__ == "__main__":
    main()
