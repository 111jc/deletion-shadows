"""Exhaustively test the insertion-cover consequence, by deletion sets.

Each bit represents a short word in lexicographic order. At the codeword
length a union collects all short descendants. At the host length an
intersection retains the descendants shared by *every* intermediate word.
The final union ranges over all hosts. No run criterion enters these steps.
"""
from itertools import combinations, groupby
from math import comb


def children(word, length, q):
    place = 1
    for _ in range(length):
        yield word // (place * q) * place + word % place
        place *= q


def forced_mask(q, m, r):
    layer = [1 << i for i in range(q**m)]
    for length in range(m + 1, m + 2*r + 1):
        new_layer = []
        for word in range(q**length):
            child = children(word, length, q)
            mask = layer[next(child)]
            if length <= m + r:
                for c in child:
                    mask |= layer[c]
            else:
                for c in child:
                    mask &= layer[c]
            new_layer.append(mask)
        layer = new_layer
    answer = 0
    for mask in layer:
        answer |= mask
    return answer


def predicted(word, length, q):
    digits = []
    for _ in range(length):
        word, digit = divmod(word, q)
        digits.append(digit)
    runs = [len(list(g)) for _, g in groupby(reversed(digits))]
    return len(set(digits)) <= 2 and all(k == 1 for k in runs[1:-1])


def test_four_bit_minimum(r):
    n = 4 + r
    first, second = "0110", "1001"
    pairs = "".join("01" if i % 2 == 0 else "10" for i in range(r + 2))
    intermediates = {"".join(pairs[i] for i in index)
                     for index in combinations(range(len(pairs)), n)}
    shadow = set()
    covered = []
    for i in range(2**n):
        c = format(i, f"0{n}b")
        targets = {"".join(c[j] for j in index)
                   for index in combinations(range(n), 4)}
        if c in intermediates and targets.isdisjoint((first, second)):
            raise RuntimeError(f"joint witness failed at r={r}")
        belongs = first not in targets
        covered.append(belongs)
        if belongs:
            shadow.update(targets)
    if len(shadow) != 15 or first in shadow:
        raise RuntimeError(f"incorrect attaining shadow at r={r}")
    for length in range(n + 1, n + r + 1):
        covered = [any(covered[c] for c in children(word, length, 2))
                   for word in range(2**length)]
    if not all(covered):
        raise RuntimeError(f"attaining code fails insertion covering at r={r}")


def main():
    cases = [(2, m, r) for m in range(1, 11) for r in (1, 2, 3)]
    cases += [(3, m, r) for m in range(1, 7) for r in (1, 2)]
    cases += [(4, m, r) for m in range(1, 6) for r in (1, 2)]
    total_targets = total_hosts = 0
    print("alphabet,short_length,radius,hosts,forced,targets")
    for q, m, r in cases:
        actual = forced_mask(q, m, r)
        expected = sum(1 << i for i in range(q**m) if predicted(i, m, q))
        if actual != expected or actual.bit_count() != q + q*(q-1)*comb(m, 2):
            raise RuntimeError(f"disagreement at q={q}, m={m}, r={r}")
        hosts = q**(m + 2*r)
        print(f"{q},{m},{r},{hosts},{actual.bit_count()},{q**m}")
        total_hosts += hosts
        total_targets += q**m
    print(f"# {len(cases)} parameter triples, {total_hosts} hosts, "
          f"{total_targets} individual target tests, zero disagreements")
    for r in range(1, 8):
        test_four_bit_minimum(r)
    print("# Joint witness and attaining 15-element deletion shadow passed for radii 1..7.")


if __name__ == "__main__":
    main()
