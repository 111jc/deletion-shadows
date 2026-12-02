"""Independent finite audit of the insertion-cover manuscript.

Run with Python 3.10 or later. Only the standard library is used. This file
does not import the manuscript's checker or use its witness construction.
It builds the two subsequence incidence matrices by matching literal words.
"""
from itertools import groupby, product
from math import comb


def words(q, n):
    return list(product(range(q), repeat=n))


def embeds(short, long):
    """Greedily match each short letter strictly after its predecessor."""
    remaining = iter(long)
    return all(letter in remaining for letter in short)


def incidence(q, m, r):
    targets = words(q, m)
    hosts = words(q, m + 2*r)
    rows = []
    for center in words(q, m + r):
        shadow = sum(1 << i for i, u in enumerate(targets) if embeds(u, center))
        covered = bytearray((len(hosts) + 7) // 8)
        for i, h in enumerate(hosts):
            if embeds(center, h):
                covered[i // 8] |= 1 << (i % 8)
        rows.append((shadow, int.from_bytes(covered, 'little')))
    return targets, (1 << len(hosts)) - 1, rows


def attainable_shadows(targets, all_hosts, rows):
    """Test every permitted target set T by admitting every center with D(c) in T.

    A cover with shadow contained in T exists exactly when these centers
    together reach all hosts. The subset transform accumulates those hosts.
    The union of their shadows also tells us if that T is attained exactly.
    """
    size = 1 << len(targets)
    coverable = [0] * size
    actual = [0] * size
    for shadow, covered in rows:
        coverable[shadow] |= covered
        actual[shadow] |= shadow
    for bit in range(len(targets)):
        step = 1 << bit
        for base in range(0, size, 2*step):
            for idx in range(base, base + step):
                coverable[step+idx] |= coverable[idx]
                actual[step+idx] |= actual[idx]
    return {t for t in range(size) if coverable[t] == all_hosts and actual[t] == t}


def all_codebooks(all_hosts, rows):
    """Direct enumeration of each codebook, feasible for at most 16 centers."""
    total = 1 << len(rows)
    upper, lower = [0] * total, [0] * total
    admissible, shadows = 0, set()
    for mask in range(1, total):
        bit = mask & -mask
        parent = mask ^ bit
        shadow, covered = rows[bit.bit_length()-1]
        upper[mask] = upper[parent] | covered
        lower[mask] = lower[parent] | shadow
        if upper[mask] == all_hosts:
            admissible += 1
            shadows.add(lower[mask])
    return total, admissible, shadows


def forced_from_rows(targets, all_hosts, rows):
    """Can any insertion cover omit this particular target?"""
    forced = set()
    for index, target in enumerate(targets):
        covered = 0
        for shadow, reached in rows:
            if not (shadow >> index) & 1:
                covered |= reached
        if covered != all_hosts:
            forced.add(target)
    return forced


def claimed_forced(target):
    runs = [sum(1 for _ in run) for _, run in groupby(target)]
    return len(set(target)) <= 2 and all(length == 1 for length in runs[1:-1])


def require(test, message):
    if not test:
        raise AssertionError(message)


def main():
    print("Binary m=4: enumerate all 65,536 candidate shadow sets for each radius")
    for r in range(1, 6):
        targets, all_hosts, rows = incidence(2, 4, r)
        shadows = attainable_shadows(targets, all_hosts, rows)
        full = (1 << len(targets)) - 1
        missing = sorted([tuple("".join(map(str, u)) for i, u in enumerate(targets)
                                if not ((mask >> i) & 1)) for mask in shadows])
        require(missing == [(), ("0110",), ("1001",)], (r, missing))
        intersection = full
        for mask in shadows:
            intersection &= mask
        print(f"  r={r}, exact shadows={len(shadows)}, "
              f"size of intersection={intersection.bit_count()}, "
              f"minimum size={min(s.bit_count() for s in shadows)}, missing={missing}")

    print("Direct enumeration of all codebooks on small parameter triples")
    for q, m, r in ((1, 0, 2), (1, 4, 3), (2, 0, 2), (2, 3, 0),
                    (2, 2, 2), (2, 3, 1), (3, 1, 1), (4, 1, 1)):
        targets, all_hosts, rows = incidence(q, m, r)
        total, admissible, shadows = all_codebooks(all_hosts, rows)
        require(shadows == attainable_shadows(targets, all_hosts, rows), (q, m, r))
        # In each of these boundary or short cases all targets are compulsory.
        require(shadows == {(1 << len(targets))-1}, (q, m, r, shadows))
        print(f"  q={q}, m={m}, r={r}, codebooks={total}, insertion covers={admissible}")

    print("Higher alphabets: compare individual target membership and cardinality")
    for q, m, r in ((3, 3, 1), (3, 3, 2), (3, 4, 1), (4, 3, 1), (5, 3, 1)):
        targets, all_hosts, rows = incidence(q, m, r)
        forced = forced_from_rows(targets, all_hosts, rows)
        require(forced == {u for u in targets if claimed_forced(u)}, (q, m, r))
        require(len(forced) == q + q*(q-1)*comb(m, 2), (q, m, r, len(forced)))
        print(f"  q={q}, m={m}, r={r}, forced={len(forced)}/{len(targets)}")
    print("All independent checks passed.")


if __name__ == '__main__':
    main()
