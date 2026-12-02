"""Independent finite check of insertion coverings and their deletion shadows.

Words are base-q integers with an explicit layer length. No Lean code is read.
The standard-library program writes a CSV to stdout; the literal codebook
checks and the final summary go to stderr.
"""
import csv
import sys
from itertools import product


def children(value, length, q):
    """All one-deletion children, including harmless repeated entries."""
    power = 1
    for _ in range(length):
        yield (value // (power * q)) * power + value % power
        power *= q


def union(values):
    result = 0
    for value in values:
        result |= value
    return result


def intersection(values):
    values = iter(values)
    result = next(values)
    for value in values:
        result &= value
    return result


def forced_by_layers(q, m, radius):
    # At the codeword layer each bit records a target in the deletion shadow.
    layer = [1 << i for i in range(q ** m)]
    for length in range(m + 1, m + radius + 1):
        layer = [union(layer[j] for j in children(i, length, q))
                 for i in range(q ** length)]
    # A host forces exactly the intersection across all its possible codewords.
    for length in range(m + radius + 1, m + 2 * radius + 1):
        layer = [intersection(layer[j] for j in children(i, length, q))
                 for i in range(q ** length)]
    return union(layer)


def predicted(q, m):
    answer = 0
    for i, w in enumerate(product(range(q), repeat=m)):
        switches = [k for k in range(1, m) if w[k - 1] != w[k]]
        if len(set(w)) <= 2 and (not switches or switches[-1] - switches[0] + 1 == len(switches)):
            answer |= 1 << i
    return answer


def word_at(value, length, q):
    return tuple((value // q ** j) % q for j in reversed(range(length)))


def is_subsequence(needle, haystack):
    stream = iter(haystack)
    return all(any(x == y for y in stream) for x in needle)


def literal_codebooks(q, m, radius):
    """Enumerate all subsets of the middle layer using the original definitions."""
    words = lambda n: [word_at(i, n, q) for i in range(q ** n)]
    short, middle, long = words(m), words(m + radius), words(m + 2 * radius)
    up = [union(1 << j for j, z in enumerate(long) if is_subsequence(y, z)) for y in middle]
    down = [union(1 << j for j, w in enumerate(short) if is_subsequence(w, y)) for y in middle]
    full = (1 << len(long)) - 1
    forced = (1 << len(short)) - 1
    covers = 0
    for mask in range(1 << len(middle)):
        chosen = [j for j in range(len(middle)) if mask & (1 << j)]
        if union(up[j] for j in chosen) == full:
            covers += 1
            forced &= union(down[j] for j in chosen)
    return forced, covers, 1 << len(middle)


def avoidance_examples():
    """Direct subsequence tests for two obstruction families and a forced word."""
    examples = [(2, (0, 1, 1, 0), 1, True),
                (2, (0, 1, 0, 1), 1, False),
                (2, (0, 1, 1, 1, 0), 2, True),
                (3, (0, 1, 2), 2, True)]
    for q, target, r, should_cover in examples:
        m = len(target)
        code = [c for c in product(range(q), repeat=m+r) if not is_subsequence(target, c)]
        missed = [z for z in product(range(q), repeat=m+2*r)
                  if not any(is_subsequence(c, z) for c in code)]
        if (len(missed) == 0) != should_cover:
            raise AssertionError((target, r, missed[:1]))
        fmt = lambda w: "".join(map(str, w))
        witness = fmt(missed[0]) if missed else "-"
        print(f"avoidance q={q} w={fmt(target)} r={r} code_size={len(code)} "
              f"uncovered_hosts={len(missed)} first_uncovered={witness}", file=sys.stderr)


def main():
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["q", "target_length", "radius", "host_words", "forced_words", "predicted_count"])
    total_hosts = total_targets = rows = 0
    for q, max_m, max_r in [(2, 11, 3), (3, 6, 2), (4, 4, 2), (5, 3, 1)]:
        for m in range(0, max_m + 1):
            expected = predicted(q, m)
            count = 1 if m == 0 else q + q*(q-1)*m*(m-1)//2
            for r in range(1, max_r + 1):
                actual = forced_by_layers(q, m, r)
                if actual != expected or actual.bit_count() != count:
                    raise AssertionError((q, m, r, actual ^ expected))
                hosts = q ** (m + 2*r)
                writer.writerow([q, m, r, hosts, actual.bit_count(), count])
                total_hosts += hosts
                total_targets += q ** m
                rows += 1
    tested = 0
    for q, m, r in [(2, 1, 1), (2, 2, 1), (2, 3, 1), (2, 2, 2), (3, 1, 1)]:
        forced, covers, books = literal_codebooks(q, m, r)
        if forced != predicted(q, m):
            raise AssertionError(("literal", q, m, r))
        print(f"literal q={q} m={m} r={r} codebooks={books} insertion_covers={covers} forced={forced.bit_count()}", file=sys.stderr)
        tested += books
    avoidance_examples()
    print(f"PASS cases={rows} host_instances={total_hosts} target_instances={total_targets} literal_codebooks={tested}", file=sys.stderr)


if __name__ == "__main__":
    main()
