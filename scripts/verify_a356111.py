#!/usr/bin/env python3
"""Computational and formal verification sources.

Exhaustive independent counts and two-sided bijection checks. Standard Python 3.
The coefficient test uses the published A356111 b-file, with no recurrence
from the conjecture used to generate its left side.
"""
from itertools import combinations_with_replacement, product
from math import comb

A = (1, 1, 2, 6, 23, 102, 497, 2586, 14127, 80146, 468688, 2810163,
     17206549, 107261051, 679096359, 4358360362, 28309516828, 185862601727,
     1232042778231, 8238155634738, 55521191613041, 376888928783870,
     2575334987109807, 17704834935517727, 122401523831513816)


def posets(n):
    """Column j contains precisely the strict predecessors of label j."""
    if n == 0:
        yield ()
        return
    for p in posets(n - 1):
        full = (1 << len(p)) - 1
        for ideal in range(full + 1):
            # If j precedes the new vertex, so do all predecessors of j.
            # Among the other old vertices (new incomparables), every pair
            # must be comparable, or the new vertex completes an antichain.
            if all((pred & ~ideal == 0 if ideal >> j & 1 else
                    ((1 << j) - 1) & ~ideal & ~pred == 0)
                   for j, pred in enumerate(p)):
                yield p + (ideal,)


def components(p):
    todo = set(range(len(p)))
    blocks = []
    while todo:
        start = min(todo)
        comp = {start}
        todo.remove(start)
        stack = [start]
        while stack:
            j = stack.pop()
            neighbors = {i for i in todo if not p[max(i, j)] >> min(i, j) & 1}
            todo -= neighbors
            comp |= neighbors
            stack.extend(neighbors)
        blocks.append(comp)
    return blocks


def colors(p):
    """Independently test both color classes against the original relation."""
    for m in range(1 << len(p)):
        if all(not ((((1 << j) - 1) & ~pred) & (m if m >> j & 1 else ~m))
               for j, pred in enumerate(p)):
            yield m


def encode(p, mask):
    # A path is the tuple of heights of its successive E steps.
    a = [j for j in range(len(p)) if mask >> j & 1]
    b = [j for j in range(len(p)) if not mask >> j & 1]
    return (tuple(sum(not (p[v] >> u & 1) for v in b) for u in a),
            tuple(sum(v < u for v in b) for u in a),
            tuple(sum(p[u] >> v & 1 for v in b) for u in a))


def decode(n, paths):
    upper, middle, lower = paths
    a = [p + y for p, y in enumerate(middle)]
    mask = sum(1 << u for u in a)
    b = [v for v in range(n) if not mask >> v & 1]
    pred = [0] * n
    for chain in (a, b):
        for j, v in enumerate(chain):
            pred[v] = sum(1 << u for u in chain[:j])
    for p, u in enumerate(a):
        for q, v in enumerate(b):
            if q >= upper[p]:
                pred[v] |= 1 << u
            if q < lower[p]:
                pred[u] |= 1 << v
    return tuple(pred), mask


def triples(n):
    for k in range(n + 1):
        paths = list(combinations_with_replacement(range(n - k + 1), k))
        for u, m, l in product(paths, repeat=3):
            if all(x >= y >= z for x, y, z in zip(u, m, l)):
                yield u, m, l


def shift_baxter(n):
    den = (n + 2) * comb(n + 2, 2)
    total = 0
    for k in range(n + 1):
        num = comb(n + 2, k) * comb(n + 2, k + 1) * comb(n + 2, k + 2)
        q, r = divmod(num, den)
        assert r == 0
        total += q
    return total


def main():
    if not __debug__:
        raise SystemExit("Run without -O so verification assertions are enabled.")
    print("Computational and formal verification sources")
    counts, indecomp, colored = [], [], []
    print(" n  posets  indecomp  ordered-colorings")
    for n in range(9):
        f = i = s = 0
        seen = set()
        for p in posets(n):
            blocks = components(p)
            cuts = [j for j in range(1, n)
                    if all(col & ((1 << j) - 1) == (1 << j) - 1 for col in p[j:])]
            boundaries = [0, *cuts, n] if n else [0]
            assert blocks == [set(range(a, b)) for a, b in zip(boundaries, boundaries[1:])]
            f += 1
            i += int(len(blocks) == 1)
            choices = list(colors(p))
            assert len(choices) == 2 ** len(blocks)
            s += len(choices)
            if n <= 5:
                for c in choices:
                    t = encode(p, c)
                    assert t not in seen and decode(n, t) == (p, c)
                    seen.add(t)
        if n <= 5:
            target = list(triples(n))
            assert len(set(target)) == len(target) == len(seen)
            assert seen == set(target)
            for t in target:
                assert encode(*decode(n, t)) == t
        counts.append(f)
        indecomp.append(i)
        colored.append(s)
        assert f == A[n] and s == shift_baxter(n)
        delta = int(n == 0)
        assert f == delta + sum(indecomp[j] * counts[n-j] for j in range(1, n+1))
        assert s == delta + 2 * sum(indecomp[j] * colored[n-j] for j in range(1, n+1))
        print(f"{n:2} {f:7} {i:9} {s:17}")
    # [x^25] only involves A[0] through A[24] since the first factor starts at x.
    bminus1plusx = [0] + [shift_baxter(j-1) + int(j == 1) for j in range(1, 26)]
    for t in range(26):
        actual = sum(bminus1plusx[j] * (2 * int(j == t) - A[t-j])
                     for j in range(1, t+1))
        assert actual == 2 * int(t == 1)
    print("Two-sided exhaustive bijection n=0..5; integer coefficient checks x^0..x^25 passed.")


if __name__ == "__main__":
    main()
