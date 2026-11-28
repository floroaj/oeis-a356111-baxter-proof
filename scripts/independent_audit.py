#!/usr/bin/env python3
"""Independent checker for OEIS A356111.

Written from scratch from the OEIS definition text only. It does NOT import,
read, or copy verify_a356111.py (different enumeration:
all subsets of forward pairs are tested directly against transitivity and the
no-3-antichain condition; no incremental insertion, no path encoding).

Definitions used (OEIS A356111, internal record rev. 19, fetched live):
  R on [n] = {0,...,n-1} (labels shifted by one) is a strict partial order
  with xRy => x < y, and no three distinct pairwise incomparable elements.
All arithmetic is exact integer / Fraction arithmetic; no floats anywhere.
Run with assertions enabled:  python3 independent_audit.py
"""
from fractions import Fraction
from itertools import combinations
from math import comb

# OEIS A356111 b-file values a(0)..a(24), fetched live from
# https://oeis.org/A356111/b356111.txt on the audit date.
B_FILE = [1, 1, 2, 6, 23, 102, 497, 2586, 14127, 80146, 468688, 2810163,
          17206549, 107261051, 679096359, 4358360362, 28309516828,
          185862601727, 1232042778231, 8238155634738, 55521191613041,
          376888928783870, 2575334987109807, 17704834935517727,
          122401523831513816]

EXPECT_A = [1, 1, 2, 6, 23, 102, 497]          # a(0..6)
EXPECT_I = [0, 1, 1, 3, 12, 55, 275]           # indecomposable i(0..6)
EXPECT_T = [1, 2, 6, 22, 92, 422, 2074]        # |T_n| = B_{n+1}, n=0..6
EXPECT_B = [1, 1, 2, 6, 22, 92]                # Baxter B_0..B_5 (A001181)


def all_posets(n):
    """Yield every valid relation R (frozenset of pairs i<j) on n labels.

    Brute force over all 2^(n choose 2) candidate relations. A candidate is
    accepted iff it is transitive and has no 3-element antichain, checked
    directly from the definitions (comparable(i,j) for i<j means (i,j) in R).
    """
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for mask in range(1 << len(pairs)):
        rel = {pairs[t] for t in range(len(pairs)) if mask >> t & 1}
        ok = True
        # Transitivity over all i<j<k.
        for i, j, k in combinations(range(n), 3):
            if (i, j) in rel and (j, k) in rel and (i, k) not in rel:
                ok = False
                break
            # No 3-antichain: among i<j<k some pair must be comparable.
            if (i, j) not in rel and (j, k) not in rel and (i, k) not in rel:
                ok = False
                break
        if ok:
            yield frozenset(rel)


def is_indecomposable(rel, n):
    """Ordinal-indecomposable: n>0 and no cut m (1<=m<n) with i R j for all
    i<m<=j (0-based labels; first m labels entirely below the rest)."""
    if n == 0:
        return False
    for m in range(1, n):
        if all((i, j) in rel for i in range(m) for j in range(m, n)):
            return False
    return True


def chain_colorings(rel, n):
    """Count ordered partitions into 2 named chains: assignments c:[n]->{0,1}
    such that each fiber is a chain (i<j, same color => (i,j) in R)."""
    count = 0
    for mask in range(1 << n):
        good = True
        for i in range(n):
            for j in range(i + 1, n):
                if ((mask >> i) & 1) == ((mask >> j) & 1) and (i, j) not in rel:
                    good = False
                    break
            if not good:
                break
        count += good
    return count


def cghk_term(n, k):
    """Chung-Graham-Hoggatt-Kleiman summand for B_{n+1}, as an exact Fraction;
    the audit asserts each summand is actually an integer."""
    num = comb(n + 2, k) * comb(n + 2, k + 1) * comb(n + 2, k + 2)
    den = comb(n + 2, 1) * comb(n + 2, 2)
    term = Fraction(num, den)
    assert term.denominator == 1, (n, k, term)
    return int(term)


def baxter(m):
    if m == 0:
        return 1
    n = m - 1
    return sum(cghk_term(n, k) for k in range(n + 1))


def det3x3(mat):
    (a, b, c), (d, e, f), (g, h, i) = mat
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def binom_or_zero(nn, kk):
    return comb(nn, kk) if 0 <= kk <= nn else 0


def main():
    if not __debug__:
        raise SystemExit("Run without -O so audit assertions are enabled.")

    # --- Baxter numbers from the CGHK sum vs A001181 prefix ---
    got_b = [baxter(m) for m in range(6)]
    assert got_b == EXPECT_B, got_b
    print("B_0..B_5 (CGHK, exact) =", got_b, "== A001181 prefix: OK")

    # --- Determinant evaluation check (PROOF Lemma 4), n<=8, all k ---
    for n in range(9):
        for k in range(-2, n + 3):
            mat = [[binom_or_zero(n, k + j - i) for j in range(3)]
                   for i in range(3)]
            expect = cghk_term(n, k) if 0 <= k <= n else 0
            assert det3x3(mat) == expect, (n, k, det3x3(mat), expect)
    print("det binom(n,k+j-i) == CGHK term for n<=8, -2<=k<=n+2: OK")

    # --- Direct census n=0..6 from the definition ---
    a_vals, i_vals, t_vals = [], [], []
    for n in range(7):
        posets = list(all_posets(n))
        a = len(posets)
        i_cnt = sum(is_indecomposable(r, n) for r in posets)
        t = sum(chain_colorings(r, n) for r in posets)
        a_vals.append(a)
        i_vals.append(i_cnt)
        t_vals.append(t)
        print(f"n={n}: a={a} i={i_cnt} |T|={t} B_{{n+1}}={baxter(n + 1)}")
        assert a == EXPECT_A[n] == B_FILE[n], (n, a)
        assert i_cnt == EXPECT_I[n], (n, i_cnt)
        assert t == EXPECT_T[n] == baxter(n + 1), (n, t)
        # Ordinal-factorization convolutions (sanity, from counted data):
        delta = 1 if n == 0 else 0
        assert a == delta + sum(i_vals[j] * a_vals[n - j]
                                 for j in range(1, n + 1)), n
        assert t == delta + 2 * sum(i_vals[j] * t_vals[n - j]
                                     for j in range(1, n + 1)), n
    assert a_vals == EXPECT_A and i_vals == EXPECT_I and t_vals == EXPECT_T
    print("a(0..6), i(0..6), |T_0..T_6|=B_{n+1} all match: OK")
    print("NOTE: i(5)=55 confirmed by direct cut test (brief's 54 is wrong;"
          " also 102-(23+6+6+12)=55).")

    # --- The OEIS %e example at n=3 (covering relations -> transitive closure,
    #     labels 1..3 shifted to 0..2) must be among the counted posets ---
    def closure(covers):
        rel = set(covers)
        changed = True
        while changed:
            changed = False
            for (x, y) in list(rel):
                for (y2, z) in list(rel):
                    if y == y2 and (x, z) not in rel:
                        rel.add((x, z))
                        changed = True
        return frozenset(rel)

    examples = [closure({(0, 1)}), closure({(0, 2)}), closure({(1, 2)}),
                closure({(0, 1), (0, 2)}), closure({(0, 1), (1, 2)}),
                closure({(0, 2), (1, 2)})]
    posets3 = set(all_posets(3))
    assert len(examples) == 6 and set(examples) == posets3
    print("All 6 OEIS %e posets at n=3 found and exhaust a(3)=6: OK")

    # --- Product identity (B-1+x)(2-F) = 2x through x^25 ---
    # d_0 = B_0-1 = 0, d_1 = B_1+1, d_j = B_j (j>=2); e_0 = 2-a_0, e_j = -a_j.
    bb = [baxter(m) for m in range(26)]
    for t in range(26):
        coeff = 0
        for j in range(t + 1):
            d = (bb[j] - 1 if j == 0 else bb[j] + (1 if j == 1 else 0))
            rem = t - j
            if d == 0:
                continue  # rem=25 occurs only here (j=0); a(25) never used.
            e = (2 - B_FILE[0]) if rem == 0 else -B_FILE[rem]
            coeff += d * e
        assert coeff == (2 if t == 1 else 0), (t, coeff)
    print("(B(x)-1+x)(2-F(x)) == 2x exactly through x^25: OK")

    print("ALL INDEPENDENT AUDIT CHECKS PASSED")


if __name__ == "__main__":
    main()
