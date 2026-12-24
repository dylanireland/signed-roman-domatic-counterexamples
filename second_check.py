#!/usr/bin/env python3
"""Second check of the paper

    Counterexamples to conjectures of Volkmann on signed Roman k-domatic numbers

with separately written code and other methods. Python 3, no other packages, only whole numbers.
Run it with  python3 second_check.py  in the folder that also has regular_graphs.json. The last line is CONFIRMED, or the program
stops with an error.

A function f with the values -1, 1, 2 is stored as two sets of vertices, the places of 2 and the places of -1, and a set of vertices is
stored as one whole number (bit v is 1 if v belongs to the set). The sum of f over a set X is |X| + |X and twos| - 2 |X and minus|.

Part 1 tests the families of Theorems 4, 8 and 9 and Remark 2. The networks are built in another way than in verify.py. For the powers of cycles the
vectors are different ones too: if they have two entries 2, there is one place between these two. For larger k the program does not go
through all vertices. It counts the residues in the neighborhoods of the vertex 0, which is enough because x -> x+1 maps the network to
itself, and tests the numbers and vectors that the proof of Theorem 8 needs.
Part 2 is about conjecture (A) and powers of 2 (Theorem 10 and Lemma 11). If the bound n+1 is attained, then p = d+1 and q = n-d are at
least k, they divide kn, and for even k they divide kn/2. The program lists all such pairs for a given k. For k = 2, 4, ..., 64 there is none
with n(p-1) even. For the other k the pair that belongs to Table 4 has to be in the list.
Part 3 goes through all regular graphs with at most 12 vertices that could violate (A) or (B). The lists in regular_graphs.json come from the
program geng of B. D. McKay. It finds no graph for (A) and two graphs for (B).
"""
import collections
import itertools
import json
import math
import os
import time
from fractions import Fraction


def size(x):
    return bin(x).count('1')


def union(sets):
    x = 0
    for s in sets:
        x |= s
    return x


def good(nb, closed, k, two, minus, need_two):
    """nb[v] = neighbors of v; are all sums at least k, and does every place of -1 have a neighbor with value 2?"""
    for v, s in enumerate(nb):
        x = s | 1 << v if closed else s
        if size(x) + size(x & two) - 2 * size(x & minus) < k:
            return False
        if need_two and minus >> v & 1 and not s & two:
            return False
    return two & minus == 0


def family_size(nb, closed, k, family, need_two=True):
    """the number of functions, after testing that they are a family"""
    assert len(set(family)) == len(family)
    assert all(good(nb, closed, k, two, minus, need_two) for two, minus in family)
    for v in range(len(nb)):
        a = sum(two >> v & 1 for two, minus in family)
        b = sum(minus >> v & 1 for two, minus in family)
        assert len(family) + a - 2 * b <= k
    return len(family)


def other(nb):
    everything = (1 << len(nb)) - 1
    return [everything ^ s ^ 1 << v for v, s in enumerate(nb)]


def from_rule(V, arrow):
    """arrow(u, v) says whether there is an arrow from u to v"""
    return [union(1 << i for i, u in enumerate(V) if u != v and arrow(u, v)) for v in V]


def store(V, value):
    return (union(1 << i for i, v in enumerate(V) if value(v) == 2), union(1 << i for i, v in enumerate(V) if value(v) == -1))


def regular(nb, d):
    n = len(nb)
    return all(size(s) == d for s in nb) and all(sum(s >> u & 1 for s in nb) == d for u in range(n))


def rotations(y):
    return [y[i:] + y[:i] for i in range(len(y))]


def vectors(m, total, r):
    """r vectors of length m with the given sum, pairwise different up to rotation, each with m different rotations"""
    out, seen = [], set()
    twos = (0,) if (m + total) % 2 else (0, 2)
    rest = [i for i in range(m) if i not in twos]
    minus = (m + len(twos) - total) // 2
    for ones in itertools.combinations(rest, len(rest) - minus):
        y = tuple(2 if i in twos else 1 if i in ones else -1 for i in range(m))
        assert sum(y) == total
        turned = rotations(y)
        first = max(turned)
        if len(set(turned)) == m and first not in seen:
            seen.add(first)
            out.append(y)
            if len(out) == r:
                return out
    raise AssertionError('not enough vectors')


def row(k):
    """a row of Table 4: n, h, m1, m2, r1, r2"""
    w = k
    while w % 2 == 0:
        w //= 2
    if k % 2 == 1:
        return (k + 1) * (k * k + k - 1), (k - 1) * (k + 1) ** 2 // 2, k * k + k - 1, k + 1, k, k
    if k % 4 == 2:
        h = (w * w + 2 * w - 1) // 2
        return (w + 2) * h, h, w + 2, h, w, w
    h = (w * (k + 2) // 2 - 1) // 2
    return (k + 2) * h, h, (k + 2) // 2, h, w, k


# ------------------------------------------------------------------ part 1
def part_one():
    # G_a: the vertices are 0 (= r) and pairs (c, x) with c = 1, 2, 3, 4 for the parts T, F, S, U on the circle 0, 1, 2, 3, 4
    for a in range(3, 10):
        V = [(0, 0)] + [(c, x) for c in (1, 2, 3, 4) for x in range(a)]

        def edge(u, v):
            return (u[0] - v[0]) % 5 in (1, 4) or u[0] == v[0] in (1, 4)
        nb = from_rule(V, edge)
        co = other(nb)
        assert regular(nb, 2 * a) and regular(co, 2 * a)

        def spin(i, x):                             # -1 at place i, 2 at the places i+1 and i+2
            return {0: -1, 1: 2, 2: 2}.get((x - i) % a, 1)

        def functions(P, Q):
            return [store(V, lambda v: spin(i, v[1]) if v[0] == P else spin(j, v[1]) if v[0] == Q else 1)
                    for i in range(a) for j in (i, (i + 1) % a)]
        k = 2 * a + 1
        for need_two in (True, False):              # signed and weak
            assert family_size(nb, True, k, functions(1, 4) + [(0, 0)], need_two) == k
            assert family_size(co, True, k, functions(2, 3) + [(0, 0)], need_two) == k
        assert family_size(nb, False, k - 1, functions(2, 3)) == k - 1 == family_size(co, False, k - 1, functions(1, 4))
    print('Theorem 4: G_3 to G_9, with 13 to 37 vertices')

    # conjecture (B): a vertex x of B_N is the pair (x mod N, x mod N-1); u - v = (t, t + (N-2)/2) for t = 1, ..., N-1
    for k in range(2, 13):
        N = k + 2 if k % 2 == 0 else k + 1
        V = [(i, j) for j in range(N - 1) for i in range(N)]
        if k % 2:
            V += [(i, 'extra') for i in range(N)]

        def arrow(u, v):
            if 'extra' in (u[1], v[1]):
                return u[1] == v[1]
            t = (u[0] - v[0]) % N
            return t > 0 and (u[1] - v[1] - t - (N - 2) // 2) % (N - 1) == 0
        nb = from_rule(V, arrow)
        co = other(nb)
        n, d = len(V), size(nb[0])
        assert regular(nb, d) and regular(co, n - 1 - d) and d == (k if k % 2 else k + 1) and n - 1 - d >= k
        y = [1] * (N - 1)                           # one -1 and one 2 for even k, one -1 and two 2 for odd k; the order is another one
        y[0], y[-1] = -1, 2
        if k % 2:
            y[1] = 2
        first = [store(V, lambda v: 1 if v[1] == 'extra' else y[(v[1] - c) % (N - 1)]) for c in range(N - 1)]
        second = [store(V, lambda v: z[v[0]]) for y2 in vectors(N, 1, k) for z in rotations(y2)]
        one, two = family_size(nb, False, k, first), family_size(co, False, k, second)
        assert (one, two) == (d, n - 1 - d) and one + two == n - 1 > n - 2
    print('Theorem 9: conjecture (B) fails for k = 2 to 12')

    # conjecture (A) for all k that are no power of 2; the vertices of C_n^h with n <= 600 are tested one by one
    done = []
    for k in range(3, 41):
        if k & (k - 1) == 0:
            continue
        n, h, m1, m2, r1, r2 = row(k)
        assert n > 2 * h + 1 and n - 2 * h >= k <= 2 * h + 1
        near = collections.Counter(x % m1 for x in range(-h, h + 1))
        far = collections.Counter(x % m2 for x in [0] + list(range(h + 1, n - h)))
        assert n % m1 == n % m2 == 0 and near == {x: r1 for x in range(m1)} and far == {x: r2 for x in range(m2)}
        assert k % r1 == k % r2 == 0 and r1 * m1 + r2 * m2 == n + 1
        Y, Z = vectors(m1, k // r1, r1), vectors(m2, k // r2, r2)
        if n <= 600:
            block = (1 << 2 * h + 1) - 1            # 2h+1 consecutive vertices
            everything = (1 << n) - 1
            nb = []
            for x in range(n):
                s = block << (x - h) % n
                nb.append((s & everything | s >> n) ^ 1 << x)
            first = [store(range(n), lambda x: z[x % m1]) for y in Y for z in rotations(y)]
            second = [store(range(n), lambda x: z[x % m2]) for y in Z for z in rotations(y)]
            assert family_size(nb, True, k, first) + family_size(other(nb), True, k, second) == n + 1
            done.append(k)
    print('Theorem 8: conjecture (A) fails for all k from 3 to 40 that are no power of 2; all vertices tested for k =', ', '.join(map(str, done)))

    # the digraphs of X. Wang in another description: 2k-1 classes of two vertices (c, 0) and (c, 1), the classes 1+2r and 2+2r are partners, and
    # every vertex has exactly one arrow from each class other than its own
    for k in range(2, 21):
        V = [(c, s) for s in (0, 1) for c in range(2 * k - 1)]

        def side(c, v):                             # which vertex of the class c has an arrow to v?
            if v[0] == 0:
                return 0
            if c == 0:
                return v[0] % 2
            return 1 if (c + 1) // 2 == (v[0] + 1) // 2 else v[1]
        nb = from_rule(V, lambda u, v: u[0] != v[0] and u[1] == side(u[0], v))
        co = other(nb)
        assert regular(nb, 2 * k - 2) and regular(co, 2 * k - 1)
        first = [store(V, lambda v: z[v[0]]) for z in rotations((1,) + (2,) * (k - 1) + (-1,) * (k - 1))]
        second = []
        for x in range(k):                          # g and 1 - g; x gives the values at (1+2r, 0)
            for turn in (False, True):
                def g(v):
                    c, s = v
                    if s == 1 or c == 0:            # the class 0 has 2 and -1; (c, 1) has -1 for odd c and 2 for even c
                        two = s == 0 if c == 0 else c % 2 == 0
                    else:
                        two = (x >> (c - 1) // 2 & 1 == 1) == (c % 2 == 1)
                    return 2 if two != turn else -1
                second.append(store(V, g))
        for need_two in (True, False):              # signed and weak
            assert family_size(nb, True, k, first, need_two) == 2 * k - 1
            assert family_size(co, True, k, second, need_two) == 2 * k
        assert 4 * k - 1 > len(V)
    print('Remark 2: the digraphs of X. Wang refute conjectures (C) and (D) for k = 2 to 20 and k = 3 to 20')


# ------------------------------------------------------------------ part 2
def pairs(k):
    """all (n, d) with p = d+1 <= q = n-d, p >= k, such that p and q divide k n, and k n / 2 if k is even, and n d is even.
    k (q-1) = x p and k (p-1) = y q give p = k (k+y) / (k k - x y) and q = k (k+x) / (k k - x y), so x y < k k."""
    found = set()
    for x in range(1, k * k):
        for y in range(1, (k * k - 1) // x + 1):
            c = k * k - x * y
            if k * (k + y) % c or k * (k + x) % c:
                continue
            p, q = k * (k + y) // c, k * (k + x) // c
            n = p + q - 1
            assert k * (q - 1) == x * p and k * (p - 1) == y * q
            half = 2 if k % 2 == 0 else 1
            if k <= p <= q and n * (p - 1) % 2 == 0 and k * n // half % p == 0 and k * n // half % q == 0 and k * n % half == 0:
                found.add((n, p - 1))
    return sorted(found)


def part_two():
    assert pairs(3) == [(5, 2), (8, 2), (10, 4), (12, 3), (20, 5), (35, 14), (44, 11)]
    assert pairs(6) == [(20, 5), (35, 14), (44, 11)]
    none = [k for k in range(2, 65) if not pairs(k)]
    assert none == [2, 4, 8, 16, 32, 64]
    for k in range(3, 41):
        if k & (k - 1):
            n, h = row(k)[:2]
            assert (n, min(2 * h, n - 1 - 2 * h)) in pairs(k)
    print('Theorem 10: among k = 2, ..., 64 there is no possible pair (n, degree) exactly for k =', ', '.join(map(str, none)))


# ------------------------------------------------------------------ part 3
def decode(line):
    n = ord(line[0]) - 63
    bits = ''.join(format(ord(c) - 63, '06b') for c in line[1:])
    nb = [0] * n
    i = 0
    for v in range(n):
        for u in range(v):
            if bits[i] == '1':
                nb[u] |= 1 << v
                nb[v] |= 1 << u
            i += 1
    return nb


def invertible(rows, n, prime=999983):
    """is the 0-1 matrix with these rows invertible modulo a prime? Then it is invertible, and every system has one solution."""
    M = [[r >> u & 1 for u in range(n)] for r in rows]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c]), None)
        if p is None:
            return False
        M[c], M[p] = M[p], M[c]
        inverse = pow(M[c][c], prime - 2, prime)
        for r in range(c + 1, n):
            if M[r][c]:
                m = M[r][c] * inverse % prime
                M[r] = [(a - m * b) % prime for a, b in zip(M[r], M[c])]
    return True


def solutions(sets, nb, k):
    """all functions with the sum exactly k on every one of the sets and with a neighbor of value 2 for every -1"""
    n = len(nb)
    inside = [[i for i, s in enumerate(sets) if s >> v & 1] for v in range(n)]
    out = []

    def go(v, two, minus, missing, places):         # missing[i] = k minus the sum so far on set i, places[i] = vertices still to come
        if v == n:
            if all(not minus >> u & 1 or nb[u] & two for u in range(n)):
                out.append((two, minus))
            return
        places = [p - (s >> v & 1) for p, s in zip(places, sets)]
        for x in (-1, 1, 2):
            new = [r - x * (s >> v & 1) for r, s in zip(missing, sets)]
            if all(-places[i] <= new[i] <= 2 * places[i] for i in inside[v]):
                go(v + 1, two | (x == 2) << v, minus | (x == -1) << v, new, places)
    go(0, 0, 0, [k] * len(sets), [size(s) for s in sets])
    return out


def choose_family(fs, number, n, k):
    """can we choose so many of the functions that they add up to exactly k at every vertex?"""
    rows = [[1 + (t >> v & 1) - 2 * (m >> v & 1) for v in range(n)] for t, m in fs]

    def go(i, left, rest):
        if left == 0:
            return not any(rest)
        if len(rows) - i < left or any(r > 2 * left or r < -left for r in rest):
            return False
        return go(i + 1, left - 1, [r - x for r, x in zip(rest, rows[i])]) or go(i + 1, left, rest)
    return go(0, number, [k] * n)


def violates(nb, k, closed):
    """are there families of the largest possible size for the graph and for its complement?"""
    n = len(nb)
    sides = [(x, [s | 1 << v for v, s in enumerate(x)] if closed else x) for x in (nb, other(nb))]
    if any(size(sets[0]) > 1 and invertible(sets, n) for x, sets in sides):
        return False                                # at most one function has all sums k, but we need more than one
    for x, sets in sides:
        fs = solutions(sets, x, k)
        if len(fs) < size(sets[0]) or not choose_family(fs, size(sets[0]), n, k):
            return False
    return True


def triangles(nb):
    return sum(size(nb[u] & nb[v]) for v in range(len(nb)) for u in range(v) if nb[v] >> u & 1) // 3


def part_three():
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'regular_graphs.json')) as h:
        lists = json.load(h)
    seen, hits = 0, []
    for closed, k_min in ((True, 3), (False, 2)):
        for n in range(3, 13):
            for d in range(1, (n + 1) // 2):
                p, q = (d + 1, n - d) if closed else (d, n - 1 - d)
                for k in range(k_min, min(p, q) + 1):
                    if n * d % 2 or Fraction(k * n, p).denominator > 1 or Fraction(k * n, q).denominator > 1:
                        continue
                    for line in lists['%d,%d' % (n, d)]:
                        nb = decode(line)
                        seen += 1
                        if violates(nb, k, closed):
                            hits.append(('A' if closed else 'B', k, n, d, triangles(nb)))
    # the two graphs: cubic, 12 vertices, k = 2; the Moebius ladder has no triangle, the truncated tetrahedron has four
    assert sorted(hits) == [('B', 2, 12, 3, 0), ('B', 2, 12, 3, 4)], hits
    ladder = [1 << (x + 1) % 12 | 1 << (x - 1) % 12 | 1 << (x + 6) % 12 for x in range(12)]
    assert violates(ladder, 2, False) and not violates(ladder, 3, True)
    print('Section 5: %d graphs with at most 12 vertices tested, no violation of (A), two graphs violate (B)' % seen)


if __name__ == '__main__':
    t = time.time()
    assert math.comb(5, 3) == 10
    part_one()
    part_two()
    part_three()
    print('%.0f seconds' % (time.time() - t))
    print('CONFIRMED')
