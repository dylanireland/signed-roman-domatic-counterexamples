#!/usr/bin/env python3
"""Checks the counterexamples of the paper

    Counterexamples to conjectures of Volkmann on signed Roman k-domatic numbers

from the definitions. Python 3, no other packages, only whole numbers. The numbers of theorems are those of the paper.
Run it with  python3 verify.py  in the folder that also has counterexamples.json. The last line is CONFIRMED, or the program
stops with an error.

The rules. Every vertex of a network gets one of the values -1, 1, 2. For a number k the values are allowed if
  (i)  for every vertex the values in its neighborhood add up to at least k,
  (ii) every vertex with the value -1 has a neighbor with the value 2.
A family is a list of different allowed ways to give out the values, such that at every vertex the values of all ways together
add up to at most k. The question is how long a family can be. There are three versions of the rules:
  signed   the neighborhood of a vertex contains the vertex itself,
  total    it does not contain the vertex itself,
  weak     like signed, but without rule (ii).
In a network with directions (a digraph) the neighbors of v are the vertices with an arrow to v.

The complement of a network has the same vertices, and exactly those connections that the network does not have. If every vertex
has d neighbors, a family has at most d+1 members, and at most d in the total version. For a network with n vertices and its
complement together this gives n+1, and n-1 in the total version. Four conjectures of L. Volkmann say that this is never reached:
  (A) signed, networks without directions, k >= 3, every vertex has at least k-1 neighbors, also in the complement
  (B) total,  networks without directions, k >= 2, at least k neighbors
  (C) signed, regular digraphs,            k >= 2, at least k-1 neighbors
  (D) weak,   regular digraphs,            k >= 3, at least k/2 - 1 neighbors
(C) was disproved by X. Wang in December 2026. The program builds the networks and the families as they are described in the paper, and those
of Wang, and tests all rules directly.
"""
import json
import os
import time
from itertools import combinations

VALUES = (-1, 1, 2)


# ------------------------------------------------------------------ the rules
# A network is a list: near[v] is the set of the neighbors of v (for a digraph: of all u with an arrow from u to v).

def allowed(near, f, k, version):
    """rules (i) and (ii) for one way f to give out the values"""
    for v in range(len(near)):
        total = sum(f[u] for u in near[v])
        if version != 'total':
            total += f[v]
        if total < k:
            return False
        if version != 'weak' and f[v] == -1 and not any(f[u] == 2 for u in near[v]):
            return False
    return all(x in VALUES for x in f)


def is_family(near, family, k, version):
    different = len(set(map(tuple, family))) == len(family)
    return (different and all(len(f) == len(near) and allowed(near, f, k, version) for f in family)
            and all(sum(f[v] for f in family) <= k for v in range(len(near))))


def complement(near):
    everything = set(range(len(near)))
    return [everything - near[v] - {v} for v in range(len(near))]


def degree(near):
    """the number d such that every vertex has d arrows coming in and d going out"""
    n = len(near)
    numbers = {len(near[v]) for v in range(n)} | {sum(u in near[v] for v in range(n)) for u in range(n)}
    assert len(numbers) == 1 and all(v not in near[v] for v in range(n)), 'not regular'
    return numbers.pop()


def has_directions(near):
    return any(v not in near[u] for v in range(len(near)) for u in near[v])


def counterexample(conjecture, name, k, near, family, family_of_complement):
    """tests that the network violates the conjecture for this k"""
    version, least, k_min, bound = {'A': ('signed', k - 1, 3, 0), 'B': ('total', k, 2, -2), 'C': ('signed', k - 1, 2, 0),
                                    'D': ('weak', k / 2 - 1, 3, 0)}[conjecture]
    other = complement(near)
    n, d, d_other = len(near), degree(near), degree(other)
    assert k >= k_min and d >= least and d_other >= least, 'the conditions of the conjecture do not hold'
    assert conjecture in 'CD' or not has_directions(near)
    assert is_family(near, family, k, version), 'no family for the network'
    assert is_family(other, family_of_complement, k, version), 'no family for the complement'
    one, two = len(family), len(family_of_complement)
    top = (d, d_other) if version == 'total' else (d + 1, d_other + 1)
    assert (one, two) == top, 'not the largest possible number'
    assert one + two > n + bound, 'no counterexample'
    print('  (%s) k=%-3d %-22s n=%-4d %4d + %4d = %4d, but the conjecture says at most %d'
          % (conjecture, k, name, n, one, two, one + two, n + bound), flush=True)


# ------------------------------------------------------------------ lists of values
def shifts(row):
    return [tuple(row[i:]) + tuple(row[:i]) for i in range(len(row))]


def wheel(a):
    """proof of Theorem 4: c[0] is constant 1, c[i] has -1 at place i, 2 at the next two places (around the circle) and 1 elsewhere"""
    c = [[1] * a]
    for i in range(a):
        row = [1] * a
        row[i], row[(i + 1) % a], row[(i + 2) % a] = -1, 2, 2
        c.append(row)
    return c


def good_vectors(m, a, c, how_many):
    """Lemma 7: all shifts of how_many vectors with the entry 2 at the first a places, -1 at c places and 1 at the others"""
    out = []
    for places in combinations(range(a, m), c):
        out += shifts([2] * a + [-1 if i in places else 1 for i in range(a, m)])
        if len(out) == how_many * m:
            assert len(set(out)) == len(out)
            return out
    raise AssertionError('not enough vectors')


def spread(vectors, residues):
    """the functions f_y: the vertex with the residue i gets the value y[i]"""
    return [tuple(y[i] for i in residues) for y in vectors]


# ------------------------------------------------------------------ Theorem 4: the graphs G_a
def graph_G(a):
    part = ['r'] + ['T'] * a + ['F'] * a + ['S'] * a + ['U'] * a
    circle = 'rTFSU'
    n = 4 * a + 1

    def joined(u, v):
        if part[u] == part[v]:
            return u != v and part[u] in 'TU'
        return (circle.index(part[u]) - circle.index(part[v])) % 5 in (1, 4)
    return part, [{u for u in range(n) if joined(u, v)} for v in range(n)]


def functions_G(part, a, P, Q, with_constant):
    """the functions f_ij in the proof of Theorem 4 on the parts P and Q"""
    c = wheel(a)
    pairs = [(i, i) for i in range(1, a + 1)] + [(i, i % a + 1) for i in range(1, a + 1)]
    if with_constant:
        pairs = [(0, 0)] + pairs
    first = {x: part.index(x) for x in 'TFSU'}
    family = []
    for i, j in pairs:
        f = [1] * len(part)
        for x in range(a):
            f[first[P] + x] = c[i][x]
            f[first[Q] + x] = c[j][x]
        family.append(tuple(f))
    return family


# ------------------------------------------------------------------ Theorems 8 and 9: powers of cycles
def cycle_power(n, h):
    """C_n^h: x is joined to x+1, ..., x+h and x-1, ..., x-h (modulo n)"""
    assert n >= 2 * h + 2
    return [{(x + d) % n for d in range(-h, h + 1) if d} for x in range(n)]


def table_4(k):
    """n, h, m1, m2 for a number k that is no power of 2"""
    w = max(d for d in range(1, k + 1, 2) if k % d == 0)
    assert w >= 3
    if k % 2:
        m1, m2, h = k * k + k - 1, k + 1, (k * k - 1) * (k + 1) // 2
        return m1 * m2, h, m1, m2
    m1 = w + 2 if k % 4 else k // 2 + 1
    h = (w * m1 - 1) // 2
    return (m1 * h if k % 4 else 2 * m1 * h), h, m1, h


def families_cycle(k, n, h, m1, m2):
    """functions by residues modulo m1 for C_n^h and modulo m2 for its complement"""
    out = []
    for m, members in ((m1, 2 * h + 1), (m2, n - 2 * h)):
        r = members // m
        assert members == r * m and k % r == 0 and n % m == 0
        a = 1 if (m + 1 - k // r) % 2 == 0 else 2
        out.append(spread(good_vectors(m, a, (m + a - k // r) // 2, r), [x % m for x in range(n)]))
    return out


def example_B(k):
    """the graph of Theorem 9 with its two families"""
    N = k + 2 if k % 2 == 0 else k + 1
    n, h = N * (N - 1), N * (N - 2) // 2
    near = complement(cycle_power(n, h))
    assert near == [{(x + h + i) % n for i in range(1, N)} for x in range(n)]
    residues = [x % N for x in range(n)]
    if k % 2 == 0:
        family = spread(shifts([2, -1] + [1] * (k - 1)), [x % (N - 1) for x in range(n)])
    else:
        family = [f + (1,) * N for f in spread(shifts([2, 2, -1] + [1] * (k - 3)), [x % (N - 1) for x in range(n)])]
        near = near + [{n + l for l in range(N) if l != j} for j in range(N)]
        residues += range(N)
    return N, near, family, spread(good_vectors(N, 1, N // 2, k), residues)


# ------------------------------------------------------------------ Remark 2: the digraphs of X. Wang (2 December 2026)
def digraph_wang(k):
    """The vertices are u, w and a_j, A_j, b_j, B_j for j = 0, ..., k-2 (Wang writes u_0, w_0 and puts a bar on a_j and b_j instead of the
    capital letters)."""
    J = range(k - 1)
    names = ['u', 'w'] + [(c, j) for j in J for c in 'aAbB']
    number = {v: i for i, v in enumerate(names)}
    small = [{('a', i), ('b', i)} for i in J]
    large = [{('A', i), ('B', i)} for i in J]
    into = {'u': set().union(*small), 'w': set().union(*small)}
    for j in J:
        for letter, rest in (('a', small), ('A', large), ('b', small), ('B', large)):
            first = {'w', ('B', j)} if letter in 'aA' else {'u', ('A', j)}
            into[letter, j] = first.union(*(rest[i] for i in J if i != j))
    return names, [{number[x] for x in into[v]} for v in names]


def families_wang(k, names):
    place = [0 if v in ('u', 'w') else 2 * v[1] + (1 if v[0] in 'aA' else 2) for v in names]
    family = spread(shifts([-1] * (k - 1) + [1] + [2] * (k - 1)), place)
    other = []
    for x in range(k):                                     # the values at u and at all a_j are free, and all others follow from them
        g = {'u': 2, 'w': -1}
        for j in range(k - 1):
            g['a', j] = 2 if x >> j & 1 else -1
            g['b', j], g['A', j], g['B', j] = 1 - g['a', j], -1, 2
        f = tuple(g[v] for v in names)
        other += [f, tuple(1 - y for y in f)]
    return family, other


# ------------------------------------------------------------------ the data file
def compare(data, near, k, family, other, what):
    assert data['n'] == len(near) and data['k'] == k
    assert [set(x) for x in data['neighbors']] == near, what
    assert sorted(map(tuple, data['family'])) == sorted(family), what
    assert sorted(map(tuple, data['family_of_complement'])) == sorted(other), what


def main():
    start = time.time()
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'counterexamples.json')) as h:
        data = json.load(h)

    # Example 1: the triangle, k = 2, by hand and by trying everything
    triangle = [{1, 2}, {0, 2}, {0, 1}]
    assert is_family(triangle, [(-1, 2, 1), (1, -1, 2), (2, 1, -1)], 2, 'signed')
    assert not is_family(triangle, [(-1, 2, 1), (-1, 2, 1)], 2, 'signed')             # equal members are not allowed
    assert not is_family(triangle, [(-1, 2, 1), (1, 1, 1), (2, 1, -1)], 2, 'signed')  # sum 4 at the second vertex

    print('One graph with 13 vertices against all four conjectures (Theorem 4, a = 3)')
    for a in range(3, 11):
        part, near = graph_G(a)
        k = 2 * a + 1
        one, two = functions_G(part, a, 'T', 'U', True), functions_G(part, a, 'F', 'S', True)
        three, four = functions_G(part, a, 'F', 'S', False), functions_G(part, a, 'T', 'U', False)
        if a == 4:
            print('The other graphs G_a')
        for conjecture in 'ACD' if a == 3 else 'A':
            counterexample(conjecture, 'G_%d' % a, k, near, one, two)
        counterexample('B', 'G_%d' % a, k - 1, near, three, four)
        other = complement(near)                  # the isomorphism r -> r, T -> F, F -> U, U -> S, S -> T
        place = {x: part.index(x) for x in 'rTFSU'}
        image = [place[{'r': 'r', 'T': 'F', 'F': 'U', 'U': 'S', 'S': 'T'}[part[v]]] + v - place[part[v]] for v in range(len(near))]
        assert all({image[u] for u in near[v]} == other[image[v]] for v in range(len(near)))
        if a == 3:
            compare(data['G3 signed k=7'], near, 7, one, two, 'G_3')
            compare(data['G3 total k=6'], near, 6, three, four, 'G_3')

    print('Powers of cycles, conjecture (A) if k is no power of 2 (Theorem 8)')
    for k in (3, 5, 6, 10, 12, 14):
        n, h, m1, m2 = table_4(k)
        near = cycle_power(n, h)
        family, other = families_cycle(k, n, h, m1, m2)
        counterexample('A', 'C_%d^%d' % (n, h), k, near, family, other)
        if k in (3, 6):
            compare(data['C_%d^%d signed k=%d' % (n, h, k)], near, k, family, other, 'C_%d^%d' % (n, h))
    counterexample('A', 'C_35^7', 12, cycle_power(35, 7), *families_cycle(12, 35, 7, 5, 7))

    print('Powers of cycles, conjecture (B) for every k (Theorem 9)')
    for k in range(2, 12):
        N, near, family, other = example_B(k)
        counterexample('B', 'B_%d' % N if k % 2 == 0 else 'B_%d and K_%d' % (N, N), k, near, family, other)
        if k == 2:
            compare(data['B_4 total k=2'], near, 2, family, other, 'B_4')

    print('The digraphs of X. Wang, who disproved conjecture (C); they refute (D) as well (Remark 2)')
    for k in range(2, 26):
        names, near = digraph_wang(k)
        family, other = families_wang(k, names)
        for conjecture in 'CD' if k >= 3 else 'C':
            counterexample(conjecture, 'Wang, %d vertices' % len(near), k, near, family, other)
        assert has_directions(near)
    print('%.0f seconds' % (time.time() - start))
    print('CONFIRMED')


if __name__ == '__main__':
    main()
