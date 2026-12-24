# Counterexamples to conjectures of Volkmann on signed Roman k-domatic numbers

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

Between 2015 and 2024 L. Volkmann stated four conjectures about a way to put numbers on the points of a
network [1-4]. The paper in this repository, [paper.tex](paper.tex), settles two of them.

- The conjecture of 2015 is about k at least 3. It is true if k is a power of 2 and false for all other k.
- The conjecture of 2017 is about k at least 2. It is false for every k.

The conjecture of 2016 was disproved by Ximing Wang [7] on 2 December 2026, for every k. His networks also
refute the conjecture of 2024. One network with 13 points, which is described below, refutes all four.

## The question

Every point of a network gets one of the values -1, 1 and 2. For a fixed number k there are two rules.

1. For every point, its own value and the values of its neighbors add up to at least k.
2. Every point with the value -1 has a neighbor with the value 2.

A family is a list of different ways to give out the values by these rules, such that at every point the
values of all ways together add up to at most k. The question is how long such a list can be. If some point
has only d neighbors, the list has at most d + 1 entries.

The complement of a network has the same points, and two points are joined in it exactly if they are not
joined in the network. For a network with n points and its complement the two longest lists together have at
most n + 1 entries. Volkmann conjectured in 2015 that n + 1 is never reached if k is at least 3 and every
point has at least k - 1 neighbors in both networks. The other three conjectures say the same for three
variants of the rules.

## The network with 13 points

The points are r, t1, t2, t3, f1, f2, f3, s1, s2, s3, u1, u2, u3. Put r and the four groups T, F, S, U on a
circle in this order. Two points in neighboring places of the circle are joined, and r is next to T and to U.
The three points of T are joined to each other, and so are the three points of U. There are no other lines.
Every point has 6 neighbors. The complement is the same network with other names.

Now let k = 7 and take these seven ways to give out the values. The points r, F and S always get the value 1.

| | t1 | t2 | t3 | u1 | u2 | u3 |
| --- | --: | --: | --: | --: | --: | --: |
| way 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| way 2 | -1 | 2 | 2 | -1 | 2 | 2 |
| way 3 | 2 | -1 | 2 | 2 | -1 | 2 |
| way 4 | 2 | 2 | -1 | 2 | 2 | -1 |
| way 5 | -1 | 2 | 2 | 2 | -1 | 2 |
| way 6 | 2 | -1 | 2 | 2 | 2 | -1 |
| way 7 | 2 | 2 | -1 | -1 | 2 | 2 |

In every row the three values on T add up to 3, and so do the three values on U. A point together with its
neighbors makes 7 points, and it always contains all of T or nothing of T, and all of U or nothing of U. So
every sum in rule 1 is exactly 7. In every column the sum is 7 as well. So the longest list has 7 entries, for
the network and also for its complement. That makes 14, and the conjecture says at most 13.

## For which k the conjectures fail

| conjecture | about | false for | true for |
| --- | --- | --- | --- |
| 2015 [1], k at least 3 | networks | every k that is no power of 2 | k = 4, 8, 16, 32, ... |
| 2017 [2], k at least 2 | the value of the point itself is not counted | every k | |
| 2016 [3], k at least 2 | networks with directions | every k (Wang [7]) | |
| 2024 [4], k at least 3 | networks with directions, without rule 2 | every k (follows from [7]) | |

Most of these networks are easy to describe. For k = 6 put 35 points on a circle and join each of them to the 7
nearest points on either side. A point and its neighbors are then 15 points in a row, so each remainder modulo 5
occurs 3 times among their numbers. In the complement a point and its neighbors are 21 points, and each remainder
modulo 7 occurs 3 times among them. If the value of a point depends only on its remainder, all sums in rule 1 are
the same, and one gets lists with 15 and 21 entries. Together this is 36, and the conjecture says at most 35.

No network with fewer than 13 points is a counterexample to the conjecture of 2015. For a given k the smallest
counterexample is not always known. It has 20, 35 or 44 points for k = 3, and 20 or 35 points for k = 6. The
smallest counterexamples to the conjecture of 2017 have 12 points, and k is 2: the truncated tetrahedron (a solid
with 12 corners) and the Moebius ladder with 12 points.

## Check it

    python3 verify.py

This needs Python 3.8 or later and no other packages. The program builds all networks and all lists from their
description, compares the small ones with [counterexamples.json](counterexamples.json), and tests the rules
directly. The last line has to be CONFIRMED.

    python3 second_check.py

This shares no code with the first program and tests the same statements in another way. It also goes through
all networks with at most 12 points that could be counterexamples to the conjectures of 2015 and 2017. Their
list is in [regular_graphs.json](regular_graphs.json) and was made with the program geng of B. D. McKay.

That the statements hold for all k rests on the proofs in the paper, which do not use a computer.

## Status

- Not peer reviewed. The paper, the proofs, the programs and this text were made with generative AI tools
  under the author's direction. The author takes full responsibility for the contents.
- A search on 24 December 2026 found no earlier answer to the conjectures of 2015 and 2017. The paper of 2015
  could be read only through the survey [5]. If you know of an earlier answer, please open an issue.

## Earlier work

- Volkmann proved the bound n + 1, and that for each k at most finitely many networks can reach it [1-4]. For
  k = 1 and, in part, for k = 2 the cases were known.
- The conjectures are repeated in two surveys by Chellali, Jafari Rad, Sheikholeslami and Volkmann [5, 6].
- Wang [7] disproved the conjecture of 2016 for every k at least 2, with networks of 4k - 2 points.

1. L. Volkmann, [The signed Roman k-domatic number of a graph](https://doi.org/10.1016/j.dam.2014.07.030),
   *Discrete Applied Mathematics* 180 (2015), 150-157.
2. L. Volkmann, [The signed total Roman k-domatic number of a graph](https://doi.org/10.7151/dmgt.1970),
   *Discussiones Mathematicae Graph Theory* 37 (2017), 1027-1038.
3. L. Volkmann, [The signed Roman k-domatic number of
   digraphs](https://ajc.maths.uq.edu.au/pdf/64/ajc_v64_p444.pdf), *Australasian Journal of Combinatorics* 64
   (2016), 444-457.
4. L. Volkmann, [Weak signed Roman k-domatic number of a
   digraph](https://doi.org/10.22049/cco.2024.29074.1834), *Communications in Combinatorics and Optimization* 11
   (2026), 449-464, published online in August 2024.
5. M. Chellali, N. Jafari Rad, S. M. Sheikholeslami and L. Volkmann, [The Roman domatic problem in graphs and
   digraphs: a survey](https://doi.org/10.7151/dmgt.2313), *Discussiones Mathematicae Graph Theory* 42 (2022),
   861-891.
6. The same authors, [The Roman domatic problem in graphs and digraphs II: a
   survey](https://doi.org/10.7151/dmgt.2616), *Discussiones Mathematicae Graph Theory* 46 (2026), 527-554.
7. X. Wang, [Disproving Volkmann's Nordhaus-Gaddum conjecture for the signed Roman k-domatic number of regular
   digraphs for all k >= 2](https://github.com/vexpaer/justsomepaper/tree/main/papers/volkmann-srk-domatic-disproof),
   manuscript, 2 December 2026.

## License and citation

Programs: MIT License. Paper, text and data: CC BY 4.0. See [LICENSE](LICENSE) and
[LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this work, use [CITATION.cff](CITATION.cff) or the "Cite this
repository" button on GitHub.
