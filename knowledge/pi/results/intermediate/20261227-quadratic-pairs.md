# Two quadratic feature tests for recurrent decimal pairs

**Label** — `proof sketch`. The qualitative characterization is
elementary. The quantitative statement about late windows of $\pi$
uses Anderson's Theorem 4 as in the companion note. No fourth pair
of $\pi$ is proved here.

Let $d_n$ be the fractional decimal digits of an irrational $x$, indexed
from zero. Apply the following two maps to each consecutive triple.
In each row, use the two-dimensional vector $f=(u,u a)^t$.

| Map | $u$ | Label $a$ on a nonzero row |
|---|---|---|
| 1 | $d_n-d_{n+1}$ | $d_n+d_{n+1}$ |
| 2 | $d_n-d_{n+2}$ | $d_{n+1}$ |

The second coordinate in the first map is
$d_n^2-d_{n+1}^2$. The second map keeps the middle digit at a failure
of period two, as in the [lag-two trigonometric test](20261227-lag-two.md). All coordinates
are integer polynomials of degree at most two.

For a finite interval $I$ of starts and either map, define
$$
 H=\sum_{n\in I} f_n f_n^t,\qquad W=H_{11}=\sum_{n\in I}u_n^2,
 \qquad \Delta=\det H .
$$
Use subscripts 1 and 2 for the two maps. Write $V=\Delta/W$ when
$W>0$ and zero otherwise. Expanding the determinant gives
$$
 \Delta=\sum_{i<j\,\in I}u_i^2u_j^2(a_i-a_j)^2,\qquad
 V=\min_{c\in\mathbb R}\sum_{i\in I}u_i^2(a_i-c)^2 .
$$
Thus $\Delta>0$ exactly when two different labels occur at nonzero
rows. In that case $\Delta\ge W-1$: split one label of total weight
$t$ from the others. Cross terms contribute at least $t(W-t)$,
where $1\le t\le W-1$ is integral.

## Exact characterization

The following are equivalent.

1. At least four distinct decimal pairs recur in $x$.
2. On finite intervals with arbitrarily late left endpoints,
   $\max(\Delta_1,\Delta_2)>0$. The lengths are unrestricted.
3. On prefixes $[0,N)$ one has $V_1+V_2\to\infty$.

Both types of nonzero row occur infinitely often by irrationality.
A map has two distinct recurrent labels if and only if it can have
positive determinant arbitrarily late, by finiteness of the alphabet.
With two such labels, the minimum defining $V$ tends to infinity:
for each center at least one of the two integer labels is at distance
at least $1/2$, and the lesser of their counts tends to infinity.
With only one recurrent label, using it as center bounds $V$ on
every prefix.

It remains to identify the case of one recurrent label in each map.
Beyond a cutoff every digit change has one sum $s$. After a visit to
$a$ the next different digit must be $s-a$, and the next change
returns to $a$. Thus exactly two digits remain, and both crossings
recur. If both doubles recur then, at exits from runs of length at
least two, the triples $aab$ and $bba$ both recur. The second map
has two recurrent labels, a contradiction. So at most three pairs
recur. Conversely, if at most three pairs recur, the eventual directed
graph of recurrent pairs is strongly connected. With as many edges
as vertices it is a cycle, excluded by irrationality. This leaves two
digits, the two crossings and one loop. All changes have the same sum
and every lag-two failure has the loop digit in the middle.

## Quantitative test for actual π

Use $x=\pi$, $I_N=[\lceil N^{3/4}\rceil,N)$ and
$G(N)=(\log N)^{3/2}/\log\log N$. Subject to
[Anderson, Theorem 4](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits.pdf#page=5)
and the [common multiplier argument](20261227-common-multiplier.md), there is a constant $c>0$ such that
for every sufficiently large $N$,
$$
 \min(W_1(I_N),W_2(I_N))\ge cG(N).
$$
Indeed use $X=\sqrt N$ in that argument. On each packed $24U$ interval
both digit events must occur. Otherwise the digits have period one or
two for at least $8U$ starts, which is excluded by (1) there with
multiplier $10^p-1$ for $p=1$ or $2$. Each nonzero row contributes
at least one to $W$. Every positive determinant on $I_N$ therefore
exceeds $cG(N)-2$.

In particular the four-pair problem for $\pi$ is equivalent, under
this input, to
$$
 \limsup_{N\to\infty}
 \frac{\max(\Delta_1(I_N),\Delta_2(I_N))}{G(N)}>0 .
$$
For the forward implication take a map with at least two recurrent
labels. Infinitely often the label at an event $i$ differs from that
at the preceding event $i'$. Apply the same packed-interval argument
with $N=i$ and $X=i^{1/5}$: for all sufficiently large $i$ the map
has an event in $[\lceil i^{9/10}\rceil,i)$, so $i'$ is in this
range. Both $i',i$ belong to $I_{i+1}$. The determinant gap proves
the asserted limsup. The reverse implication follows directly from
the characterization. The open input is variation of a label, even
once per selected window. The two lower bounds for $W$ do not imply it.

## Finite calibration and controls

**Label** — `experiment`. Run `python workflows/experiments/pi_gram_audit.py`
from the repository root with NumPy. Both maps use the same starts and
the last start needs two more digits. The script checks the stored
4,700,000-digit input digest and bounds the integer arithmetic against
overflow. The last column is the minimum over all windows of the
**larger** determinant.

| Starts per window | Windows | Both zero | Minimum of maximum |
|---:|---:|---:|---:|
| 8 | 4,699,991 | 39 | 0 |
| 9 | 4,699,990 | 7 | 0 |
| 10 | 4,699,989 | 0 | 24 |
| 12 | 4,699,987 | 0 | 92 |
| 16 | 4,699,983 | 0 | 560 |
| 32 | 4,699,967 | 0 | 90,076 |
| 64 | 4,699,935 | 0 | 984,222 |

At length 10 each determinant separately has minimum zero. The minimum
of their maximum first occurs at zero-based offset 3,850,060.
The data make 10 the shortest length passing on every available
window, since a failing length-nine interval also fails on all its
subintervals. There is no extrapolation to all later windows.

The periodic controls 1112, 4455 and 0407 give respectively neither,
only the second and only the first positive determinant on every
tested 64-start window. An irrational control concatenating blocks
11 and 12 in a nonperiodic order has at most three pairs, hence
both determinants vanish on every window despite unbounded event
counts. Conversely the concatenation of $(4455)^j4$ for
$j=1,2,\ldots$ is irrational (runs of three fours have unbounded
gaps) and both doubles and both crosses recur. This gives
arbitrarily late passing windows of length 10 while omitting every
digit other than 4 and 5. Even the positive test would not give
three recurrent digits or V1.
