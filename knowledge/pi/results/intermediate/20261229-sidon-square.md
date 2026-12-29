# Distinct marker differences in π force six digits in its square

**Label** — proof sketch with an exact finite check. Suppose that in
decimal $\pi$ has just three recurrent adjacent pairs and the positions
of the isolated digit, after some finite prefix, have all positive
differences distinct. Then **at least six digits recur in $\pi^2$**.

More generally, suppose the gaps between consecutive remaining markers
tend to infinity. If every sufficiently large integer has at most $M$
unordered representations as a sum of two markers, allowing equality,
then the following bounds hold.

| $M$ | Recurrent digits of $\pi^2$ |
|---|---|
| 1 | at least 6 |
| 2 | at least 4 |
| 3 | at least 3 |

The case $M=1$ by itself implies distinct differences after dropping finitely
many markers, since equal positive differences give equal sums.
The six-digit assertion uses this in an additional counting step.
There is a local consequence without any sum bound. If the gaps
diverge and $\pi^2$ has only two recurrent digits, **every**
sufficiently late marker $n$ has some
$$
    1\le k\le\log_{10}|A\cap[1,n]|+O(1)
$$
for which $n+k$ has at least four unordered representations by
markers strictly earlier than $n$. With three or four recurrent
digits the required numbers of representations are three or two,
respectively. These hypotheses do not exclude three recurrent pairs
for $\pi$ alone. Here the known initial digits of $\pi$ enter through
a necessary constraint at **arbitrarily late** markers.

For a separator take an infinite set of odd marker positions $A$ with
distinct differences and polylogarithmic count and form $x=3+\sum_{a\in A}10^{-a}$. The square has only
digits $0,1,2,6$ after its integer part. Its linear contribution 6
lies at odd positions and the square contributes 1 or 2 at even
positions. All four recur. Such an example can retain the arithmetic
property of the [sparse Subspace Theorem control](20261227-sparse-subspace.md)
under its stated hypothesis. Take the positive sites of a
[distinct-differences branch](20261227-distinct-differences.md),
replace each $a$ by $2a+1$, and use the allowed-site assertion
there with one-based positions. The longest gap through $N$ remains
$o(N)$, and any infinite subset selected by the assertion still
has distinct differences. The zero digit of the square recurs
since the larger allowed set has polylogarithmic count.

## Looking from a marker

After deleting a finite prefix, the three recurrent pairs consist of
one loop and both directions between two digits. Indeed the recurrent
graph is strongly connected and a directed cycle alone would give
eventual periodicity. Write
$$
      \pi=u+h\sum_{a\in A}10^{-a},\qquad
      9\cdot10^L u\in\mathbb Z,\qquad 1\le |h|\le9 ,
$$
where $A$ consists of marker positions and $u$ includes the constant
background. Distinct differences imply diverging gaps, since every
fixed positive difference occurs at most once. They also imply at
most one unordered representation per sum by subtracting two
representations.

Let $n\in A$ tend to infinity. For $k\ge1$ put
$$
  s_{n,k}=\#\{(a,b)\in A^2:a,b<n,\ a+b=n+k\}.
$$
These are **ordered** counts. Expand $10^n\pi^2$ and reduce modulo one.
The part from $10^nu^2$ and the earlier linear terms
$2hu\sum_{a<n}10^{n-a}$ is $j_n/81$ modulo one. In fact $n\ge2L$
and $n-a\ge L$ eventually. Moreover $j_n\bmod9$ is constant, since
the linear terms have denominator dividing 9 and $10\equiv1\bmod9$.
The marker at $n$ contributes $2h\pi+o(1)$ from its cross terms
with the preceding part and its own square. All terms involving
later markers are $o(1)$ by the diverging next gap. Thus
$$
 \{10^n\pi^2\}\equiv j_n/81+2h\pi
              +h^2\sum_{k\ge1}s_{n,k}10^{-k}+o(1)\pmod1.       \tag{1}
$$

Let $Y$ contain all recurrent digits of the square. From any
infinite sequence of these markers we can pass to a subsequence
with constant $j_n\bmod81$, and with every fixed ensuing square
digit and count eventually constant, say $y_k\in Y$ and $s_k$.
The counts are bounded by $2M$, hence the series converge to the
corresponding limit series. At most one $s_k$ is odd, since two
odd counts at fixed different indices would give two markers near
$n/2$ at a fixed distance. Consequently
$$
 \delta=2h\pi+j/81\equiv
            \sum_{k\ge1}(y_k-h^2s_k)10^{-k}\pmod1.              \tag{2}
$$
This uses only bounded sum multiplicity and diverging gaps.

## The first exclusion

Multiply (2) by 81. Let $t_i$ be the floor of
$81\sum_{k>i}(y_k-h^2s_k)10^{i-k}$ and $d_i$ the $i$th fractional
digit of $162h\pi$. Then
$$
 9(\min Y-2Mh^2)\le t_i<9\max Y,\qquad
 t_i=10t_{i-1}+d_i-81(y_i-h^2s_i).
$$
The strict upper bound follows from irrationality. Starting at a
finite terminal index with every integer in this interval, go
backwards. For each possible $s_i$ the digit $y_i$ is forced
modulo ten, hence determined. Track whether an odd count has
already been used. We may check positive $h$ only, since replacing
$y_k,s_k$ by $9-y_k,2M-s_k$ negates the sum after multiplication
by 81 modulo one.

The script below empties these sets for $(M,|Y|)=(3,2),(2,3),(1,4)$.
Smaller alphabets are covered by enlarging them. For $(1,5)$ it
does so except when $|h|=5$ and $Y$ contains one representative
of each residue modulo five.

For the local consequence, if the bound fails choose late markers
$n$ along which the first index with more than $M$ unordered
representations by earlier markers exceeds $\log_{10}|A\cap[1,n]|$
by a quantity tending to infinity. Allow an absent index to count
as infinity. Up to that first violation the ordered counts are
bounded by $2M$. Starting there the contribution to (1) is $o(1)$,
since each count is at most $|A\cap[1,n]|$. Thus the same limit
argument gives (2) and the first exclusion applies.

## Counting the remaining corrections

Now take the exceptional five-digit case under the distinct-differences
hypothesis. For every fixed $k$, the off-diagonal events $s_{n,k}=2$ consume
two distinct earlier markers each. No earlier marker $b$ can be
used for two such $n$, since $n-a=b-k>0$ determines the ordered
pair $(n,a)$ by distinct differences. Hence at most half the
markers up to any bound can have this event at $k$.

Put $z_k=s_k/2$, so apart from at most one exception $z_k\in\{0,1\}$.
Equation (2) becomes
$$
 \delta\equiv -5z_1+\sum_{i\ge1}D_i10^{-i},\qquad
 D_i=y_i-5z_{i+1}.
$$
Here and below this congruence is modulo one. In a block of seven
positions $i,\ldots,i+6$ without the exception, the first six $D$
values belong to $Y\cup(Y-5)$, a complete residue system modulo
ten. Write $e_k$ for the floor of the remaining tail
$\sum_{\ell>k}D_\ell10^{k-\ell}$. For $i-1\le k\le i+5$ its
fractional part is $\{10^k\delta\}$, since any earlier half-integer
term is multiplied by a multiple of ten. Also $e_k\in\{-1,0\}$,
by $-5\le D_\ell\le9$ and irrationality. With $d'_k$ the digits
of $\delta$, the rule
$$
         D_k=10e_{k-1}+d'_k-e_k
$$
determines $D_k$ and $e_{k-1}$ backwards from $e_k$. Try both
terminal values $e_{i+5}$. If both give $D_i\notin Y$ then
$z_{i+1}=1$ is forced, hence $s_{i+1}=2$.

For each sign, alphabet and fixed $j\bmod9$, there are nine
possible phases $j\bmod81$. Form a nine-bit mask for each
disjoint seven-position block in the first 8400 digits. A bit
marks the forcing test just described for that phase. In each
case some mask of weight at least five has nine distinct cyclic
rotations, each occurring at least three times. Choose three
occurrences of each, giving **27 fixed blocks**. For every phase
at least 15 force the event at their respective offsets. At most
one block contains the exception. Thus every limit in (2) has
at least 14 events among the 27 selected offsets. The offsets
are independent of the marker, since $j_n\bmod9$ is constant.
By subsequence extraction the same holds for all sufficiently late
markers. This contradicts the upper bound of half the markers per
offset, since $14>27/2$.

## Nine digits for six backgrounds

Under the distinct-differences hypothesis, if the loop digit is
$1,2,4,5,7$ or $8$, at least **nine** digits recur in the square.
In fact the [square pattern estimate](20261229-square-patterns.md)
gives the particular nine rotations with the stated frequencies
on a subsequence. Here is why the needed subsequence exists.

Write $a(X)=|A\cap[1,X]|$. Distinct positive differences give
$a(X)\le 2\sqrt X$ for large $X$. Suppose $a(X)\ge c\sqrt X$
for all large $X$ with $c>0$. Choose a fixed integer $g$ so large
that $2/\sqrt g<c/2$. For every sufficiently large power $X$
of $g$, the interval $(X/g,X]$ has at least $c\sqrt X/2$
markers. For an integer $H\le X\le \rho H^2$ partition this
interval into at most $2X/H$ pieces of length at most $H$.
By Cauchy–Schwarz, the number of unordered pairs in common
pieces is at least
$$
           \frac{c^2H}{16}-\sqrt X\ \ge\ c^2H/32
$$
for a sufficiently small fixed $\rho>0$. There are unboundedly
many such disjoint intervals as $H$ grows. Every counted pair
uses a different positive difference at most $H$, impossible.
Thus $\liminf a(X)/\sqrt X=0$, as required.

## Reproduction

Run `python workflows/experiments/pi_sidon_square.py` from the repository
root on Python 3.10 or later with assertions
enabled. No digit file or third-party package is needed. The script
uses $\pi=16\arctan(1/5)-4\arctan(1/239)$, immediate by the tangent
addition law and the angles' ranges. At a fixed integer scale the
successive integer divisions give exact floors of the positive
term magnitudes. Each rounding costs less than one unit and the
first omitted term is below one unit. All required decimal floors
are checked at both endpoints of the resulting enclosure.

| Test | Cases | Maximum backwards steps until empty |
|---|---|---|
| $(3,2)$ | 405 | 55 |
| $(2,3)$ | 1080 | 103 |
| $(1,4)$ | 1890 | 64 |
| $(1,5)$ excluding the residue case | 2236 | 892 |

The first tests use terminal index 320, except index 2000 for
$h=7$, $|Y|=5$. The remaining 576 phase tests give minimum
repetition count 5, where only 3 is required.
