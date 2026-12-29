# Finitely many recurrent rectangle lags in a three-pair word

**Label** — `proof sketch`. Let a non-eventually-periodic one-sided word on a finite alphabet
have exactly three recurrent adjacent pairs. For example, this is the
first open alternative for the decimal digits of π. The graph of
recurrent pairs is strongly connected. With three vertices it would
be a cycle, so there are two vertices with both crossings and one loop.
Relabel its eventual alphabet so
1s are isolated and write a=00, b=01, c=10. At lag s>0 keep a link between
adjacent pairs if it occurs infinitely often. A rectangle means a four-cycle
in this bipartite graph. Thus two different adjacent pairs on the
left and two on the right realize all four combinations infinitely
often, with the same lag. Lag 1 allows overlap.

**Classification.** Only finitely many lags have a rectangle if and only if,
after a finite prefix, one of the following holds.

1. The markers (positions of 1s) form clusters of bounded diameter whose
   successive separations tend to infinity.
2. On one parity all digits vanish. On the other parity all digits are 1
   except for omission clusters of bounded diameter whose successive
   separations tend to infinity.
3. In the sequence of successive marker gaps, all entries are 3 except for
   clusters of bounded diameter whose successive separations tend to infinity.
   Within each cluster the non-3 entries, read in order, alternate between
   2 and 4, with an odd number of entries. Their first and last entries
   coincide, with this same choice for every cluster.

Here diameters and separations in (3) are measured in gap indices. Each
cluster in (3) changes the phase of the period-three background by the
same signed unit. All three possibilities include nonperiodic examples.
Let R be the largest lag with a rectangle, or zero if none. Take the
largest cluster diameter recurring infinitely often in the relevant case,
ignoring initial clusters. The following formulas are exact.

* In (1), with diameter B in original positions, R=B+1 for B positive
  and R=0 for B=0.
* In (2), with diameter B in original positions (twice the compressed
  diameter), R=B+1 even for B=0.
* In (3), with diameter H in gap indices, R=3H-1 for H positive and R=0
  for H=0. The original positions of the first and last markers starting
  defective gaps in a cluster of diameter H differ by 3H.

Thus if **no** lag has a rectangle, exactly (1) with singleton clusters
and (3) with singleton clusters remain.

## Fixed-lag reduction

Write D for the positive distances occurring infinitely often between markers.
The joint digit states at any fixed lag s include both 10 and 01 recurrently,
since otherwise there is eventual monotonicity on each residue class, giving
eventual periodicity. State 00 recurs too, since its eventual absence would
map every late adjacent 00 in the first row to an impossible 11 in the second.
State 11 recurs precisely for s in D.

For s in D with s at least 3 and without a rectangle, the six-cycle
argument of [linked pairs](20261229-linked-pairs.md) applies directly to the recurrent language.
Indeed the constant and any finitely many distinct translates of the digit
are linearly independent on every tail. A dependence would determine each
late digit from boundedly many predecessors, forcing eventual periodicity.
With at most five recurrent links, every function of the digits on
{0,1,s,s+1} would be affine there by this rank. Express the product of the
digits at 0 and s this way, then express the product at 1 and s+1 and
translate back by one. Uniqueness on the union of offsets leaves only 0,s,
contradicting the four joint states. Thus at least six links recur, and
without a rectangle the links must be a chordless six-cycle.

Since bb and cc are present, there are three possible missing matchings.
Missing aa,bc,cb means that joint zero states alternate with nonzero states,
so all late markers have one parity. Missing ab,bc,ca means each 10 is
immediately followed by 01 and each 01 preceded by 10. Missing ac,ba,cb
reverses those roles. In the last two cases match the rows at 11 states
and across those consecutive discrepancies. This is an increasing bijection
on tails of the marker lists, hence has a fixed index displacement k.
Consequently the kth successive marker distances are eventually s and s+1,
or s-1 and s, with both recurring. Moreover bc and cb respectively stand
for distances s-1 and s+1, so exactly one neighbor of s belongs to D.

## Finite D or a single parity

Finite D is equivalent to (1). If B bounds D, group successive markers
at gaps at most B (take B at least 1). Clusters eventually have diameter
at most B, since the first crossing of B would give a distance in (B,2B].
The separating gaps tend to infinity. Conversely (1) gives finite D.
For large s none of s-1,s,s+1 is in D, excluding bc,cb,bb,cc, so there
is no rectangle.

If eventually all markers have one parity, delete the other parity.
The compressed binary word is still not eventually periodic. At every
large compressed lag r, at least one of 00 and 11 must fail to recur,
else the two crossings and these two equalities produce a rectangle on
a,c at lag 2r. If the missing equality varies with r then the frequency
of 1 exists and is 1/2, by the upper and lower bounds from averaging
the respective inequalities on the sum of two digits. But now at each
large lag the digits must be complementary with density one. Applying this
at r and 2r is impossible. Hence one symbol has only finitely many
recurrent positive distances. Apply the same grouping argument as for
finite D to that symbol's positions to obtain (1) or (2).

In (2) a occurs precisely at each omitted marker and one position before
it. Thus at s>B+1 there is no aa. Even lags also lack bc,cb, while odd
lags lack bb,cc, precluding a rectangle in either case. At s=B+1 the link
aa occurs from one position before the first omission to the last omission
of each cluster of diameter B. The links ab,ca occur by taking the last
omission followed at distance s+1 by an active marker, or the first omission
preceded at distance s+1 by an active marker, respectively. Long unbroken
alternation gives cb. Thus R=B+1.

For (1) and B positive, at s=B+1 there is bc from the first and last
markers of a maximal cluster, ba from the last marker and ac from the
first marker, using the external empty intervals. Together with aa this
is a rectangle. Larger lags have none by the finite-D argument. When B
is zero, all s at least 2 are covered by that argument, and at s=1 only
aa,ab,bc,ca can recur.

## Both parities and infinite D

A single large s in D now bounds the marker gaps by the order matching.
Write p_j for the marker list, g_j=p_{j+1}-p_j and
$D_k(j)=p_{j+k}-p_j$. For every sufficiently large k the recurrent values of
D_k(j) are exactly t_k,t_k+1. Indeed any recurrent value s is large, and
its matching must have displacement k, since there cannot be two successors
of p_j in the two consecutive possible positions. Distinct k use disjoint
pairs, and no three consecutive large elements of D are possible by the
one-neighbor property. In particular t_{k+1} is at least t_k+3.

Fix K so these conclusions hold for k at least K, t_k-1 is outside D and
this latter lag has no rectangle. On a sufficiently late tail depending on k,
at lag t_k-1 each marker p_j gives state 10 followed by 01 at displacement
1 or 2 according as D_k(j) is short or long. These are all the shifted
markers, in order. Both displacements recur, giving cb and the two links
ca,ab through the intermediate zero. Thus aa cannot recur. Between that
01 and the next 10, the displacement is g_j minus the first displacement,
necessarily 1 or 2. It cannot be zero since $t_k-1$ is outside D,
and a displacement at least three would give two consecutive joint
zeros, hence aa. Thus eventually g_j is in {2,3,4}, and for every
fixed k at least K the following hold eventually:

* At every 2-gap, $D_k(j)=t_k$.
* At every 4-gap, $D_k(j)=t_k+1$.

These two rigidities give bounded clusters without frequency estimates.
For either defect type e=2 or 4, each g_{j+k} with k at least K is
eventually prescribed at every e-start j, by subtracting consecutive
distances. If two e-starts at some fixed separation h at least K recur,
then every sufficiently late e-start forces another exactly h later.
All length-h segments starting K after these successive starts are the
same, giving eventual periodicity. Thus no such fixed separation recurs.

Take any two-sided local limit of the gap sequence centered at indices
tending to infinity. Equivalently every finite window in the limit occurs
arbitrarily late in the original sequence. In each limit all occurrences
of either defect type span less than K, so the support of all defects is
finite. In particular the pure 3 background occurs in arbitrarily long
recurrent windows. For k at least K, the recurrent k-window sums of g-3
therefore have the form {0,epsilon_k} with epsilon_k equal to 1 or -1.
As t_k-3k is nondecreasing, the sign is eventually fixed, say epsilon.
Increase K accordingly.

In any nontrivial local limit every prefix and every suffix of the finite
defect list has sum in {0,epsilon}, by padding with 3s on the external side.
Here a defect contributes its value minus 3. Thus the signs alternate
starting and ending with epsilon. The diameter of the list is at most K,
since if larger the interval strictly between the two extreme defects would
have length at least K and sum -epsilon. These uniform constraints on all
limits imply (3). Indeed group defects at successive distances at most K.
An oversize cluster would first cross K at distance at most 2K, impossible
arbitrarily late by local compactness. Intercluster gaps tend to infinity
by the same argument. Any recurrent cluster then appears in a limit by
itself and has the required signs.

## Converse and sharp cutoff for (3)

Write epsilon for the signed change of the first defective gap from 3.
For every fixed k at least 1, late k-windows see at most one cluster,
so their sums of g-3 belong to {-1,0,1} by alternation. For k at least H
they cannot lie strictly inside a cluster and the sums are 0 or epsilon,
both recurrent by using empty windows and windows ending at the first
defect. Thus the recurrent distances are t_k,t_k+1 with
t_k=3k+min(0,epsilon). For k>H the two displayed rigidities hold as well,
since a window starting at a defect contains the whole remaining suffix.
The physical diameter assertion follows by omitting the last defect from
the sum over a cluster, leaving signed sum zero.

For k>H, neither t_k-1 nor t_k+2 belongs to D. At t_k or t_k+1 match
kth successors, which align exactly or by a unit with a single sign.
At t_k the links ab,ca are impossible by the consecutive discrepancies,
and bc is absent since t_k-1 is outside D. The other lag is symmetric,
missing ac,ba,cb. At t_k-1 the two rigidities force both successive
displacements to be 1 or 2, so aa,bb,cc are absent. This exhausts all
lags from t_{H+1}-1 onward. For H=0 only lag 1 can be left, and only
when epsilon is positive. Then 101 does not recur, ruling out a rectangle.

If H is positive it is at least 2. At k=H the upper lag t_H+1 still
lacks ac,ba,cb, since t_H+2 is outside D. If epsilon is positive,
t_H-1=3H-1 is outside D as well, since any shorter distance of order k<H
is at most 3k+1 on a late tail. Thus t_H lacks ab,ca,bc. At t_H-1 the
first 4-gap in a maximal cluster gives displacement 1, because the
H-window excludes the last defect and has signed sum zero. The following
displacement is 3, giving aa. Both first displacements 1 and 2 recur,
giving cb,ca,ab and hence a rectangle.

If epsilon is negative, the H-1 gaps strictly between the extreme defects
of a maximal cluster have signed sum +1, so t_H-1=3H-2 belongs to D.
Thus t_H=3H-1 is in D along with both neighbors. It must have a rectangle
by the six-cycle reduction, as both parities recur. This proves the
claimed sharp formula in both cases.


## No escape by lengthening either word

In either case with no rectangular lag, there are exactly
n+1 recurrent words of every length n≥2. Moreover for **any fixed**
lengths m,n≥2 and positive lag there is no recurrent rectangle of
m-words against n-words, including overlapping words.

With diverging gaps, the recurrent words consist of the all-zero
word and one word for each marker position. A word with a marker
determines any surrounding fixed window at sufficiently late copies,
so has just one possible recurrent partner. Only the all-zero word
remains on each side.

With sparse departures from gap 3, look at the n−1 consecutive
adjacent pairs inside the word. They follow the three-cycle, or
have one exceptional step a→a or c→b, of the type fixed for this
expansion. This gives exactly three ordinary phases and n−2 words
with a visible exception. Each possibility recurs because the
exceptions are infinite and separated by diverging distances.
An exceptional step again determines every surrounding fixed
window at sufficiently late copies. The three ordinary phases on
each side are determined by their first adjacent pair, and those
pairs cannot make a recurrent rectangle by the converse above.
Thus for the three-pair hypothesis, existence of a rectangle at
some two fixed word lengths at least two is equivalent to existence
at lengths two and two, possibly at a different lag.

## An endpoint consequence for a single multiplier

Let the actual base be $B\ge2$ and let $x$ be the irrational
number with the indicated digits. Write the late digits as
$A+v u_i$ where $u_i$ is the marker bit indexed from zero and
$v$ is the signed difference of the two digits.
If just three pairs recur and there are only finitely many recurrent
rectangle lags, then for **every** positive integer $q$, exactly
one of 0 and 1 is an accumulation point in the closed interval
$[0,1]$ of
$$
          \{q(B^6-1)B^n x\},\qquad n\longrightarrow\infty .
$$
Here braces denote fractional part. The endpoint is the same for
all $q$. In decimal this is a test at $999999x$. It says that
arbitrarily long runs of exactly one of the two extreme digits
occur in this multiple. It leaves the original expansion undecided.

Take a shift $L$ after the cutoff. In cases (1), (2)
and (3) respectively take $r=1,2,3$. Modulo one we have
$$
 (B^r-1)B^L x\equiv v\sum_{j\ge1}e_j B^{-j} .
$$
In (1) take $e_j=u_{L+j-1}(B-1)$. In (2) subtract the periodic
alternating background and take $e_j=-(B^2-1)$ at each omission,
zero elsewhere. In (3) take
$$
 e_j=(B-1)(u_{L+j-1}+u_{L+j}+u_{L+j+1}-1).
$$
Indeed, the three shifted digit series add modulo one to the
series of the three-term sums, and multiplication by $B-1$
removes the constant part. A gap 2 gives a single $+1$ inside the
parentheses at its starting marker and a gap 4 gives a single
$-1$ one position after its starting marker. These are all the
nonzero terms.

In each case group the terms of a cluster into an integer
coefficient at its last exponent $n_j$. There is a finite set of
coefficients since both cluster sizes and diameters are bounded.
They are nonzero and of one common sign. In (3) the first
contribution dominates the rest even for $B=2$, by the strict
finite geometric sum bound. The first defect in every late cluster
has the same type. Multiply by $q(B^6-1)/(B^r-1)$ and absorb $v$
to denote the resulting signed coefficients by $c_j$.
Thus the orbit starting at exponent $L$ is the orbit of
$\sum_j c_j B^{-n_j}$ modulo one with $n_{j+1}-n_j\to\infty$.

On the circle its accumulation set is exactly
$$
 \{0\}\ \cup
 \{c B^{-k}\bmod 1 : k\ge1,\ c\text{ occurs infinitely often among the } c_j\}.
$$
Indeed at large shifts the distance to the next exponent either
tends to infinity on a subsequence or is fixed on a further
subsequence, and all later terms tend to zero in either case.
Both kinds of limits are attained. In the closed unit interval,
even when the first term is integral, the remaining tail approaches
zero from the same side. Thus the endpoint is 0 for positive
coefficients and 1 for negative ones. The orbit also spends a
fraction tending to one near that endpoint on intervals whose
length tends to infinity, uniformly in the initial position. Only
boundedly many positions per exponent can fail any fixed neighborhood
test and the exponents have gaps tending to infinity.

**No rectangular lag at all.** Now only (1) and (3) with singleton
clusters can occur. One can use $B^3-1$ instead of $B^6-1$.
For $q=1$ the circle formula above has a **single** coefficient
$$
      c=v(B^3-1)\quad\text{or}\quad c=-\varepsilon v(B-1)
$$
respectively, where $\varepsilon$ is the exceptional gap minus 3.
For example in decimal, any accumulation point of
$\{999\cdot 10^n\pi\}$ in the interval $[0.461,0.499]$
would force either a fourth recurrent adjacent pair or a
fixed recurrent rectangle. Indeed $1\le |v|\le9$. At depth one
the grid has mesh $0.1$, at depth two the residues are
$\pm 9h$ or $\pm h$ modulo 100 for $1\le h\le9$.
At depth three the residues are $\pm9h$ or $\pm h$ modulo 1000.
At depth four the grid $\pm 999h/10000$ modulo one skips that
interval, the smaller coefficients give distances below $0.01$,
and deeper levels have distance to zero at most $8991/100000$.
Reflection gives the same conclusion for $[0.501,0.539]$. In
particular recurrence of any one of 47, 48, 51 or 52 in $999\pi$
would suffice, by compactness of the corresponding closed cylinder.

Neither the classification nor this orbit calculation proves
which alternative holds for $\pi$. The input distinguishing $\pi$
in the [moving-lag result](20261229-linked-pairs.md) does not by
itself settle fixed recurrence.

## Finite checks

Run `python workflows/experiments/pi_fixed_rectangles.py` with
assertions enabled. It tests the largest lag through 30 on isolated
clusters through diameter eight in the marker, compressed or gap
indices respectively (34, 256 and 256 tests). It also checks the two
decimal intervals at depths one through four by integer arithmetic.
These tests illustrate the arguments and do not test recurrence in π.
