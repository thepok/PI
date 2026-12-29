# Weighted marker slots in the remaining seven-digit cases

**Label** — proof sketch with an experiment. Keep the assumptions and
the table of [fixed phases](20261229-fixed-phases.md). If a listed
triple fails to recur, meaning each of its digits is absent sufficiently
late in the square, then
$$
 J(X)=O(X^\delta),\qquad \delta=\log_2(1+1/(2m)).
$$
The original 8400-place tests allow $m=1230$ for jump three and
$m=76$ for jump eight. With the longer check below one may take
$m=1476042$ and $80031$, respectively. In particular $\delta<0.00000049$
and $\delta<0.0000091$, respectively. The growth estimate is conditional
on the three-pair and distinct-difference hypotheses and on the
particular omission. It gives no unconditional digit bound for $\pi$.

There is also a restriction at the critical exponent. Let $K$ be
the union of possible deficit offsets for the $m$ selected tests,
as defined below. Then
$$
 \sum_{\substack{a\in A\\ 2a-t\notin A\ \text{for all }t\in K}}
      a^{-\delta}<\infty .
$$
For each test, outside a set of markers $n$ with finite sum of
$n^{-\delta}$, its selected representation uses summands both
within $\epsilon n$ of $n/2$, for every fixed $\epsilon>0$
(the exceptional set may depend on $\epsilon$). Thus the displayed
estimates constrain which markers can account for growth near the
upper bound, without assuming that bound is attained.

## Two inputs per test and one additional slot per marker

Take the tests of the fixed-phase note. Each test has two offsets
and requires an earlier unordered representation $a+b=n+t$
at one of them for every sufficiently late marker $n$. Select an
off-diagonal one whenever possible. A diagonal needed instead then
has $t$ in a prescribed set for that test. For jump three the tests
are disjoint pairs $k,k+1$ and both are possible deficit offsets.
For jump eight they are the pairs $k,k+2$ at occurrences of 31
and only $k$ is a possible deficit offset. The pairs can overlap
in this last case, but their possible deficit offsets are distinct.
Write $B$ for a fixed upper bound on all offsets.

Give a marker one slot for each of the two offsets of each test,
keeping separate copies for different tests. An off-diagonal event
spends the corresponding slot at each summand. A diagonal spends
that slot just once at its one summand. No slot is spent twice,
since knowing one summand $a$ and $t$ determines the ordered
pair $n,b$ by the positive difference $n-b=a-t$.

Give **one additional slot** at each marker for the second copy
in a diagonal. A marker $a$ can supply such a copy only for a
child $n=2a-t$. For all sufficiently large $a$ there is at most
one such child by gap divergence. Its offset is determined and is
a possible deficit offset of at most one test. Thus these slots
also suffice. Discard a fixed initial segment of children before
allocating any slots. All their subsequent parents are large, since
each exceeds the preceding gap of its child. Work only with parents
$a>B$.

## A convex weight

Give every slot of $a$ weight $(a-B)^{-\delta}$. For a selected
representation, including a diagonal, $a+b-2B\le n-B$. The sum
of its two weights is at least
$$
  (a-B)^{-\delta}+(b-B)^{-\delta}
         \ge 2^{1+\delta}(n-B)^{-\delta}
$$
by convexity and monotonicity. Over all $m$ tests the cost at
$n$ is at least $(2m+1)(n-B)^{-\delta}$, exactly the weight
of the slots it creates.

Sum through $X$. Since every parent is strictly earlier than its
child, the total weight of unused slots through $X$, plus all
excesses over the displayed convex bounds, is at most the constant
initial endowment. This proves the claim on markers without a
possible child. Strict convexity gives the second summability
claim, since for fixed $\epsilon>0$ the normalized excess is bounded
below by a positive constant when either summand is more than
$\epsilon n$ from $n/2$, for large $n$.

Every marker $X<n\le 2X-B$ must use at least one of the slots
still unused at $X$, by taking a smaller summand in a test. Each
weighs at least $X^{-\delta}$. Thus $J(2X)-J(X)=O(X^\delta)$.
Geometric summation proves the assertion.

## Longer reference check

For jump three the condition on the next reference digit may be
weakened to $d_{k+1}\le7$. Indeed, if the two counts were zero,
the carry after the digit at $k+1$ is at most two and hence the
carry into $k$ is zero. For jump eight the check in the fixed-phase
note handles every possible digit after 31. Greedy nonoverlapping
matches suffice for jump three and all occurrences of 31 count
for jump eight.

The experiment uses Python with gmpy2 2.3.2 and MPFR 4.2.2.
Each directed product bounds $B\pi$ on its indicated side,
since $B$ is represented exactly. The next floor check treats
negative multipliers too.

Run `python workflows/experiments/pi_weighted_slots.py` with assertions enabled.


In the order of the four rows for each sign, the counts were

~~~text
 3 0 [1599341, 1600184, 1600097]
 3 1 [1476229, 1477370, 1477569]
 3 4 [1478053, 1600327]
 3 7 [1477900, 1599464]
-3 0 [1599747, 1600947, 1599090]
-3 1 [1476042, 1477512, 1476154]
-3 4 [1476700, 1601333]
-3 7 [1476680, 1600142]
 8   80031
-8   80351
~~~

The output is a finite check on the specific reference digits in
the tests. No distribution assumption is made about later digits.
