# All ten digits near sparse markers in the decimal square of π

**Label** — proof sketch with an exact finite check. Use one-based
fractional positions. Suppose just three adjacent pairs recur in
decimal π, so on a tail there is one loop digit and one isolated
digit. Let $A$ be the set of isolated positions there. Assume the
gaps of $A$ tend to infinity. Write $a(X)=|A\cap[1,X]|$ and
$B_d(X)$ for the count of digit $d$ through $X$ in $\pi^2$.

Put $K=10000$. At each marker $n\in A$ count **unordered** sums
of earlier markers, including a possible diagonal,
$$
 r_{n,k}=\#\{(a,b)\in A^2:a\le b<n,\ a+b=n+k\},\qquad k\ge1.
$$
Define
$$
 W_n=\sum_{1\le k\le K} r_{n,k}
       +\sum_{k>K}10^{K+1-k}(r_{n,k}-1)_+ .
$$
These are finite sums. For every sufficiently late marker $n$ and
every digit $d$,
$$
             B_d(n+K)-B_d(n)\ \ge\ 720-W_n.                     \tag{1}
$$
In particular
$$
 B_d(X)\ \ge\ 720a(X)-\sum_{n\in A,\ n\le X}W_n-O(1).           \tag{2}
$$
If the average of $W_n$ through $X$ is at most 700, **each** digit
occurs at least $20a(X)-O(1)$ times. This conclusion also works on
a subsequence. With distinct positive differences, $W_n$ simply
counts the occupied offsets from 1 through $K$. No lower bound on
the spacing between these occupied offsets is imposed.

If the distance between sums from any two different unordered pairs
tends to infinity when all four entries tend to infinity, then
$W_n\le1$ eventually. Indeed each summand in a representation here
exceeds the gap from the previous marker to $n$. An example below
shows that bounded $W_n$ is substantially weaker than this separation.

## The finite input about π

Write
$$
              \pi=u+h\sum_{a\in A}10^{-a},\qquad
              9\cdot10^L u\in\mathbb Z,\quad 1\le |h|\le9,
$$
where $h$ is the isolated digit minus the loop digit. For
$n\ge2L$ with preceding gap at least $L$, the
[expansion at a marker](20261229-sidon-square.md#looking-from-a-marker)
gives an integer $0\le j<81$ such that
$$
 10^n\pi^2\equiv\delta+h^2\sum_{k\ge1}s_{n,k}10^{-k}+E_n
        \pmod 1,\qquad
 \delta=2h\pi+j/81,\qquad 0\le s_{n,k}\le2r_{n,k},               \tag{3}
$$
where $s_{n,k}$ counts the same sums with order. The earlier linear
terms and $10^n u^2$ have denominator dividing 81. Earlier quadratic
terms at indices at most $n$ are integral. The cross term from the
current marker accounts for the derivative $2h\pi$.
If the next gap is $g$ and $v=h\sum_{a>n,\ a\in A}10^{-a}$,
the error is exactly
$$
       E_n=-h^2 10^{-n}+10^n\big(2(\pi-h10^{-n})v-v^2\big).
$$
Thus $|E_n|\le81\cdot10^{-n}+101\cdot10^{-g}$. We may take both
$n$ and $g$ at least $K+16$, so $|E_n|<10^{-K-12}$.

Here $j\bmod9$ is a square modulo nine. Indeed the earlier
linear terms have denominator dividing nine, while $81\cdot10^n u^2$
is a square times a power of ten. Thus $j\bmod9$ is $0,1,4$ or $7$.
For each of the $18\cdot36$ choices of $h,j$ so retained, use the first $K$
fractional digits of $\delta$, including for negative $\delta$.
Scan positions $i=1,\ldots,K-4$ of any one target digit $d$.
Choose an interval $[i,i+l-1]$ by the first applicable rule.

| Condition on the digits immediately after $i$ | $l$ | Lower bound on distance to the right endpoint, in digit units |
|---|---:|---:|
| Next two form a number below 65 | 3 | 0.35 |
| Next two form a number below 96 | 4 | 0.04 |
| Next three form a number below 996 | 5 | 0.004 |

Skip any position with no rule, or already covered by an interval
chosen for the same digit. The **experiment** below certifies that
at least 720 disjoint intervals are chosen for each $h,j,d$.
It also checks that the 12 digits following the first $K$ are not
all zero. In particular at every tested $i$ the distance to the
left endpoint in original units is at least $10^{-K-12}$.

## Charging a lost digit to the sums

In digit units, obtained by multiplying (3) by $10^i$, the digit
at $i$ is the units digit of the integer part. All offsets $k<i$
have no effect on that digit. Charge one representation to each
chosen interval containing an occupied offset. These charges are
disjoint for a fixed target.

For an empty interval ending at $e=i+l-1$, any effect apart from
the small error comes from $k>e$. Allow one unordered representation
at **every** such position. Their total possible effect in digit
units is bounded by
$$
               162\sum_{k>e}10^{i-k}=0.18\cdot10^{3-l}.
$$
The remaining margin to the right is at least $0.17\cdot10^{3-l}$.
The error cannot cross the left endpoint and costs less than
$10^{-12}$ in digit units. Hence a lost digit at this position needs
at least $0.166\cdot10^{3-l}$ of extra contribution.

Each excess representation at $k>e$ can supply at most
$$
       \frac{162\cdot10^{i-k}}{0.166\cdot10^{3-l}}
             =\frac{0.162}{0.166}10^{e+1-k}
$$
of this requirement. Summing over the disjoint empty intervals
uses endpoints spaced at least three apart. The total charge per
excess representation is at most
$$
    \frac{0.162}{0.166(1-10^{-3})}\min(1,10^{K+1-k})
                   \ <\ \min(1,10^{K+1-k}).
$$
Thus $W_n$ covers every loss, proving (1). The length-$K$ samples
following sufficiently late markers are disjoint, and the final
$K$ positions lose only a bounded number of markers. This proves (2).

## Three digit gaps needing only distinct differences

Suppose the loop digit is 0 or 9 and $|h|$ is 1, 2 or 5. With
distinct positive marker differences alone,
$$
                       B_d(X)\ge46a(X)-O(1)
$$
for every $d$. Here $u$ is terminating so $j=0$ in (3). For
$1\le i\le K-2$ select every occurrence of $d$ in $\delta$ whose
next two digits form a number below 77, 11 or 44 for $|h|=1,2$ or 5 respectively.
The minimum counts over $d$ are as follows.

| $h$ | $-5$ | $-2$ | $-1$ | $1$ | $2$ | $5$ |
|---|---:|---:|---:|---:|---:|---:|
| Minimum count | 415 | 93 | 719 | 721 | 97 | 409 |

For $|h|=1,2$, it suffices that $s_{n,i}=0$, since the later
contribution is at most $2h^2/9$ in digit units. For $|h|=5$
it suffices that $s_{n,i}$ be even and $s_{n,i+1}=0$. Indeed
$2h^2=50$ contributes a multiple of ten at $i$, and the remaining
tail from $i+2$ on costs at most $5/9$. All bounds leave room
for the error in (3).

For any fixed $k$, $\sum_{n\in A,\ n\le X}s_{n,k}\le a(X)$.
Each second summand $b$ determines $(n,a)$ by the positive
difference $n-a=b-k$. Also $s_{n,k}\in\{0,1,2\}$ by distinct
differences. An odd count comes only from a diagonal, and at most
one of the first $K$ offsets has an odd count for each sufficiently
late marker, since two such diagonals would give two large markers
within $K$ of one another. Thus on $m$ selected offsets the number
of nonzero counts, summed over these markers through $X$, is at
most $(m+1)a(X)/2$. The extra evenness test for $|h|=5$ loses at most
another $a(X)$. Subtracting these bounds from $m(a(X)-O(1))$
and using the table proves the assertion.

## A control with close sums

Set $Q=10000$, and for each $t\ge1$ put $M=1000^t$. Let $B$
be the union of the five-element sets
$$
           \{M,3M,4M,9M,12M+1\}.
$$
Use $A=\{1+Qb:b\in B\}$ and $x=3+\sum_{a\in A}10^{-a}$.
The positive differences inside a new group of $B$ are distinct
by inspection. Older differences are below $M/2$. Differences
from new to old elements lie strictly between $rM-M/2$ and $rM$
for a new leading multiplier $r$, and are distinct there. They
cannot equal a new internal difference, which is an integer
multiple of $M$ or one more. Thus the whole set has distinct
positive differences, and its gaps tend to infinity.

Only $k=1$ can contribute to $W_n$ since $k\equiv1\bmod Q$.
It does contribute at $n=1+4QM$ from the first two markers
of the group. Also $M+(12M+1)$ and $4M+9M$ give two disjoint
marker pairs with sums differing by exactly $Q$, arbitrarily late.
Yet $x^2$ has only $0,1,2,6$ after the point. Linear terms occupy
odd sites, quadratic terms even sites, and no carries occur.

One can also retain the arithmetic property of the
[sparse Subspace Theorem control](20261227-sparse-subspace.md)
under its stated hypothesis, without requiring the displayed close
sums. Take any [distinct-differences branch](20261227-distinct-differences.md)
with zero-based support $B$. The allowed zero-based sites $QB$
still have longest gap $o(N)$ through $N$. The cited allowed-site
assertion gives an infinite subset with that arithmetic property.
In one-based positions this again gives $W_n\le1$ and the same
four-digit restriction for the square.

## Reproduction

Run `python workflows/experiments/pi_square_cache.py` with Python
3.10 or later and assertions enabled. The script uses the repository
Machin enclosure of π at scale $10^{K+32}$. Both endpoints must
give the same floor after applying $2h\pi+j/81$ and scaling by
$10^{K+12}$. The least count 720 occurs at $(h,j,d)=(-7,37,5)$.
All checks concern the prefixes used in (3). The marker hypothesis
itself remains unproved.
