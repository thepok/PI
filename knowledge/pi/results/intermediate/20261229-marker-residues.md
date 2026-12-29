# All ten square digits with a congruence restriction on positions

**Label** — `proof sketch` with an exact finite check. Fix a
background digit $a$ and let $A$ be the fractional positions where
$\pi$ differs from $a$, ignoring a fixed finite prefix. Use one-based
indexing, $J(X)=|A\cap[1,X]|$, and $B_d(X)$ for the count of digit $d$
in the first $X$ fractional digits of $\pi^2$. The results are conditional.
They do not require distinct positive differences.

## One residue class modulo any integer at least four

Assume consecutive gaps in $A$ diverge. Suppose $A$ lies in one
residue class modulo some integer $m\ge4$. For each sufficiently
large integer $t$, suppose that **at most three** unordered pairs
of distinct members of $A$ sum to $t$, with either sign of deviation.
Then for every decimal digit $d$,
$$
                     B_d(X)\ \ge\ 16 J(X)-O(1).                 \tag{1}
$$
With at most **one** representation the two-sided case even gives
$34J(X)-O(1)$. With at most **five** the bound becomes
$3J(X)-O(1)$ for either sign.
For uniqueness of sums with distinct summands the divergent-gap
assumption is automatic by the
[weak Sidon argument](20261229-marker-alphabets.md#repeated-differences).

In fact at each sufficiently late marker $n\in A$ there are at
least 16 copies of every digit among the **next 8400 positions**
of the square. For the congruence assumption it suffices that the
occupied offsets $1\le k\le8400$ of earlier sums $u+v=n+k$,
$u,v\in A$, $u,v<n$, lie in one residue class modulo an integer
$m\ge4$. Both the class and the modulus can change with $n$.
Global congruence implies this local version by subtraction.

### Three-position tests

Write $h_u$ for the signed deviation at $u$ and
$\pi=q+\sum_{u\in A}h_u 10^{-u}$, where $9\cdot10^L q$ is integral
for some fixed $L$. As in the
[marker expansion](20261229-sidon-square.md#looking-from-a-marker),
for $n\in A$ tending to infinity we have modulo one
$$
 10^n\pi^2\equiv \delta+\sum_{k\ge1}c_k10^{-k}+o(1),\qquad
 \delta=2h_n\pi+j/81,\quad j\in\{0,\ldots,80\},
 \quad c_k=\sum_{\substack{u,v\in A,\ u,v<n\\u+v=n+k}}h_u h_v. \tag{2}
$$
Indeed the previous gap eventually exceeds $L$, so the background
square and earlier linear terms contribute a multiple of $1/81$.
The current marker gives $2h_n\pi$ up to an error tending to zero
by the next gap and bounded digits. The sum defining $c_k$ is
ordered, with at most one diagonal.

Let $D_i$ be the fractional digits of $\delta$. To find digit
$d$ at $n+i$ in the square, test $D_i=d$ with no occupied offset
in $[i,i+2]$. In digit units (multiply by $10^i$), earlier offsets
contribute multiples of ten. In the one-sided case $0\le c_k\le
7\cdot81$, so the remaining contribution is in $[0,0.63]$.
Take $D_{i+1}\le2$. First take the two-sided case with at most one representation.
Then $|c_k|\le3\cdot81$,
so the contribution has absolute value at most $0.27$.
Take $3\le D_{i+1}\le6$. These conditions leave strict margins
at both boundaries, using irrationality for the left boundary in
the one-sided case. There are finitely many test positions and
phases, so the error in (2) is harmless eventually.


Take $1\le i\le8398$. For $4\le m\le11$ the script subtracts
the largest number of candidates in any three consecutive residue
classes, allowing wraparound. For $m\ge12$ it greedily pairs
candidate indices at distance between three and nine, without
reusing indices. The two three-position tests in each pair occupy
disjoint residues, so at least one avoids the occupied class.
The minima over the $18\cdot81\cdot10$ inputs are as follows.

| Condition on $D_{i+1}$ | $4\le m\le11$ | $m\ge12$ |
|---|---:|---:|
| $0,1,2$ | 31 | 16 |
| $3,4,5,6$ | 49 | 34 |

Late samples from distinct markers are disjoint by gap divergence.
The final 8400 positions cost only a bounded number of samples.
This proves (1) in the two cases tested so far.

### Allowing more representations and either sign

For **three** representations by distinct summands with deviations
of both signs, $1\le a\le8$ and every ordered product is between
$-20$ and $64$. A diagonal is nonnegative. Thus
$-120\le c_k\le448$. Testing $2\le D_{i+1}\le4$ leaves strict
margins because the tail lies in $[-120/900,448/900]$. The two
finite minima are 33 and 17. This removes the sign condition from
the sixteen-copy bound.

For **five** representations by distinct summands, of either sign,
there are at least **three** copies of every digit after each
sufficiently late marker in the same 8400-place sample. Keep the
same congruence and gap assumptions. Use $i\le8395$ and first test
that the initial three offsets avoid the class as before. Among
$i+3,i+4,i+5$ at most one offset can contribute. Discard any
candidate with a diagonal at $i+3$. At most one candidate is lost,
since two such diagonals would give nearby large markers. Thus
at $i+3$ there are at most ten ordered products. Later positions
have at most eleven. The total absolute contribution from $i+6$
on is at most $891/900000=0.00099$.

Here are bounds for the whole correction in digit units. Use the
interval for the two digits directly after $D_i=d$. The minima
count candidates before removing the possible diagonal.

| Background | Correction bounds | Next two digits | $4\le m\le11$ | $m\ge12$ |
|---|---|---|---:|---:|
| $0,9$ | $[0,0.81099]$ | 00–17 | 14 | 4 |
| $1,8$ | $[-0.081,0.641]$ | 09–34 | 27 | 12 |
| $2,\ldots,7$ | $[-0.201,0.491]$ | 21–49 | 32 | 15 |

Indeed the product bounds at $i+3$ are respectively $[0,81]$,
$[-8,64]$ and $[-20,49]$ per ordered pair. If the first occupied
offset is $i+4$ or $i+5$, the extra power of ten more than
compensates for the possible eleventh product. The three tests
again leave a strict margin, with irrationality at the lower
boundary in the first case.

## Concentration on just one parity

There is a different result with modulus **two**. Suppose the
decimal digits of $\pi$ have just three recurrent pairs with loop
digit $a\in\{0,3,6,9\}$. Suppose sums of two **distinct** markers
are unique on the tail. Fix either parity $r$ and let $F(X)$
count markers of the opposite parity through $X$. For every
decimal digit $d$,
$$
               B_d(X)\ \ge\ J(X)/6 - 35 F(X)-O(1).             \tag{3}
$$
In particular, if either parity comprises at least 999 out of
every 1000 markers in the prefix at unbounded scales, then **all
ten digits recur** in $\pi^2$. The more frequent parity can vary.
Here (3) allows errors without imposing any spacing condition on
the errors beyond the stated weak Sidon hypothesis.


The difference $h$ of the isolated digit from $a$ is now fixed.
The [phase calculation](20261229-marker-alphabets.md#fewer-phases)
applies with $p=1$ or $3$ phases, each occurring $J(X)/p+O(1)$
times. In the case $p=3$, $|h|\le5$. Every correction $c_k$
in (2) is in $[0,3h^2]$. For each target $d$ choose seven indices
$z\equiv r\bmod2$, $2\le z\le8399$, with disjoint triples
$[z-1,z+1]$. At a strict majority of phases one of the following
tests must pass for the indicated digits of $\delta$.

* For one phase use $D_{z-1}=d$, $D_z\le5$.
* For three phases use either $D_{z-1}=d$, $D_z\le8$ or
  $D_z=d$, $D_{z+1}=0$.

Scanning greedily in increasing order gives at least 196 disjoint
triples in the single-phase cases and seven in the three-phase
cases, taking minima over all signs, phase lists, parities and
digits. Whenever a passing triple is empty of occupied offsets,
it gives $d$ at $n+z-1$ or $n+z$. At $z-1$ the tail in digit units
is bounded by $3h^2/900$, at most $0.27$ in general and less than
$0.084$ for three phases. At $z$ in the second test it is bounded
by $75/90$. All have the required margins.

### How many tests can fail?

There are at least $14J(X)/3-O(1)$ passing marker-triple pairs
before charging any losses. Discard all markers of parity other
than $r$, losing at most $7F(X)$. For the remaining markers,
an occupancy at $z-1$ or $z+1$ requires an earlier summand $v$
of parity different from $r$. For a fixed offset $k$ each such
$v$ can occur for at most two markers, since $n-u=v-k>0$ has
at most two representations as a difference. These fourteen
offsets thus cost at most $28 F(X)$.

Across the seven central offsets the sum of ordered representation
counts is at most $8J(X)+O(1)$. Indeed each offset and second
summand account for at most one representation, plus one extra
for a repeated distance. As in the
[weak Sidon count](20261229-marker-alphabets.md#charging-the-five-digit-exception),
a repeated distance is available to at most one of the seven
offsets apart from bounded exceptions. There are at most $J(X)$
repeated distances through the cutoff. At most one of the central
offsets per sufficiently late marker can have a diagonal since
the marker gaps diverge. Hence at most $(8+1)J(X)/2+O(1)$ central
tests can be occupied. The remaining triples give distinct starts
by disjointness and divergent gaps. Subtracting these losses gives
(3), since $14/3-9/2=1/6$.

The [odd-position control](20261229-sidon-square.md) can have
markers in one residue modulo four as well, by using $4u+1$
instead of $2u+1$. Its square still has only four digits. The
arithmetic input distinguishing $\pi$ is the finite set of actual
digits of $2h\pi+j/81$ used after translation to late markers.
None of these conditional counts establishes the marker structure
of $\pi$ itself.

## Reproduction

Run `python workflows/experiments/pi_marker_residues.py` from
the repository root with Python 3.10+ and assertions enabled.
The program uses both endpoints of the integer Machin enclosure
from `pi_sidon_square.py`.
