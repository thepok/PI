# The side of approach in the loop-nine cube

**Label — proof sketch.** Assume the decimal expansion of $\pi$
eventually uses only 9 and $9-t$, for $t=3$ or $8$, and the
positions $A$ of the latter digit have distinct positive differences
on a tail. Suppose **9 does not recur in the square**. Write
$J(X)=|A\cap[1,X]|$ on that tail.

For either $\lambda=0$ or $1/10$, the actual decimal of
$\pi^3+\lambda\pi^2$ has at most
$$
          O((1+J(2X))^3)
$$
digits other than **9** through $X$. The same holds for any fixed
terminating $\lambda\in[0,1/10]$. In particular, if only seven
digits recur in the square, the [fixed phases](20261229-fixed-phases.md)
table gives the required omission, and
[weighted slots](20261229-weighted-slots.md) give the bound
$O(X^{3\alpha})$ for $\alpha=\log_2(1+1/(2m))$, with
$m=1476042$ for jump three and $80031$ for jump eight.
In these seven-digit cases this determines which of the two constant words in the
[power frequencies](20261229-power-frequencies.md) estimate
occurs with density one in the cube. It forces runs of nines of length
$\gg X^{1-3\alpha}$ in every sufficiently large interval $[X,2X]$.
It does not exclude either jump.

## One representation per late marker

Take a sufficiently late fixed cutoff $L$, let
$u=10^{-L}(\lfloor 10^L\pi\rfloor+1)<3.15$, and write
$\pi=u-tT$ with $T=\sum_{a\in A}10^{-a}$ using only $a>L$.
Every unordered sum of two markers, including a double, is unique
by distinct differences. The gaps between markers tend to infinity.

For every sufficiently late marker $n$ choose a pair $a,b\in A$ with
$$
        a+b=n+j,\qquad j\in\{-2,-1,0\}.
$$
Prefer $j<0$. If $j=0$ and $t=3$, the pair must be off-diagonal.
Indeed, reduce $10^{n-3}\pi^2$ modulo one. Earlier linear terms
are integral by gap divergence. Terms from $T^2$ of index at most
$n-3$ are also integral. If there is no pair at $j=-2,-1$,
the remaining real sum is
$$
     10^{-3}\left(-2tu+o(1)+t^2\sum_{j\ge0} r_j10^{-j}\right),
$$
where $0\le r_j\le2$ counts ordered pairs summing to $n+j$.
This lies strictly between $-1/10$ and zero if $r_0=0$,
or if $t=3$ and $r_0\le1$, since
$\sum_{j>0} r_j10^{-j}\le 2/9$. That would give a 9 at
position $n-2$.

Call markers above a fixed threshold late, choosing it so all
these selections exist and late markers have gaps greater than two.
A selected unordered pair determines its child $n$ uniquely by that
gap bound. Moreover the selected pairs with $j=0$ are disjoint
as sets of vertices, loops included. If $a$ belongs to such a pair,
the positive difference $n-b=a$ determines both $n$ and $b$.

## Paying for the positive terms

In the expansion
$$
 \pi^3+\lambda\pi^2=u^3+\lambda u^2
       -t(3u^2+2\lambda u)T+t^2(3u+\lambda)T^2-t^3T^3,
$$
the aim is to regroup the nonconstant terms into negative amounts.
In $T^2$ first separate pairs containing at least one early marker.
Writing $T=E+F$ for the early and late parts, $E$ terminates and
$T^2=F^2+2ET-E^2$. The new linear coefficient is strictly negative
since $E\le10^{-L}/9$. The change to the constant terminates.

For each unordered late pair $n,c$ use the selected representation
$a+b=n+j$ to request part of the negative triple $a,b,c$, including
all its distinct permutations. For $n\ne c$ also request the triple
obtained by representing $c$ instead. For $n=c$ make just one request.

Each triple multiset receives at most one request per distinct
unordered subpair, since the subpair determines the child and
the leftover marker. At most one request has $j=0$ by disjointness
and the fact that any two subpairs in a triple share a vertex.
Give the following fractions of the triple's full multiplicity to
each request.

| Number of distinct vertices | $j<0$ | $j=0$ |
|---|---:|---:|
| 3 | $1/8$ | $3/4$ |
| 2 | $1/8$ | $7/8$ |
| 1 | $1$ | $1$ |

The row sums with multiplicity never exceed one, as the three rows
permit at most three, two and one requests, respectively.

With $M$ the number of ordered permutations of the triple
and $p$ its assigned fraction, measure each request in units of
$3t\,10^{-(n+c)}$. Its negative magnitude is
$$
                       d=t^2(M/3)p\,10^{-j}.
$$
The positive magnitude to overcome for $n<c$ is
$2t(u+\lambda/3)$ and for $n=c$ it is $t(u+\lambda/3)$.
For a request representing $n\le c$ the leftover $c$ exceeds
both parents. Thus $M=6$ for an off-diagonal and 3 for a diagonal.

* At $t=3$, the request representing $n\le c$ gives
  $d\ge 90/8$ for $j<0$ and $d\ge 18\cdot3/4$ for $j=0$.
  The other request when $n<c$ still gives $d\ge 9\cdot7/8$,
  even when a parent is repeated. For $j<0$ and all three equal
  it gives at least $90/3$. Thus a distinct pair gets at least
  $153/8=19.125>6(3.15+1/30)$, and a double gets
  $90/8>3(3.15+1/30)$ or more.
* At $t=8$, the first request gives $d\ge64\cdot3/4$.
  The other gives $d\ge64/3$ even for a triple of equal markers.
  Both bounds on required magnitude follow at once.

## Decimal conclusion

Leave unused triple fractions negative. All sums converge absolutely,
and each assigned triple has index within two of its pair sum.
The constants and all the regrouped weights are terminating decimals
with a common fixed power of ten as denominator. Clearing it by
moving indices forward by a fixed amount gives
$$
       \pi^3+\lambda\pi^2=C-\sum_{s\ge1} q_s10^{-s},
       \qquad q_s\in\mathbb Z_{\ge0},\qquad
       \sum_{s\le Y} q_s\ll (1+J(Y))^3
$$
for a terminating $C$. Here the count follows by counting triples,
pairs and single markers, with bounded weight per tuple. Infinitely
many $q_s$ are positive already from the linear term.

At every shift $i$ beyond the constant, the fractional part is
that of $-R_i$ for $R_i=\sum_{s>i}q_s10^{i-s}>0$. If $R_i<1/10$
the next digit is 9. Summing $R_i$ over $0\le i<X$ costs
$O((1+J(2X))^3)$ by geometric summation through $2X$ and
$O(X^3 10^{-X})$ beyond it. This proves the claimed bound.

There is also a joint inequality with no phase ambiguity. Outside
$O((1+J(2X))^3)$ indices $i\le X$,
$$
  0<\{10^i\pi^2\}< 10\big(1-\{10^i\pi^3\}\big).
$$
Indeed at the shifts $i,i+1$ of the cube and $i+1$ of
$\pi^3+\pi^2/10$ the next digits are all 9 outside this set.
The next digit in the square at $i$ is not 9 for large $i$.
Adding its shifted fractional part to the cube's at $i+1$
cannot wrap around one while keeping a leading 9, so the former
is strictly smaller than the latter's distance from one.
The cube's distance from one multiplies by ten from $i$ to $i+1$.

## Stronger allocation and same-shift comparison

The same hypotheses suffice for every fixed terminating
$\lambda\in[0,9/5]$, with the same exceptional count
$O((1+J(2X))^3)$. In the allocation table replace the first two
rows by $(1/12,5/6)$ and $(1/6,5/6)$ respectively, retaining
$(1,1)$ for one vertex. Each budget is still at most one, and
multiplication by the respective permutation counts $6,3,1$
gives terminating weights.

For $t=3$ the first request now contributes at least $15$:
for $j<0$ the two possibilities give
$9\cdot2\cdot10/12$ and $9\cdot10/6$; for $j=0$ the parents
are distinct and give $9\cdot2\cdot5/6$. The second request
contributes at least $15/2$ (a repeated vertex with $j=0$).
All-equal triples have $j<0$ in this case. Thus the distinct-pair
budget is at least $45/2$ and the double budget at least $15$.
Since $u+\lambda/3<3.75$, both required positive magnitudes
are strictly smaller. For $t=8$ the respective request
bounds are $160/3$ and $64/3$, again sufficient. The same
regrouping and decimal-tail argument therefore applies.

Write $a_i=\{10^i\pi^3\}$ and $b_i=\{10^i\pi^2\}$.
Outside $O((1+J(2X))^3)$ indices $i\le X$, both $a_i$ and
$\{a_i+b_i\}$ are at least $9/10$, using $\lambda=0,1$.
By eventual omission of 9 from the square, $0<b_i<9/10$.
If $a_i+b_i\ge1$, its fractional part is less than $9/10$,
a contradiction. Hence $0<b_i<1-a_i\le1/10$; in particular
the next square digit is zero.

Discard also indices whose predecessor fails this comparison.
Then $\lfloor10^i\pi^2\rfloor$ ends in zero, so multiplication
by $9/5$ introduces no fractional contribution from that
integer part. Using $\lambda=9/5$ at shift $i$ gives
$\{a_i+(9/5)b_i\}\ge9/10$. Since $b_i<1/10$, wrapping
would leave a fractional part below $9/50$, impossible.
Consequently
$$
     0<b_i<\frac59(1-a_i)
$$
outside the same order of exceptional indices. The extra
predecessor condition matters for the noninteger multiplier.
These bounds concern the square and cube under the original
hypotheses; neither jump is excluded and no new recurrence
of digits in $\pi$ is proved.

Research funded by Marcel Richter (thepok).
