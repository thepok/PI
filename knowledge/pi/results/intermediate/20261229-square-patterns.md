# Sparse isolated digits force zero runs in a multiple of π²

**Label** — `proof sketch`. Fix an integer base $b\ge2$ and number
the fractional digits of $\pi$ from one. Suppose just three adjacent
pairs recur. They are $aa,ac,ca$ with $a\ne c$ by the
[recurrent graph argument](20261229-reciprocal-markers.md).
Write $A(N)$ for the count of the isolated letter $c$ through $N$.
Assume
$$
                      A(N)=o(\sqrt N).
$$
All conclusions through scale $N$ also hold along any subsequence
with $A(N)/\sqrt N\to0$. Put
$$
            d=\frac{b-1}{\gcd(a,b-1)},\qquad Y=d^2\pi^2.
$$

For **every fixed positive integer** $q$, the base-$b$ digits of
$qY$ are zero at density one. In every fixed proportional interval
$(\alpha N,\beta N]$, $0\le\alpha<\beta\le1$, there is a run of zeros
of length at least
$$
                \big(2(\beta-\alpha)-o(1)\big)\frac{N}{A(N)^2}.  \tag{1}
$$
This works simultaneously for any fixed finite list of $q$.
The corresponding digits of $-qY$ are $b-1$. In decimal this gives
**CW0 for $81\pi^2$ and CW9 for $-81\pi^2$**, irrespective of which
letter is larger. The same run can have the background digit $a$
throughout in $\pi$ itself.

## The direction of the tail

Choose a fixed prefix length $L$ after which the only digits are
$a,c$. Let $u_j$ be the indicator of $c$ at $j>L$, zero at every
other integer. Discarding occurrences through $L$ changes counts
by $O(1)$. Put $\delta=c-a$ and
$$
       \pi=\frac{p}{d b^L}+\delta\sum_{j>L}u_j b^{-j},
       \qquad p=d\lfloor b^L\pi\rfloor+\frac{da}{b-1}.
$$
Thus $p$ is integral and coprime to $d$. Write
$$
 Y=p^2 b^{-2L}+\sum_{i\ge1}f_i b^{-i},\qquad
 f_i=2dp\delta u_{i-L}+d^2\delta^2\sum_{j+k=i}u_j u_k,\qquad
 T_n=\sum_{i>n} f_i b^{n-i}.
$$
For $n\ge2L$, $b^nY-T_n$ is an integer. The crucial sign estimate is
$$
                     \#\{0\le n<N:T_n\le0\}=o(N).              \tag{2}
$$

For $\delta>0$ the tail is always positive. For $\delta<0$ use
[the proportional-interval property](20261229-reciprocal-markers.md#on-which-scales-must-the-reciprocal-contribute)
from the integer Subspace Theorem. For each fixed $0<\eta<1/2$ and
all sufficiently large $H$ there is a marker $j$ in
$[(1-\eta/2)H,(1-\eta/4)H]$. This is an input about $\pi$ at
**all** large scales, including the individual gap lengths.

Partition the indices from the first shifted marker onward into gaps
$[m,m+H)$ between consecutive shifted markers $m=M+L$ with $u_M=1$,
truncating the last gap at $N$. The negative linear terms strictly
after $m$ start no earlier than $m+H$. For a sufficiently long gap
the positive quadratic term at $M+j$ lies after
$m+(1-\eta)H$ and at least $\eta H/4$ before $m+H$.
For $m\le n<m+(1-\eta)H$ we therefore have
$$
       T_n\ge d^2\delta^2 b^{n-M-j}
              -\frac{2dp|\delta|}{1-b^{-1}}\,b^{n-m-H}>0 .
$$
Short gaps and the initial segment cost $O_\eta(A(N)+1)$ indices.
The remaining losses total at most $\eta N+O(A(N)+1)$. Let $\eta$
decrease to zero to prove (2). In particular the direction comes
from a pair sum inside the gap even when the linear coefficient
has the opposite sign.

## Width and frequency

Put $D_N=\#\{1\le i\le N:f_i\ne0\}$. Counting unordered marker pairs
with repetition, and summing a geometric series, give
$$
 D_N\le\tfrac12 A(N)^2+O(A(N)),\qquad
 \sum_{0\le n\le N}|T_n|
   \ll \sum_{i\le N}|f_i|+\sum_{j\ge1}|f_{N+j}|b^{-j}
   \ll A(N)^2+1.
$$
Indeed the number of ordered representations of $N+j$ is at most
$A(N)+j$. Fix an integer $Q\ge1$. For any width $k\ge1$ consider
starts $n$ such that $n+1,\ldots,n+k$ lie in $(\alpha N,\beta N]$.
Except for at most
$$
                      kD_N+o(N)
$$
of these starts, $n\ge2L$, $T_n>0$, no $f_i$ is nonzero for
$n<i\le n+k$, and $|T_{n+k}|<1/Q$. The error is uniform in $k$
by (2) and the sum bound. Consequently
$$
                  0<T_n=b^{-k}T_{n+k}<b^{-k}/Q.                \tag{3}
$$
This certifies $k$ zeros simultaneously for $qY$, $1\le q\le Q$.
For the negatives it certifies $k$ maximal digits by complementation.
Requiring $k$ copies of $a$ in $\pi$ on the same positions costs
at most $kA(N)+O(L)$ more starts. Thus every width
$k=o(N/A(N)^2)$ succeeds on all but $o(N)$ starts. For (1), take
$k=\lfloor(2(\beta-\alpha)-\xi)N/A(N)^2\rfloor$ with any small
fixed $\xi>0$. There are still $\gg_\xi N$ successful starts since
$A(N)\to\infty$. Let $\xi$ decrease to zero. More precisely, counting
the excluded starts directly gives a simultaneous run of length
at least $(\beta-\alpha-o(1))N/(D_N+A(N)+1)$, which can improve
(1) when many marker pairs have the same sum.

## What appears in π² itself?

At a successful start let $R_n$ be the residue in $[0,d^2)$ of
$$
         p^2 b^{n-2L}+2dp\delta\sum_{j\le n-L}u_j
                            \pmod {d^2}.
$$
Indeed the quadratic prefix terms are multiples of $d^2$ and the
linear terms already have a factor $d$, so their powers of $b$
can be replaced by one modulo $d$. Thus
$\{b^n\pi^2\}=(R_n+T_n)/d^2$. Its first $k$ digits agree
with those of $R_n/d^2$, using terminating zeros at zero. Indeed
the next boundary of a length-$k$ cylinder lies at least
$b^{-k}/d^2$ above this rational, and (3) approaches from above.
Also $R_n\equiv p^2\bmod d$ since $b\equiv1\bmod d$. Thus $d\pi^2$
has $k$ copies of the single digit
$(b-1)(p^2\bmod d)/d$ at these starts.

For $b=10$ the possibilities for the unscaled square are explicit.

* If $a=0$ or $9$, then $d=1$ and (1) holds for $\pi^2$.
* If $a=3$ or $6$, then $d=3$. The blocks in $\pi^2$ are constant
  runs of one of $1,4,7$, since $R_n\equiv1\bmod3$. If
  $3\mid\delta$, the digit is always $p^2\bmod9$ on the successful
  blocks. In every case $3\pi^2$ has the digit $3$ there.
* Otherwise $d=9$. The blocks in $\pi^2$ follow rotations of the
  repeating word $012345679$, $049382716$ or $086419753$ according
  as $a^2\bmod9$ is $1,4$ or $7$. Indeed $R_n$ lies in that residue
  class modulo nine, and the nine possible fractions with denominator
  $81$ form one orbit under multiplication by ten modulo one.
  The length-$k$ prefix of each rotation occurs at a fraction
  $1/9+o(1)$ of all starts through $N$
  for widths $1\le k=o(N/A(N)^2)$. Between changes of the marker
  count, $R_{n+1}=10R_n\bmod81$, so the discrepancy in the nine
  counts before discarding unsuccessful starts is $O(A(N)+1)$.
  The nine initial digits of the rotations are distinct.

For $\pi$ the hypothesis itself gives arbitrarily long runs of $a$.
If $a$ is an interior digit, both zero runs and maximal-digit runs
are bounded, since the exceptional letter is isolated. The square
conclusion therefore gives no unconditional CW0 or CW9 for $\pi$.
The [sparse three-pair control](20261227-sparse-subspace.md) also
admits the argument under the same external input.

## Other exceptional digits and higher powers

The positive-tail and run estimates above only require that the
departures from $a$ are eventually all on one side. Replace each
$\delta u_j$ by the actual signed deviation and let $A(N)$ count
all departures. The nonzero products still have size at least one
and uniformly bounded size. The shifted linear terms still have
a common sign, and the same proof applies to (1)–(3).

For the **unscaled decimal** with $1\le a\le8$ there is also a
two-sided version with no isolation or sign restriction. Put
$d=9/\gcd(a,9)$, and for fixed $k\ge2$ write
$$
   d\pi=p+d\sum_{j\ge1}(d_j-a)10^{-j},\qquad
   p=d\lfloor\pi\rfloor+da/9,
$$
where $d_j$ are the fractional digits of $\pi$. Every nonconstant
coefficient in the $k$th power of this series is divisible by $d$.
Thus every prefix scaled by $10^n$ to the corresponding integer
$Z_n$ satisfies $Z_n\equiv p^k\bmod d$. In particular $3\nmid Z_n$.
Between successive nonzero coefficients the fractions $Z_n/d^k$
modulo one follow a grid of period $D=d^k/9$, by the same
[order calculation](20261229-power-grid.md#counting-visits-on-the-grid).
The support size through $N$ and the sum of absolute tail errors
through the same scale are $O_k((1+A(N))^k)$ by convolution and
geometric summation. The distance from a grid point to a length-$L$
boundary is at least $10^{-L}/d^k$. Each fixed word of length $L$
therefore occurs in $\pi^k$ among the first $N$ starts between
$$
    \frac{\lfloor D/10^L\rfloor}{D}N-O_{k,L}((1+A(N))^k)
     \quad\text{and}\quad
    \frac{\lceil D/10^L\rceil}{D}N+O_{k,L}((1+A(N))^k)
$$
times. For $k=2$ the listed rotations for $d=9$, and the digit
set $\{1,4,7\}$ for $d=3$, persist on all but $O_L((1+A(N))^2)$
starts. In particular with $A(N)=N^{o(1)}$ and an interior
background, every fixed word has positive lower frequency for
**all** sufficiently large integer powers, with upper and lower
frequencies tending to $10^{-L}$ as the power tends to infinity.
This order of limits fixes the power before sending $N$ to infinity.
