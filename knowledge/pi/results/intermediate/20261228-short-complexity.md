# More than twice the word length on short windows of π

**Label** — `proof sketch`, using the [varying-cofactor
estimate](20261228-mask-bases.md#exceptional-scales-with-independent-cofactors).
Write $p_I(n)$ for the number of different length-$n$ words
starting in an interval $I$ of $M$ consecutive positions, **identifying
words up to any invertible real affine change of digit values**.
This means $v_j=\alpha u_j+\beta$ throughout the word, with
$\alpha\ne0$ allowed to depend on the comparison. Equivalently
identify first-difference vectors differing by a nonzero scalar,
keeping the zero vector as a separate class. Fractional digits
start at index zero. Words may extend beyond $I$.

Take any integer base $b\ge2$, large integer $h$ and
$0<\eta<1/10$. Except for $O(h^2\eta^{-3}\log^2(h/\eta))$ dyadic
bands $[P,2P)$, all intervals of starts $I$ in the band and all
$P/h\le n\le P/8$ satisfy for $\pi$
$$
   p_I(n)\ \ge\ 2.004n-O\left(\eta n+1+\frac{n^2}M\right).       \tag{1}
$$
The constants are absolute. In particular with any fixed
$\epsilon>0$, outside $O_\epsilon(h^2\log^2 h)$ bands,
$p_I(n)\ge(2.004-\epsilon)n$ as soon as $M\ge C_\epsilon n$
in that range, discarding also the first $O_\epsilon(\log h)$ bands.
Thus for any fixed $0<\lambda<1$ and sufficiently large $J$,
one can use $h$ of order $\sqrt J/\log J$ with sufficiently small
constant on at least $\lambda J$ of the first $J$ bands. The short scale $P/h$ matters here. For a fixed base and fixed proportional lengths the [two-term
estimate](20261227-shifted-blocks.md#separation) eventually separates
all starts, also up to these affine changes by the multiplier below.
No particular word is asserted.

## Simultaneous restriction on squares and affine matches

Apart from the same order of exceptional bands,
all starts $t\in[P,2P)$ admitting any of the following matches
lie in $O(h)$ integer intervals of total length $O(\eta P+h)$.
Use **any** integer lag $P/h\le d\le P$, and set
$$
      L_d=\lceil d-\eta\sqrt{dP/h}\rceil .
$$
For the digits $u_j$ ask that, for some real $\alpha,\beta$ with
$\alpha\ne0$, one has
$$
             u_{t+d+j}=\alpha u_{t+j}+\beta\qquad (0\le j<L_d).
$$
The transformation and lag may depend on the start. In particular
this covers all literal squares, complementary squares and two
successive blocks with the same first differences. The estimate
simultaneously covers an entire range of lengths. For fixed small
$\eta$ it gives a small exceptional fraction on sufficiently
late good bands.

To see this take $a=(5/4)^jP/h$, $j\ge0$, $a\le P$, and
$\zeta=\eta(5/4)^{-j/2}$. Except for $O(\log h)$ bands take
$P/h\ge100$. An affine match of lag $1\le D\le\min(5a/4,P)$
at start $P\le i$, $i+D\le7P/2$, has length at most
$$
                          D+\zeta a+6 .                       \tag{2}
$$
Use the varying-cofactor estimate. On a
nonconstant source the slope is $p/q$ with $1\le q\le b-1,\ 1\le|p|\le b-1$
and $q\beta$ integral, by taking differences of two digits.
On a constant source the target is constant and one can take
$p=q=1$. Summing $L$ matched places and clearing the offset gives
$$
 c=(b-1)(q b^D-p),\qquad 1\le c\le b^{D+3},
 \qquad \|c b^i\pi\|\le (b-1)(|p|+q)b^{-L}\le b^{3-L}.
$$
Use $Q=c b^i$, $P\le\log_b Q\le4P$, and round
$\log_Q c\le2a/P$ upwards on the grid of step $\zeta a/(16P)$
capped at one. Use $h'=\lceil16P/(\zeta a)\rceil$, enlarged to the absolute
threshold of the cofactor estimate if necessary.
The resulting norm threshold exponent is at most
$D+3+\zeta a/2$, proving (2) on the unmarked bands. The cost
is $O(\zeta^{-1}(h')^2\log^2 h')$ bands. Since
$\zeta^{-1}(h')^2\ll \eta^{-3}h^2(5/4)^{-j/2}$, summing gives
the stated total.
The [alternative Darling estimate](20261228-mask-bases.md#a-short-digit-window)
gives the same argument with $O(h^4\eta^{-5}\log^3(h/\eta))$ bands,
rounding each $h'$ up to a power of two and splitting the
$\log_b Q$ range between $P$ and $2P$ as lower dyadic endpoints.

For $a\le d<5a/4$, partition the band of starts into intervals
of length $\lfloor a/3\rfloor$. Two successful starts in one
interval have source overlap at least
$(2/3-\sqrt{5/4}\,\zeta)a$. If their lags differ the corresponding
targets are related by a nonconstant affine transformation, giving
a match of that length at lag below $a/4$, contrary to (2).
The overlap itself cannot be constant by (2) at lag one. Thus
equal lags force the same map, and the two matches merge. By
(2) their starts are at distance at most
$(1+\sqrt{5/4})\zeta a+6$. Hence the successful starts for this
lag range lie in $O(P/a)$ intervals of length $O(\zeta a+1)$.
Sum over $j$ to finish.

## Local first returns

Take $P/h\le n\le P/8$, $E=\lceil 2\eta n\rceil+8$ and $s=n-E$.
For any $1\le D\le3n$ at starts in $[P,2P+n]$, (2) bounds the
length of an affine match by $D+E-2$. Indeed for $D<P/h$
use $j=0$, otherwise use $a\le D<5a/4$ and
$\zeta a=\eta\sqrt{aP/h}\le\sqrt3\eta n$.
In particular no constant overlap of length $E+1$ can begin
in that range, by taking lag one.
For $t\in I$ let $d_t$ be the first positive distance to another
occurrence of its length-$n$ affine class on the right in $I$, capped at
$4s$, using $4s$ also if there is none. Write
$$
 z_t=d_t/s-2,\quad A=\sum_t(z_t)_+,\quad D=\sum_t(-z_t)_+,
 \qquad B=M/s+s .
$$
We will show $A-D\ge0.004M-O(B)$. This suffices since
$$
 s(2M+A-D)=\sum_{t\in I}d_t\le (M+4s)p_I(n).
$$
For each class the gaps telescope up to its last occurrence, which
costs at most $4s$.

Call $d>0$ a match at $t$ if the words at $t,t+d\in I$ are
affinely equivalent.
Three consequences of (2) will be used.

* Every match has $d\ge s$.
* For different matching distances $d,d'$ at starts $t,t'$,
  $$
                  |t-t'|+|d-d'|\ge s .                       \tag{3}
  $$
  This holds even with $t=t'$. Otherwise the two invertible maps
  compose with one inverted, giving an affine match of length
  $n-|t-t'|$ at the two starts
  $\max(t,t')+d,\max(t,t')+d'$ in $[P,2P+n]$.
* At a fixed $d\le3n$, a run of $L$ consecutive matching starts
  has $L\le d-s+1$. Indeed neighboring matches use the same
  map, as their overlap is nonconstant. Thus the first start has
  a match of length $n+L-1$. For the same reason two matches
  at equal distances separated by fewer than $s$ starts fill
  in all intermediate starts since the overlap exceeds $E$.

In any range of distances of width strictly less than $s$,
there are $O(M/s+1)$ maximal runs of matches at fixed distances,
counted over that whole range. Indeed each start admits at most
one such distance. Any interval of $\lceil s/2\rceil$ starts
sees at most two distances by (3), and at most one run of each.

## The total absolute deviation cannot be small

Fix $0<\lambda<1/2$. Group all matches in
$[(2-\lambda)s,(2+\lambda)s]$ into the runs just described. A run
at distance $(2+x)s$ has length at most $s(1+x)+1$. Two successive
runs with parameters $x,y$ leave at least
$$
        s(1-|x-y|)-1
        \ \ge\ (1-2\lambda)s(1+(x+y)/2)-1
$$
intervening positions. This follows by (3) or by filling in equal
distances. The inequality is linear for $x\le y$ and has smallest
margin at $x=-\lambda,\ y=\lambda$.
Summing, the two end losses cost $O(s)$ and the rounding errors
$O(M/s+1)$. Hence the number of starts with $|z_t|\le\lambda$
is at most $(M+O(B))/(2-2\lambda)$, counting even matches that
are not first returns. Integration over $0<\lambda<1/2$ gives
$$
      A+D\ \ge\ \frac{1-\log 2}{2}M-O(B)
              \ \ge\ 0.1534 M-O(B).                          \tag{4}
$$

## Short returns force long ones nearby

Consider now the runs for $s\le d<2s$, all necessarily first
returns. Their parameters are $x=d/s-1\in[0,1)$, and each
contributes at most $s f(x)+1$ to $D$, where $f(x)=x(1-x)$.
Write $J=O(M/s+1)$ for their number. All positions between
successive runs have $z_t\ge0$.

For a run with parameter $x$, take the closest $R$ positions
in an adjoining gap, on either side, with $1\le R\le s/2$.
The sum of $z_t$ on them is at least $Rx-1$.
Indeed at distance $u=1,\ldots,R$ from the nearest run endpoint,
(3) implies $z_t\ge x-u/s$. A capped value $z_t=2$ obeys this
too. Let $z_*$ be the minimum. If $z_*<x$, put
$H=s(x-z_*)$, an integer between one and $R$. At distances $u<H$
the value is strictly above $z_*$. Comparing to a minimizing
position via (3) gives $z_t\ge z_*+1-R/s$ there, again true for
capped values. The sum is at least
$$
 Rz_*+(H-1)(1-R/s)\ \ge\ Rx-1 .
$$

Suppose a gap of length $g$ separates runs with parameters $x\le y$,
interchanging the sides if needed. Put $v=1-y+x$, so $g\ge sv-1$.
Assign up to $s\min(1/2,v)$ positions to the $y$ side and
$s(v-1/2)_+$ to the $x$ side, rounding down and trimming one
more if necessary. The assignments are disjoint. The preceding
estimate bounds the sum of $z_t$ on this gap below by
$$
 s\big(y\min(1/2,v)+x(v-1/2)_+\big)-5
 \ \ge\ s\left(\frac{f(x)+f(y)}2+
                    \frac{(f(x)+f(y))^2}{6v}\right)-5 .       \tag{5}
$$
For $v\ge1/2$ the excess inside the first parentheses over
$(f(x)+f(y))/2$ is $(3x^2-2xy+y^2)/2\ge(x+y)^2/6$.
Also $f(x)+f(y)\le v(x+y)$ since $x^2+y^2\ge y^2-x^2$.
For $v<1/2$ the excess is $(y(1-y)+x(2y-1)+x^2)/2$.
Here $f(x)+f(y)\le v$. The excess is at least $(f(x)+f(y))/6$
because $2y(1-y)+(6y-4)x+4x^2\ge0$. This is immediate for
$y\ge2/3$, and for $1/2<y<2/3$ the last two terms total at
least $-1/16$.

Sum (5) over successive gaps. Their linear terms pay for $D$
apart from $O(B)$ in rounding and the two ends. Moreover
$$
 \sum_{\rm gaps}s(f(x)+f(y))\ge 2D-O(B),\qquad
 \sum_{\rm gaps}sv\le M-D+J ,
$$
since $D$ is at most the number of short-return positions.
By Cauchy, with absolute constants,
$$
 A-D\ \ge\ \frac23\frac{(D-O(B))_+^2}{M-D+O(B)}-O(B).         \tag{6}
$$
Use positive constants inside the denominator and after the
minus signs, enlarging them to cover zero or one run too.

If $A-D<0.004 M$, (4) gives $D\ge0.0747M-O(B)$. Then (6) gives
$A-D\ge0.004 M-O(B)$ since
$(2/3)(0.0747)^2/0.9253>0.004$. This proves (1).

The [three-pair controls](20261228-cofactor-controls.md) satisfy
the same varying-cofactor bound, even with a common exceptional set
for all bases in the first two constructions. The proof of (1)
therefore does not force a fourth recurrent pair.

## Optional extension to high differences

The same bound (1) holds on the same good bands for the **filtered**
stream $v_t=F(S)u_t$, where $S$ shifts forward and $F$ is any
integer polynomial of degree at most $m\le\eta n$, with sum of
absolute coefficients at most $b^m$ and $F(b)\ne0$.
The bound counts length-$n$ filtered words modulo arbitrary
invertible affine transformations. In particular $F=(X-1)^m$
gives a count of the $(m+1)$-st differences up to scaling.
All filter choices are simultaneous. It suffices to check this
for $\eta\le1/100$ and large $n$, enlarging the absolute error
constant for the remaining cases.

Indeed the grid argument proving (2) also gives
$$
 \|c b^i\pi\|>b^{-\log_b c-2\eta n}
 \quad(P\le i\le2P+n,\quad 1\le c\le b^{4n},\ c\in\mathbb Z).
$$
Use the smallest listed $a\ge2n$ so $a<5n/2$, and
$\log_Q c\le2a/P$, $\log_b Q\le2P+5n<4P$.
Now $|v_t|\le(b-1)b^m$ and
$\sum_{j\ge0}v_{i+j}b^{-1-j}\equiv F(b)b^i\pi\bmod1$.
A constant run of length $L$ thus gives
$\|(b-1)F(b)b^i\pi\|\le b^{m+1-L}$ and
$L\le3m+2+2\eta n$ by the grid bound.

For an affine match of length $L$ at distance $1\le d\le3n$
in the same start range, assume the source is nonconstant and
write the slope $p/q$ with $1\le |p|\le b^{m+2},\ 1\le q\le b^{m+2}$.
If $q b^d\ne p$ the multiplier
$c=|(b-1)(q b^d-p)F(b)|$ is at most $b^{d+3m+4}\le b^{4n}$.
Its norm against $b^i\pi$ is at most $b^{2m+4-L}$ by summing
the relation and clearing the offset. Thus
$L\le d+5m+8+2\eta n$. Otherwise the first differences
satisfy $\Delta v_{i+j+d}=b^d\Delta v_{i+j}$ for $0\le j<L-1$.
Every initial difference with $0\le j<L-m-3$ is zero by
iteration for $\lfloor(m+2)/d\rfloor+1$ steps, using integrality
and $|\Delta v|\le b^{m+2}$. The resulting constant prefix and
its bound above give the same claimed upper bound for $L$.
Take $E=\lceil 7\eta n\rceil+10$ in the first-return proof.
