# Thirteen positive shifts into gaps of the nine-sum set

**Label** — `proof sketch`, conditional on the integer `experiment`
in [pi_thirteen_shift_audit.cpp](../../../../workflows/experiments/pi_thirteen_shift_audit.cpp). Let $D$ be the fractional decimals with
each adjacent digit sum at most nine and let
$U=\bigcup_{h=1}^9(\pm hD)\bmod1$.

For every irrational $x$ there is **one open nine-digit cell**
disjoint from $U$, depending on $x$, such that the sum modulo one
of **thirteen** shifts $10^{n_i}x$ belongs to that cell for arbitrarily
large cutoffs and minimum spacings between starts. Thirteen is optimal
even when the cell may be replaced by any one fixed open interval
disjoint from $U$. The lower bound allows hits in varying gaps converging
to $U$. The [twelve-shift classification](20261227-twelve-shifts.md)
describes every obstruction and gives an escape for all inputs with
a varying gap. The thirteen-term result improves the [twenty-shift bound](20261227-twenty-shifts.md).
The [nine-shift sufficient condition](20261227-nine-sums.md) for a
fourth recurrent pair of $\pi$ remains open. If the **same** interval
must work across all inputs, [at least 27](20261227-common-gap.md)
summands are necessary at a fixed count.

## A pair of backward paths

Let $T(y)=10y\bmod1$ and let $K$ be the orbit limit set of $x$.
As in the [positive-shift grid](20261227-positive-shifts.md#a-grid-from-two-backward-paths),
$TK=K$ and some $z\in K$ has two distinct preimages in $K$.
For completeness, if $T$ were injective on $K$, uniform continuity of
the inverse would make it contract sufficiently small distances by ten.
A fixed finite cover of $K$ by sufficiently small sets could be pulled
back repeatedly to covers of arbitrarily small diameter with the same
cardinality. Then $K$ would be finite. For all sufficiently late shifts
their closest points in that finite set would follow $T$, since the
distances to $K$ tend to zero. Those distances would multiply by ten,
forcing an exact hit and rationality.

By reflecting $x$ to $-x$ if needed assume $0\le z\le1/2$.
This reflects target cells and preserves $U$. Write its two preimages as
$(z+d)/10,(z+e)/10$ with $0\le e<d\le9$. Both extend to
backward paths. The first seven points on either path can be written
$(z+(c\bmod 10^k))/10^k$ for $1\le k\le7$. The code $c$ is the integer part of
$10^7$ times the last point. Its units digit is $d$ or $e$.

Suppose that sufficiently late, sufficiently spaced thirteen-term sums
miss every open nine-digit cell disjoint from $U$. This is enough for
a contradiction, since finitely many cells are available. They also
miss all such eight-digit cells by irrationality. Any thirteen members
of $K$ may be approximated independently by shifts with those cutoffs
and spacings, including repeated limit points.

## Common allowed cells and endpoints

Set $P=10^8$. Index the open eight-digit cells by $l\bmod P$,
and call a cell allowed if it passes the following outer test.
Every cell meeting $U$ is allowed. The script uses the
[nine-sum prefix test](20261227-nine-sums.md). For a legal eight-digit
prefix $v$, the convex hull of tails after the last digit $b$ extends from 0 to
$(10-b)/11$ at that scale. For multiplier $h$ mark indices
$hv+r\bmod P$ for $0\le11r<h(10-b)$, and their reflections
$P-1-(hv+r\bmod P)$. Even using the full interval hull here is safe.

For $g\in\{1,2,5,10\}$ put $p=P/g$. Keep an index $l\bmod p$ if
all $g$ cells indexed by $l+jp$ are allowed. Each kept index includes
both endpoints in the following necessary test. A simultaneous grid of
sums $w+j/g$ must have $Pw$ in a retained closed unit cell modulo $p$,
provided there is a common summand in its representations. Indeed,
approximate that summand by actual shifts converging strictly from
one side, possible since all shifts are distinct. Approximate the
other terms in each representation much more closely. At a grid
boundary all $g$ approximations therefore use the **same side**.
The common-summand condition holds throughout.

The array at $l$ stores the cyclic distance $D_g(l)$ to the next
retained index, counting zero if $l$ is retained. For a scaled range
$Pw\in[L/H,(L+A)/H]$ with integer data, a necessary test is
$$
 b=\lfloor(L-1)/H\rfloor,\qquad
 D_g(b\bmod p)\le\lfloor(L+A)/H\rfloor-b .
$$
Thus the code permits either adjacent cell at an exact endpoint.
Adding multiples of $PH$ to $L$ keeps all divisions nonnegative.

## Finite elimination

Cover $[0,1/2]$ by closed intervals $[i,i+1]/10^n$, refining only
survivors by ten at a time for $n=8,9,10$.

1. Let $g=10/\gcd(d-e,10)$. Use $r$ first predecessors with
   $g-1\le r\le13$, $m$ copies of $Tz$, and $13-r-m$ copies of
   $z$. Vary $g-1$ of the predecessor slots between the two choices,
   keeping all others fixed. This gives a grid of order $g$ with
   $14-g$ common slots. Its origin is
   $w=(Az+rd)/10$ modulo one with $A=130-9r+90m$.
   At depths eight and nine try all $g$ and all $d\bmod(10/g)$.
   Use $H=10^{n-7}$ and $L=Ai+PHrd/10$ in the test. The omitted
   higher part of $d$ translates by whole grid steps.

2. At depth nine test all actual digit pairs $d,e$, using the
   unprojected array $D_1$. Allow $0\le r\le13$ with $u$ copies of the
   first predecessor and $r-u$ of the other. Among the remaining
   slots use $m$ copies of $Tz$, $j$ of $T^2z$, $h$ of $T^3z$ and
   fill with $z$. Require $h=0$ at depth nine and permit it at depth
   ten. Replace $rd$ above by $ud+(r-u)e$ and use
   $A=130-9r+90m+990j+9990h$. All multiplicities are nonnegative.
   A digit pair may change between stages.

3. At depth ten test one backward path at a time. For $p=10^k$,
   $1\le k\le7$, choose $0<j<p$ of digit sum at most thirteen
   with nonzero units digit. Use the digits of $j/p$ as multiplicities
   on that path. With $r$ slots left use $m$ copies of $Tz$ and
   $r-m$ copies of $z$. This gives
   $$
     w=cj/p+(j/p+t)z\bmod1,\qquad t=r+9m.
   $$
   Set $N=10^{10}$, $H=100p$, $A=j+tp$ and
   $L=N(cj\bmod p)+ij+p(ti\bmod N)+Np$. Extend each surviving
   code by all ten higher digits. Two different units digits must
   still admit paths through level seven.

   For $i=0$ and $c=\pm1\bmod10^5$, take $k=5,j=148$.
   The digit sum is thirteen. The result lies within
   $0.00148\cdot10^{-10}$ of $\pm0.00148$. The script verifies
   by the long-division prefix test that both adjacent nine-digit
   cells at each point miss $U$. Actual approximations are irrational,
   so this excludes these paths as well.

Compile the self-contained C++17 file with optimization. The arrays
for orders $10,5,2,1$ respectively contain $6{,}028{,}426$,
$14{,}344{,}158$, $38{,}195{,}430$, $84{,}454{,}296$ retained indices.

| Test | Surviving intervals |
|---|---:|
| Grid, depth eight | 6,413,850 |
| Grid, depth nine | 3,137,624 |
| Digit pairs, depth nine | 17,795 |
| Digit pairs, depth ten | 7,881 |
| Two extendible units digits | 0 |

All products fit in signed 64-bit arithmetic. In the last test the
reduced numerator is below $4Np\le4\cdot10^{17}$ before adding
$A\le131p$. The earlier tests have $A\le130000$ and $i<10^{10}$.

## The lower bound, including endpoints

Take $x=\sum_j10^{-n_j}$ with successive gaps tending to infinity,
for instance $n_j=j^2$. Its shift limits are $0$ and $10^{-i}$ for
$i\ge1$. Each shift equals its first surviving power plus a strictly
positive error uniformly tending to zero. Along any sequence of sums
of at most twelve shifts with cutoffs tending to infinity, pass to a
subsequence with fixed count and convergent first powers in each slot.
Each first power is then eventually fixed or tends to zero from above.
The sums approach their limit strictly from the right, modulo one.
The limit is a terminating decimal $u$ of digit sum $S\le12$ by
carrying and discarding the integer part.

We show every such $u$ is a right accumulation point of $U$. If $u\in D$,
append an isolated 1 arbitrarily far out. Otherwise choose adjacent
digits $a,b$ with $a+b\ge10$, and let $L,R$ be the sums of digits
before and after this pair. Then $L+R\le2$. Consider
$$
 y=u/9,\qquad z=(S-8-u)/9.
$$
Their eventual digits are respectively $S-9\in\{1,2,3\}$ and 1.
If either belongs to $D$, changing a sufficiently late digit by one
in either direction stays legal, giving the required accumulation.

For $y$, before digit $a$ the division remainder is $L$. If $L+a\ge9$,
the two output digits are $L+1,L+a-9$, and all digits are at most
three. Otherwise the outputs are $L,L+a+1$, followed by $L+a+b-9$.
All other digits are at most three, and $L+a+b-9>L$. Hence illegality
requires $2a+b+2L\ge18$.

For $z$, maintain a remainder $v$ starting at $S-8$. On input $d$
output $v$ if $v>d$ and $v-1$ otherwise, updating $v$ to
$v-d$ or $v-d+9$, respectively. This is the identity
$10v-d=9\,\mathrm{output}+v'$. The remainder stays in $[1,9]$ and
ends at 1 after the last nonzero input. It enters the pair at
$M=a+b+R-8$. If $b+R>8$ the outputs are $M,b+R-9$, with all digits
at most four. Otherwise the outputs are $M-1,b+R+1$, followed by
$R+1\le M-1$. All other digits are at most four, so illegality
requires $a+2b+2R\ge18$.

If both fail, addition gives $36\le3S-L-R\le36$. Thus $L=R=0$
and $a=b=6$. Here $u/2$ has the isolated block 33 and lies in $D$,
again allowing right accumulation. No fixed open interval disjoint
from $U$ can therefore contain arbitrarily late sums.

The same lower bound holds with the repeated-coefficient and fixed-base
band estimates of the [distinct-differences control](20261227-distinct-differences.md).
Its positive support differences are distinct, so its consecutive gaps
tend to infinity. A fixed integer part has no effect on the shifts.
