# Absolute jumps and convex functions with a bend at zero

**Label** — `proof sketch`, with the same arithmetic input as the
[many-lags theorem](20261227-many-lags.md). Use its notation
$I=[L,N)$, $L=\lceil N^\delta\rceil$, $R=\lfloor N^\beta\rfloor$,
$0<\delta<\beta<1$, $G(N)=(\log N)^{3/2}/\log\log N$. Fix the base
$b\ge2$. For all sufficiently large $N$ there are
$\gg_{b,\delta,\beta}G(N)^2$ lags $L\le r\le R$ such that
**simultaneously** for every convex function $\phi$ on $[1-b,b-1]$
with $\gamma=\phi(1)+\phi(-1)-2\phi(0)>0$,
$$
 v_n=(1,d_n,d_{n+r},\phi(d_n-d_{n+r}))^{\mathsf T},\qquad
 \det\left(\sum_{n,n+r\in I}v_nv_n^{\mathsf T}\right)
 \gg_{b,\delta,\beta} \gamma^2 N G(N)^2.
$$
This includes $\phi(t)=|t|$. For either minimum or maximum in the
last column, the Gram determinant is exactly one quarter of that
for $|t|$, by the sum and difference identities. Thus neither
envelope is affine in the two digits at these lags. The lags can vary
with $N$. The conclusion leaves lag one open.

## Two certificates

Write $w(t)=(\phi(t)-\phi(0))/t$ for nonzero jumps. Convexity gives
$w(s)-w(-t)\ge\gamma$ for positive integers $s,t$ in range.
Either of the following observed configurations suffices.

1. Two distinct loops $(a,a),(a',a')$ and jumps $s,-t$ of both
   strict signs. Subtract the first row from the others, and
   subtract one digit column from the other. The four-row
   determinant has modulus $|a-a'|st(w(s)-w(-t))\ge\gamma$.
2. The four pairs $(a,a),(c,d),(c,e),(h,c)$, where $D=c-a>0$,
   $0<y=c-e<x=c-d\le2D$ and $0<z=c-h\le2D$.
   Interpolate the first three by an affine function with slopes
   $p,q$. For $S=(\phi(x)-\phi(y))/(x-y)$ this gives $q=-S$ and
   $p+q=(w(y)-S)y/D$. The residual at the fourth is
   $$
   z(w(y)-w(-z))+(S-w(y))(z+y-yz/D)\ \ge\ \gamma.
   $$
   Indeed $S\ge w(y)$ and $(y-D)(z-D)\le D^2$. The four-row
   determinant therefore has modulus at least $D(x-y)\gamma$.

For either certificate, subtract any affine fit in the last column
and expand there. Each cofactor has modulus at most $2b^2$ by
differencing the digit pairs. Thus the maximum error $E$ on the
four rows satisfies $E\ge\gamma/(8b^2)$.

Reversing the interval, negating digits, or doing both preserves
these error conclusions. Reflect $\phi$ when the jump changes sign.

## Finding a small monotone lag unless already done

Fix $\delta<f<\beta$ and $Q=\lfloor N^f\rfloor$. If no digit
occupies more than $3/4$ of $I$, two distinct digits each occupy
at least $1/(4b)$ of it. Choose independent uniform $n,m$ in
$[L,N-Q)$. For every $0\le j\le Q$, the probability that
$n+j,m+j$ respectively carry these two digits is $\gg_b1$.
Some choice therefore has $\gg_b Q$ successful shifts. Differences
from the first give that many distinct lags with both loops.
Discard lags below $L$ and the $o(Q)$ exceptions to
[both strict signs](20261227-strict-comparisons.md) at $X=N/Q$.
This gives certificate 1.

Otherwise a dominant digit $a$ gives $aa$ at every lag through $R$
by overlap. To obtain another loop, choose $b$ disjoint ordered
exponent ranges $(s,t)$ strictly between $\delta$ and $f$.
Use the [blocks at these scales](20261227-many-lags.md#blocks-at-three-scales)
with $H=\lfloor N^t\rfloor$ and $X=N^{t-s}$ for each range.
There are $\gg_{b,\delta,\beta}G(N)$ disjoint blocks per range
if the exponents are chosen at fixed equal spacings. Each is
nonconstant. For each range, some digit different from $a$ occurs
in $\gg_{b,\delta,\beta}G(N)$ of the blocks. Two ranges share this
digit. Choose one such position in each of the corresponding blocks
in those two ranges. All differences from the earlier to the later
range are distinct and in $[L,Q]$, using every other later block
to leave gaps exceeding the entire earlier range. This gives
$\gg_{b,\delta,\beta}G(N)^2$ lags with two loops.

If all these lags have both strict signs we are done. Otherwise one,
say $r\le Q$, is monotone. Reverse $I$ if needed so that
$d_n\le d_{n+r}$ throughout. **Every** monotone lag $u\le R$
must now be nondecreasing. Opposite directions would force period
$\gcd(r,u)$ by the cyclic comparison argument on intervals of
length $r+u$, contradicting a late block.

## Filling residue classes

Use the late intervals of the many-lags proof at $(s,t)=(\beta,1)$.
Each interval of $24U$ digits has a central $8U$-digit block without
any period through $2R$ and margins of $8U>2R$ on both sides.
On each whole interval choose a digit $c$ farthest from $a$.
Keep $\gg_{b,\beta}G(N)$ intervals with the same choice. This digit
differs from $a$. If needed, reverse $I$ and negate the digits
together so that $c>a$, keeping monotonicity. Relabel $a,c$ accordingly
and order the retained intervals from left to right. Thus $c$ is the
maximum on each retained interval and all its digits are in
$[c-2D,c]$, $D=c-a$.

We seek a residue class modulo $r$ whose every lag in
$[\lceil R/2\rceil,R]$ gives a certificate. Such a class contributes
$\gg R/r\gg N^{\beta-f}$ lags. Suppose there is no such class.
One occurrence of $c$ in the first interval fills its residue modulo
$r$ with digits at least $c$ from that point onward, by monotonicity.
At each subsequent interval $[v,v+24U)$ maintain a nonempty set
$A\subseteq\mathbb Z/r\mathbb Z$ of residues filled from $v$ onward
with digits at least $c$. They equal $c$ on all remaining selected
intervals. The whole group would contradict nonconstancy.

* If $A$ is not a coset, every $\Delta\in A-A$ gives $cc$ at every
  lag $u\equiv\Delta\bmod r$ in the specified range, using a start
  in the first $r$ positions of the interval. We already have $aa$.
  Some such $u$ fails certificate 1 and is therefore nondecreasing.
  This fills $A+\Delta$ from $v+R$ onward. Taking all $\Delta$
  replaces $A$ by $A+A-A$ for the next interval.
* Suppose $A$ is a proper coset. If the central block has $c$ in
  a residue $w\notin A$, take $\Delta=w-a_0$ with $a_0\in A$.
  Using that position as endpoint gives $cc$ at every lag in the
  class of $\Delta$. As before, fill $A+\Delta$ for the next
  interval, doubling the set by disjointness.
* In the remaining case the central block carries $c$ exactly on
  $A$. Period exclusion gives positions $j,j+r$ in it with distinct
  digits $d,e$, both below $c$. Take $\Delta=j-a_0\bmod r$ for
  $a_0\in A$. For every lag $u$ in this class, $j-u,j+r-u$ are
  inside the interval and carry $c$. We also have an edge $(h,c)$
  entirely in the central block, by choosing an endpoint in $A$
  at least $R$ positions from the left edge of that block. Its
  starting residue is in $A-\Delta$, disjoint from $A$, so $h<c$.
  Together with $aa$ this gives certificate 2 for the whole class,
  after ordering $d,e$. This is a contradiction.

By the [elementary growth argument](20261227-many-lags.md#growth-of-filled-residue-classes),
$A+A-A$ is a coset or has size at least $3|A|/2$. Thus two updates
give at least this growth factor, and $O(1+\log r)$ intervals suffice
for a contradiction. This is less than the number retained.

Finally the [minor count](20261227-many-lags.md#counting-minors)
applies unchanged. For each first row and each ordered pair of the
$\gg_\beta G(N)$ spanning intervals, extend to an affinely independent
triple of digit pairs. Interpolate the jump values there. The error
bound supplies a fourth row giving a determinant of modulus at least
$\gamma/(8b^2)$ since the triple has nonzero integer determinant.
The first three rows determine the interval choices, so each unordered
minor is counted at most $24$ times. Cauchy–Binet proves the claim.

## Exact check of the second certificate

**Label** — `experiment`. Run [pi_jump_hinges.py](../../../../workflows/experiments/pi_jump_hinges.py)
with Python 3. It tests all decimal configurations in certificate 2
against $\phi(t)=\max(t-j,0)$ for every integer $-8\le j\le8$,
checking 77,520 determinants and the residual identity by rational
arithmetic. Only $j=0$ has $\gamma=1$. The argument above uses
convexity directly and works at any fixed base.
