# Thin two-prime samples at the decimal cutoff

**Label** — proof sketch. Use the actual modified Salikhov coefficients,
normalizations and arithmetic inputs of [simultaneous precision](20261228-salikhov-density.md),
[odd parts](20261229-salikhov-units.md) and [cutoff rotations](20261229-cutoff-rotations.md). In particular
$y_n=-c_n/q_n=-a_n/b_n=P_n/Q_n$ in lowest terms with $Q_n>0$.
Put $A_n=\lfloor10^{m_n}y_n\rfloor\bmod100$, $m_n=\lfloor n\omega\rfloor$,
$u(x)=2^{-v_2(x)}x$ and $s=s_2$. We use the externally checked
[Schanuel](https://math.mit.edu/~drew/schanuel/#Schanuel) and
[integer Subspace Theorem](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace) inputs as in those notes, without
an independent formal verification.

There are explicit intervals of length only $L$ near $5^L/2$ where
the reduced denominator typically has **asymptotically exactly $L$
powers of five**. This persists even for every specified pair of
growing binary unit residues on an explicit sparse progression. This
differs from the density-one lower estimate $22L/81-o(L)$ on the full
scale. The cutoff test below detects **any tail on two digits**,
including four recurrent pairs. It requires a real cancellation input
that the prime calculations alone do not supply.

## Statement

For large integers $L$ set
$$
 C=(5^L-1)/2,\quad M=2^{\lceil\log_2(128L)\rceil},\quad
 B=M\lfloor(C-4L)/M\rfloor,\quad I=[B,B+L),\quad
 m=\lfloor(\log_2 L)/8\rfloor,\quad r=\lfloor10^{-9}\log_2 L\rfloor .
$$
For each prescribed odd pair $(z,w)$ modulo $2^r$ take all $n\in I$
with
$$
 n\equiv1\bmod2^m,\qquad
       u(q_n)\equiv z,\quad u(10^{m_n}y_n)\equiv w\bmod2^r .       \tag{1}
$$
One may replace $u(10^{m_n}y_n)$ here by $u(y_n)$ or $u(c_n)$.
Uniformly for each such sample,

* Its cardinality is $(1+o(1))L/2^{m+2r-2}$ and
  $(\{n\omega\},\{n\tau\})$ tend to area measure.
* For **all** its indices
  $v_2(y_n)=2n+2-s(n)-s(3n)$.
  One may also require
  $|v_5(a_n)+L|,|v_5(b_n)|\le L^{1/3}$ without changing the
  assertions on size or rotations. Then $Q_n$ is odd,
  $v_5(Q_n)=L+O(L^{1/3})$ and $5\nmid P_n$.
* Write $S_j$ for the sample mean of $\exp(2\pi i j A_n/100)$.
  If only two digits recur in the decimal expansion of $\pi$, then
  for every sufficiently large $L$, on **every** such sample,
  $$
           2|S_1|^2+|S_2|^2>0.38,\qquad
                   \max(|S_1|,|S_2|)>0.366 .                   \tag{2}
  $$
  This holds with or without the additional five-adic tests.
  If only three pairs recur, the stronger $0.566$ bound on the
  quadratic score in [cutoff score](20261229-cutoff-score.md) transfers unchanged.
  Consequently even one sequence of exceptional unit pairs on
  unbounded levels violating (2) would prove a third recurrent digit.

The two-digit implication (2) also holds on ordinary intervals of length
tending to infinity by the same rotation argument. The six calibration
scores below $0.014$ and square-marker scores above $2.6$ of the cutoff
score note concern the ordinary samples only. No cancellation on
the thin samples has been established.

## Five-adic saturation in a short interval

In fact at most $O(L^{3/4})$ indices of the entire interval $I$ fail
the two five-adic tests. Write $n=C-t$, so $3L\le t\le260L$.
Use $W_n,\widetilde d_n,g$ from [simultaneous precision](20261228-salikhov-density.md). Throughout
$I$ we have
$$
 v_5(a_n)\ge-L-O(1),\qquad v_5(b_n)\ge0,\qquad
 v_5(\widetilde d_n)\ge-L-O(1).
$$
These follow respectively from integrality of $R_n$ in
[numerator content](20261228-salikhov-gcd.md), the coefficient extraction at the pole in
[five-adic absorption](20261228-salikhov-absorption.md), and the shifted primitive there in the
density note (each polynomial denominator is at most $4n$).
For bounded shifts $j=0,\ldots,8$, the base-five digit sums of
$n+j,2n+j,3n+j,4n+j$ are respectively
$$
              2L,\quad4L,\quad2L,\quad4L
                       \quad \text{up to } O(\log L).
$$
Indeed $C$ consists of twos, $2C=5^L-1$, $3C=5^L+C-1$ and
$4C=2\cdot5^L-2$. Subtracting the small positive corrections
changes only $O(\log L)$ trailing digits. The factorial formula for
the Casoratian thus gives
$$
                 v_5(W_n)=-2L+O(\log L)+v_5(g(n)).
$$

Put $H=\lfloor L^{1/4}\rfloor$. For $0<i<j\le H$ the determinant
on rows $n,n+i,n+j$ equals $B_{i,j}(n) W_n$ for a rational function
with integer numerator and denominator of degrees $O(H)$ and
coefficient absolute sums $\le \exp(O(H\log H))$. Indeed propagate
the three initial rows by at most $H$ companion matrices, clearing
each by the leading recurrence coefficient at that shift. Each
cleared matrix and denominator has bounded degree and coefficient
sum polynomial in $H$. Take the determinant after clearing each row.

Every numerator is nonzero. At infinity this is the determinant on
the three exponential solutions, divided by the ordinary Vandermonde
there. Scaling the rows reduces its bases to
$1,\alpha/\Lambda,\bar\alpha/\Lambda$. The three-shift argument of
[single cutoff entropy](20261229-single-cutoff-entropy.md) applies to any distinct exponents.
In detail all three bases are congruent to one with valuation $>1$
by [cutoff words](20261229-cutoff-words.md). A nonzero trinomial on exponents $0,i,j$
cannot vanish at them. Its minimum derivative valuation $b$ through
order two is finite by Vandermonde and bounds all subsequent
derivative valuations from below by reducing falling factorials
modulo $X(X-i)(X-j)$. Substituting $1+\eta U$ with $v_5(\eta)=a$
strictly between one and the two finite depths, some coefficient
through order two has valuation $\le b+2a$, whereas all higher
ones have valuation $>b+2a$ by $v_5(k!)\le(k-1)/4$. After primitive
scaling the reduction has degree at most two and would have a
triple root at zero, impossible.

For each of these integer numerators and $g$ exclude the $t$ where
the polynomial vanishes at $-t-1/2$. This costs $O(H^3)$ indices
in all by degree. Every surviving value at $-t-1/2$ has valuation
$O(H\log L)$ by clearing the powers of two and using ordinary size,
or $O(\log L)$ for $g$. Substitution of $n=-t-1/2+5^L/2$ preserves
that valuation. Denominators in the propagation are nonzero at
large positive indices and have nonnegative valuation. Hence every
such triple starting at a surviving $n$ has determinant valuation
at most $-2L+O(H\log L)$.

Partition $I$ into blocks of length $H$, including a possible
shorter final block. In each block at most two surviving indices
can have $v_5(a_n)>-L+L^{1/3}$. Otherwise expand their determinant
using $\widetilde d$ for the third column. Every product has
valuation at least $-2L+L^{1/3}-O(1)$, a contradiction. The same
argument gives at most two with $v_5(b_n)>L^{1/3}$. The total loss
is $O(H^3+L/H)$ as claimed.

## Exact binary normalization and rare residue classes

The low-bit formulas of [odd parts](20261229-salikhov-units.md) hold here on
**all** the indices $n\equiv1\bmod2^m$ in $I$. Namely with
$W(t)=u(t!)$ (distinct from the determinant $W_n$),
$$
 v_2(c_n)-2n+s(n)=2,\quad v_2(q_n)-s(3n)=0,\quad
 u(c_n)\equiv G_1 W(n),\quad u(q_n)\equiv G_2/W(3n)\pmod{2^r}
$$
for fixed odd residues $G_1,G_2$. For the companion use the analytic
formula on the disc of $1$ in [binary precision](20261228-salikhov-binary.md) and the locality
proof in the units note, comparing with $n=1$, where $c_1=-11272/3$.
For the multiplier compare with $q_1=1196$ in formulas (2),(3)
of the binary note. Here $a=(n+1)/2$, $n=B+u_0$ with $1\le u_0<L$.
For $1\le i\le20L$,
$$
      v_2(a+i)=v_2((u_0+1)/2+i)\le\log_2(21L)
$$
by $M/2\ge64L$. For $i\le 2\log_2(21L)$ this is precisely
$v_2(1+i)$ since $a\equiv1\bmod2^{m-1}$.
For $20L<i$ through the last nonzero term one has
$v_2(a+i)\le\log_2(2n)<3L$. Thus for $k>K=\lfloor m/64\rfloor$
the maximum of $v_2(a+i)$ through $i=k$ is at most $k/2$.
The tail has valuation at least $K/2$ uniformly, including at the
comparison index $1$ where it vanishes. For $k\le K$ the truncated
terms agree modulo $2^{m-1-2(4K+1)}$ by the denominator estimate
in the units note. This gives the asserted locality and exact
centered valuations. In particular there is no density-zero error
to condition upon.

Discard the two partial blocks of length $2^{3m}$ at the endpoints
of $I$. In each remaining full block freeze the low $m$ bits as
prescribed. For a nontrivial character of the factorial pair and
any additive twist, the switch bound (4) and the finite-conductor
argument in [odd parts](20261229-salikhov-units.md) now give
$$
 \left|\mathbb E\chi(W(n),W(3n)) e(\xi n)\right|\le
 \begin{cases}
 L^{-10^{-7}} & \text{conductor at least }2^{16},\\
 O(L^{-c}) & \text{otherwise}
 \end{cases}
$$
for some absolute $c>0$, with $e(t)=\exp(2\pi i t)$. Indeed
$2^{-11}(1-2^{-1/2})/(1024\log 2)>10^{-7}$.
The coarse bound in the second line affects only boundedly many
characters. The pair change in (1) is invertible on the odd units
apart from the factor $5^{m_n}$. Thus a nontrivial character still
has a nontrivial factorial character and possibly an additional
factor $e(\beta m_n)$ with $|\beta|\le1/2$.

To absorb the latter write it as
$e(\beta n\omega)e(-\beta\{n\omega\})$. The circle function in the
second factor has Fourier coefficients $O(1/(1+|j|))$ uniformly.
Its Fejér mean of order $R=\lfloor L^{1/50}\rfloor$ has error
$O(R^{-1/2})$ outside distance $R^{-1/2}$ of zero, by the kernel
tail and the Lipschitz bound away from the jump. The exceptional
proportion on the progression of length $2^{2m}$ and step $2^m$
is $O(L^{-1/100})$. Indeed for $1\le j\le R$,
$\|j2^m\omega\|\gg(j2^m)^{-1.1}$ by the irrationality exponent
input of [cutoff rotations](20261229-cutoff-rotations.md). Geometric sums and the
Erdős–Turán inequality give discrepancy
$O(1/R+(2^mR)^{1.1}(\log R)/2^{2m})$. This approximation costs
$O(L^{-1/100})$ per character plus a logarithmic multiplier in
the switch bounds.

Expand the pair indicator in multiplicative characters against any
fixed torus character $e((h\omega+k\tau)n)$. Before the common
factor $2^{-(2r-2)}$, the sum of all nontrivial unit terms is
$o(1)$ by $2^{2r}\le L^{2\cdot10^{-9}}$. For the trivial unit
term a nonconstant torus character has mean $o(1)$ by a geometric
sum. Indeed $\xi=h\omega+k\tau$ is irrational and in the same
real curve-period field, so $\|2^m\xi\|\gg(2^m)^{-1.1}$ by the
integer Subspace Theorem at infinity on the two forms
$x,\xi x-y$ as in the cutoff note. This proves relative counting
and equidistribution in each full block. The discarded blocks and
the entire exceptional set of the five-adic argument together
cost $O(L^{3/4})=o(L/2^{m+2r-2})$, proving the sample claims.

## A quadratic test for an arbitrary two-digit tail

Suppose the two digits are $a,a+h$ with $1\le h\le9$. Use
$H(n)=K10^{-\{n\omega\}}\cos(2\pi(n\tau+\psi))$ with $K<10.6$
and $10^{m_n}(\pi-y_n)=H(n)+O(1/n)$ from the cutoff notes.
Set $\alpha_0=2\pi/100$, $x=\cos(\pi h/10)$ and
$$
 b=11(a+h/2)+(a+h/2)/9-1/2,\qquad
 w=h/2+(1+h/9)/2.
$$
Modulo 100, $A_n-b$ is within $w+|H(n)|+o(1)$ of either $5h$ or
$-5h$. Indeed the tens digit contributes the two centers, the units
digit costs $h/2$, the fractional part of $10^{m_n}\pi$ ranges in
$[a/9,(a+h)/9]$, and the final floor error has width one.

Write $X_n=\cos(\alpha_0(A_n-b))$. Lipschitz continuity gives
$$
 2\mathbb E(X_n-x)^2\le
 D_h+o(1),\qquad
 D_h=2\alpha_0^2\left(w^2+2w\,\frac{2(10.6)0.9}{\pi\log10}
                 +\frac{(10.6)^2\,0.99}{4\log10}\right),
$$
using just the first absolute and second moments of the rotation
signal. The identity
$4xX_n-(2X_n^2-1)=1+2x^2-2(X_n-x)^2$ gives
$$
 1+2x^2-D_h-o(1)
 \le 4|x|\,|S_1|+|S_2|
 \le \sqrt{(1+8x^2)(2|S_1|^2+|S_2|^2)} .
$$
For clarity, the following outward bounds suffice. For
$h=1,\ldots,9$, upper bounds on $D_h$ are respectively
$$
 .1482,\ .1830,\ .2227,\ .2673,\ .3168,\ .3711,\ .4303,\ .4944,\ .5633 .
$$
Use $3.1415926<\pi<3.1415927$, $2.3025850<\log10$, and for
$h=1,\ldots,5$ use $|x|=.951057,.809017,.587785,.309017,0$
to within $10^{-6}$, reflecting for the rest. Substitution gives
$(1+2x^2-D_h)^2/(1+8x^2)>0.38$ and
$(1+2x^2-D_h)/(1+4|x|)>0.366$ throughout, proving (2).
The stronger three-pair test needs only torus equidistribution and
the same support and amplitude bounds as the original proof.
