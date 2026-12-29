# Cutoff multipliers on full and short progressions

**Label** — `proof sketch`. Use the actual rational approximants
$y_n=-a_n/b_n$, $m_n=\lfloor\omega n\rfloor$,
$\omega=5.87027448\ldots$ and [cutoff score](20261229-cutoff-score.md).
For $N\le n<2N$ put
$$
 X_n=10^{m_n-2}y_n,\quad A_n=\lfloor100X_n\rfloor\bmod100,\quad
 Q=\operatorname{lcm}_{N\le n<2N}\operatorname{den}(X_n).
$$
Here $\operatorname{den}$ is the reduced positive denominator and
$e(x)=\exp(2\pi i x)$. With $j=1,2$ define
$$
 C_j(h)=\frac1N\sum_n e((j+100h)X_n),\qquad
 S_j(t)=\frac1N\sum_n e(j\lfloor100tX_n\rfloor/100).
$$
The $C_j$ occur in an exact finite expansion of the original score.
Indeed Fourier inversion of $e(-j\{100X_n\}/100)$ on the $Q$-grid gives
$$
 S_j(1)=\sum_{h=0}^{Q-1}
  \frac{1-e(-j/100)}{Q(1-e(-(h+j/100)/Q))}\, C_j(h).
$$

For any fixed $\epsilon>0$, any integer $c$, and any positive
integer $d=2^u5^v d_0$ with integers $1\le d_0\le10^{N/8}$ and $u,v\ge0$, let $h=c+dL$
with $L$ uniform modulo $Q$. Then
$$
 \Pr\left(\max_{j=1,2}|C_j(h)|>\epsilon\right)
 +\Pr\left(2|S_1(h)|^2+|S_2(h)|^2>\epsilon\right)
                \le\exp(-c_\epsilon N)                         \tag{1}
$$
eventually, uniformly over these progressions. In particular one may
take the score multipliers congruent to one modulo any power of ten.
The second assertion also holds on restricting to $h$ coprime to $Q$,
if that restriction is nonempty. This corresponds to taking the
conjugates of the roots $e(X_n)$ **before** reading the cells.

This controls the number of large aliases, with an exponential saving
even in restricted residue classes. It provides no cancellation at
$C_j(0)$ or at $S_j(1)$. The Fourier weights concentrate near the
ends of the range, so (1) does not bound the original score.

## Where the exact recurrence enters

Discard $o(N)$ indices so the retained ones satisfy
$$
                 v_2(y_n)\ge1.9N,\qquad v_5(y_n)\ge-0.01N.         \tag{2}
$$
The first bound follows from [binary precision](20261228-salikhov-binary.md).
For the second, $v_5(a_n)\ge-O(\log N)$ by the
[coefficient denominators](20261228-denominator-sieve.md#why-these-are-denominators-for-actual-pi).
We explain why $v_5(b_n)\ge0.005N$ occurs only $o(N)$ times.

Use the three rational columns $a,b,d'$ of
[simultaneous precision](20261228-salikhov-density.md#the-third-solution-and-the-five-adic-estimates).
Every entry has valuation at least $-O(\log N)$ at five. For the third
column this follows directly from its shifted version $d'+\iota a$,
whose pole terms are integral and whose polynomial terms lose at most
$\log_5(4n)$, with $\iota^2=-1$ in $\mathbb Q_5$. The consecutive
three-row determinant has valuation $O(\log N)$ by the exact factorial
formula and Legendre's formula. For every fixed $i>0$ and all
sufficiently large fixed $j$, the rows $n,n+i,n+j$ have determinant
given by multiplying this one by a nonzero rational function of $n$
from the [shifted determinant argument](20261228-salikhov-density.md#from-a-determinant-to-almost-every-index).
This changes the valuation by $O_{i,j}(\log N)$ since each polynomial
has polynomial size and is eventually nonzero. Thus these three rows
cannot all have the displayed large valuation of $b$. If the set had
positive upper density on these windows, counting neighboring pairs
with bounded gaps would give a fixed $i$ and a positive proportion of
starts having both $n,n+i$ in the set on a subsequence. Apply the same
count to the starts, first thinning greedily to have spacing larger
than the threshold for $j$. Two surviving starts with a fixed bounded
gap $j$ on a further subsequence give the forbidden triple.

## A frequency restriction and its consequence

Split $[N,2N)$ into 20 intervals of equal real length and fix the
retained indices $B$ of one. Write $H=\lfloor10^{N/10}\rfloor$.
For integers $|l_n|\le H$ a resonance
$$
                    d\sum_{n\in B}l_nX_n\in\mathbb Z             \tag{3}
$$
forces $\sum_{n\in B}l_n10^{m_n-m_a}=0$, where $a$ is the first
nonzero index. In particular $10^5\mid l_a$ for a nontrivial resonance.

Indeed (3) gives
$U=d_0\sum l_n10^{m_n-m_a}y_n\in\mathbb Z[1/10]$.
If nonzero, (2) gives $|U|\ge 2^{1.9N}5^{-0.01N}>10^{0.56N}$.
But $|U|\le 4Nd_0 H10^{1+\omega N/20}<10^{0.53N}$ eventually.
Thus $U=0$. Replacing $y_n$ by $\pi$ after dividing out $d_0$
costs $O(NH10^{-m_a})=o(1)$ by the signed asymptotic. This proves
the asserted integer relation. Multiplying $d$ by 100 changes nothing.

For clarity, the following consequence handles all the cell boundaries.
In a block $B$ take the phases $hX_n$ or $(j+100h)X_n$ modulo one.
Independently add circle noise of Fejér density
$H^{-1}|\sum_{r=0}^{H-1}e(rx)|^2$ to each phase. All Fourier modes
of magnitude at least $H$ in any coordinate vanish. Among the
remaining modes, averaging $L$ eliminates all except (3), with
$100d$ in the second case. Thus on any translated product of cells
of length $1/100$ the noisy law gives exactly $100^{-|B|}$.
Every nonconstant surviving mode meets an interval Fourier zero at
its first active coordinate. Each noisy marginal is in fact uniform,
since no nonzero one-coordinate resonance survives.

A noise value exceeds $H^{-1/2}$ in circle distance with probability
$O(H^{-1/2})$, by the bound $1/(4H\|x\|^2)$ for its density.
The noisy marginal is within that distance of any of the hundred
cut points with probability $O(100H^{-1/2})$. By the union bound,
the true cell word therefore differs in total variation from
independent uniform symbols by $O(NH^{-1/2})$. This gives the
second assertion of (1) by bounded independent sums in each block,
since the discarded fraction tends to zero. For $C_j$ one can
directly use that the mean of
$\prod_{n\in B}(1+t\Re(\zeta e((j+100h)X_n)))$ equals one for
$0<t<1/2$ and $\zeta\in\{1,-1,i,-i\}$. This follows from (3)
with frequencies $0,\pm1$. On a block with the corresponding real
mean above $\eta>0$ the product exceeds
$\exp((t\eta-t^2)|B|)$ by $\log(1+x)\ge x-x^2$ for $|x|\le1/2$.
Take $t$ small, then sum over the finitely many blocks and directions.

Finally $\log Q=O(N^2)$ by the same coefficient heights. If an
admissible progression contains any units, their fraction is at
least $\prod_{p\mid Q}(1-1/p)\ge(1+\log_2 Q)^{-1}$ by ordering
the prime factors. Conditioning thus preserves the exponential saving.

## A local bound including windows next to the original multiplier

Here we use the external Schanuel and curve-period Subspace Theorem
inputs in [rotation packing](20261229-single-cutoff-entropy.md#rotation-packing).
Let the integer $H\to\infty$ with $H\le N^{1/4}$. For **any** integer $c$
and $1\le d\le H$, each of the following tests fails for at most
$H^{1/3+o(1)}$ integers $0\le l<H$, uniformly in $c,d$, for
each fixed $\epsilon>0$. Put $h=c+dl$.

* Both $|C_j(h)|$ are at most $\epsilon$.
* In the histogram of $\lfloor100 h X_n\rfloor\bmod100$, every
  entry differs in proportion from $1/100$ by at most $\epsilon$.
  In particular one can also use any fixed positive threshold
  on the quadratic score, by decreasing $\epsilon$.

These intervals may start at one or pass through zero. The result
still allows a persistent exception at either specified multiplier.
It controls short portions of the frequency sum using the signed
asymptotic, while (1) uses the arithmetic columns over a full period.

### A list bound under dilation

Let $1\le D\le C H$ be an integer with $C$ fixed, and divide
the circle into $H$ equal cells. For any fixed $\delta>0$, any
list of at most $H^{2/3-\delta}$ cells contains $D X_n\bmod1$
for only $o(N)$ indices. We give details to account for the
growing dilation in the [three-observation argument](20261229-single-cutoff-entropy.md#three-observations-determine-the-rotation-to-high-precision).

Write $Z_n=c_*10^{-\{n\omega\}}e(n\tau)$ with the nonzero amplitude
of that argument and $\lambda=\alpha/\Lambda$. At a fixed shift $j$,
$$
 D X_{n+j}\equiv10^{\Delta_j}\left(U_n-\frac{D}{100}\Re(Z_n\lambda^j)\right)
                +O(D/N)\pmod1,\qquad
 U_n=\{D10^{m_n-2}\pi\},\quad \Delta_j=m_{n+j}-m_n .
$$
Here $D/N=o(1/H)$. For any fixed $0<i<j$ and three prescribed
cells at $0,i,j$, fixing either choice of each increment leaves
$O_{i,j}(D^2)$ possible integer lifts of these three equations.
To see this, cover the bounded annulus of $Z_n$ by $O(D^2)$
squares of side $1/D$. Within each square each expression on
the right varies by $O_j(1)$ as $U_n\in[0,1)$, giving boundedly
many lifts. For each triple of lifts, invert the fixed matrix on
$1,\lambda,\bar\lambda$ at $0,i,j$, nonsingular by the cited
argument. This puts $Z_n$ in a disk of radius $O_{i,j}(1/(D H))$.

Every such disk has probability $(DH)^{-2+o(1)}$ or less by the
[rotation packing estimate](20261229-single-cutoff-entropy.md#rotation-packing).
Here $(DH)^2=O(N)$, so even for one incomplete block the same
estimate holds, using the separation at scale $(DH)^2$.
Thus the three-cell probability is at most $H^{-2+o(1)}$.
For any fixed $T$, a union bound over the triples of offsets in
$[0,T)$ and the list gives $o(1)$ probability of at least three
hits there. Translating the sampled interval by a bounded amount
costs $O_T(1/N)$. The limiting upper proportion is at most $2/T$
for every $T$, proving the list bound.

### From cell lists to harmonics

Let $x_n=D X_n\bmod1$, and take any weights $|w_n|\le1$
fixed across $l$ (they may depend on $N,H,D,c$).
Discard the indices in the $\lfloor H^{2/3-\delta}\rfloor$
heaviest cells, at $o(1)$ normalized cost. Every remaining cell
has mass $O(H^{-2/3+\delta})$, normalized by the original $N$.
For the remaining sum the mean over $0\le l<H$ of
$$
          \left|N^{-1}\sum_n w_n e(l x_n)\right|^2
$$
is $O(H^{-2/3+\delta}\log(2H))$. Indeed expand, bound the
normalized geometric sum for each pair by
$\min(1,(2H\|x_n-x_m\|)^{-1})$, and sum by cell distance.
Markov's inequality at any fixed positive threshold, then
arbitrarily small $\delta$, gives the claimed exception count.

For the first test use $D=100d$ and $w_n=e((j+100c)X_n)$.
For the second apply the same bound at $D=qd$ with
$w_n=e(qc X_n)$ for a fixed finite set of positive harmonics $q$.
Smallness at sufficiently many such harmonics implies the stated
cell bounds. For example, enclose each indicator between continuous
piecewise linear functions with integrals within $\epsilon/4$ of
$1/100$, approximate these uniformly to $\epsilon/8$ by trigonometric
polynomials, then take the harmonic threshold sufficiently small
for this finite list. This includes exact endpoint ties.

### When the number of exceptions is subpolynomial

If the word entropy of $\pi$ is zero, the bound is $H^{o(1)}$ for
all the short progressions above. Indeed a prefix of
$\lceil\log_{10}(DH)\rceil+2$ true decimal digits starting just after
position $m_n-2$ determines $U_n$ to within $O(1/H)$ on the circle.
There are $H^{o(1)}$ possible prefixes. For a prescribed cell of
$D X_n$, each prefix thus confines $\Re Z_n$ to $O(D)$ intervals of
length $O(1/(DH))$. Rotation packing gives each interval mass
$(DH)^{-1+o(1)}$ by covering the annulus with $O(DH)$ disks per
interval. The cell mass is at most $H^{-1+o(1)}$ and the mean-square
argument applies directly.

Without any entropy hypothesis the same improved bound holds for
fixed $d$ and $H=10^k\le N^{1/4}$, outside $o(\log\log N)$ choices
among $k=1,2,4,8,\ldots$. By [most widths](20261229-single-cutoff-entropy.md#most-widths-have-full-entropy)
the $H$-cell entropy of $100X_n$ is $(1-o(1))\log H$ there.
The cell of $D X_n$ leaves only $O_D(1)$ possibilities for the
cell of $100 X_n$, so for fixed $D$ it has the same entropy bound.
A list of size $H^{1-\delta}$ then has mass $o(1)$ for any fixed
$\delta>0$. Indeed a mass $p$ would give entropy at most
$\log 2+(1-p\delta)\log H$ by conditioning on list membership.
Discard the heaviest such list as before. These assertions about
the exceptional set of multipliers still leave the original score open.

## Limitation of the signed asymptotic alone

Take the square-marker control $x=3+\sum_{i\ge2}10^{-i^2}$ and round
$x-10^{-m_n}H(n)$ to $m_n+\lceil2\log_{10}n\rceil$ decimal places,
where $H(n)$ here is the signed leading error in
[grid words](20261228-grid-words.md#the-exact-input-and-its-limitation).
The same signed asymptotic holds. Almost all its cutoff readings are
within 12 of zero modulo 100, since $|H(n)|<10.6$ and fixed zero
words have frequency one there. In particular its first harmonic
has real part above $0.7$ eventually. A common denominator for the scaled $X_n$ is a
power of ten of size $O(N^2)$, so choosing the progression equal
to one modulo that denominator defeats (1). The actual arithmetic
used in (2) precludes this example.

## A three-pair control that passes the alias test

**Label** — proof sketch. Use the actual $y_n,m_n$ and the alias
estimate (1) above. There is a computable irrational $x$ with recurrent
pairs exactly $00,01,10$ and a sequence of positive rationals $z_n$
of reduced height below $10^{4.1n}$ satisfying, eventually,
$$
 10^{m_n}(x-z_n)=10^{m_n}(\pi-y_n)+O(10^{-0.12n}).
$$
On a density-one set we even have
$$
 v_p(z_n/y_n-1)\ge\lfloor n/12\rfloor\qquad (p=2,5),
$$
including agreement of both valuations. With $z_n$ replacing $y_n$
and the common denominator recomputed, (1) holds in full, yet the
original quadratic score stays above $0.63$. The construction uses
freedom in the denominators and imposes no Salikhov recurrence.

### Choosing the avoiding real

Use the fair independent digits on
$E=\{3+\sum_{j\ge1}\epsilon_j100^{-j}:\epsilon_j\in\{0,1\}\}$
with law $\mu$ and $\delta=\log_{100}2>0.15$.
For every $n\ge100$ set $D=10^{4n}$ and $T=10^{\lfloor2.6n\rfloor}$.
For every $s=2^e5^f$ with integers $|e-2n|,|f|\le n/200$, remove
the open intervals
$$
      |x-sp/q|<2s/(qD)+10^{-\lfloor5.8n\rfloor},
      \qquad 1\le q\le T,\quad p/q\text{ reduced}.
$$
Here $10^{0.597n}<s<10^{0.608n}$. For dyadic $R\le q<2R$
the centers are separated by at least $r=s/(4R^2)$ and the radii
are at most $\rho=2s/(RD)+10^{-\lfloor5.8n\rfloor}$. Thus
$$
 \rho/r\le8\cdot10^{-1.4n}+40\cdot10^{-1.197n},\qquad
                  2\max(\rho,\rho/r)<10^{-n}.
$$
Cover $E$ by its level-$k$ cylinders with $k\ge0$ least such that
$100^{-k}\le r$. Each has diameter at most $r/99$, so meets at
most one interval of this group. There are at most
$2\max(1,r^{-\delta})$ cylinders. Any interval of length $l\le1$
has mass at most $4l^\delta$, by taking the level with
$100^{-j-1}<l\le100^{-j}$ where at most two cylinders meet it.
Thus each group costs at most $8\cdot10^{-0.15n}$ in measure.
There are at most $9n$ dyadic groups per $s$ and at most $n^2$
choices of $s$. The sum of $72n^3 10^{-0.15n}$ from 100 on is
below $10^{-6}$ by a geometric comparison.

For a deterministic choice, successively minimize the sum of
conditional group probabilities over the two next digits, comparing
them to absolute precision $2^{-j-4}$ at step $j\ge1$ and breaking
ties towards zero. Use fixed rational approximations within that
tolerance. These are computable by the preceding tail bound times
$2^j$ and cylinder approximation of finite unions with rational
endpoints, since the measure has no atoms. At each step the sum
rises by at most $2^{-j-3}$ over the parent, so remains below one.
The point avoids all the open intervals, since membership would
eventually trap a whole cylinder. A rational $x$ would have
$x/4^n$ of denominator at most $4^n\operatorname{den}(x)<T$ for
large $n$, impossible. Irrationality forces both choices of
$\epsilon_j$ infinitely often, giving the asserted pairs.

### Farey interpolation with both units prescribed

Take $e=v_2(y_n), f=v_5(y_n)$ whenever admissible above, and
$e=2n,f=0$ otherwise. Set $s=2^e5^f$. The former case has density one by binary
precision and the five-adic estimates (the determinant argument
above works for either column at threshold $0.004N$).
Bracket a rational within $10^{-7n}$ of $(x-\pi+y_n)/s$ by
consecutive fractions $p_i/q_i$ of
Farey order $D$ in $[0,1]$, allowing equality at either endpoint.
Both denominators exceed $T$ for all
large $n$. Otherwise the other exceeds $D/2$ since $q_1+q_2>D$,
and the gap $1/(q_1q_2)$ together with $|\pi-y_n|+s10^{-7n}<10^{-5.8n}$
contradicts the exclusions. This also excludes equality with any
fraction of denominator at most $T$.

Put $J=10^{\lfloor n/12\rfloor}$ and let $u$ be the residue of
$y_n/s$ modulo $J$ in the admissible case, and one otherwise.
The Farey determinant is a unit $\pm1$, so choose $1\le k_i\le J$
with
$$
 (P,Q')=k_1(p_1,q_1)+k_2(p_2,q_2)\equiv(u,1)\pmod J,\qquad
 z_n=sP/Q'.
$$
Both $P,Q'$ are units at two and five, giving the stated local
precision. The error after rescaling is at most
$2s/(DT)+s10^{-7n}=O(10^{-5.992n})$ since one denominator exceeds $D/2$.
Use $\omega<5.871$. As $z_n<4$ eventually, its reduced height is
at most $8JD5^{n/200}<10^{4.1n}$. Finitely many initial terms
can be set to one.

For large $N$ and $N\le n<2N$ we have $v_2(z_n)\ge1.9N$ and
$v_5(z_n)\ge-0.01N$. Thus the resonance proof and all conclusions
of (1) apply with $x$ as the common real, including the unit
restriction by the height bound. In contrast,
$|10^{m_n}(x-z_n)|<10.6$ eventually by the cutoff amplitude bound.
The integer part of $10^{m_n}x$ modulo 100 is $0,1$ or $10$ and
the fractional part is at most $1/9$. Hence the two cutoff digits
of $z_n$ lie in $[-11,20]$ modulo 100. Projection at the midpoint
gives $2|S_1(1)|^2\ge2\cos^2(31\pi/100)>0.63$.
