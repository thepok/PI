# Every short word in one window for most geometric multiples

**Label** — `proof sketch`. Fix multiplicatively independent integers
$a,b\ge2$ and a constant $C>0$. Choose fixed parameters
$$
 c\ge0,\qquad \nu>0,\qquad 2c+\nu<\tfrac12,\qquad
 0<\rho<\frac{1/2-2c-\nu}{1-2c-\nu}.                         \tag{1}
$$
Use natural logarithms and index the fractional digits in base $a$
from zero. A window consists of $L$ consecutive starting positions.
Occurrences may overlap and may end beyond the window.

## Finite windows for $\pi$

Fix $0<\beta<1$. Let $N,m,H$ be positive integers and $A$ a
nonnegative integer with
$$
 \log m+A+H\le N^\beta,\qquad h=\min(H,\log N)\longrightarrow\infty .
$$
There is a common integer length $L\asymp\log h$ such that all but
$O(H/(\log h)^\nu)$ exponents $A\le j<A+H$ have the following
property. The expansion of $m b^j\pi$ has $\gg_\beta\log N$ pairwise
disjoint windows of length $L$ inside
$$
 I=[\lceil N^{(1+\beta)/2}\rceil,N).
$$
In **each** window, simultaneously for every integer $k\ge1$ with
$a^k\le C(\log h)^c$, every word of length $k$ occurs at least
$\rho L/a^k$ times. The windows may depend on $j$.

Under [Anderson's Theorem 4](20261227-common-multiplier.md#external-input-and-scope)
the number of disjoint windows can be increased to
$\gg_\beta G(N)$, where $G(N)=(\log N)^{3/2}/\log\log N$.
Implied constants throughout may depend on $a,b,C$ and (1).
For $a=10$ this includes every integer $b\ge2$ other than a power
of ten. For any fixed finite list of words take $c=0$ and $C$
large enough. By choosing $\nu$ small, the guaranteed fraction
$\rho$ of the uniform count can be arbitrarily close to one half.

## Infinite windows for irrational inputs

Let $x$ be any irrational number and set $h=H\to\infty$. Uniformly
in $x$ and $A\ge0$, all but $O(H/(\log H)^\nu)$ exponents
$A\le j<A+H$ have infinitely many pairwise disjoint windows in
$b^j x$ satisfying the same simultaneous word counts, with a common
length $L\asymp\log H$.

In particular, for each fixed $k$ the set $E_k$ of nonnegative
exponents $j$ for which some length-$k$ word fails to recur in
$b^j x$ has zero upper Banach density. In symbols,
$$
 \limsup_{H\to\infty}\ \sup_{A\in\mathbb Z_{\ge0}}
             \frac{|E_k\cap[A,A+H)|}{H}=0 .
$$

The [mixed powers estimate](20261227-mixed-powers.md) finds hits
for every short arc while allowing the exponent to vary with the
arc. Here a single exponent and window serve all the words.
The [geometric multiplier bound](20261228-geometric-multipliers.md)
gives a smaller exceptional set for the narrower question of
at most three recurrent decimal pairs, even allowing rational translates.

The exceptional sets can depend on the word length. For example,
take $a=10$, $b=3$ and $x=\sum_{n\ge1}10^{-n^2}$. In each fixed
positive integer multiple of $x$, the shifted copies of the
multiplier's decimal digits are eventually separated by arbitrarily
long zero runs. Thus the lengths of runs of nonzero digits are
bounded for that multiple. No $3^j x$ is disjunctive, even though
allowing $j$ to vary gives infinitely many good windows for
arbitrarily large word lengths. The result gives no prescribed
word for $\pi$ itself.

### Stronger arithmetic separator for the original row

Conditional on the [integer Subspace Theorem input used for sparse
decimals](20261227-sparse-subspace.md), there is a **single** irrational
$x$ for which every nonconstant rational affine image $y=ux+v$
($u,v\in\mathbb Q$, $u\ne0$) fails decimal disjunctivity, even though
the geometric-multiplier window conclusion holds and the full
integer Subspace Theorem holds over $\mathbb Q(\pi,x)[i]$.
Indeed take the prescribed allowed sites to be the positive squares;
their longest gap through $N$ is $O(\sqrt N)=o(N)$. The sparse
construction supplies $x=3+\sum_j 10^{-p_j}$ with occupied positions
among those squares (with an immaterial indexing shift), infinitely
many occupied positions, and $p_{j+1}-p_j\to\infty$.
In particular $\mu(x)=2$ by the two-row archimedean specialization
with forms $X_1,xX_1-X_2$ and Dirichlet approximation.
The coefficient field is identical for every such $y$, so the same
Subspace Theorem and irrationality exponent hold there as well.

For $u>0$ write $y=(Mx+C)/Q$ with integers $M,Q\ge1$ and $C$.
Set $\ell=1+\lfloor\log_{10} M\rfloor$. Beyond a finite prefix,
the decimal digits of $Mx+C$ consist of disjoint copies of the
$\ell$ digits of $M$ separated by zero gaps tending to infinity:
split off an initial terminating prefix so all subsequent
$p_j$ are more than $\ell$ apart. The summands then have disjoint
decimal supports with no carry between copies. For a fixed $k$,
every sufficiently late length-$k$ input word intersects at most
one copy and is determined by the relative offset or is all
zero, giving at most $k+\ell$ possibilities. Long division by $Q$
determines the corresponding output word from the input word
and its entering remainder in $\{0,\ldots,Q-1\}$. Thus the number
of **recurrent** length-$k$ words of $y$ satisfies
$$
                      R_y(k)\le Q(k+\ell).
$$
For $u<0$, apply the positive case to $-y$ and complement digits
(the expansion is irrational). A disjunctive stream must have
every finite word recurrent, so the bound excludes disjunctivity
of every fixed rational affine image. On the other hand, the
infinite-window assertion above applies to each of those images,
as it does to any irrational. This strengthens the square-site
control without assuming any unproved estimate about actual
$\pi$. It does not show that the stronger Anderson packet count
extends to this $x$; the missing input for the original row is
still arithmetic information beyond the shared hypotheses.

Research funded by Marcel Richter (thepok).

## Finite statement

Write $\alpha=\log_a b$. Let $z$ be real and take two nonnegative
integer starts $n_1,n_2$ with
$$
 0<\Delta=\{a^{n_1}z\}-\{a^{n_2}z\}\le b^{-H}.
$$
Set $D=\log_a(1/\Delta)$, $r_s=\lfloor D-s\alpha\rfloor$ for
$0\le s<H$ and $L=\lfloor(\log_a H)/3\rfloor$. There is a common
integer $0\le r\ll H$ with the following property. Put
$p_{s,e}=n_e+r_s+r$. For a prescribed $C_1 L^{-c}\le R\le1/2$,
$C_1>0$ fixed, all but $O(H/(\log H)^\nu)$ indices $s$ have
one of the two windows
$$
                   p_{s,e}+[0,L),\qquad e=1,2                  \tag{2}
$$
giving at least $\rho R L$ visits of $\{a^n b^s z\}$ to **every**
circle arc of length $R$. Take $R=a^{-k}$ at the largest requested
length and add counts for extensions to get all the shorter words.

The proof combines the normalized differences and Fourier sampling
ideas of [Bourgain, Lindenstrauss, Michel and Venkatesh, §§3–4](https://www.math.ias.edu/~akshay/research/blmv.pdf#page=7)
with a repeated pattern of low counts. We retain the entropy at
both ends of a difference and average over starting digits. Two
scales of the rotation allow shared prime factors between the bases.
No quantitative logarithmic form estimate is required.

## Normalizing the differences

The differences in (2) before the extra shift $r$ are, modulo one,
$d_s=a^{-\{D-s\alpha\}}$. We choose $r$ so that every circle arc
of length $w$ contains $O(Hw+\sqrt H)$ of the $\{a^r d_s\}$,
counting multiplicities.

Take a reduced Dirichlet approximation $p/q$ with
$q\le H$ and $0<\eta=|q\alpha-p|\le1/H$. Always
$\log_a(1/\eta)\ll q$ by $|b^q-a^p|\ge1$.
If $q\ge\sqrt H$, take $r=0$. On each block of $q$ successive
indices the angles are within $1/q$ of a translated $q$-grid,
and $v\mapsto a^{-v}$ on $[0,1]$ is bi-Lipschitz. Splitting at wrap
points gives the claimed bound, including a partial block.
Otherwise choose
$a^r\asymp q/(H\eta)\ge1$. In each residue class modulo $q$ the
angles advance by signed steps of size $\eta$ over length at most
$1/q$, with at most one wrap. After applying $a^{r-v}$ each piece
has bounded span and separation $\gg q/H$. Reduction modulo one
therefore gives $O(1+Hw/q)$ points per class.

## Repeating a pattern of low counts

Suppose at least $HL^{-\nu}$ indices fail (2) for length $R$.
Set $M=\lfloor L/(\log L)^2\rfloor$. Call an index bad if for
**each** endpoint there is some arc of length $R$ with fewer
than $\rho RL$ visits. Record for each endpoint a subarc of
length $(1-\epsilon)R$ from a fixed grid of $O_\epsilon(1/R)$
choices inside such an arc, for small fixed $\epsilon>0$. Use a
blank for all other indices.

Averaging over starting indices in $[0,H-M]$, at least
$HL^{-\nu}/4$ length-$M$ patterns have $\ge ML^{-\nu}/2$
nonblank places, counting repetitions. Indeed each bad index
except for at most $2M$ boundary indices contributes $M$.
Some common pattern occurs at starts $s$ in a set $J$ with
$$
              \log_a |J|\ge\log_a H-o(L)
$$
since $M\log L=o(L)$. Write $T\subset[0,M)$ for the nonblank
places and $I_{e,t}$ for their recorded arcs. For **every** $s\in J$,
$t\in T$ and $e$, the visits for $s+t$ at endpoint $e$ to $I_{e,t}$
number less than $\rho RL$.

Choose $s$ uniformly from $J$ and put $Y_e=\{a^{p_{s,e}} b^s z\}$.
Use base-$a$ Shannon entropy, and write $H_e$ for the entropy of
the first $L$ digits of $Y_e$. Any pair of digit cells places
their difference in an arc of length $2a^{-L}$. By normalization
the probability of a given pair is $O(Ha^{-L}/|J|)$.
The joint entropy is at least the negative logarithm of the largest
atom. Hence
$$
                            H_1+H_2\ge L-o(L).                  \tag{3}
$$

## Sampling two digit blocks

Take a **new** reduced Dirichlet approximation with $q\le M$,
$0<\eta=|q\alpha-p|\le1/M$. Set
$$
 B=M/q,\quad U=\lfloor\log_a B\rfloor,\quad
 V=\lceil\log_a(1/(q\eta))\rceil,\quad W=\lfloor\log_a q\rfloor,
 \quad \ell=\lfloor\log_a(R/\eta)\rfloor .
$$
Here $V\ge U$, $0\le\ell\ll M$ and $V+W\ll M$, by the same
integer separation as before. Consider locations in $[0,1)$ grouped
into classes with separation $\gg1/B$ between classes and diameter
$\le q\eta$ and separation $\gg\eta$ inside each class. All grid partitions use
half-open cells and terminating expansions at ambiguous points.

Write $e(x)=\exp(2\pi i x)$ and $\lambda_t=a^{\ell+\{t\alpha\}}$.
For any weights $w_y$ on such locations and $1\le m\le C_0/R$,
with fixed $C_0$, we have
$$
 \sum_{t=0}^{M-1}\left|\sum_y w_y e(m\lambda_t y)\right|^2
       \ll_{C_0} (mR)^{-2} M\sum_y |w_y|^2 .                    \tag{4}
$$

Here is the elementary sampling fact used twice. Let $P(\xi)$ be
an exponential sum on locations in $[0,1]$. For samples in
$c+[-A D,A D]$ separated by $\gg\theta$, $0<\theta\ll1$, $D\ge1$,
$$
 \sum_{\xi}|P(\xi)|^2\ll_A
 \theta^{-1} D\int_{\mathbb R}\psi(z)
 (|P(c+Dz)|^2+|P'(c+Dz)|^2)\,dz.
$$
Use the unit-interval bound of the supremum squared by a constant
times the integral of $|P|^2+|P'|^2$, from the fundamental theorem
of calculus, and $O(1/\theta)$ samples per unit interval.
Take $\psi(z)=(\sin(\pi\sigma z)/(\pi\sigma z))^2$
with $\sigma$ sufficiently small. It is bounded below on
$[-A-2,A+2]$ and its Fourier transform vanishes outside
$[-\sigma,\sigma]$ by convolution. Hence terms between locations
of distance $>\sigma/D$ in the integral vanish. In particular
for locations separated by $\gg1/D$ the bound is
$O_A(\theta^{-1}D)$ times the sum of squared coefficients.

For (4) put $\theta=mR$. Each angle $\{t\alpha\}$ equals
$l/q+t(\alpha-p/q)$ for some integer $-q\le l\le2q$.
Group samples by $l$, with centers $c_l=m a^{\ell+l/q}$.
In each group $t$ is fixed modulo $q$, so the samples are separated
by $\gg\theta$ and within $O(\theta B)$ of the center.
Use the sampling fact with $D=B$, choosing $\sigma$ small enough
to remove all cross terms between different classes $F_v$.
For each fixed $v,z$, the remaining sums at $c_l+Bz$ and their
derivatives have coefficients of modulus $O(|w_y|)$. Subtract the
left endpoint of the class from the locations and divide them by
$q\eta$, absorbing the $Bz$ phases into coefficients. These locations
are in $[0,1]$ with separation $\gg1/q$. Frequencies $q\eta c_l$
are separated by $\gg\theta$ and of size $O(\theta q)$.
The last case of the sampling fact with $D=q$ bounds the sum over
$l$ by $O(\theta^{-1}q\sum_{y\in F_v}|w_y|^2)$. Integration and summation over $v$
give (4).

## From entropy to hit counts

Choose $2c+\nu<\gamma<1/2$ close enough to $2c+\nu$ so
$(1/2-\gamma)/(1-\gamma)>\rho$. Let $i$ range over the integers
in $[C_2M,L-C_2M)$, with $C_2$ a sufficiently large constant.
For either $Y_e$ fix its first $i$ digits and consider the conditional
law of $y=\{a^iY_e\}$. In $y$ look at two digit blocks
$$
                         (0,U],\qquad (V,V+W]
$$
using one-based digit numbers within this display. Call their
values $v,w$, with intervening digits $g$. Disintegrate this law
as follows.

* Independently for each possible $v$ of positive probability
  choose a value $g_v$ according to the conditional law of $g$
  given $v$. With this table fixed, draw $v$ from its original law
  and continue conditionally on $v,g_v$. Averaging over tables
  restores the original distribution.
* For a fixed table write $p_{v,w}$ for the probabilities of
  $(v,w)$. The expected entropy of this array over the table is
  exactly the entropy of $v$ plus the conditional entropy of $w$
  given $v,g$, throughout at the fixed initial prefix.
* Let $P$ denote the mass of light cells $p_{v,w}\le M^{-\gamma}$.
  There are at most $M^\gamma$ heavy cells and at most
  $a^{U+W}\le M$ cells in total. The entropy of the array is at most
  $$
           \log_a 2+(\gamma+(1-\gamma)P)\log_a M .              \tag{5}
  $$

On the light part, choose one representative $y$ per nonempty
cell according to the conditional law there and give it weight
$p_{v,w}$. Split these cells by the parities of $v$ and $w$ into
four sets. In each, different $v$ classes are separated by at least
$a^{-U}\ge1/B$. Within a class the gap digits agree, so the diameter
is at most $a^{-V}\le q\eta$ and the separation at least
$a^{-V-W}\ge\eta/a$. Thus (4) applies and the sum of the squared
weights is at most $M^{-\gamma}$. By averaging representatives and
Cauchy–Schwarz, for the light subprobability $\mu$,
$$
 \frac1{|T|}\sum_{t\in T}\left|\int e(m\lambda_t y)\,d\mu(y)\right|
       \ll_{C_0} (mR)^{-1}\sqrt{M^{1-\gamma}/|T|}.               \tag{6}
$$

For any arcs $J_t$ of length $(1-\epsilon)R$ this gives
$$
 \frac1{|T|}\sum_{t\in T}\mu\{y:\lambda_t y\bmod1\in J_t\}
                 \ge (1-3\epsilon)RP-o(R).                      \tag{7}
$$
Here are details on the minorant. Put $\tau=\epsilon R/4$,
$n=\lceil C_\epsilon/R\rceil$, and
$K_n(x)=n^{-1}|\sum_{j=0}^{n-1}e(jx)|^2$.
Convolve the indicator of the arc shortened at both ends by
$\tau$ with
$$
 \left(1-\frac{\sin^2(\pi x)}{\sin^2(\pi\tau)}\right)
                    \frac{K_n(x)^2}{\int K_n^2}.
$$
The result is nonpositive outside the arc and at most one everywhere.
Since $\int K_n=1$, $\int K_n^2\ge n/2$ by squaring the Fourier
coefficients and $\sin^2(\pi x)K_n(x)\le 1/n$, the kernel has
integral at least $1-\epsilon$ for large enough $C_\epsilon$, and
bounded absolute integral. The minorant has mean at least
$(1-3\epsilon)R$, degree at most $2n$ and coefficients $O(R)$.
The error from (6) is
$O_\epsilon(\log(2/R)\sqrt{M^{1-\gamma}/|T|})=o(R)$ since
$|T|\ge ML^{-\nu}/2$ and $\gamma>2c+\nu$.

## Sliding and comparing the counts

Let $P_e$ be the average of $P$ over the table, initial prefix
and the uniform choice of $i$ for endpoint $e$. The mean entropy
on the left of (5) is at least
$$
          (U+W)(H_e/L-o(1)).
$$
Indeed, the chain rule gives the sum of the individual digit
entropies conditioned on all previous digits at the $U+W$ offsets
in the two blocks. For each offset the sum over $i$ misses only
$O(M)$ terms of $H_e$, each at most one. Since
$U+W=\log_a M+O(1)$, (3) and (5) give
$$
                       P_1+P_2\ge\frac{1-2\gamma}{1-\gamma}-o(1).
$$

For each $t\in T$ take $d=i+\ell-\lfloor t\alpha\rfloor\ge0$.
With $u=\lfloor a^iY_e\rfloor$ fixed by the prefix we have
$$
 a^{p_{s,e}+d} b^{s+t} z
       \equiv a^d b^t Y_e=\lambda_t(u+y)\pmod1 .
$$
The offset from $p_{s+t,e}$ is $i+\ell$ or $i+\ell+1$ because
$r_s-r_{s+t}$ is $\lfloor t\alpha\rfloor$ or one more. Thus the
start belongs to the tested window, by the choice of $C_2$, and
different $i$ give distinct starts for fixed $s,t,e$.

Apply (7) with $J_t=I_{e,t}-\lambda_t u$, discard the heavy
contribution using nonnegativity of the actual counts, and average
over tables and prefixes. Summing over $i,e$ gives a lower bound
for the mean of the sum of both counts over $s\in J,t\in T$ of
$$
      RL\left((1-3\epsilon)\frac{1-2\gamma}{1-\gamma}-o(1)\right).
$$
For small enough $\epsilon$ this exceeds $2\rho RL$, a
contradiction. This proves (2).

## Finding the windows

For irrational $x$ take $z=b^A x$. Beyond any prescribed cutoff,
$b^H+1$ consecutive base-$a$ shifts give two starts as required
by pigeonholing and irrationality. If more than the allowed number
of exponents had just finitely many good windows, take a cutoff
beyond all of those. This proves the infinite assertion.

For $\pi$ cover $[A,A+H)$ by $O(H/H_0)$ intervals of the same
integer length $H_0=\min(H,\lfloor c_0\log N\rfloor)$, overlapping
the last two if needed. Choose $c_0>0$ so small that
$b^{H_0}\le N^{1/4}$. Apply (2) with $H_0$ in place of $H$ and
$z=m b^{A_0}\pi$ at the start $A_0$ of each interval. Thus
$L=\lfloor(\log_a H_0)/3\rfloor\asymp\log h$ is common.
We may take $R=a^{-k}$ at the largest requested $k$ whenever
any word is requested, decreasing $C_1$ depending on $a,b,C,c$.

Pack $\gg_\beta\log N$ disjoint intervals $[P,16P)$ inside $I$
by successive multiplication by 16, beginning at its left end.
In each take the first $b^{H_0}+1$ starts and choose two as above.
The integer $Q=m b^{A_0}|a^{n_1}-a^{n_2}|$ has
$\log_a Q=P+o(P)$ uniformly. The [irrationality measure bound
of Zeilberger and Zudilin](https://arxiv.org/abs/1912.06345)
gives $\Delta\ge\|Q\pi\|>Q^{-6.11}$ for large $N$. Thus
$D\le7P$, and (2) fits inside this interval, since the extra
shift and length are $O(H_0)$.

For the conditional strengthening use the [unmarked bands and
their disjoint intervals](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier)
with $X=N^{1-\beta}$ and base $a$. In that notation each interval
has length $24U$ and throughout it
$\|d a^n\pi\|>a^{-6U}$ for all integers $1\le d\le a^K$.
There $K=N^{(1+\beta)/2-o(1)}$ and $U\ge20K$.
Again take the first $b^{H_0}+1$ starts in each interval. Now
$d=m b^{A_0}(a^{|n_1-n_2|}-1)\le a^K$, giving $D<6U$ by using
$n=\min(n_1,n_2)$. This leaves ample room for (2).

In either case, with $B_0$ packed intervals, the total number of
failing exponent and interval pairs is $O(B_0 H/(\log h)^\nu)$.
Only $O(H/(\log h)^\nu)$ exponents can fail on at least half the
intervals. This proves the claimed finite counts.
