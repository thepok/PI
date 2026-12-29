# Deleting a sparse set of terms from the unweighted series for pi

**Label — proof sketch.** Keep the actual coefficients of
[weighted arctangents](20261229-weighted-arctangents.md), with
**no weights**,
$$
 c_j=\frac{(-1)^j}{2j+1}(2^{-2j-1}+3^{-2j-1}),\qquad
                   4\sum_{j\ge0} c_j=\pi.
$$
Choose a set $S$ of permissible nonnegative integer indices. For $A\subseteq S$ put
$$
                   x_A=\pi-4\sum_{j\in A}c_j.
$$
Thus the operation is simply omitting terms. In particular
$x_\varnothing=\pi$. The estimates do not exclude this case from
the possible exceptions.

1. For integer $r_0\ge0$, $S=\{2^r:r\ge r_0\}$ and independent fair deletion decisions,
   $x_A$ is almost surely decimal normal. Only $O(\log n)$ of the
   first $n$ terms are even eligible. The first permitted index
   can be arbitrarily late. There is also a computable normal
   choice of omissions from these powers of two.
2. Alternatively take **any** sequence $S=\{j_r\}$ with
   $j_{r+1}>\exp(20j_r)$ and $j_1\ge10$. Then all but countably
   many $A\subseteq S$ give every decimal word, even with
   simultaneous uniform frequencies along a subsequence. For each fixed
   length $l$, at most $O(10^{2l})$ classes modulo finite changes
   can have even one word with upper frequency below $10^{-l}/2$.
   This last bound counts all words at that length together.
   Growth of $j_r$ has no upper restriction. In fact one can
   computably choose a successful deletion set inside any such
   computable $S$.

The signed differences in both proofs cancel the common unmodified
sum. Thus the results hold for every
fixed replacement of the initial $\pi$ by any real, with the
exceptional sets allowed to depend on that real. The computable
selection uses a computable initial real. The results address
stability under actual deletions, with no transfer claim for $\pi$.

## The arithmetic for a pair of finite masks

Let $j$ be the largest differing index. For either $S$, the
difference rational has, after at most $3j$ decimal shifts for
large $j$, reduced denominator
$$
  3^b m,\qquad b=2j+1+v_3(2j+1),\qquad
  (m,30)=1,\qquad \log m=O((\log j)^2).
$$
Indeed $j$ supplies the unique largest ternary exponent since
all smaller permitted indices are at most $j/2$. Powers of
two and five clear in the indicated time, and the remaining
cofactor divides the product of $2i+1$ over permitted $i\le j$.
In particular $T=\operatorname{ord}_m(10)\le m$ (use 1 at $m=1$).
For each fixed $h\ne0$, multiplication by $h$ leaves a ternary
exponent $b'=b-v_3(h)$. Once $j\ge j_*(h)$, we have
$b'>2+v_3(T)$. The complete average of
$e(h10^u(x_A-x_{A'}))$, $e(z)=\exp(2\pi iz)$, over
$T3^b$ consecutive shifts after clearing is zero. On each
class modulo $T$ the cofactor phase is constant, and the
ternary units traverse a multiplicative coset of the residues
$1\bmod 3^{2+v_3(T)}$, a uniform additive mesh with more than
one point. This follows by lifting the exponent.

## Random omissions at powers of two

Let $L$ be the number of decimal starts used. Condition on
all decisions except those for $j=2^r$ between a sufficiently
large fixed $j_*(h)$ and $(\log L)^{4/3}$. Increase $j_*(h)$
to respect $r_0$. The $M$ resulting masks number
$M\asymp_{h,r_0}(\log L)^{4/3}$. For any two of them the
common conditioned terms cancel. The normalized inner products
of their vectors $(e(h10^u x_A))_{0\le u<L}$ are
$$
              O_h(\exp(-c(\log L)^{1/3}))                    \tag{1}
$$
off the diagonal.

If $3^b\le L^{1/2}$ use the complete average and discard
$O(j+T3^b)=L^{1/2+o(1)}$ positions at most.
Otherwise put $Q=3^{b'}$. After clearing, compare the mean
to the mean additionally shifted by $rT$ for $0\le r<R$,
$R=\lfloor L^{1/4}\rfloor$, at cost $O(RT/L)$.
Square by Cauchy in the original shift variable. For distinct
$r,s$ the cofactor cancels, leaving a pure ternary orbit of
denominator
$$
                D=Q/3^{2+v_3(T)+v_3(r-s)}\ge L^{1/4-o(1)} .
$$
Here $\log D\ll(\log L)^{4/3}$. Split into as few consecutive
pieces of length at most $\lfloor\sqrt D\rfloor$ as possible,
balanced to within one. Each length $Y$ has $\log Y\gg\log L$.
Apply [Korobov's estimate as stated by Vandehey, Theorem 2.4](https://arxiv.org/pdf/1606.07911#page=5)
with $p=3$, base ten and endpoint $Y-1$, absorbing the initial
position into the unit numerator. The ratio
$\log D/\log(Y-1)$ is at least two and $O((\log L)^{1/3})$,
hence $o(\log D)$. The normalized bound is
$O(\exp(-c(\log Y)^3/(\log D)^2))$. The diagonal costs
$1/R$, proving (1) after adjusting $c$.

The normalized Gram matrix has operator norm at most
$1+O(M\exp(-c(\log L)^{1/3}))$ by the row sum bound.
Testing against the constant vector gives
$$
 \mathbb E\left|\frac1L\sum_{0\le u<L}e(h10^u x_A)\right|^2
                      \ll_{h,r_0}(\log L)^{-4/3}.
$$
The estimate was uniform in the conditioning. These bounds are
summable on $L=\lfloor(1+1/k)^t\rfloor$ for each fixed positive
integer $k$. Almost surely the means vanish along all these
subsequences and for every fixed frequency, so interpolation
and $k\to\infty$ give normality by Weyl's criterion.

## Arbitrarily sparse opportunities

Fix finitely many masks pairwise inequivalent modulo finite
changes. At stage $r$ sample the first
$L_r=\lfloor j_{r+1}/4\rfloor$ decimal starts. Truncating
the omissions after $j_r$ costs $o(1)$ even after multiplication
by $10^{L_r}$, since $|c_j|\ll 4^{-j}$.
The largest differing index of each pair tends to infinity.
The period above is at most $\exp(3j_r)$ eventually. Thus
every fixed nonzero frequency gives pairwise orthogonal
vectors in the limit, normalized as before.

Write $\Delta=10^{-l}$ and $K$ for the number of selected
inequivalent masks. If each has its own word of upper frequency
below $\Delta/2$, test that arc with a height-one trapezoid
of integral $3\Delta/4$. For example convolve a centered
interval of width $3\Delta/4$ with the uniform probability on
an interval of width $\Delta/4$, then translate to the word.
This vanishes outside the word interior. All translates share
Fourier magnitudes with sum at most $\sqrt3$ by Parseval and
Cauchy. Their average against the corresponding empirical laws
is eventually at most $\Delta/2$.
For each fixed $h\ne0$ the sum of squared empirical Fourier
means over the $K$ masks is at most $1+o(1)$ by the Gram
estimate. Cauchy across masks and absolute Fourier convergence
therefore give
$$
                    \Delta/4\le\sqrt{3/K}.
$$
In particular $K\le48\cdot10^{2l}$. Each equivalence class
is countable, proving the assertion.

In fact, apart from countably many masks, a subsequence of the
$L_r$ gives simultaneous convergence to the uniform law for
**all** words. Otherwise there are integers $H,m\ge1$ such that
for every sufficiently large $r$ the maximum modulus among
the first $H$ positive-frequency Fourier means is at least $1/m$.
This follows by diagonal selection and Weyl's criterion. Among
pairwise inequivalent masks with these same $H,m$, take any
finite number $K$. Sum the Gram bounds over the $H$ frequencies
and let $r$ grow to get $K/m^2\le H$. Take the countable union.

For computable selection, fix a prefix of decisions and a word.
There is a completion hitting the open cylinder, since
uncountably many completions have positive upper frequencies for
all words of this length. An endpoint hit would force eventual
termination, inconsistent with this property.

Search finite extensions
and positions by dovetailing, accepting when rational enclosures
using the $O(4^{-j})$ tail certify a strict hit for all further
completions. This terminates by continuity. Extend the prefix
by at least one decision per stage and enumerate every word.
The first term removed can thus be arbitrarily late, and the
total change from $\pi$ is $O(4^{-j_1})$.

## A computable normal choice using only the powers of two

In the first construction put $J_h=\max(2^{20},2^{r_0},h)$
for positive integer frequencies $h$. For $j\ge J_h$ one has
$\log m\le 10(\log j)^2$ from the product bound, so
$b-v_3(h)>2+v_3(T)$. The preceding second moment proof gives,
for $L=L_{k,t}=\lfloor(1+1/k)^t\rfloor$ and $k,t\ge1$,
$$
 F_{h,k,t}=\frac1L\sum_{u<L}e(h10^u x_A),\qquad
       \mathbb E|F_{h,k,t}|^2\ll (kJ_h)^2 t^{-4/3}
$$
with an absolute constant. Indeed for $t\ge 4k$ we have
$\log L\ge t/(4k)$. If $J_h>(\log L)^{4/3}$ the trivial
estimate suffices. Otherwise $h\le(\log L)^{4/3}$, so the loss
$3^{v_3(h)}$ in the denominator is at most polylogarithmic.
All estimates in (1) are therefore uniform for large $L$, and
there are at least $(\log L)^{4/3}/(2J_h)$ masks. This proves
the bound, increasing the constant for bounded $L$ and using
the trivial bound when $t<4k$.

Consider the nonnegative sum
$$
      Z=\sum_{h,k,t\ge1}\frac{2^{-h-k}}{(kJ_h)^2}|F_{h,k,t}|^2 .
$$
Let $Z_d$ restrict all three indices to $2^{12(d+1)}$ or less.
Then $\mathbb E(Z-Z_d)\ll 2^{-4d}$. After fixing any $d+1$
decisions the conditional tail is at most $2^{d+1}$ times
this bound. The conditional expectation of the **finite** sum
is computable to any accuracy by finite enumeration with the
geometric tail bound on $c_j$. This uses the continuity of the
exponential even when the fractional part crosses zero.

With $d$ decisions fixed, compute both child expectations of
$Z_d$ to within $2^{-d-2}$ and choose the child with smaller
approximation, using a fixed tie rule. The conditional expectation
of $Z$ increases by at most $2^{-d}+O(2^{-3d})$, since the exact
average over the two children for $Z_d$ is its conditional
expectation at the parent. Thus the expectations stay bounded
on the selected path. The procedure does not need the implied
constants. Conditional expectations of any fixed finite partial
sum converge along that path to its value by continuity. Hence
$Z$ is finite there. This implies $F_{h,k,t}\to0$ for fixed
$h,k$ as $t\to\infty$ and proves normality as before. This is
a computability result without a feasible running time bound.

## Robustness across bases, and the finite-deletion barrier

The following extensions use the same coefficient differences and Gram
argument; they are proof sketches, not new results about the empty mask.

**Powers of two.** For any fixed even integer base $B$ with $3\nmid B$,
clear the base factors in $O_B(j)$ shifts. The reduced denominator is
still $3^b m$, with the same $b$ and $\log m=O((\log j)^2)$, now
$(m,3B)=1$. Set $T=\operatorname{lcm}(2,\operatorname{ord}_m(B))$,
using order 1 at $m=1$. The loss in the ternary exponent on taking
differences of shifts $rT$ and $sT$ is
$$
 v_3(B^{(r-s)T}-1)=v_3(B^2-1)+v_3(T)+v_3(r-s)
 \qquad(r>s).
$$
The complete-period cancellation and the denominator bounds in (1)
therefore hold with base-dependent constants. Vandehey's Theorem 2.4
cited above allows any fixed $B$ coprime to the odd prime 3; its
exponent and range requirements are unchanged asymptotically.
Consequently the *same* fair mask is normal in every such $B$ almost
surely, by countable intersection (for example bases 2, 10 and 14).

More generally, with independent omissions of fixed probability
$p\in(0,1)$, testing the normalized Gram matrix against the vector
of mask probabilities gives a second moment of order
$(p^2+(1-p)^2)^k$, where
$k=(4/3)\log_2\log L+O_{B,h,r_0}(1)$ is the number of unconditioned
decisions. Thus the same conclusion holds when
$$
 \frac43\log_2\frac1{p^2+(1-p)^2}>1,
$$
in particular for $p=1/3$. This is an almost-sure assertion, not
a computable selection assertion for these enlarged families.

**Arbitrarily sparse opportunities.** The complete-period argument
alone works in all bases $B\ge2$ with $6\nmid B$, including odd
bases. Take $p=3$ if $3\nmid B$, and $p=2$ otherwise. In the first
case the largest differing index $j$ contributes the unique
largest ternary denominator exponent $2j+1+v_3(2j+1)$; in the
second case it contributes the unique largest binary exponent
$2j-1$ (including the factor 4). After clearing base factors,
write the denominator as $p^b m$, $(m,pB)=1$. In the first case
$m$ divides a power of 2 times the product of the $2i+1$'s
with their factors of 2 and 3 removed. In the second case the
large ternary factor has cleared, leaving only the small cofactor.
In either case $\log(p^b m)\le(2\log 6)j+O((\log j)^2)$.
Moreover for $T=\operatorname{lcm}(2,\operatorname{ord}_m(B))$,
$v_p(T)=O((\log j)^2)$: use the bound by $\varphi(m)$ for the
order, noting that the extra binary power in the first case
contributes no ternary valuation. For $p=2$ use
$v_2(B^T-1)=v_2(B^2-1)+v_2(T)-1\ge2$.
For either prime, on each class modulo $T$ the cofactor phase
is fixed and the surviving $p$-power units traverse a full coset
of $1\bmod p^{v_p(B^T-1)}$. This gives an exactly zero complete
average for each fixed nonzero frequency once $j$ is sufficiently
large, including after the fixed loss $v_p(h)$. A full period
$Tp^b$ is at most $\exp(4j)$ eventually.

Use a single common length
$L_r=\lfloor j_{r+1}/\sqrt{\log j_{r+1}}\rfloor$ instead of
the earlier decimal-only length. For every fixed $B$, the
truncation error multiplied by $B^{L_r}$ tends to zero, and
$L_r/\exp(4j_r)\to\infty$ by the prescribed gap growth.
Thus the pairwise Gram bounds hold simultaneously for any finite
list of base-frequency pairs. A mask with no common uniform
subsequence fails some finite list, at threshold $1/m$, at all
sufficiently large stages. Among $K$ pairwise inequivalent masks
with the same list of $H$ tests and threshold, summing the Gram
bounds gives $K/m^2\le H$. There are only countably many lists
and thresholds and countably many masks per finite-change class.
Hence all but countably many masks have a **common subsequence**
of these $L_r$ giving uniform word frequencies in every base
not divisible by 6. This is subsequence uniformity, not ordinary
normality or absolute normality.

The excluded bases cannot simply be handled by the same period
argument. For example choose the permissible sparse indices of
the form $j=(3^a-1)/2$, with $a$ growing sufficiently rapidly.
Every finite difference of masks then has only 2 and 3 in its
denominator. In any base divisible by 6 it terminates after
$O_B(j_r)$ shifts for the truncation at stage $r$. On the same
$L_r$ above, each mask's mean at every fixed frequency differs
from that of the initial real by $o(1)$ (discard these initial
shifts, then bound the remaining tail uniformly). There is no
pairwise orthogonality from the sparse omissions at these stages.

Finally, every finite deletion is a rational translation, and by
Wall's rational-translation theorem (see
[Theorem 1.3](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/descriptive-complexity-in-cantor-series/19EAD3B2B426D3826A6DA9405DFB7D81))
is normal in a given base if and only if the unmodified number is
normal in that base. Almost-sure infinite-deletion conclusions,
even arbitrarily close to $\pi$, do not settle this exceptional
finite-change class.

Arithmetic control: 504 exact rational cases for last differing
indices 4 and 8, all signed lower-mask combinations, in 14 bases
not divisible by 6. Checked reduced prime exponent, period-step
congruence, its first surviving prime-adic digit and exact prime-power
order when nontrivial. These are indexing and denominator controls,
not a formal verification of the asymptotic argument.

Research funded by Marcel Richter (thepok).
