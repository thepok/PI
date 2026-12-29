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
