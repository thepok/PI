# Exact ranks of masks when the extra words are localized

**Label** — `proof sketch`, using the [interval rank theorem](20261227-interval-rank.md),
the [sparse correction estimate](20261227-joint-occurrences.md#a-separation-estimate-with-sparse-corrections)
and the [mask reconstruction lemma](20261227-occurrence-masks.md#a-quantitative-reconstruction-lemma).
Write $d_n$ for the fractional decimal digits of $\pi$, indexed from zero.

Fix positive integers $k,R,s,t,D$, and constants $C,\epsilon>0$.
There is an $\eta>0$ such that the following holds for all large $N$.
Let $I,J$ be nonempty sets of integers in $[0,CN]$, unions of at most
$s,t$ intervals respectively. Call a length-$k$ word **dispersed** if
it occurs in $\pi$ at $R+1$ starts in $I+J$ at pairwise distances at
least $\eta N$. Let $G$ be the set of these words.

Assume $\max(|I|,|J|)\ge\epsilon N$. The words of $G$ affinely span
$\mathbb R^k$. For **every** $w\in G$ whose removal destroys this span
let $u(n)$ be its actual binary occurrence indicator and set
$$
             v_i=(1,(u(i+j))_{j\in J}),\qquad i\in I.
$$
Then the following conclusions hold.

* If $|I|\ge|J|+\epsilon N$, the $v_i$ span the entire space
  $\mathbb R^{1+|J|}$.
* If $|I|\le D|J|-\epsilon N$, the $v_i^{\otimes D}$ are independent.
  Hence arbitrary real labels on **all** the starts in $I$ can be
  interpolated by a polynomial of degree at most $D$ in the mask.

In particular either there are at least $k+2$ dispersed words, or
all $k+1$ dispersed words individually have these ranks.
More generally both rank conclusions hold for the actual stream of
any member $f$ of a prescribed finite list of rational-valued tables on
the finite word alphabet satisfying the following condition on $G$.
For rational $A\ne0$, a positive integer $B$ and a bounded rational
table $H$ on a fixed finite digit window, require
$$
 B f(d_n,\ldots,d_{n+k-1})=A d_n+10H(n)-H(n+1)
 \tag{1}
$$
whenever the word belongs to $G$. The identity must hold for all
digit strings with that word, and $H(n)$ means evaluation at start
$n$. The threshold and $\eta$ may depend on the list. In particular
the condition holds for a table agreeing on $G$ with a rational
affine filter $c+\sum_{j<k}a_jd_{n+j}$ with $\sum_j10^ja_j\ne0$.
Indeed divide the filter polynomial by $X-10$ and absorb the
constant into $H$.

## Adjacent pairs

Take $k=2$. Either at least four pair labels are dispersed, or the dispersed
labels are exactly $aa,ab,ba$ with $a\ne b$. In the second case the
rank assertions hold separately for each of the three pair indicators,
the absolute jump, the squared jump, both one-sided jump sizes and the
signed jump, all evaluated on the **unmodified** digits. They also
hold for the uncentered product if $a\ne0$. Indeed on the three pairs
these tables are affine in $x,y$. The absolute and squared jump
are nonzero multiples of $x+y-2a$, the one-sided jumps are multiples
of individual indicators, and $xy=a(x+y)-a^2$.

For instance take $I$ to be $N$ consecutive starts and $J$ the first
$\lfloor\lambda N\rfloor$ offsets, $0<\lambda<1$. A failure of full
affine rank for the absolute jump forces four different pair labels,
each occurring at more than $R$ mutually $\eta N$-separated locations.
No fourth pair is asserted unconditionally.

## A shared coefficient in the arithmetic estimate

Use the notation of [the interval estimate (1)](20261227-interval-rank.md#an-estimate-for-a-bounded-number-of-terms)
with $b=10$. Thus $z=\sum_j q_j10^{n_j}\ne0$,
$W=\sum_l B_l10^{-v_l}$, $P_0=\prod_j\max(1,|q_j|)\prod_l\max(1,|B_l|)$,
and $|W|\le |z|10^{o(N)}$. Exponents are nonnegative integers of
size $O(N)$ and coefficients are integers of size $10^{O(N)}$.
Take also a fixed nonzero integer $A$ and
$$
 T=\sum_r c_r10^{-u_r},\qquad
 c_r\in\mathbb Z,\quad |c_r|\le10^{o(N)},\quad
 u_r\in\mathbb Z\cap[0,O(N)] .
$$
All three sums have bounded numbers of terms. For every fixed
$\gamma>0$ along every such sequence we have eventually
$$
             \|z(A\pi+T)+W\|P_0>10^{-\gamma N}. \tag{2}
$$
Crucially $zT$ costs no second product of the $q_j$.

Here are the changes to the [proof of (5)](20261227-joint-occurrences.md#a-separation-estimate-with-sparse-corrections).
Use the same diagonal choice of subsequence and monomial bases with
generators $10^{n_j},10^{-v_l},c_r10^{n_j-u_r}$ and $10^N$.
The rate argument there uses only powers of ten times integers
of size $10^{o(N)}$, allowing either sign of the exponents.
For $p$ nearest to $z(A\pi+T)+W$, take basis columns among
$pU,q_jV,B_lV$ as there, with $U,V$ ranging over the monomial
bases of degrees at most $m,m+1$ respectively. The rows
$$
             U\big(z(A\pi+T)+W-p\big)
$$
need no further columns, since each $q_j Uc_r10^{n_j-u_r}$
is in the span of $q_jV$. The $\pi$-coefficient rows still
represent $zU$ up to $A$, so the pivot estimate (6) is unchanged.
Also $|p|\le |z|10^{o(N)}$. With $h$ the first monomial dimension
and second dimension at most $(1+\delta)h$, failure of (2) gives
the same all-place product bound
$10^{-h\gamma N+o(N)}P_0^{\delta h}$. Taking $\delta$ sufficiently
small gives the identical integer Subspace Theorem contradiction.

Consequently the **entire** interval rank theorem applies also to
any varying bounded integer stream $u_N(n)$ of uniformly bounded
size whose value $\sum_{n\ge0}u_N(n)10^{-n-1}$ equals $A\pi+T$
modulo one. Indeed in the linear proof replace $9$ in the size
bounds by a fixed bound on $|u_N|$ and count signed outputs
in the pigeonhole step. All polynomial collision, division and
gap estimates are unchanged up to fixed factors. The last norm
bound now has left side $\|z(A\pi+T)+W\|$, contradicting (2).
The interpolation proof uses only this linear assertion on the same
stream with other row and column sets, so it transfers in full.

## From short exceptional intervals to actual local observables

If no $\eta$ works, take increasing failing $N$ with $\eta\to0$
and, by a subsequence, a fixed $G$. Each word outside $G$ has its
starts in $I+J$ covered by at most $R$ intervals of length $o(N)$.
Greedily take the first uncovered start and cover to its right.
Thus all exceptions together lie in a bounded number of such
intervals. The set $I+J$ contains an interval of length $\gg N$,
by translating a longest interval from the larger set. Removing
the exceptional intervals leaves a consecutive run of length
$\gg N$ on which all words belong to $G$. The original interval
theorem applied to these starts and offsets $0,\ldots,k-1$ gives
the asserted affine span. If $k=2$ and $|G|=3$, this run is a long
walk on three edges. A strong component must branch internally.
Otherwise the walk crosses at most ten components, one giving a
periodic subrun of length $\gg N$ with period at most ten, contrary
to the interval theorem on offsets zero and the period. A branching
strong component needs at least one more edge than vertices, forcing
two vertices with both crossings and one loop.

Given (1), clear denominators so $B,A,H$ and $Bf$ are integral.
Define an extended integer stream by $Bf$ on $I+J$ and by
$A d_n+10H(n)-H(n+1)$ elsewhere. Its difference from the latter
rule is supported on the exceptional intervals. Each disjoint
piece $[u,v)$ of their union contributes to the decimal value a
term $c10^{-v}$ with $|c|=O(10^{v-u})=10^{o(N)}$. The potential
telescopes to the integer $H(0)$. Hence the extended stream has
value $A\pi+T$ modulo one and the required ranks. Scaling by $B$
does not change them on the original rows.

For an essential word $w$, use the mask reconstruction lemma on
$G\setminus\{w\}$. In its notation the residual on each word is
$R=qd_{n+\ell}-10F(n)+F(n+1)$ with $q\ne0$ and $F$ a bounded
integer function of finitely many digits at start $n$. On $G$
this is $R(w)e_w(n)$. Transfer the shift $\ell$ into the potential
as for affine filters above. The coefficient $R(w)$ cannot vanish,
since the same extension would give a zero stream on $I+J$,
contrary to full linear rank on a long consecutive run of starts
there and the single offset zero. Change signs if needed to get (1).
All potential choices can be fixed in advance for the finitely many
$G,w,f$. This excludes the failing sequence and proves the claim.

## Rank as a function of the number of dispersed words

Take $N$ consecutive rows and the first $r=\lfloor\lambda N\rfloor$
offsets with $0<\lambda<1$. Put $L=N+r-1$ and define
$$
              m=\min(|G|-k,9\cdot10^{k-1}).
$$
For sufficiently small fixed $\eta$ and all large $N$, if
$\lambda<1/(2m-1)$ then the dispersed words whose actual masks
have full affine rank $r+1$ **affinely span** $\mathbb R^k$.
In particular there are at least $k+1$ such words. If $|G|\le k+2$
this works for every $\lambda<1/3$. With no restriction on the
dispersed words it works for $\lambda<1/17$ at $k=1$ and for
$\lambda<1/179$ at $k=2$. At $k=2$ throughout the stated
range $\lambda<1/(2m-1)$ one can require
both two distinct followers of a common digit and two distinct
predecessors of a common digit among the passing pairs.

To see this, again suppose there is a failing sequence with
$\eta\to0$, fixing $G$ and the passing words by subsequences.
Extend a maximal affinely independent subset of the passing words
to $k$ affinely independent members of $G$. Their hyperplane
contains every passing word. Use the first and last nonzero
coefficients of its equation to trim to offsets $\ell,\ldots,\ell+h$.
On the $10^h$ states of length $h$ the permitted transitions
have at most one outgoing edge per state. Complete to exactly
one outgoing edge per state arbitrarily, including for $h=0$.
Solve
$$
           10F(u)-F(v)=q x
$$
on this graph, with $x$ the first digit of the transition word.
Indeed take $q=1$ initially. The square system is invertible
by taking the largest absolute potential in its homogeneous
version. Clear denominators for integral $F,q$ with $q>0$.
The residual $q x-10F(u)+F(v)$ on all length-$k$ words at the
trimmed offsets is zero on the passing words and on at least $k$
members of $G$. It vanishes on at least $10^{k-1}$ words in the
whole alphabet, by the number of completed transitions and free
digits outside the trimmed part.

On $G$ the residual is thus a combination of at most $m$ failing
indicators. Its stream, extended by this same combination on
**all** words, satisfies (1) on $G$ with $A=q10^\ell$.
The preceding extension argument gives the interval rank theorem
for this combination on our $L$ consecutive locations. Let $E$ denote
forward shift. Any nonzero polynomial $P$ of degree $a$ for which $P(E)$ applied to
the combination is constant at the first $L-a$ locations must have
$a\ge L/2-o(N)$. Otherwise the affine rank conclusion on those rows
with the first $a+1$ offsets gives a contradiction along a subsequence.

But a failing indicator has a nonzero annihilating polynomial of
degree at most $r-1$ up to an additive constant on the first $N$
rows. Multiplying these polynomials for the indicators in the
combination gives a nonzero polynomial of degree at most $m(r-1)$
which makes the combination constant on at least the first
$L-m(r-1)$ locations. Use the empty product for an empty combination.
Apply the preceding rank conclusion directly at width $m(r-1)+1$,
padding by zero coefficients if necessary. This contradicts
$L-2m(r-1)\gg N$, equivalent up to rounding to the stated strict
inequality. More generally if one takes the least orders of affine
recurrence over the entire $L$-term strings, their sum over the
indicators used must be at least $L/2-o(N)$.

For the two branch requirements at $k=2$, if either fails then
the passing pairs have at most one outgoing or at most one incoming
edge per digit. Complete just that rule on the ten digits.
Choose an edge in $G$ at every available source or destination.
There are at least two such sources and two such destinations
by the affine span of $G$. For the incoming case the matrix is
congruent to $-I$ modulo ten after indexing rows by destination.
There are at most $m$ residual pairs in $G$, all failing,
so the same contradiction applies.

## What survives with four dispersed pairs

Take $k=2$ and $|G|=4$. Decrease $\eta$ as needed for the finite
lists of observables below. A strong component must branch by the
long-run argument. Unless $G$ is **all four pairs on two digits**,
the rank conclusions hold for both one-sided jump sizes and each
pair indicator inside the branching component. They also hold
for absolute and squared jump, except possibly on a bidirected
three-digit star whose center is the midpoint of the two leaves.

Indeed if the branching component has three edges, the remaining
edge involves at least one new digit. A potential $H(n)=H(d_n)$
in (1) on the component extends to that edge by assigning a new
value, even for a loop. The three-edge proof thus carries over.

Otherwise there are four edges on three vertices in the component.
The map $H\mapsto (10H(x)-H(y))_{xy\in G}$ is injective by following
a digit of largest absolute potential. Its image has codimension
one over the rationals. A table in the image gives the same decimal
sum along any two infinite walks from the same vertex by telescoping.
There is a unique branching vertex $s$, whose two first-return
walks are simple cycles covering the graph. Their lengths must be
$(1,3),(2,2)$ or $(2,3)$. Indeed the paths are deterministic
after their first step and merge permanently until their return.
Two length-three cycles would have to visit the other two vertices
in opposite orders, impossible under determinism.

Repeating each cycle gives different periodic digit sequences
from $s$. Distinct purely periodic decimal digit streams give
different sums, since decimal ambiguity requires eventually constant
tails of zeros and nines with a preceding digit difference. Thus
the first-digit table is outside the image. Any other rational
table outside it satisfies (1) by codimension one.

Each indicator has different periodic outputs on the two cycles.
An edge used by both cycles can only be the shared last edge in
case $(2,3)$, hit at different times. Both one-sided jump sizes
likewise distinguish the cycles. For unequal lengths equality
would force a constant output by coprimality, impossible on a
nontrivial cycle. For $(2,2)$ the two upward jumps around a
two-cycle record its signed first step by their difference, as
do the downward jumps. All these outputs are decimal digits.
The absolute jump gives distinct streams except on the stated
equal-step star, since three distinct digits cannot be pairwise
equidistant. For squared jumps the comparisons for $(1,3)$
and $(2,2)$ are immediate. For $(2,3)$ let $t$ be the first signed
step on the shorter cycle and $a$ the first on the longer one.
Equality of the two decimal sums would require
$100a^2+10(t-a)^2+t^2=111t^2$, so $11a^2-2ta-10t^2=0$.
This is impossible since $t\ne0$ and $111$ is not a square.

For the full two-digit square the preceding rank-versus-count
argument still gives at least three passing indicators for every
fixed $\lambda<1/3$.
