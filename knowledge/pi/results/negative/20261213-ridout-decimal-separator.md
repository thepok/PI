# Finite-prime Ridout bounds and decimal targets

Status of the separator: `proof sketch` (not formalized). The literature
below was checked against the cited versions. No conclusion about V1 for π
or claim of priority is made here.

## What the literature adds

- [OpenAI's September manuscript](https://github.com/openai/math/tree/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026)
  reports that π has irrationality exponent 2.
  [PI's native verification run](https://github.com/thepok/PI/actions/runs/39036618132/job/117407671035)
  rechecked the pinned upstream proof (`openai/math@1581d4cbdd69a0faf34b2089614fe2a814316a6a`)
  in Lean 4.34.1. The literal `Real.pi` statements and four axiom
  reports passed; the only axioms listed are `propext`, `Classical.choice`
  and `Quot.sound`. The [original archived report and axiom log](../../archive/pi-exponent-native-20261017.zip)
  were checked against GitHub's SHA-256:
  `57138fa33a3d9251b72c23ec3642117c714a6c1b6f1e4f4c35f0fe1c2aa6e763`.
  This records verification in the upstream environment, not a port to
  PI's toolchain or a digit-occurrence result.
- [Yu, 3 December, arXiv:2612.06532](https://arxiv.org/abs/2612.06532)
  reports that the base-b irrationality exponent of π is 1. This yields
  restrictions on long constant runs, not lower bounds forcing their
  occurrence.
- [Yu, 7 December, arXiv:2612.11441v1](https://arxiv.org/html/2612.11441v1)
  gives the stronger finite-prime inequalities (1.1) and consequences for
  repetitions and subword complexity. The [pinned Lean statement](https://github.com/YinkaiYu/pi-ridout-theorem/blob/cd15c3cb954bcfae74d765b29ef142d2dbb22352/lean/Main.lean#L12-L19)
  states the bound for Mathlib's π; [Paperlane](https://pragyaangaur.dev/Paperlane/lean/YinkaiYu/pi-ridout-theorem.html)
  reports a clean build for that commit. We did not rebuild or import it here.
  The paper's own Theorem 1.6 concerns normality: its universal subsequential
  digit laws imply that every word occurs, by considering the invariant law
  of the periodic repetition of the word. Its witnesses do not separate V1.

## A target-word separator

For any positive-dimensional Ahlfors-regular probability measure on
[3,4], almost every point satisfies all inequalities (1.1) with that
point in place of π. In particular:

- Omitting 7 from an independent uniform decimal tail gives transcendental
  witnesses with arbitrarily long runs of both 0 and 9 but no 7 in the tail.
  Without a fixed prefix, 7 never occurs. An arbitrary fixed finite prefix
  can also be retained, and some sufficiently long run of 7 still never occurs.
- For any integer k ≥ 1 and chosen word w of length k+1, choose a digit d
  different from both endpoint digits of w. Form independent blocks
  `u d^(k+1)`, where u ranges uniformly over all k-digit words. Every k-digit
  word occurs infinitely often almost surely, by independence at block
  starts. Yet w cannot occur in the tail: it cannot fit in a free block,
  lie inside a separator, or cross one boundary without starting or ending
  with d. It cannot cross both boundaries of a separator of length k+1.
  The uniform measure on these blocks is Ahlfors regular with dimension
  k/(2k+1), by using standard base-10^(2k+1) grid cylinders.
- Omitting 0 or 9 instead gives witnesses for exactly one of CW0 and CW9,
  while E holds in either case. For any allowed finite word in these
  independent digit constructions, the occurrence probability on a fixed
  aligned block is positive, so it occurs infinitely often almost surely.

## Packing argument

Write s_P(n) for the part of n supported on a finite prime set P. Fix
P, D and ε > 0. For Q = 2^u, consider q in [Q,2Q). If the inequality
fails anywhere on the support, the bad radius is at most
(|p|/q)Q^(−ε); for Q^(−ε) < 1/2 we must have |p| ≤ 16Q.
Group by the exact pair A = s_P(|p|), B = s_D(q). There are
O((log Q)^(|P|+|D|)) groups. Within a group AB divides pq′−p′q,
so distinct centers are at least AB/(4Q²) apart. This also handles
overlapping prime sets and unreduced fractions.

Give each distinct center radius δ = AB Q^(−2−ε) and put r = AB/(16Q²).
For large Q, δ < r. From each interval meeting the support choose a point
of the support in the interval. Its r-ball is disjoint from all other
such r-balls, and its 2δ-ball covers the bad interval on the support.
Ahlfors regularity of dimension s > 0 gives O(r^(−s)) balls and a total
bad mass O((δ/r)^s) = O(Q^(−εs)) per group. Regularity constants can
be extended over bounded radii by adjusting the constants. The dyadic
sum converges even with the polylogarithmic group count. Borel–Cantelli,
then a countable intersection over P,D and ε = 1/n, give all inequalities.
The measure is nonatomic, so decimal endpoints and algebraic numbers
can be discarded. Fixing a finite decimal prefix preserves regularity;
the packing argument applies to the resulting translated and scaled
measure, rather than assuming prime parts are translation invariant.

## Exact additive decomposition of π into two arithmetic word-avoiders

**Proof sketch (2026-12-28).** Even keeping an exact additive
relation with the distinguished period does not force either
component to meet a prescribed decimal target. There are
uncountably many pairs $u,v$ with $u+v=\pi$ such that both
fractional decimal expansions omit **0, 7 and 9 everywhere**, while
each separately satisfies all finite-prime inequalities (1.1)
and the [uniform all-base estimate](../intermediate/20261227-common-multiplier.md#an-all-base-control-with-no-exceptional-exponents).
In particular both have irrationality exponent two, no late 7,
and neither endpoint-run property.

Write $x=\pi-2-4/9\in(0,1)$ and let $d_n$ be its canonical
decimal digits. Let $A=\{1,2,3,4,5,6,8\}$. For each $d=0,\ldots,9$
there are at least two ordered pairs $(a,b)\in A^2$ with
$a+b=d+4$; the exact counts in order are
$(3,4,5,6,5,6,5,4,3,2)$. Keep two distinct pairs for each
$d_n$ and choose independently and equiprobably between them at
each index. Set $u=1+\sum a_n10^{-n}$ and
$v=1+\sum b_n10^{-n}$, with indices starting at one. Then
$$
 u+v=2+x+4/9=\pi .
$$
No decimal normalization ambiguity occurs since all digits lie in
$A$. Both marginal laws are Ahlfors regular with dimension
$\log 2/\log 10$: every allowed length-$n$ cylinder has mass
$2^{-n}$ (the two options differ in both coordinates), and the
usual comparison with decimal grid cells bounds support-centered
balls above and below. This does not require the menus to be
stationary. Apply the packing argument above and the uniform
all-base packing argument to each marginal, and intersect the
two full-probability events on the common choice space. The
[repeated-coefficient estimate](../intermediate/20261227-shifted-blocks.md#a-three-pair-control-for-the-full-repeated-coefficient-estimate)
also applies separately: its measure and nondivergence proof only
uses compact support bounded away from zero and Ahlfors regularity
of the reciprocal law (here $1<u,v<2$, so use the clipping interval
$[1/4,1]$ in its lattice frame, changing only fixed constants).
Any fixed countable set
of forbidden values for either component, including the algebraic
closure of $\mathbb Q(\pi)$, can be removed by nonatomicity.

This is an exact relation with π, not a random replacement for
π itself, and not a claim about joint independence or joint
approximation of $(u,v)$. The individual inequalities and even
the exact sum do not choose a decimal digit of either summand.
It gives no recurrence statement about their sum. Reopen additive
transfer only with additional digit-sensitive restrictions on the
particular operands and their carries.

## One low harmonic can vanish under the same Ridout bounds

**Proof sketch.** For either $m=1$ or $m=2$, there is a transcendental
$x$ with any prescribed finite π prefix and exactly two recurrent
decimal digits, satisfying (1.1) and
$\lim_{K\to\infty}K^{-1}\sum_{n<K}\exp(2\pi i m10^n x)=0$.
The two witnesses need not be the same. In particular, adding the
finite-prime bounds does not make either mode of the
[two-frequency criterion](../intermediate/20261213-three-recurrent-digits.md#direct-two-frequency-criterion-for-three-recurrent-digits)
sufficient on its own.

Use the stationary symmetric Markov chain on digits $\{0,h\}$ with
staying probability $p$. Reflection about $h/18$ makes the centered
complex expectation real. It is continuous in $p$, by uniform
approximation by finite prefixes. At $p=0$ (alternation) and $p=1$
(the equal mixture of the constant orbits), it equals $\cos(\pi mh/11)$
and $\cos(\pi mh/9)$, respectively. Their signs differ for
$(m,h)=(1,5),(2,7)$, so there is an interior zero. For $(1,5)$ one can
take $p=1/2$ directly: the two equally likely first-digit phases cancel,
independently of the suffix. At an interior zero the chain is ergodic,
so its orbit average vanishes almost surely and both digits recur.

The Markov law need not be Ahlfors regular. It does satisfy the relative
ball bound $\mu(B(x,\delta))\le C(\delta/r)^s\mu(B(x,r))$ for
$0<\delta\le r$, support centers $x$, and bounded radii, with
$s=-\log_{10}\max(p,1-p)>0$. Indeed first differing digit $j$ separates
two points by at least $(8h/9)10^{-j}$. For $10^{-k-1}<r\le10^{-k}$
the support ball contains the length-$(k+1)$ cylinder at $x$ and is
contained in its length-$k$ cylinder. Apply this at each radius and use
the bound $\max(p,1-p)$ for each additional transition; the bounded
depth slack is absorbed in $C$. A fixed prefix preserves this bound
after rescaling and only changes finitely many orbit terms.

In the packing argument above, cover each bad interval by the
$2\delta$-ball about its chosen support point. Sum the relative bound
over the disjoint $r$-balls: their masses sum to at most 1, so the bad
mass per group is still $O(Q^{-\varepsilon s})$. The same dyadic
summation and countable intersection apply. Nonatomicity then allows
discarding the algebraic points without losing the almost-sure
cancellation. This does not control either average for π.

## Sparse control against a constant short-window Fourier bound

**Proof sketch.** One can retain a fixed π prefix and all of Yu's
finite-prime inequalities while both low Fourier modes fail the
short-window test on *every* sufficiently late window. In digit-depth
blocks $[2^j,2^{j+1})$ for $j\ge12$, place $j^2$ evenly spaced free
positions (round down the equally spaced depths). Use independent
fair digits 0 and 1 there and 0 elsewhere. Almost surely both digits
recur, and the measure is nonatomic.

For the packing proof above, support-centered balls are bracketed by
matching cylinders at depths $\log_{10}(1/r)+O(1)$: the distance at
the first differing digit $i$ is at least $(8/9)10^{-i}$. For radii
$r\asymp AB/Q^2$ and $\delta\asymp AB Q^{-2-\varepsilon}$, the
intervening depth interval has length $\gg_\varepsilon\log Q$ and
lies below $O_\varepsilon(\log Q)$. Its later half meets only a
bounded number of dyadic depth blocks with depths comparable to
$\log Q$. It thus contains $\gg_\varepsilon(\log\log Q)^2$ free
positions. The relative small-ball mass is at most
$\exp(-c_\varepsilon(\log\log Q)^2)$ times that of the large ball.
Summing the latter masses over disjoint large balls and then over
the polylogarithmically many groups is summable on $Q=2^u$.
The same countable intersection and prefix rescaling apply.

For a fixed $m\ge1$, write $M_m(I)$ for the mean of
$\exp(2\pi i m10^n x)$ over a window $I$ of starts. The geometry of
the sparse digits gives, for each fixed $L_0\ge1$,
$
 \liminf_{N\to\infty}\ \inf_{L\ge L_0}\Re M_m([N,N+L))
 \ \ge\ 1-\frac{2\pi^2m^2}{99 L_0}.
$
Indeed, let $K\to\infty$ be a lower bound for gaps between free
positions in the remaining tail. For $L<K/2$, the window plus
the following $\lfloor K/2\rfloor$ digits contains at most one
free digit. Its total contribution to the real-part loss is at
most $2\pi^2m^2\sum_{d\ge1}10^{-2d}=2\pi^2m^2/99$, using
$1-\cos t\le t^2/2$. The later tail contributes an exponentially
small error per shift. For $L\ge K/2$, each free digit in the
window costs at most $1/9$ in the sum of fractional parts, and
the entire later tail costs $O(1)$ by geometric summation.
There are at most $1+L/K$ free digits in the window, so the
normalized real-part loss is $O_m(1/K)$.

In particular, for both $m=1,2$ and all sufficiently late
windows of length at least six, the modulus exceeds $.86$.
The same construction works for the two modes simultaneously.
It does not keep the Bellard numerator of π fixed. It rules out
a fixed useful short-window bound based on the finite-prime
inequalities alone, rather than only ruling out a bound on long
prefixes or dyadic blocks.

## Sparse perturbations preserve growing-window laws

**Proof sketch.** Start with any decimal tail $y$ on two digits $a<b$.
Use the same sparse free positions as above, but keep the digits of
$y$ elsewhere and choose $a$ or $b$ fairly at each free position.
Any prescribed finite prefix can be kept. The first differing digit
still separates support points by at least $(8(b-a)/9)10^{-i}$.
The relative ball proof is unchanged, so almost every resulting $x$
satisfies (1.1), is transcendental, and has both digits recurring.

Let $T$ multiply by 10 on the circle, $I=[N,N+L)$, and $G_N$ be the
minimum gap between free positions after depth $N$. Put $h=b-a$.
A free digit within the window's depths $N+1$ through $N+L$ costs
at most $h/9$ in the sum of the distances between $T^n x$ and $T^n y$.
There are at most $1+L/G_N$ such digits. Even changing every digit at
later depths costs at most $h/81$ by summing the geometric series.
Thus the mean distance is at most
$h/(9G_N)+10h/(81L)$. Since $G_N$ tends to infinity, all continuous
test averages differ by $o(1)$ as both $N$ and $L$ tend to infinity,
by uniform continuity on the circle.

This preserves the full set of weak limits along any specified sequence
of growing late windows, not just individual Fourier averages. For
example, seed with growing runs of the two constant orbits and the
alternating orbit as in the
[two-frequency controls](../intermediate/20261213-three-recurrent-digits.md#direct-two-frequency-criterion-for-three-recurrent-digits).
For gap seven, taking alternating proportion about $.796932$ and
splitting the rest equally between the constant runs makes both
moduli tend to about $.486617$ on dyadic windows. By the perturbation
argument this same limiting pair is compatible with (1.1). This does
not preserve bounded-length window statistics uniformly, or preserve
the numerator of a Bellard truncation of π.

## Consequence for PI

Do not try to deduce a prescribed longer word solely from the finite-prime
bounds and shorter-word coverage. This does not close an approach with a
separate π-specific signed input. For a smaller positive target, keep
[MC0 / CW0](../../workstreams/OPEN_PROBLEMS.md) separate from V1: it asks
for arbitrarily long runs of zeros. The packing result says that even
arbitrarily close returns to integers (E), plus the Ridout bounds, cannot
choose the zero side. A new approach needs a genuinely directed estimate.

## A check on qualitative transcendence

[OpenAI's December Schanuel preprint](https://github.com/openai/math/tree/main/preprints/Schanuels-conjecture-December-11-2026)
reports algebraic independence of e, π, log π, exp(π), π^e (Corollary
“Algebraic independence of five constants”). Its Schanuel statement
would also add the decimal-orbit phase exp(2πiπ) to that tuple. In
fact apply it to 1, iπ, log π, π, e·log π and 2iπ². The five-constant
corollary implies the real arguments are rationally independent, and
π irrational gives the independence of the two imaginary arguments.
The six arguments and their exponentials belong, up to adjoining i,
to the field generated by the enlarged tuple. This is a deduction
from the reported statement, not an audit of the preprint.

**Separator (proof sketch).** Even that enlarged independence property,
with x in place of π (keeping the fixed phase normalization 2πi),
holds together with all the Ridout inequalities on almost every point
of any prefixed two-digit Cantor measure above. To see the independence,
evaluate a nonzero rational polynomial in
(e, x, log x, exp(x), x^e, exp(2πix)). Its coefficients after substitution
of e are not all zero, since e is transcendental. Group its terms by
the decreasing lexicographic order of (k, a+eb, c), where a, b, c and k
are the powers of x, x^e, log x and exp(x), respectively. Irrationality
of e makes a+eb distinct for distinct pairs (a,b). The leading
coefficient is therefore a nonzero trigonometric polynomial in x,
coming from powers of exp(2πix). On a sequence x = n+t, with t chosen
so that this leading coefficient does not vanish, dividing by the
leading growth gives a nonzero limit. The evaluated polynomial is a
nonzero real-analytic function (possibly complex-valued) on x > 0;
its zeros are isolated there. Excluding their countable union over
all rational polynomials costs zero measure. Thus even the qualitative
independence of the phase and the other special values does not exclude
two-digit tails. This does not test quantitative estimates uniform at
the powers 10^n, nor the full preprint.

## Nonlinear images can be normal even in the same base

A `proof sketch` ruling out another marginal-statistics route: even
absolute normality of x², or joint equidistribution of several
nonlinear images, need not imply three recurring decimal digits in x.
The examples can keep any chosen finite prefix of π and all the
finite-prime Ridout bounds.

Use a prefixed two-digit Cantor measure μ from the packing argument.
After affine rescaling it is a non-atomic self-similar measure on
[0,1]. [Baker–Banaji, Theorem 1.1](https://link.springer.com/article/10.1007/s00208-025-03091-z)
gives power Fourier decay for every non-affine analytic image of
this measure; composing the map with the affine rescaling preserves
its being non-affine. As a concrete example take x² and x³. For
integers h₀,h₂,h₃ with (h₂,h₃)≠(0,0), the polynomial
P(x)=h₀x+h₂x²+h₃x³ is non-affine, so P_*μ has decay exponent η>0.

Fix an integer base b≥2. The squared L²(μ) norm of
Σ_(n≤N) exp(2πi bⁿP(x)) is O(N): the diagonal contributes N, and
the off-diagonal terms are bounded in total by a constant times
Σ_(n≥1) n b^(−ηn), using |bⁿ−bᵐ|≥(1−1/b)bⁿ for m<n.
Chebyshev and Borel–Cantelli give convergence of the normalized
sum to zero along N=j²; bounded summands and (j+1)²/j²→1 fill
the gaps. Intersect over the countably many bases and harmonics,
and with the full-measure Ridout set. In particular (x²,x³) is
jointly equidistributed under multiplication by bⁿ modulo 1,
including b=10. More strongly, every weak subsequential limit of
the empirical orbits of (x,x²,x³) on the torus factors as its
first-coordinate marginal times Haar measure on the other two
coordinates: all Fourier coefficients with (h₂,h₃)≠(0,0) vanish.

This also applies to the equal-length allowed block measures above,
so nonlinear equidistribution can coexist with every shorter word
recurring while the prescribed longer word is absent from the tail.
It proves no distribution result for π² or π³. A viable transfer
needs control of the pure linear harmonics or some other input
selecting the original decimal target, not stronger distribution
of nonlinear images alone.

## Continued-fraction statistics and repetend transfer

**Length of a convergent's decimal period (proof sketch).**
The [curve-period subspace theorem](https://github.com/openai/math/blob/0a7d702ba75d/lean/ComparatorChallenges/CurvePeriodSubspace.lean)
(as announced in December, [independently checked for the exact
statement](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace),
not imported into PI) gives the following consequence. For fixed
integer b≥2 and ε>0, uniformly for large M and 0≤r<M,
$$
\|(b^M-b^r)\pi\|>b^{-\varepsilon M}.
$$
Indeed, for a violating sequence use the integer vector
$(u,v,p)=(b^M,b^r,p)$, p a nearest integer to $(u-v)\pi$.
The independent forms at infinity are $\pi(u-v)-p,u,v$;
at primes dividing b use the identity forms. The product formula
cancels u and v, while the finite-place factors of p are at most
one. The remaining product is at most $b^{-\varepsilon M}$,
and the vector height is $O(b^M)$. The theorem places these vectors
in finitely many proper rational subspaces. On a subsequence
with $M-r\to\infty$, a relation $Au+Bv+Cp=0$ divided by u
gives $A+C\pi=0$, so $A=C=0$ and then $B=0$. Otherwise fix the
bounded difference g on a subsequence and use the same theorem in
dimension two on $(b^r,p)$ with the irrational curve period
$(b^g-1)\pi$. Dividing any proper-subspace relation by $b^r$
again contradicts irrationality. Here π belongs to the curve-period
field by integrating $dz/z$ around the unit circle.

For a reduced continued-fraction convergent $p_j/q_j$ of π,
write $q_j=q'_j d_j$, where $q'_j$ is supported on the primes
dividing b and $\gcd(d_j,b)=1$. By
[Yu, §5.1](https://arxiv.org/html/2612.11441v1#S5.SS1),
$q'_j=q_j^{o(1)}$. Let r be the least exponent with $q'_j\mid b^r$
and m the multiplicative order of b modulo $d_j$ (eventually
$d_j>1$). The denominator divides $b^r(b^m-1)$, so, at
$M=r+m$, the preceding bound and the convergent error give
$$
b^{-\varepsilon M}
 < |(b^M-b^r)(\pi-p_j/q_j)|
 < b^M/q_j^2.
$$
Since $r=o(\log_b q_j)$, the period length satisfies
$m\ge(2-o(1))\log_b q_j$. By $\mu(\pi)=2$, a common
prefix of π and the convergent has at most
$(2+o(1))\log_b q_j$ fractional digits. Thus it cannot
contain two complete periods for all sufficiently late convergents.
This constrains the available prefix for a repetend-coverage route;
it neither excludes a single complete period nor proves recurrence.

**Matched separator (proof sketch).** Even a much stronger
continued-fraction input can coexist with only three recurrent
decimal pairs, and with no arbitrarily long zero or nine runs.
After any fixed π prefix take independent fair blocks 11 or 12.
The resulting strongly separated homogeneous self-similar
measure has dimension s=log 2/log 100 and satisfies the above
packing argument; the recurrent pairs are almost surely
11,12,21. [Simmons–Weiss, Theorem 1.2 and §13](https://arxiv.org/abs/1611.05899)
give Haar-generic diagonal lattice flow for almost every point
of this set, hence Gauss-normal continued fractions and the usual
Lévy limit $\log q_j/j\to\pi^2/(12\log 2)$ (their Lemma 13.3
with the constant identified by Lebesgue-a.e. points).

The displayed difference-of-powers bound also holds almost surely
on this same measure, for all fixed b. At depth comparable to
$b^{-M}$ partition into its equal-scale cylinders. Since
$b^M-b^r$ is between $(1-1/b)b^M$ and $b^M$, each cylinder
maps to a bounded-length interval, meeting only $O(1)$ integer
neighborhoods of radius $b^{-\varepsilon M}$. Their inverse
images have lengths $O(b^{-(1+\varepsilon)M})$.
Relative to the cylinder mass, regularity bounds their mass
by $O(b^{-s\varepsilon M})$. Sum over cylinders and the M
choices of r, then apply Borel–Cantelli and take countable
intersections. All the preceding conclusions, including the
repetend lower bound, can therefore hold simultaneously with
the deficient decimal language. A short-prefix transfer would
need actual numerator-sensitive hits, not further marginal
continued-fraction or full-period statistics.

## Signed digit changes and quadratic convolution

[Cai, 2612.04144v2, Theorem 1.1 and §2](https://hexagonmath.org/2612.04144v2)
obtains a uniform lower bound of order
$(\log N)^{7/2}/(\log\log N)^{9/2}$ for the number of nonzero
bounded signed digits of quadratic irrationals. The author reports
Lean verification of the signed bounds, not the whole paper.
Its mechanism uses exact quadratic and power identities to make
integer truncation errors vanish except at few indices; a finite-field
convolution argument then forces many jumps.

**A fixed-degree approximate identity cannot replace this step
for π (proof sketch).** Let $\xi=a+c\pi$, for fixed rational a,c
with $c\ne0$, and write $\xi=\sum_{i\ge0}d_i b^{-i}$ with
integer $|d_i|\le B$. For each N consider any nonzero
$P_N\in\mathbb Z[X]$ of degree at most a fixed D≥1 and height
$H_N\le N^A$ for fixed A≥0 (height is the maximum absolute
coefficient). Let $T_{P,n}$ be the expansion of $P(\xi)$
retaining terms whose index sum is at most n, including the
constant term. Then $b^nT_{P,n}$ is an integer. Counting
compositions of the omitted total index gives, uniformly in the
signed expansion,
$$
|P(\xi)-T_{P,n}|\le C H(n+1)^{D-1}b^{-n}.
$$
The [fixed-degree π polynomial approximation theorem](https://github.com/openai/math/blob/0a7d702ba75d/lean/ComparatorChallenges/PiPolynomialApproximation.lean),
[independently checked at the exact statement](https://math.mit.edu/~drew/leopoldt/),
gives $|P(\xi)|\ge c_0 H^{-D-1}$: compose with the fixed rational
affine map and clear a fixed denominator; bounded heights are
handled by transcendence. Thus for $n$ between
$K\log_b N$ and N, with fixed $K>A(D+2)+D$, the truncation
error is eventually less than half $|P_N(\xi)|$. Consequently
$b^nT_{P_N,n}\ne0$ at **every** such index, not merely a sparse
exceptional set. In particular a polynomial-height approximate
quadratic equation cannot substitute for the exact identity
in Cai's Lemma 2.1 / Proposition 2.2. This does not exclude
growing degrees or direct modular cancellation without real equality.

**Uniform signed-support bounds still have a three-pair separator
(proof sketch).** In the preceding 11/12 block measure, fix any
integer b≥2, B≥1 and rational affine map $\xi=a+cx$, $c\ne0$.
There are at most
$$
(2B+1)(N+1)\exp[N(h(\delta)+\delta\log(2B))]
$$
signed prefixes through index N with at most $\delta N$ nonzero
digits at indices 1 through N, for $0<\delta<1/2$, where h is binary
entropy in natural logarithms. Each prefix locates ξ in an interval
of radius $B b^{-N}/(b-1)$ by the tail bound. The transformed
measure is s-regular, $s=\log 2/\log100$, so each interval has
mass $O(b^{-sN})$. Choose δ so that
$h(\delta)+\delta\log(2B)<s\log b$; the total exceptional
mass is summable. Borel–Cantelli gives, almost surely, **every**
bounded signed expansion of ξ at least $\delta N$ nonzero
digits through N for all sufficiently large N. Countable
intersection covers all fixed b,B and rational affine maps
simultaneously, together with the preceding Ridout and
continued-fraction properties. Thus even a linear bound
uniform over all bounded signed representations is compatible
with only three recurrent decimal pairs and no late zero,
seven or nine in x. A target-directed estimate is still needed.

### Growing-degree Lambert test

The fixed-degree obstruction leaves growing degree open. A specific
test uses the [Lambert tangent continued fraction](https://dlmf.nist.gov/4.25):
put $\xi=\pi/4$ and let
$$
L_0=1,\quad L_1=1-X,\qquad
L_d=(2d-1)L_{d-1}-X^2L_{d-2}.
$$
These are denominator minus numerator polynomials for the
convergents to $\tan X$. The exact coefficient of $X^k$ is
$s_k a_{d,k}$, where $s_k$ repeats $1,-1,-1,1$ and
$$
a_{d,k}=\frac{(2d-k)!}{2^{d-k}(d-k)!k!}
=\binom{2d-k}{k}(2(d-k)-1)!! .
$$
Here $(-1)!!=1$. The formula follows by induction from the
recurrence. It gives exact height $H_d=(2d-1)!!$ since
$a_{d,k}/H_d\le1/k!$.

**Positive real residual (proof sketch).** Writing the convergent
as $P_d/Q_d$, the initial values and the
[spherical Bessel recurrence](https://dlmf.nist.gov/10.51)
give $Q_d(x)\sin x-P_d(x)\cos x=x^{d+1}j_d(x)$.
At $\xi$, sine equals cosine, and the
[integral formula](https://dlmf.nist.gov/10.54.E1) gives
$$
\frac{\xi^{2d+1}}{(2d+1)H_d}
\le L_d(\xi)\le
\frac{\sqrt2\,\xi^{2d+1}}{(2d+1)H_d}.
$$
Indeed, the integrand $\cos(\xi t)$ on $[-1,1]$ is between
$1/\sqrt2$ and 1, and its weight $(1-t^2)^d$ integrates to
$2^{d+1}d!/(2d+1)!!$. Thus a degree of order $N/\log N$
suffices for a tiny positive residual at decimal depth N.
This really uses the particular π: by dominated convergence
$L_d(x)/H_d\to\cos x-\sin x$, which is nonzero for
$x\in(0,1)$ other than $\xi$. But the height grows exponentially
in the desired precision; the residual is not an integer
truncation error.

**Modular structure and actual omitted carries (proof sketch).**
For an odd prime p the double factorial in $a_{d,k}$ makes
$L_d\bmod p$ supported on degrees $k\ge d-(p-1)/2$.
If $p\mid d$, Lucas' theorem makes every coefficient with
$1\le d-k\le(p-1)/2$ vanish too: writing $k'=d-k$, the low base-p digit of the
numerator in $\binom{d+k'}{d-k'}$ is $k'$, strictly smaller
than the denominator's $p-k'$. Hence $L_d(X)\equiv s_dX^d\pmod p$.

This nonzero packet still does not give the needed carries.
Let $D(z)=\sum_{j\ge1}d_jz^j$ be the canonical digits of
$\xi$, starting with $d_1=7$. Put
$c_{d,j}=[z^j]L_d(D(z))$ and
$C_{d,n}=\sum_{j\le n}c_{d,j}10^{n-j}$.
If $10^N L_d(\xi)\le N^A$ for fixed A, the real residual
bound implies $d\log d+O(d)\ge N\log10-O(\log N)$.
Consequently $d-(p-1)/2>N^{0.8}$ for all primes $p\le\log N$
at sufficiently large N. Modular vanishing of every
$C_{d,n}$ on Cai's $n\le N^{0.8}$ analysis window is then
automatic for **any** input with $D(0)=0$: it only says
the surviving powers are of too high degree.

Even abandoning that shorter analysis window does not justify
discarding carries. Fix $p=3$, $d=3^r$. Frobenius gives
$L_d(D(z))\equiv s_dD(z^d)\pmod3$. For **every**
$d\le n<2d$,
$$
C_{d,n}\equiv s_d\,7\cdot10^{n-d}\not\equiv0\pmod3,
\qquad 0<10^nL_d(\xi)<1
$$
for all sufficiently large r, the second claim from the
factorial residual. Thus
$\lfloor10^n\sum_{j>n}c_{d,j}10^{-j}\rfloor=-C_{d,n}$
is nonzero modulo 3 throughout those d consecutive depths.
This is an actual carry obstruction for the analytic
family, not only a large upper bound on the error.
Neither small positive residual nor high-degree modular
structure can be substituted for an exact sparse-error
identity. A different construction would need control of
the omitted-tail carries with a target-dependent sign;
these identities alone do not prove any recurrent digit.


## Weighted prefix repetition in the continued fraction itself (2026-12-25)

Status: `proof sketch`, not a digit-recurrence statement. This addresses
the partial-quotient sequence, not the decimal repetend of a convergent
as in the earlier section. Adapt the three subspace applications in
[Adamczewski–Bugeaud, Acta Math. 195 (2005), proof of Theorem 1](https://adamczewski.perso.math.cnrs.fr/ComplexityII_final.pdf)
to the independently verified curve-period
[`integer_subspace`](https://github.com/openai/math/blob/0a7d702ba75d/lean/ComparatorChallenges/CurvePeriodSubspace.lean)
([verification](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)).
No additional growth assumption on partial quotients is required for
the following denominator-weighted statement.

Write $x=\pi-3=[0;a_1,a_2,\ldots]$, with convergents $p_j/q_j$.
For each $s\ge1$ let $t_s$ be the longest prefix shared with
$[0;\overline{a_1,\ldots,a_s}]$. It is finite by transcendence.
Then
$$
\frac{\log q_{t_s}}{\log q_s}\longrightarrow1.
$$
In particular, arbitrarily long initial squares of partial quotients
are impossible. More precisely, if the initial length-$k$ word recurs
at offset $s$ (overlap allowed), then along such occurrences with
$s\to\infty$ one has $\log q_k=o(\log q_s)$. This follows from
$t_s\ge s+k$ and the continuant inequality $q_{s+k}\ge q_s q_k$.
Under an additional bound $\sup_j\log q_j/j<\infty$ this excludes
returns of those prefixes at offsets $s=O(k)$, but that extra
bound is not asserted for $\pi$.

**Arithmetic argument.** Abbreviate $(Q,R,P,T)=(q_s,q_{s-1},p_s,p_{s-1})$.
The periodic approximation is a zero of
$F_s(X)=R X^2+(Q-T)X-P$, of height $O(Q)$. Sharing $t_s$ digits
implies $|F_s(x)|\ll Q/q_{t_s}^2$. Both convergent errors
$|Qx-P|$ and $|Rx-T|$ are at most $1/Q$; the second uses the
next denominator in the standard convergent error bound.
Suppose $q_{t_s}\ge Q^{1+\delta}$ for infinitely many $s$ and
one $\delta>0$. On $(Q,R,P,T)$ the four independent linear forms
$$
x^2 R+x(Q-T)-P,\quad xQ-P,\quad Q,\quad R
$$
have product $O(Q^2/q_{t_s}^2)=O(Q^{-2\delta})$.
They are independent since $x\ne0$, and their coefficients
are curve periods. Apply the integer subspace theorem with
no finite places and any smaller positive exponent. We obtain
one fixed nonzero integer quadruple $(a,b,c,d)$ such that
$aQ+bR+cP+dT=0$ on an infinite subsequence.

The convergent errors force $(b,d)\ne(0,0)$ and
$$
\beta=-\frac{a+cx}{b+dx},\qquad
\left|\frac RQ-\beta\right|=O(Q^{-2}).
$$
Indeed $(b+dx)R+(a+cx)Q=O(Q^{-1})$ and $b+dx\ne0$.
The limit $\beta$ is irrational: if it were a rational with fixed
denominator, the coprime fraction $R/Q$ for unbounded $Q$
would be separated from it by $\gg Q^{-1}$.
Also $\beta$ is in the curve-period field, which is essential
for the next applications, not just an unidentified limit.

On $(Q,R,P)$ use independent forms $\beta Q-R,xQ-P,Q$,
and on $(Q,R,T)$ use $\beta Q-R,xR-T,Q$. Each product is
$O(Q^{-1})$ and each vector has norm comparable to $Q$.
Two further subspace applications and subsequences give fixed
nonzero rational triples $(a_i,b_i,c_i)$ with
$$
a_1+b_1\beta+c_1x=0,\qquad
a_2+b_2\beta+c_2x\beta=0
$$
after dividing the respective relations by $Q$ and taking
limits. Irrationality of $x$ and $\beta$ makes $b_1,c_1,c_2$
nonzero. Eliminating $\beta$ gives a rational polynomial in $x$
with nonzero coefficient of $x^2$, contradicting transcendence.
This establishes the denominator-weighted conclusion. The
identical argument applies to every fixed continued-fraction
tail of $x$, a rational Möbius transform still in the curve-period
field and still transcendental. It does not give a uniform
tail-dependent threshold. The matrix/continuant identities were
checked exactly for all 9,840 words of lengths 1 through 8 on
partial quotients 1,2,3 and 147,624 repeated-prefix concatenations.

**Matched decimal separator.** Even the weighted conclusion
on every fixed CF tail does not force four recurrent decimal
pairs. Use the existing prefixed 11/12 Bernoulli measure,
translated by the integer part into $(0,1)$, with regularity
dimension $d=\log2/\log100$. At a dyadic denominator scale
$Q\le q_s<2Q$, the ordinary CF cylinders have lengths
between $1/(8Q^2)$ and $1/Q^2$. Their interiors are disjoint
or nested; any nesting chain at this scale has bounded length
by $q_{s+2}\ge2q_s$. Cover the regular support by
$O(Q^{2d})$ intervals of length $Q^{-2}$, so only
$O(Q^{2d})$ such cylinders meet the support.
Within one cylinder, the infinite periodic approximation
is fixed. All points extending this repeated pattern until
their denominator reaches $q_s^{1+\delta}$ lie within distance
$Q^{-2-2\delta}$ of that periodic approximation (use the first
periodic-prefix depth attaining the threshold). Their total
measure per cylinder is $O(Q^{-2d(1+\delta)})$.
Hence the exceptional mass at scale $Q$ is $O(Q^{-2d\delta})$,
summable on dyadic scales. Countable Borel–Cantelli gives
the stated weighted conclusion for all positive rational
$\delta$, almost surely. For any fixed tail index, condition
on each of the countably many fixed CF-prefix cylinders:
the tail coordinate is bi-Lipschitz there by its fixed
Möbius formula, so the upper mass and support-covering estimates
are retained with prefix-dependent constants. Intersect these
full-measure conclusions for all tail indices.

The same digit-avoiding measure already supplies the Ridout
and Gauss-normal CF controls above.
Thus even this prefix-repetition constraint on the actual CF
of $\pi$ is compatible, as a property, with exactly three
recurrent decimal pairs and no late 7. It is not a new
decimal target direction or an application to the missing
fourth pair; do not pursue further marginal CF restrictions
without a genuinely new connection to an actual decimal hit.


## Fresh inverse Littlewood test: sparse changes with low Fourier norm (2026-12-25)

Status: `proof sketch`. [Alsalem, arXiv:2612.39753v1,
Theorem 2.2](https://arxiv.org/html/2612.39753v1) gives the inverse
Littlewood conclusion for any finitely supported integer-valued
coefficient function: an $L^1$ norm bounded by $K\log\|a\|_2^2$
implies approximation by a bounded number of signed arithmetic
progression indicators, with at most $\|a\|_2^{2\eta}$ incorrect
positions for any fixed $\eta>0$. The author reports Lean
verification; the external proof was not rebuilt here.
Could this new structural information conflict with the already
proved actual-$\pi$ digit-change and first-repeat estimates?

The following explicit decimal control shows why these inputs
alone do not conflict. Set every digit to 1 except at a sequence of
defect positions, where it is 2. Start the defects at position 1.
For each integer stage $m=4,5,\ldots$, take the next $m$ successive
gaps to be
$$
2^m,\ 2^m+1,\ \ldots,\ 2^m+m-1 .
$$
All gaps are strictly increasing. Through stage $m$ there are
$1+\sum_{j=4}^m j=\Theta(m^2)$ defects, at total depth
$\Theta(m2^m)$; the same asymptotic comparisons hold between stages
using the preceding complete stage. Consequently there are
$\Theta((\log N)^2)$ defects and adjacent digit changes through
depth $N$, with maximum gap through depth $N$ (including the next
defect) $O(N/\log N)=o(N)$. This exceeds the known logarithmic
digit-change rate, also for every fixed base $10^l$ by grouping:
late isolated defects make distinct neighbouring aligned blocks.
The number is irrational and has exactly the recurrent pairs
11, 12, 21, omitting 7 as well as both endpoints.

For every fixed $A$, each sufficiently long length-$k$ factor
starting at most $Ak$ contains at least two consecutive defects,
because the largest gap through $(A+1)k$ is $o(k)$.
Equal factors would align a pair of consecutive defects of the
same gap, which is unique globally, forcing equal starts.
Thus $r_{10}(k)/k\to\infty$ as in the actual-$\pi$ lower bound.
More generally two factors having different starts at most $M$
cannot agree for length $\epsilon M$ at sufficiently large $M$,
for any $\epsilon>0$, by the same maximal-gap estimate.
A finite prefix may be prepended without affecting these facts
(use a unique sufficiently late gap inside each long factor).

For the coefficient polynomial $A_N(z)=\sum_{n=1}^N d_nz^n$,
write it as a length-$N$ interval sum plus the indicator polynomial
of the defects. The triangle inequality, the elementary
Dirichlet-kernel $L^1=O(\log N)$ bound and Parseval give
$$
\|A_N\|_1\le O(\log N)+O(\sqrt{(\log N)^2})=O(\log N)
$$
on the probability-normalized unit circle. Its squared coefficient
norm is $\Theta(N)$. Similarly the 11-pair indicator has this
logarithmic $L^1$ bound and squared coefficient norm $\Theta(N)$,
since it differs from an interval indicator in only
$O((\log N)^2)$ positions. The 12 and 21 indicator polynomials
also have $O(\log N)$ norm simply by their sparse support,
but their own inverse-theorem normalization is smaller
($\log\|a\|_2^2=O(\log\log N)$). No small norm relative to
that latter normalization is claimed.

The actual coefficient functions in the control differ from the
single interval indicator in $O((\log N)^2)$ positions, which is
less than $N^\eta$ for every fixed positive $\eta$ eventually.
Thus even the full-function inverse theorem is compatible with
high change counts and strongly separated repeated factors
while a fourth recurrent pair is absent. The exact gap order,
stage counts and depth lower bounds were tested with 5,044
integer gaps through stage 100, without a digit scan.
The control also stays away from decimal endpoints, but is
**not** asserted to satisfy the full finite-prime Ridout inequalities
or the all-base actual-$\pi$ theorems. This is a separator for
the proposed Fourier/decimal-combinatorial deduction only.
Neither a suitable small $L^1$ bound for actual $\pi$, nor an
arithmetic contradiction from the progression approximation,
has been supplied. Do not retry with a different Fourier norm
or longer scan absent a genuinely target-dependent estimate.


## Positive lacunary interpolation with two missing endpoint runs (2026-12-27)

Status: `proof sketch`. The new [positive Hermite interpolation theorem,
§6](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf)
admits sparse frequency nodes but requires room for arbitrarily long
support intervals and allows a correction to the zero-frequency data.
An interpolant for a smooth density is not an interpolant for the
point mass at $\pi$: the latter's lacunary Fourier values have modulus
one and do not decay. Here is a compact-support, positive,
mass-normalized test of what even exact finite-order lacunary
moment information would supply; it uses only finite Fourier masks,
not the interpolation theorem as a black box.

Fix integers $D,H\ge1$. There is a nonatomic probability measure
$\mu$ with any prescribed finite $\pi$ prefix, satisfying all the
finite-prime inequalities almost surely, such that neither CW0 nor
CW9 holds anywhere on its support. Yet for every $1\le t\le D$,
integers $|a_i|\le H$, and arbitrary starts $n_i$ beyond the prefix,
$$
 \int \exp\left(2\pi i x\sum_{i=1}^{t}a_i10^{n_i}\right)\,d\mu(x)
 =\mathbf1_{\{\sum_i a_i10^{n_i}=0\}} .
$$
This is the Haar answer for every such joint Fourier moment, with
no upper bound on the gaps between the starts. Almost surely the
corresponding time averages also give the Haar answer. The measure
depends on $D,H$; the claim is not cancellation of all harmonics
on a single word-avoiding support.

**Finite positive mask.** Take $B=10^\ell$ and let $S_\ell\subset
\mathbb Z/B\mathbb Z$ consist of sums of at most $D+1$ terms
$c10^r$ with $|c|\le DH$, $0\le r<\ell$. The set is symmetric,
contains zero, and has size at most
$(1+(2DH+1)\ell)^{D+1}$. For sufficiently large $\ell$ there is an
$h$ coprime to 10 with $h,2h\notin S_\ell$: at most $3|S_\ell|$
residues can be excluded by these two conditions (multiplication
by 2 has fibers of size at most two), while $4B/10$ residues
are coprime to 10. Assign probability to the base-$B$ digit
$j=0,\ldots,B-1$ proportional to
$$
 \bigl(1-\cos(2\pi h j/B)\bigr)
 \bigl(1-\cos(2\pi h(j-(B-1))/B)\bigr).
$$
The only zeros are $0,B-1$. The discrete Fourier transform of this
nonnegative mask is supported on $0,\pm h,\pm2h$. After dividing
by its positive total mass, it annihilates $S_\ell\setminus\{0\}$.

Append independent blocks from this law after the fixed prefix.
No aligned block is $0^\ell$ or $9^\ell$; any run of $2\ell-1$
identical digits in the tail contains an aligned length-$\ell$
block. Thus zero and nine runs are uniformly bounded, and even
their unsigned long-run disjunction fails.

**Exact sparse moments.** It suffices to start at the beginning
of the block tail, after absorbing the fixed prefix into integer
phases. Put $K=\sum_i a_i10^{n_i}\ne0$ and let $v$ be the greatest
integer with $10^v\mid K$. The terms with $n_i<v$ sum to a multiple
of $10^v$ because all other terms and $K$ are divisible by it.
Their sum divided by $10^v$ has absolute value at most $DH$
(and is zero if there are no such terms). Hence $K/10^v$ is
a sum of at most $D+1$ terms of the indicated form with nonnegative
powers, now without a degree bound.
Write $v=q\ell+r$, $0\le r<\ell$. The first block with a possibly
nonintegral phase is block $q+1$; its discrete Fourier frequency is
$$
  K/B^q=10^r(K/10^v)\pmod B .
$$
This is nonzero, since $10\nmid K/10^v$, and belongs to $S_\ell$
by discarding powers at least $\ell$. Its expected phase is zero.
Independence of later blocks proves the displayed equality for
the whole expansion; the case $K=0$ is immediate. For time averages
with fixed relative starts, the block shift is ergodic on each of
the $\ell$ starting residues. Equivalently truncate the observable
to finitely many blocks, use the strong law on disjoint windows,
and then let the truncation length grow, by uniform continuity.
Intersect the full-measure conclusions over the countable
choices of lags and coefficients.

The law has the same relative-ball bound as in the
[packing argument above](#one-low-harmonic-can-vanish-under-the-same-ridout-bounds):
the allowed digits lie in $[1,B-2]$, so the first differing
block at depth $j$ separates values by at least
$2B^{-j}/(B-1)$. Support-centered balls are bracketed by
matching cylinders up to bounded depth slack. Descendant cylinder
mass decays geometrically in additional depth, because the
largest block probability is strictly less than one.
The disjoint-ball argument therefore gives every finite-prime
Ridout inequality almost surely, even after the fixed prefix;
nonatomicity discards the algebraic points.

The frequency mask and normalization step were checked for
$(D,H,\ell)=(1,3,3),(2,2,4),(2,3,5),(3,1,5)$ and 21,264
nonzero signed combinations with starts 0 through 11, using
exact modular arithmetic. This is not a Lean theorem.
It rules out finite-order bounded-harmonic moment information
alone as a route to unbounded endpoint runs or V1, even if
the moments at arbitrary gaps are known exactly. It does not
test the target-specific *four-pair* criterion, nor establish
any moment or recurrence in actual $\pi$. A viable use of
the new interpolation tools needs an independent estimate
on the point mass at $\pi$ or a target-dependent mass/support
constraint, not just a stronger null-packet construction.


### Radix-log samples do not reconstruct an Artin-null test

A second direct calibration of the same December 25 paper
(`proof sketch`, not Lean). Its §6 proposition "Reconstruction
from the samples", following Bondarenko--Radchenko--Seip, uses
samples at $(\log n)/2$ for **all** positive integers $n$.
One cannot replace those samples by just the decimal scales,
even if the samples at the actual $\pi$-shifted scales are added.

Put $T=(\log10)/2$, $\omega=2\pi/T$, $a=(\log\pi)/2$ and let
$\Gamma$ be the ordinates of the nontrivial zeta zeros, with
multiplicity. Enlarge it to $\Gamma'=\bigcup_{|j|\le3}(\Gamma+j\omega)$,
retaining maximum multiplicity at overlaps. This is symmetric
and has local multiplicity $O(\log(2+|u|))$ on unit intervals.
It avoids zero: $24/5<\omega<44/7$, so $\omega,2\omega$ lie below
the first positive ordinate, and $3\omega$ is between the first two.
The bounds on the ordinates are certified in the
[FLINT zero-isolation example](https://github.com/flintlib/flint/blob/4c9eadc8e339976c04b8dde1d774aceb4b47ec50/doc/src/acb_dirichlet/zeta-zeros.md)
(first two enclosures with certified indexing). The inequalities
for $\omega$ follow from $3<\pi<22/7$ and $2<\log10<5/2$.

For any $b>1/2$, construct an even smooth function $q>0$ of
exponential decay $b$ with Fourier zeros of the required
multiplicities at $\Gamma'$. This is the positive-majorant lemma
of the Artin paper, but also follows directly: sum independent
fair signs times $\pi/(2\gamma)$ for each positive node
$\gamma\in\Gamma'$, repeated according to its multiplicity.
The squared shifts are summable, so the sum exists almost surely
and in $L^2$. The inequality $\cosh(t)\le e^{t^2/2}$ and Fatou's
lemma give all exponential moments of its law. Convolve with
$e^{-b\sqrt{1+x^2}}$: every derivative decays at rate $b$ by the
exponential moment bound. Splitting off the finitely many signs
for any given node gives the corresponding Fourier cosine
factor to its full multiplicity, with an analytic remainder.

Now multiply by the even nonnegative mask
$$
 M(t)=(1-\cos\omega t)(1-\cos\omega(t-a))(1-\cos\omega(t+a)).
$$
The result $h=Mq$ is nonzero and smooth, and has the same decay
with all derivatives. Its Fourier transform is a linear
combination of translates by $j\omega$, $|j|\le3$, of the
transform of $q$, so all zeta-ordinate jets still vanish.
But $h(nT)=h(nT+a)=h(nT-a)=0$ for every integer $n$.

This nonuniqueness persists at fixed positive total mass:
replace $q(t)$ by $(q(t-s)+q(t+s))/2$ for any $s\ne0$, which
keeps all the needed zeros. If the two resulting masked functions
were proportional, division off the discrete zero set of $M$
and continuity would make the two $q$'s proportional everywhere.
Their equal integrals force equality, contradicting the different
Fourier transforms near zero (where $\widehat q$ is nonzero).
Normalize the two masked functions separately.

Thus even on positive normalized tests with every zeta-ordinate
jet fixed to zero, the samples at $10^n$ and $10^n\pi$ on the
logarithmic sampling scale do not determine the function.
This does not contradict the all-integer reconstruction theorem,
nor imply anything about the actual digits of $\pi$. It closes
only the direct sparse-sample replacement; an additional
target-dependent restriction on the test family is needed.
