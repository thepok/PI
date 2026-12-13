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
