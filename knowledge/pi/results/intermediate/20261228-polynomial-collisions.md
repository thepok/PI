# Collisions among four cubic or quartic polynomial values

**Label** — `proof sketch`. The mixed assertion below is an argument to
audit. In particular the reductions for quartics, the use of Fourier
sheaves and the passage from pair correlations to four distinct
polynomials are part of the argument here.

Suppose $P_i\in\mathbb Q[T]$ have the same leading coefficient and
degree $D\in\{3,4\}$. For $j\in\mathbb Q$ consider
$$
 P_1(a)+P_2(b)=P_3(c)+P_4(d)+j,\qquad 1\le a,b,c,d\le X.       \tag{1}
$$
Remove the two types of pairings matching the left variables to
the right variables by integer translations, where the corresponding
polynomials agree up to additive constants and the constants balance
$j$. For some $\kappa>0$ depending on the four polynomials
the remaining count is $O(X^2(\log X)^{-\kappa})$ uniformly in
$j$. Indeed, after clearing fixed denominators, only integral
shifts of polynomial size in $X$ need be considered. We use this
for [quadratic images of polynomial positions](20261228-polynomial-volume.md).

## One shape and the shift argument

For a **single polynomial** in positive arguments and zero shift use
[Wooley, Theorem 2](https://www.math.purdue.edu/~twooley/publ/2000%20sdcp.pdf#page=2)
for cubics, $O_\epsilon(X^{5/3+\epsilon})$. Its third affine plane
contributes only $O(1)$ positive solutions. For quartics use
[Browning, Theorem 1.3](https://arxiv.org/pdf/1306.6767#page=4)
with the [2024 correction](https://research-explorer.ista.ac.at/download/19051/19052/2024_IMRN_Browning.pdf),
$O_\epsilon(X^{11/6+\epsilon})$. Always clear denominators first.
For a single polynomial and nonzero shift [McGrath, Theorem 1.1](https://arxiv.org/pdf/2207.03595#page=2)
states $O_P(X^{2-1/(50D)})$ uniformly in the integer shift.
The proof here does not depend on that preprint. His
Theorem 1.2 requires a linear factor on one side and a no-line
condition on the other. It does not cover arbitrary mixed shapes.

Here is a separate argument for the shifted case. It applies also to
the signed quartic box below. It uses only an unshifted power saving
and the modular sieve in the next section. Use a range on which $P$
is injective, removing a bounded initial part of each ray if needed.
Write $r_X(t)$ for the integer difference counts. Then for some
$\delta>0$ the unshifted estimate gives
$$
 \sum_{t\ne0}r_X(t)(r_X(t)-1)\ll X^{2-\delta},\qquad
 \sum_t r_X(t)^2=O(X^2).
$$
Indeed in an equality of two nonzero differences only the repeated
ordered pair is a trivial solution. Off zero the counts therefore
differ from support indicators by $O(X^{1-\delta/2})$ in $\ell^2$
and are individually $O(X^{1-\delta/2})$. In a shifted correlation
at nonzero integer $j$, the terms at $0,j$ and the cost of replacing
both remaining counts by indicators total $O(X^{2-\delta/2})$ by
Cauchy–Schwarz. It remains to separate the supports.

Use sufficiently large primes $p\equiv1\bmod D$ not dividing $j$
after clearing denominators. Write $f(y)$ for the number of roots
of $P(x)=y$ over $\mathbb F_p$ and $R(t)=\sum_y f(y)f(y+t)$.
Put $m=(p-1)/D$. The moments $\sum_y y^i(f(y)-1)$ in the field
vanish for $0\le i<m$, and the moment at $m$ is minus the $m$th
power of the leading coefficient. This follows by summing $P(x)^i$
over the field. Thus $f-1$ is supported at at least $m+1$ points
by Vandermonde inversion, giving $R(0)=p+\sum_y(f(y)-1)^2\ge p+m+1$
over the integers.

Among the first $(D-1)^2+1$ positive multiples $kj$ there is one
outside the differences of critical values over the algebraic
closure of $\mathbb F_p$. The curve $P(x)-P(y)=kj$ is smooth,
including at infinity by the leading form, hence geometrically
irreducible by Bézout. The [Hasse–Weil bound](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0010437X00000208#page=1)
gives $R(kj)=p+O_D(\sqrt p)$. Now
$2(R(0)-R(t))=\|f-f(\cdot+t)\|_2^2$, so the triangle inequality
gives $R(0)-R(j)\gg_D p$. Already at residue zero the two difference
laws $R(t)/p^2,R(t-j)/p^2$ satisfy (2) below. Only $|j|\ll X^D$
is relevant since other shifts give no solutions.

## A quantitative sieve for mixed shapes

In any partition of (1) into two pairs, put the two signed sums on
opposite sides, including the shift on the appropriate side. Denote
their value laws modulo $p$ on independent uniform inputs by
$\mu_p,\nu_p$. Each atom is at most $D/p$. A useful local condition is
$$
          \sum_y(\mu_p(y)-\nu_p(y))^2 \ge c/p^2                \tag{2}
$$
with fixed $c>0$. For fixed shifts and a qualitative conclusion,
primes with divergent reciprocal sum suffice. Indeed the affinity
$\sum_y\sqrt{\mu_p(y)\nu_p(y)}$ is at most $1-c' /p$ by factoring
the difference of squares. For any fixed finite product of these
primes, each residue contains at most the smaller of the two pair
counts in common support points. Divide by the number of input pairs in the box and let $X$ grow
(using the larger box size if necessary).
By the Chinese remainder theorem the limsup of the normalized
support intersection is bounded by the product of those affinities.
Taking more primes gives $o(X^2)$.

We give a quantitative version to allow errors in the positions.
Set $L=\log\log X$, $m=\lfloor\eta L\rfloor$ with small fixed
$\eta>0$. Suppose (2) holds on a set of primes up to
$Z=X^{1/(10m)}$ with reciprocal sum at least $c_0 L$. The set can
vary with the shift and $X$. Write
$$
 g_p=\frac{\mu_p-\nu_p}{\mu_p+\nu_p},\qquad
 r_p=\frac12\sum_y\frac{(\mu_p(y)-\nu_p(y))^2}{\mu_p(y)+\nu_p(y)},
 \qquad R=\sum_p r_p\gg L ,
$$
using zero at a common zero. Under the two laws $g_p$ has mean
$r_p$ and $-r_p$ respectively, with second moments at most $2r_p$.
Split any common integer values according to the sign of
$\sum_p g_p$ evaluated at those values. For each value at least one
side deviates from its mean by at least $R$.

For independent residues with the laws of either side, let $Y$
be the sum centered by its corresponding mean. For $|\lambda|\le1$
we have $\mathbb E e^{\lambda Y}\le e^{C\lambda^2 R}$ by Taylor's
formula, since each centered term is bounded by two. With
$\lambda=\sqrt{m/R}\le1$, expansion of $\cosh(\lambda Y)$ gives
$$
          \mathbb E Y^{2m}\le (C' m R)^m .
$$
For uniform input pairs from the actual box the moment differs
by $o(1)$. Each term in the expansion uses a product of distinct
primes at most $Z^{2m}=X^{1/5}$, so the two input residues are
within $O(X^{-4/5})$ of uniform in total variation. Uniform residues
have exactly the required independence. Sum the error over at most
$Z^{2m}$ terms bounded by $2^{2m}$. Markov's inequality at $R$
now bounds the number of common support points by
$$
       O(X^2(\log X)^{-\kappa})
$$
for some $\kappa>0$, choosing $\eta$ so small that $C'm/R\le1/2$.

In the applications we have (2) at every sufficiently large prime
of a fixed reduced progression, possibly after choosing one of
three partitions at each prime. The prime number theorem for
that progression and partial summation give reciprocal sum
$\gg L$ up to $Z$, also after removing primes below $(\log X)^2$
and all divisors of any nonzero integer of polynomial size in $X$.
Those divisors above the cutoff cost $O(1/\log X)$ in reciprocal
weight. Select the partition of greatest remaining weight.
The lower bound constant for $R/L$ can be chosen independently of
fixed $\eta$ since $\log\log Z\sim L$.

## Normalizing and choosing a partition

For $D=3,4$ normalize to monic polynomials and depress them by
rational translations. Drop constants when classifying shapes.
Use the following list.

* Cubic $x^3+A x$ has shape $A$.
* Quartic $x^4+A x^2+B x$ has shape $(A,B^2)$.

When using one shape, clear all translated inputs by the same
positive integer dilation, rescaling the output by its $D$th power
so that all new coefficients are integral. Cubic inputs are on the
positive ray after dropping a bounded initial segment. For quartics
use either sign of the argument to absorb the sign of $B$. Fold
even quartics onto the positive ray. Bounded initial segments cost
$o(X^2)$ throughout. For example any fixed coordinate costs
$O(X^{3/2})$ by Cauchy–Schwarz since each two-input representation
function has squared norm $O(X^2)$ by ordinary unshifted one-polynomial
energy and Cauchy–Schwarz on the two difference counts.

For quartics with $B\ne0$ we need the zero-shift bound for a single
polynomial with **signed** inputs. The short adaptation of Browning
below supplies it. With this understood, all four of one shape are
handled by the one-polynomial results, including the shift
sieve on the signed box. For injectivity, a fixed nonzero difference
of a non-even depressed quartic has only finitely many signed
representations. On opposite rays equality up to a fixed constant
requires opposite arguments eventually, impossible for $B\ne0$.
The same reasoning gives injectivity after discarding bounded
arguments. Diagonal matches back in the original arguments have
positive slope and yield exactly the removals in (1).

For the remaining case let
$$
 W_i(t)=p^{-1/2}\sum_{x\bmod p}e_p(tP_i(x)),\qquad
 T_i(t)=|W_i(t)|^2,\qquad t\in\mathbb F_p^\times .
$$
Here primes are large enough for good reduction. We need two local
facts, proved below on primes $p\equiv1\bmod3$ for cubics and
$p\equiv3\bmod4$ for quartics. Expectations use uniform nonzero $t$.

1. For different shapes $\mathbb E(T_i-T_k)^2\gg1$.
2. Every subsequential limiting law of $T_i$ gives zero mass to
   zero, with the possible exception of pure cubics. For a cubic of
   nonzero shape the law has no atoms. For a pure cubic all limiting
   laws have at most three atoms and positive mean.

**Controlling multiplicity.** For different shapes the laws of
$P_i(a)-P_i(a')$ and $P_k(b)-P_k(b')$ satisfy (2) by Parseval
since their Fourier transforms at nonzero $t$ are $T_i(t)/p$
and $T_k(t)/p$. Reversing either difference has no effect.
The nonzero integer difference counts are each within
$O(X^{1-\delta/2})$ in $\ell^2$ of indicators by the single-polynomial
result. Thus the sieve and Cauchy–Schwarz bound their nonzero
cross-correlation at zero shift by $O(X^2(\log X)^{-\kappa})$.
By injectivity this counts exactly the ordered pairs of distinct
representations of a signed mixed sum, summed over all values.
Consequently these mixed counts are within
$O(X(\log X)^{-\kappa/2})$ in $\ell^2$ of indicators.

For same-shape pairs the single-polynomial bound gives the analogous
approximation by functions bounded by two, except for equal-input
cancellations in differences. Indeed work on the common input grid,
where a sum has at most the two permutations outside the counted
collisions. More explicitly, excess above two has squared norm
bounded by the number of ordered collisions outside permutations.
Restriction to the given progressions can only reduce the excess.

Every pair count after removing such cancellations is therefore
$O(1+X(\log X)^{-\kappa/2})$ pointwise, reducing $\kappa$ as needed.
A cancellation fixes the other pair's value, so costs
$O(X+X^2(\log X)^{-\kappa/2})$ unless both pairs cancel. The latter
case is exactly a removed pairing, since cancellations match opposite
signs and the balanced shift. With these terms removed, all pair
counts have norm $O(X)$ in $\ell^2$. Thus in any partition we may
replace the counts by their truncations at two with total error
$O(X^2(\log X)^{-\kappa/2})$ by Cauchy–Schwarz. The support
intersection estimate now suffices.

**Choosing a pairing.** Take all three partitions $ij\mid kl$.
Parseval and the reverse triangle inequality give
$$
 \sum_y(\mu_p(y)-\nu_p(y))^2
 \ \ge\ \frac{p-1}{p^3}\,
 \mathbb E\left(\sqrt{T_iT_j}-\sqrt{T_kT_l}\right)^2 .
$$
The sum of these three expectations stays bounded below when at
least two shapes differ. Otherwise pass to a limiting joint law on
the compact box $[0,(D-1)^2]^4$, by Weil. In the limit each product
equals its complementary product almost surely. Thus either all four
coordinates are equal or at most one is nonzero. If all marginals
have no atom at zero, this contradicts fact 1. With both pure and
nonpure cubics present, a pure coordinate is positive with positive
probability, and a nonpure one is positive almost surely. They would
then agree at one of finitely many positive values with positive
probability, contradicting fact 2. Thus at every sufficiently large prime in the progression
one of the three pairings satisfies (2) with a uniform constant.
This proves the claim given the two local facts.

## The two local facts

We give details since applying a theorem for pairwise inequivalent
Sidon–Morse polynomials directly would miss several cases.

Use the Fourier sheaf of the trace-zero part of the polynomial
cover $x\mapsto f(x)$, with the normalization giving trace $W_f$
on $\mathbb G_m$. All isomorphisms below are geometric unless
specified. [Kowalski–Soundararajan, §5 through (5)](https://arxiv.org/pdf/2107.06527#page=13)
give the construction and the trace formula used here. The sheaf
is pure of weight zero on $\mathbb G_m$, of rank $D-1$. Its
monodromy at zero consists of the nontrivial $D$th-root characters.
On wild inertia at infinity the summands are the Artin–Schreier
characters indexed by critical values, each critical point counted
with multiplicity as a root of $f'$. Indeed the original cover is
tame for $p>D$, with a single $D$-cycle at infinity. At a finite
critical point of index $e$ its nontrivial tame characters are the
$e-1$ nontrivial $e$th-root characters. Apply [Katz, 7.4.1–4 including the middle extension case 7.4.2](https://web.math.princeton.edu/~nmk/wholebookcorrms.pdf#page=214)
for stationary phase and the tame local transform, and
[7.5.4(6)](https://web.math.princeton.edu/~nmk/wholebookcorrms.pdf#page=221)
at zero. This description allows repeated critical points.

We use two consequences of the trace formula with Deligne's bounds.

* For geometrically irreducible pure weight-zero sheaves of bounded
  conductor on $\mathbb G_m$, the normalized trace inner product is
  $O(p^{-1/2})$ for geometrically inequivalent sheaves and
  $1+O(p^{-1/2})$ for a sheaf paired with itself. This is the same
  argument as equation (5) cited above applied to the Hom sheaf.
  Our fixed tensor constructions have bounded conductors by the
  displayed inertia description, with breaks at most one.
* If the connected geometric group contains $\mathrm{SL}_r$ in its
  natural representation, $r=2,3$, then $|\mathrm{tr}|^2$ tends in
  law to $|\mathrm{tr}\,U|^2$ for Haar $U\in\mathrm{SU}_r$.
  Indeed for every fixed moment apply that trace formula to
  $(V\otimes V^\vee)^{\otimes k}$. Its $\mathrm{SL}_r$-invariants
  are fixed by all of $\mathrm{GL}_r$, since scalars act trivially.
  Thus Frobenius acts trivially there, and the dimensions are the
  stated compact-group moments. The variables are bounded, and the
  limiting law has no atoms since the trace norm squared is a
  nonconstant real analytic function on this connected group.

For a **nonpure cubic**, the cover has group $S_3$ by transitivity
and a transposition at a simple critical point. Its trace-zero part
is irreducible. The Fourier sheaf has connected group containing
$\mathrm{SL}_2$ by [Katz, 7.9.4 and 7.9.6](https://web.math.princeton.edu/~nmk/wholebookcorrms.pdf#page=234)
applied with two distinct simple critical values. The character of
the trace-zero endomorphism sheaf is $T_A-1$. This sheaf is
irreducible because the adjoint representation of $\mathrm{SL}_2$
is irreducible. Its wild characters have parameters $0,\pm 2v$
where $v^2=-4A^3/27$. These sets differ for different nonzero
rational $A$ at all large primes. Orthogonality thus gives fact 1
with limit 2 for two such shapes. For $A=0$, $p\equiv1\bmod3$,
$W_0$ is constant on the three cosets of cubes. Moreover
$\mathbb E T_0=2$ by Parseval since
$\#\{x^3=y^3\}=3p-2$. This gives both facts by comparison with
the mean $1+o(1)$ in the nonpure case.

For a **quartic with $B\ne0$**, the cover has group $S_4$.
Indeed a decomposition into quadratics would make the centered
polynomial even. Imprimitivity would give such a decomposition by
the intermediate cover and Lüroth's theorem, since the pole is unique.
At least one critical point is simple, and two distinct critical
points with the same value would make $f-c$ a product of two squared
linear factors, again even after centering. There is therefore a
transposition. A primitive group with a transposition is symmetric.
The trace-zero representation is irreducible, as is its Fourier
transform by Fourier inversion for simple middle extensions
([Katz, 7.3.8](https://web.math.princeton.edu/~nmk/wholebookcorrms.pdf#page=212)).

The three wild characters have multiplicities either $1,1,1$ or
$2,1$. By [Katz, 7.9.5](https://web.math.princeton.edu/~nmk/wholebookcorrms.pdf#page=235)
this excludes Kummer induction. By [Katz, 7.2.6(4)](https://web.math.princeton.edu/~nmk/wholebookcorrms.pdf#page=205)
the connected group acts irreducibly for $p>7$. Its derived group is
therefore $\mathrm{SL}_3$ or the image of $\mathrm{SL}_2$ in its
symmetric square, by the classification of irreducible semisimple
representations of dimension three. The latter preserves a quadratic
form up to scalar even under its normalizer. Its wild characters would
then be symmetric about some center, impossible for multiplicities
$2,1$. In the distinct case such symmetry would make their mean
$-A^2/6$ a critical value. But the discriminant of
$x^4+Ax^2+Bx+A^2/6$ is
$$
          8A^6/27+20A^3B^2-27B^4.
$$
This is nonzero over $\mathbb Q$ since the corresponding quadratic
in $A^3/B^2$ has nonsquare discriminant $432$, so it stays nonzero
for all large primes. This proves the claimed $\mathrm{SL}_3$ input.

If two such quartics have isomorphic trace-zero endomorphism sheaves,
then their rank-three Fourier sheaves agree up to a rank-one twist
and possibly duality. Indeed an intertwiner conjugates their
projective images, both Zariski dense in $\mathrm{PGL}_3$ acting by
the adjoint representation. Automorphisms of $\mathrm{PGL}_3$ are
inner or inner composed with inverse transpose. The remaining scalar
ratio is a rank-one character. It is unramified at zero since the
three nontrivial fourth-root characters are preserved by no nontrivial
multiplicative shift. At wild infinity it must be a character with
parameter the difference of two of the critical values, using their
negatives on dualizing. After removing that linear Artin–Schreier
twist the character is lisse on the affine line and tame at infinity,
hence trivial. Compare the twist argument in
[Kowalski–Soundararajan, proof of Proposition 6.6](https://arxiv.org/pdf/2107.06527#page=19).

By Fourier inversion, undoing the possible duality by negation and
the twist by translation of the output, the two trace-zero permutation
representations are equivalent. Here the transforms are middle
extensions and their restrictions to $\mathbb G_m$ suffice. These
representations of $S_4$ are faithful, so the two covers have the
same Galois closure and equivalent actions, since $S_4$ has only
inner automorphisms. An isomorphism of their source projective
lines fixes the unique pole. Consequently $g(x)=\pm f(mx+n)+c$
over $\overline{\mathbb F}_p$. Centering gives $n=0$, and comparing
linear coefficients gives $m=\pm B_g/B_f$. For arbitrarily large
primes the leading relation $\pm m^4=1$ must therefore hold over
$\mathbb Q$, forcing the plus sign and $m=\pm1$. This gives identical
shapes. Thus for different shapes the two adjoints are inequivalent
at all large primes, and orthogonality again gives fact 1 with
limit 2. Each has mean $\mathbb E T=1+o(1)$.

For an **even quartic** with $A\ne0$, writing $\chi$ for the
quadratic character gives the decomposition
$$
 W_A(t)=G_A(t)+V_A(t),\quad
 G_A(t)=p^{-1/2}\sum_y e_p(t(y^2+Ay)),\quad
 V_A(t)=p^{-1/2}\sum_y\chi(y)e_p(t(y^2+Ay)).
$$
Here $G_A$ is rank one of modulus one. The rank-two part $V_A$
is the Fourier transform of the pushforward of the quadratic
Kummer character by $y\mapsto y^2+Ay$. That pushforward is
irreducible since its two conjugate characters, ramified respectively
at $0$ and $-A$ in the source affine line, are distinct. Its two
finite drops at $0,-A^2/4$ are each one, the former from Kummer
ramification and the latter from the simple branch point.
Thus [Katz, 7.9.6](https://web.math.princeton.edu/~nmk/wholebookcorrms.pdf#page=235)
applies with $r=2$. Write $H_A=V_A/G_A$ for the rank-two twist.
Its wild parameters are $0,A^2/4$. We have
$$
 T_A=2+\operatorname{tr}(\mathrm{Ad}\,H_A)+H_A+\overline{H_A},
$$
where $H_A$ also denotes its trace and $\mathrm{Ad}$ denotes
trace-zero endomorphisms. All three nonconstant terms are
irreducible, and the two rank-two terms are inequivalent by the
wild parameters. The mean is $2+o(1)$. The limit gives no mass to
$T_A=0$ since that would require $|V_A|=1$, excluded by continuity
of its limiting law. For $A'\ne\pm A$ the rank-two terms for $A'$
have different wild parameters even after dualizing, since $A,A'$
are rational. Orthogonality to all rank-three terms too gives fact 1.
For $A'=-A$, $H_{-A}=-H_A$ exactly since $p\equiv3\bmod4$, and
the same estimate follows by the two rank-two terms. Finally for
$x^4$ the value distribution equals that of $x^2$ on these primes,
so $T_0=1$ identically. The mean separates it from the other even
shapes and the nonzero adjoint variance separates it from non-even
quartics. This proves both facts.

## Signed inputs for the one-quartic bound

Here are the changes to [Browning's proof, §3](https://arxiv.org/pdf/1306.6767#page=6)
for $f(x)=x^4+ax^2+bx$ with $b\ne0$ on $[-B,B]$. Use the
[corrected sieve and Lemmas 1.2–1.3](https://research-explorer.ista.ac.at/download/19051/19052/2024_IMRN_Browning.pdf#page=2)
throughout. The original estimate at frequency zero for the second
moment was incorrect. The correction recovers the full stated exponent.
First the total energy is $O(B^2)$ even on this box, by applying
his positive theorem to $f(x)$ and $f(-x)$ and Cauchy–Schwarz
to the mixed energy. Equivalently use the triangle inequality for
the $L^4$ norm of the exponential sums. A bounded number of fixed
arguments cost $O(B^{3/2})$ by Cauchy–Schwarz. Remove small arguments
to ensure injectivity as above.

In (3.1) choose the side ordering to have $v_1>0$, swapping
$(y_1,y_2)$ with $(y_3,y_4)$ if necessary. A zero $u_1$ or $v_1$
implies a diagonal. A zero $u_2$ or $v_2$ costs $O(B^{3/2})$ by
Cauchy–Schwarz against the full difference counts, since
$f(y)-f(-y)=2by$ gives distinct differences. The case $u_1=v_1$
is either diagonal or bounded by the positive definite quadratic
form on p. 6. Use positive gcds in (3.2), keeping $\rho>0$ and
allowing either sign for $r,s,\sigma$. The restriction
$h_2s\ne\sigma$ need not be imposed. Indeed $h_2\mid 2b$ gives
$h_2=O(1)$ and $c\ne0$. For fixed $h_1,h_2,\rho,r$ the cubic in
$s,\sigma$ is absolutely irreducible whenever $r\ne h_2\rho$.
A possible line must have $\sigma=\lambda s$ by comparing degree
two and then $rc=\rho h_2 c$ by constants. This verifies the
part of Lemma 3.1 needed here. In detail the large-$h_1$ contribution
is $O_\epsilon(B^{1/3+\epsilon}\sum_{h_1>H}(B/h_1)^2)$ by
Bombieri–Pila. The bounded-$|A|$ case fixes $h_1h_2\rho=O(1)$
in Browning's notation, costing $O_\epsilon(B^{4/3+\epsilon})$.

For Lemma 3.2 use all integer $\sigma$ as in (3.10) and the displayed
sum following it, allowing a factor three for the roots. Split the
$r,s$ ranges into four signed boxes. The complete sums are unchanged.
In the corrected analogue of [equation (3.16)](https://arxiv.org/pdf/1306.6767#page=12)
each affected interval transform $\Gamma(L,m)$ becomes
$\Gamma(L,-m)$, with unchanged zero mode and unchanged absolute
value at each frequency. The subsequent complete-sum estimates
and the corrected zero-mode bound therefore apply unchanged.
Take $Q=B^{1/6}$ and $H=B^{1/2}$ as in Browning. This supplies the signed
$O_\epsilon(B^{11/6+\epsilon})$ bound outside permutations.

The application here is a bound on collisions of sums of polynomial
locations. It supplies no prescribed digit or word of $\pi$.
