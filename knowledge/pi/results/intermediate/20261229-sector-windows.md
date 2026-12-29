# Quadratic products in every interval beyond the square-root scale

**Label** — `proof sketch`, conditional on the usual grand Riemann
claim for $\mathrm{GL}_1$ over number fields. In classical terms
we use RH for $\zeta$ and GRH for unitary Hecke characters of
one fixed imaginary quadratic field, with arbitrary angular type
and bounded finite conductor. These are instances of the mathematical
content assumed for the
[grand Riemann clauses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L132-L137)
via the classical identification of $\mathrm{GL}_1$ automorphic
characters with idèle class characters. No verification of that
library or formal comparison of definitions is asserted.

Take a bilinear product $w=Axy+Bx+Cy+F$ as in
[polynomial products](20261229-polynomial-products.md), with
$A\ne0$, rational coefficients and two irrational degree-two
morphic digit models in base $b$. There are fixed $c,\kappa,C_1>0$
such that for all large $N$ and **every** integer window
$[N,N+W)$ with $W\le N$, put
$$
 R=\log\frac{W}{\sqrt N\log N},\qquad
 L_s=\frac{(\log R)^{2/3}}{(s+1)^{1/3}},\qquad
 D_s=\frac{\exp(\kappa L_s-C_1s^3\log(2s))}{\log N}.
$$
For $R$ above a fixed threshold and
$1\le s\le c(R/\log R)^{1/3}$, **each** word of length $s$
has at least $W D_s$ starts in this window. This allows up to
$\sqrt W D_s$ digit substitutions through $2N$ in each input
and arbitrary later digits.

* Each fixed word occurs in every window of length
  $C_{\rm word}\sqrt N\log N$ in the unedited product.
* For $W\ge N^{1/2+\epsilon}$ and any fixed $\eta>0$ the length
  reaches $c_{\epsilon,\eta}(\log N/\log\log N)^{1/3}$ with
  count at least $W N^{-\eta}$ by decreasing the constant.
* In the same windows put $T=\log\log N$. Through length
  $c_\epsilon T^{1/5}/(\log T)^{3/10}$ we retain the density
  $\exp(\kappa' T^{2/3}/(s+1)^{1/3})/\log N$.
  Indeed $s^{10/3}\log(2s)\ll T^{2/3}$ with an arbitrarily
  small constant. This extends the growing range of
  [quadratic frequency](20261229-quadratic-frequency.md).

If $\pi$ has the required model with these edits, take
$x=y=\pi$ for a conclusion on $\pi^2$. The model and any
direct prescription of digits of $\pi$ remain open.

## Two consequences of the zero hypothesis

Here are details on uniformity. Use the ordinary
[Hecke functional equation](https://people.maths.ox.ac.uk/horawa/L-functions.pdf#page=13)
with the completed functions of order one after removing poles.
For an imaginary quadratic character of pure angular type $k$,
the archimedean factor is proportional to
$(2\pi)^{-z}\Gamma(z+|k|/2)$. For the Riemann zeta function
use $k=0$ and its usual real factor. Write $\Lambda_K$ for
the ideal von Mangoldt function and $\xi$ for the character.
For fixed smooth $g$ of compact support in $(0,1)$, $1\le Y\le X$,
$$
 \sum_{\mathfrak a}\Lambda_K(\mathfrak a)\xi(\mathfrak a)
 g((N\mathfrak a-X)/Y)=
 \mathbf1_{\xi=1}Y\int g+
 O_g(\sqrt X\log(2X(2+|k|))).                                  \tag{1}
$$
For fixed smooth $f$ of compact support in $(1,\infty)$ and real $t$,
$$
 \sum_p (\log p) f(p/X)(p/X)^{it}
 = X\int f(v)v^{it}\,dv+O_f(\sqrt X\log(2X(2+|t|))).           \tag{2}
$$

For completeness the number of zeros at heights in $[u,u+1]$
is $O(\log(2+|u|+|k|))$. In the real part of the logarithmic
derivative of the pole-cleared completion, Hadamard factorization
gives $\sum_\rho\Re(1/(z-\rho))$ plus a real constant.
The constant vanishes by evaluating on the critical line off
the zeros, using GRH and reflection to the complex conjugate.
At $2+iu$ all summands are positive and those in the indicated
interval are bounded below. The Euler product and Stirling
give the bound, uniformly since the finite conductors are bounded.

Apply Mellin inversion to the negative logarithmic derivative
and shift from $\Re z=2$ to $-1/4$. For (1) the Mellin transform
on this strip is
$O_g(X^{\Re z}\Delta(1+\Delta|\Im z|)^{-3})$, $\Delta=Y/X$,
by integration by parts. For (2) use $\Delta=1$ and replace
$\Im z$ by $\Im z+t$. The pole gives the displayed integral,
and the zero count gives the stated errors by summation on the
critical line. The line at $-1/4$ costs less by the functional
equation and Stirling, with at most a bounded residue contribution
at zero. Horizontal sides may be taken to infinity at heights
avoiding zeros by inverse squared logarithmic distance, since
subtracting the logarithmic derivative at $2+iu$ in the Hadamard
formula bounds the distant-zero contribution by
$O(\sum_{|\Im\rho-u|>1}|\Im\rho-u|^{-2})$.
Omitting finitely many Euler factors costs $O(\log X)$.
Prime powers of exponent at least two, and degree-two prime
ideals in (1), cost $O(\sqrt X\log X)$ by direct counting.
This proves both estimates.

For the single form of the two models use the same imaginary
quadratic field and coordinate congruences as in
[simultaneous rotations](20261228-multiple-scales.md#rotating-several-forms-at-once).
Take a fixed integer modulus multiple of $2m_0$, increasing it
to eliminate nontrivial units congruent to one. The number of
usable prime norms in $(X,X+Y)$ admitting a generator congruent
to one with angle of magnitude below $\omega$ is
$$
             \gg \omega Y/\log X
 \quad\text{if}\quad X^{-1}\le\omega\le1,\quad
             \omega Y\ge C_2\sqrt X\log X.                    \tag{3}
$$
Indeed on the identity ray class the generator is unique and
its angle gives a circle character. Extend each integer power
to the ideal group by choosing roots successively along cyclic
extensions of the finite ray class quotient. These Hecke
characters have finite conductors dividing the fixed modulus.
Use ray class orthogonality and a nonnegative smooth angular bump
supported in $(-\omega,\omega)$ with coefficients bounded by
$O(\omega(1+|k|\omega)^{-3})$ and constant term comparable to
$\omega$. Only frequency zero can give a principal character
since the allowed generators have dense angles. Sum (1) with
a fixed nonnegative nonzero $g$ to get a positive main term
of order $\omega Y$ and total error $O(\sqrt X\log X)$.
Each rational prime accounts for at most two ideals.

## A product with prescribed leading digits

Put $\ell=s+1$. For sufficiently large fixed $C_3$ and every target modulo one
we can approximate it within $e^{-C_3\ell}$ by
$\log_b\prod_i m_i$ with $O(\ell)$ primes $m_i\asymp\ell^2$,
allowing repetition. Indeed choose a nonnegative smooth $f$
as in (2) so $e^u f(e^u)$ is the convolution of the indicator
of $[0,\log b]$ with a nonnegative nonzero smooth bump supported
in $(1,2)$. Thus the integral in (2) vanishes for
$t=2\pi k/\log b$ at every nonzero integer $k$.
Choose $X=C_4\ell^2$ and sample primes with weights
$(\log p)f(p/X)$. By (2) the normalized Fourier coefficients
of $\log_b p$ are at most $1/2$ in magnitude for
$1\le |k|\le e^{2C_3\ell}$ by taking $C_4$ sufficiently large.
For $\lceil C_5\ell\rceil$ independent choices this bound is
raised to that power. The Erdős–Turán inequality gives discrepancy
$O(e^{-2C_3\ell}+C_3\ell 2^{-C_5\ell})$, sufficient upon enlarging
the constants.

Follow the notation of quadratic frequency for $B_0,S(a_0)$,
the cell midpoint $z_*$ and $\rho=b^{-B_0(s+1)}/4$.
Set $p=\lfloor\lambda L_s\rfloor$ with small fixed $\lambda>0$,
$C_*=2^{p+1}S(a_0)$ and $z=1+z_*$ if $C_*>0$, $2-z_*$ otherwise.
Apply the approximation to $\log_b(z/|C_*|)$ with $C_3$
large. Some integer $h=O(p+\ell\log(2\ell))$ satisfies
$$
  \left||C_*| b^{-h}\prod_i m_i-z\right|<\rho/4,
                \qquad b^{-h}<\rho/100.
$$
Fix this $h$ for every center of the requested word. The second inequality follows by taking $C_5$ large enough.
By (3) assign distinct split primes $P_i$ of size
$Z=C_6\ell^{12}$ with angle below $\delta/\ell^4$ times
a sufficiently small fixed constant. This is possible since
$Z^{1/2}\ell^{-4}\gg\log Z$ for large $\ell$, and we can
increase $C_6$ for bounded $\ell$. Thus all rotations for
$H_1=a_0\prod P_i^{m_i-1}$ cost at most $\delta$ in angle,
$\sum 1/P_i=O(1)$ and
$\log H_1\ll s^3\log(2s)$. Choose $C_1$ large enough
that this last bound is at most $C_1s^3\log(2s)/2$,
then $c$ small enough to make it at most $R/4$.

## Many centers in the short window

For $p>0$ take $p$ additional split primes from
$\exp((\log R)^4)<P\le\exp(\sqrt R)$ with angles below
$\delta/U$, $U=C_7\sqrt{p(s+1)}$. This pool is disjoint from
the first one. By (3) on dyadic intervals the reciprocal sum
is $\gg (\log R)/U$. Indeed $p>0$ implies $s+1\ll(\log R)^2$.
As in quadratic frequency, taking $\lambda$ small ensures
$$
                 \sum_H H_1/H\ge 4^p
$$
over products $H$ of $H_1$ with unordered sets of $p$ distinct
additional primes. For $p=0$ take just $H=H_1$. In all cases
$\log H\le R/2$ by increasing the fixed threshold on $R$.

For each $H$ use (3) with fixed angle $\delta$ and
$$
 X=D(N+W/3)/H,\qquad Y=DW/(3H).
$$
Here $D$ is the fixed floor denominator. We have
$Y\gg\sqrt N\log N$, $\log X\asymp\log Y\asymp\log N$,
so there are $\gg Y/\log N$ final primes $q$.
They exceed all earlier primes. The centers $l=\lfloor Hq/D\rfloor$
are distinct by factorization and the fixed congruences modulo $D$.
The norm contributes $B_0 C_*\prod_i m_i$ with relative error
at most $\rho/8$ by the independent signs argument in quadratic
frequency, taking $C_7$ large. Explicitly at most
$2\exp(-C_7^2(s+1)/2)$ of the extra allocations exceed $\delta$
in absolute angle. All others preserve every quadrant at $a_0$
for $3\delta$ small enough. The bad allocations cost only a fixed
multiple of their fraction since the starting total is nonzero
and the starting shell finite.

Use the [isolation and tail proof](20261229-growing-quadratic-words.md#growing-gaps-around-the-selected-norms)
with radius $2h+\lceil10\log_b\log N\rceil+10=o(\sqrt{\log N})$.
In the prime upper sieve use level $Y^{1/10}$ and replace the
interval length by $Y$ throughout the main term. The remainder
is $O(Y^{8/10})$ per displacement and
$\prod_{P\mid H}(1-1/P)^{-1}=O(1)$. In the divisor estimate
the cutoff is $O(\sqrt N)$ and for $0<|j|\ll\log N$ the sum
over $X<q<X+Y$ of representation counts at $Hq+j$ is
$O(Y\log^2 N+\sqrt N)$ using $(H,j)\le |j|$.
Thus per $H$ all but $o(Y/\log N)$ candidates have no other
represented norm within the radius and have future absolute
tail in units at $l$ at most one. Altogether at least
$\gg W4^p/(H_1\log N)$ centers remain.

The integral error coefficients in $[N,N+W)$ have absolute
sum $O(\sqrt W+E\sqrt W+E^2)$ for $E$ edits in each input.
Each translated quadratic row has $O(\sqrt W)$ terms in any
such interval by the square-root difference bound. The surviving
centers are separated by more than $h$, so an error in $(l-h,l]$
removes at most one. Future absolute error tails greater than
one remove at most a constant times this same sum by geometric
summation over distinct centers. Terms beyond the window are
negligible by the interior margins and polynomial coefficient
bounds. These losses are below half the guaranteed count for
$E\le\sqrt W D_s$ by taking $\kappa<\lambda\log(4)/2$
and $C_1$ large. Here $\sqrt W\log N\,H_1/W=o(1)$
uniformly since $H_1\le e^{R/4}$.

The central value is within $\rho/4$ of the target modulo one
before the relative perturbation, and its magnitude is bounded
by three. The two tails together cost at most $2b^{-h}/B_0$.
Earlier digits add an unknown translate $j/B_0$ modulo one.
The translated cells therefore give the requested word at the
corresponding offset inside the window. Each start arises at most
$B_0$ times, proving the bound after the same constant choices.

## A power of the logarithm when the full shell survives

Suppose at some fixed positive norm $a_0$ the sum of periodic
weights on the **full plane** is nonzero, including both axes.
This holds for nonnegative nonzero row products, in particular
for the square of a series of ones at the pentagonal positions.
Here the same result holds for
$$
             s\le c_8(\log R/\log\log R)^{1/3},\qquad
             D_s'=R^{\kappa_8}/\log N,
$$
with small positive fixed $c_8,\kappa_8$. Thus for
$W\ge N^{1/2+\epsilon}$ the lower bound is
$\gg_\epsilon W/(\log N)^{1-\kappa_8}$, and the same density
factor multiplies $\sqrt W$ in the edit allowance. The input
hypothesis for $\pi^2$ is now correspondingly more restrictive.

Replace $S(a_0)$ in the leading-digit construction by one quarter
of the full sum. Take $p=\lfloor\lambda\log R\rfloor$ additional
primes, using the same pool bounds but allowing **all angles**
with the fixed congruences. For each eligible rational prime
choose a generator angle $\theta$, unique up to sign since
the modulus removes units. Sample independently with probabilities
proportional to the reciprocals of these primes. Their sum of
reciprocals is $\asymp\log R$ by (3) and the elementary prime
upper bound on dyadic intervals.

Uniformly for $1\le k\le K=\lceil e^{C_9(s+1)}\rceil$, we have
$\mathbb E|\cos(k\theta)|\le1-c_9$ for a fixed $c_9>0$.
Indeed take $\gg k$ disjoint arcs of length $\asymp1/k$
on which the absolute cosine is below $3/4$. Estimate (3)
holds for any arc center by translating the bump, and its
size requirement holds uniformly even on the first dyadic
interval. Summing over the arcs counts each rational prime
at most twice, and the condition is invariant under negation.
This proves the claim on each dyadic interval and hence in
the pool, with incomplete end intervals harmless.

For given choices of the primes the distribution of their sum
of independently signed angles has $k$th Fourier coefficient
$\prod_i\cos(k\theta_i)$. Thus the expected interval discrepancy
is $O(K^{-1}+(1-c_9)^p\log(2K))$ by Erdős–Turán.
With $C_9$ sufficiently large and $R$ above a fixed threshold
this is as small a fixed multiple of $\rho$ as required.
The collision probability is $O(p^2\exp(- (\log R)^4))$.
Hence at least half the ordered weight has distinct primes and
discrepancy below the required multiple by Markov's inequality.
Both tests are invariant under reordering. Dividing by $p!$,
we still obtain $\sum_H H_1/H\ge4^p$ for small enough $\lambda$.

For every orientation of the other prime factors, every point
on the full initial shell now lands in the open first quadrant
with frequency $1/4$ up to this discrepancy, since the other
rotations just translate the test arc. There are no final
axis points because $q$ divides the norm exactly once and
avoids the form coefficients. All residues are preserved.
The weighted sum therefore gives the same relative error
bound as before. In fact with discrepancy $\Delta$ its relative
error is at most $4\Delta\sum|c|/|\sum c|$ over the fixed full
shell, including the starting axis points.
Finally $\log H_1\ll s^3\log(2s)\le C c_8^3\log R$, so
choose $c_8$ small and $\kappa_8<\lambda\log(4)/2$.
The earlier isolation, error and digit arguments give the claim.


### Removing GRH in long intervals

The full-shell gain for $W=N$ through
$s\le\exp(c_{10}(\log\log\log N)^{2/3})$ even holds
**without GRH**. Put $T=\log\log N$. Keep $p=\lfloor\lambda\log R\rfloor$
and substitute the leading-digit construction and first prime
pool of [quadratic frequency](20261229-quadratic-frequency.md). Its cost
$\log H_1\le\exp(O((\log(2+s))^{3/2}))$ is $o(T)$ for small
$c_{10}$, and $h=(\log N)^{o(1)}$. The original approximation
error $<\rho$ there also suffices since the central absolute
value is at most two and $b^{-h}=o(\rho)$. In the additional
pool now $\log K=O(s)=o(T)$ while $\sqrt{\log P}\gg T^2$.
Thus the unconditional shrinking-box estimate of that proof
gives the same arc counts by taking a rectangle of fixed
relative radial width and angular width comparable to $1/k$
inside each dyadic sector. Its error
$O(P\exp(-c'\sqrt{\log P}))$ is negligible relative to $P/k$.
The final interval has fixed relative width and uses the same
estimate with fixed angle. Everything else is unchanged.
Consequently the power of the logarithm at fixed lengths
already follows from classical inputs in long windows. The
conditional gains here concern the short windows and the
larger lengths.


In fact the same unconditional argument works for
$W\ge N\exp(-c'\sqrt{\log N})$ for sufficiently small $c'>0$.
Here $R\asymp\log N$. For the final primes pack the fixed-angle
annular sector with $\asymp X/Y$ disjoint squares of side comparable
to $Y/\sqrt X$, occupying a fixed fraction of its area. The sum of
the errors in [Kai's convex-box estimate](https://arxiv.org/pdf/2209.11816#page=2)
is $O((X/Y)X e^{-c''\sqrt{\log X}})=o(Y)$, since $X/Y\ll N/W$,
$\log X\sim\log N$ and $2c'<c''$. Removing higher degree primes
also costs $o(Y)$. The rest of the proof applies unchanged.

## From the GLn statements to the Hecke input

* [Results/Main.lean, lines 132–137](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L132-L137) gives Results.riemann_hypothesis_standard_and_pairs. Projection .2.1.1 is MainClauses.ArithmeticGeometry.GrandRiemannIsobaric. The local Langlands premise on the first conjunct does not apply to this projection. The same theorem is the [first conjunct of Results.grandRiemann](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L291).
* [Challenge.lean, lines 22044–22067](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22044-L22067) gives the definitions. For every number field in the designated algebraic closure, and every isobaric multiset $A$ of unitary cuspidals, one gets Riemann $A$ **at shift zero** with $T=\mathrm{poles}(A)$. Its equation field supplies an entire $\Xi$, all of whose zeros have real part $1/2$. For $\Re s>1$ the finite Euler product equals
  $\Xi(s)\,\mathrm{inverseArchimedeanLFactor}(A,s)/\mathrm{polar}(T,s)$.
  The polar polynomial has zeros only at real parts zero and one. Challenge is the specification.

### Rank one

Take $K=\mathbb Q(i)$, or any fixed imaginary quadratic field. For a finite modulus $\mathfrak m$ and angular frequency $k\in\mathbb Z$, take a unitary ideal character $\psi$ on ideals prime to $\mathfrak m$ with $\psi((z))=(z/|z|)^k$ for $z\equiv1\bmod\mathfrak m$. For an idèle $x$ choose $h\in K^\times$ such that $x_v/h\equiv1\bmod\mathfrak m_v$ at all $v\mid\mathfrak m$, by weak approximation. Let $\mathfrak a$ be the fractional ideal of $x_f/h$. Then
$$
\chi(x)=\psi(\mathfrak a)\left(\frac{x_\infty/h}{|x_\infty/h|}\right)^{-k}.
$$
Changing $h$ multiplies the two factors by inverse phases. This is continuous, principal-trivial and trivial on positive real scalings. At places outside $\mathfrak m$ it takes uniformizers to $\psi(\mathfrak p)$. Use the primitive character at the remaining places. For $K=\mathbb Q(i)$ and modulus one, $k=4j$ gives exactly the Gaussian family $\Xi_j((z))=(z/|z|)^{4j}$. With a modulus eliminating nontrivial units congruent to one, all $k$ occur by extending from the principal ray to the ideal group, using divisibility of the circle. Different extensions differ by finite ray characters.

1. [Hecke](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L580-L583) imposes continuity and triviality on principal idèles, with no finite-order restriction. [Hecke.cusp](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1634-L1651) uses Fact CharCusp, the usual rank-one assertion for the span of $\chi\circ\det$ (compact norm-one class quotient and no proper parabolic). [Cen and Cusp.Unitary](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L675-L696) hold with exponent zero. Use the [singleton of cf at rank one](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L6018-L6030).
2. The chosen [Cusp.par](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1590-L1604) applies rec' to Cusp.loc. The latter is the character on the one-dimensional space by right translation. The needed IsRecs rec' is the **first** conjunct of [Grand](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/LFunctions/GrandRiemannHypothesis/Statement.lean#L54) in [grand_riemann_hypothesis_holds](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/LFunctions/GrandRiemannHypothesis/Main.lean#L12-L14). [IsRec.iso and gl1](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1558-L1566) then give [parameterOfQuasicharacter](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1475-L1477). In rank one the bounded Weil character itself with zero real twist gives its decomposition. The [inverse in reciprocity](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1329-L1339) cancels the [inverse in Phi](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1131). The conductor field of Riemann identifies [the inverse determinant](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L1235-L1241). Monodromy vanishes and inertia invariants have dimension one at unramified places and zero otherwise. This gives $1-\chi_v(\varpi_v)N(v)^{-s}$ and $1$, respectively.
3. [chC and HasComplexParameter](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L796-L841) reduce at rank one to the angular character with parameter $(\pm k,0)$ depending on embedding. Thus [the inverse archimedean factor](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L9944-L9948) is $1/\Gamma_{\mathbb C}(s+|k|/2)$, nonvanishing in the open strip. Meromorphic continuation now transfers every open-strip zero of the classical primitive $L$ to a zero of $\Xi$. Dropping Euler factors for the fixed modulus affects no such zero. The trivial character over $\mathbb Q$ similarly gives ordinary RH, or use $\zeta_{\mathbb Q(i)}=\zeta L(\cdot,\chi_{-4})$.

These are classical identifications. In particular existence and uniqueness properties behind choices by Classical.epsilon (local reciprocity, local representations and their parameters) require actual mathematics. Reading off the Riemann field alone does not establish them.
