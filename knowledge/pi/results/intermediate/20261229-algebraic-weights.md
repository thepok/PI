# Fibonacci divisor sums and ratios of geometrically weighted squares

**Label — proof sketch**, conditional on
[Dave Goel, multi-point modular Schanuel, v3, Theorem 1.7](https://github.com/david44hello/paper_multipoint-modular-schanuel/blob/fef2d109a91e00351451306a21b1f370ec2a1cf1/src/multipoint_modular_schanuel_v3.tex#L433-L441)
([preprint](https://doi.org/10.5281/zenodo.25560388)). The split elliptic
paths assertion is an external assumption here. The
[author's verification scope](https://github.com/david44hello/paper_multipoint-modular-schanuel/tree/fef2d109a91e00351451306a21b1f370ec2a1cf1#lean-4-verification)
includes an abstract recurrence concerning this theorem. The underlying period argument has not been verified here.

Write $F_n,L_n$ for Fibonacci and Lucas numbers with initial values
$0,1$ and $2,1$. Use an integer base $b\ge2$ and $x=1/b$. Define
$$
 U(X)=\sum_{d\ge1} F_{2d}\frac{X^{2d}}{1-X^{2d}},
 \qquad V(X)=\sum_{d\ge1}d L_{2d}\frac{X^{2d}}{1-X^{2d}},
$$
$$
 S(X)=1+\sum_{n\ge1}L_{2n}X^{n^2},\qquad
 T(X)=\sum_{n\ge1}nF_{2n}X^{n^2},\qquad
 W(X)=\sum_{n\ge1}n^2L_{2n}X^{n^2}.
$$
Then $\pi,\log b,U(x),V(x)$ are algebraically independent
over the algebraic closure of
$\mathbb Q(E_2(x^2),E_4(x^2),E_6(x^2))$. The same holds replacing
the last two entries by $T(x)/S(x),W(x)/S(x)$. In fact the two
pairs generate the same algebraic closure over that modular field.

Consequently one cannot obtain the digits of $\pi$, even up to
finitely many edits, by **carrying** the coefficients of any
polynomial in $U,V$ with rational Laurent polynomial coefficients.
In particular this rules out fixed shifts and additive
convolutions of the two sequences at even positions $2m$ given by
$$
               \sum_{d\mid m} F_{2d},\qquad
               \sum_{d\mid m} dL_{2d}.
$$
Carrying here means evaluating at $x$ and taking the canonical
fractional digits. The series converge absolutely since
$(3+\sqrt5)/2 < b^2$. The same exclusion applies to rational
functions of $T/S,W/S$ with coefficients in $\mathbb Q(X)$ wherever
the expression evaluates at $x$. In particular a linearly filtered
digit equation such as
$$
                   S(x)(D_\pi(x)+a)=cT(x)+eW(x),
                   \qquad a,c,e\in\mathbb Q
$$
is impossible, with $D_y(X)=\sum_{n\ge1}d_n(y)X^n$ using one-based
digits. Here finite edits to the input digits can be absorbed in
$a$. The exponentially growing weights in these examples fall
outside the periodic weights and polynomial derivatives in
[modular digits](20261227-modular-digits.md).

## Arithmetic input at a non-torsion point

Put $c=(3+\sqrt5)/2$, $\theta=2\pi i$, $\tau=-2\log b/\theta$,
$t=\log c/\theta$ and $\Lambda=\mathbb Z+\tau\mathbb Z$.
The curve is non-CM by Gelfond–Schneider since
$e^{2\pi i\tau}=b^{-2}$ is algebraic. The numbers $1,\tau,t$
are rationally independent. Indeed any relation between the two
real logarithms would make a nonzero power of $c$ rational,
impossible since its conjugate is $1/c$.

Apply the cited theorem with one non-CM orbit, exponential argument
$\log c$ and one elliptic argument $p=t$ or
$p=t-(1+\tau)/2$ on the lattice $\Lambda$. In either case the
point is non-torsion and $\operatorname{End}^0=\mathbb Q$. In
[the author's notation](https://github.com/david44hello/paper_multipoint-modular-schanuel/blob/fef2d109a91e00351451306a21b1f370ec2a1cf1/src/multipoint_modular_schanuel_v3.tex#L346-L356)
the toric rank is two. The lower bound is $3+1+2+2=8$.
For this lattice the extra model invariants are already present by
[the normalization formulas](https://github.com/david44hello/paper_multipoint-modular-schanuel/blob/fef2d109a91e00351451306a21b1f370ec2a1cf1/src/multipoint_modular_schanuel_v3.tex#L505-L510).
Writing $\eta=\zeta(z+1)-\zeta(z)=\pi^2 E_2(\tau)/3$, the eight
generators can thus be taken as
$$
   \pi,\log b,\log c,E_2(\tau),E_4(\tau),E_6(\tau),\qquad
       P(p)=\wp(p)/\theta^2,\quad Z(p)=(\zeta(p)-\eta p)/\theta .
$$
Thus they are independent. In particular $P(t),Z(t)$ and
$P(t-\rho),Z(t-\rho)$ for $\rho=(1+\tau)/2$ generate the
same algebraic closure over the modular field. Indeed translation
by the half-period is algebraic on the normalized elliptic curve,
whose invariants are $E_4/12,-E_6/216$, and
$Z(\rho)=-1/2$ by the Legendre relation. Apply the
[two addition formulas](https://dlmf.nist.gov/23.10.i) after dividing
by the indicated powers of $\theta$. The normalized derivative
$\wp'/\theta^3$ is algebraic by the curve equation.

## Two evaluations

The [Fourier expansions for $\wp$ and $\zeta$](https://dlmf.nist.gov/23.8.i)
with DLMF half-periods $1/2,\tau/2$ give
$$
  Z(t)=\frac{c+1}{2(c-1)}-\sqrt5\,U(x),\qquad
  P(t)=\frac{E_2(\tau)}{12}+\frac{c}{(c-1)^2}+V(x).
$$
Here $c^n-c^{-n}=\sqrt5 F_{2n}$ and $c^n+c^{-n}=L_{2n}$.
The Fourier strip condition is $|\Im t|<\Im\tau$, since $c<b^2$.

For the second evaluation use
$f(z)=\sum_{n\in\mathbb Z} x^{n^2} e^{\theta n z}$.
It is periodic under $1$ and
$f(z+\tau)=x^{-1}e^{-\theta z} f(z)$. Pairing $n,-1-n$
gives a zero at $\rho$. Integrating $f'/f$ round a translated
period parallelogram with boundary avoiding zeros gives $\theta$
by the translation laws, hence this is the unique zero modulo
$\Lambda$, simple. Consequently
$f'(z)/(\theta f(z))-Z(z-\rho)$ is entire and doubly periodic.
Evaluation at zero gives its constant value $-1/2$. Evaluating
and differentiating at $t$ gives
$$
 \sqrt5\,T(x)/S(x)=Z(t-\rho)-1/2,\qquad
 W(x)/S(x)-5(T(x)/S(x))^2=-P(t-\rho)+E_2(\tau)/12.
$$
This proves the assertions. As in the
[digit-series specialization](20261227-modular-digits.md#specializing-the-five-functions),
one may also pass to functions. Separately with each pair,
$D_\pi,D_{\log b}$ and that pair are jointly algebraically
independent over $\mathbb C(X,E_2(X^2),E_4(X^2),E_6(X^2))$.
Indeed descend a putative relation among the seven series by their
rational coefficients, remove the common power of $X-x$, and
specialize. This excludes eventual formal coefficient relations
even with filters vanishing at $b$.

## Arbitrary finite sets of algebraic weights

The exclusion does not require the special Fibonacci unit, or
even multiplicative independence among the weights. For **any**
finite set of real algebraic $1<c<b^2$, make the substitutions
$$
      L_{2n}\longmapsto c^n+c^{-n},\qquad
      F_{2n}\longmapsto c^n-c^{-n}
$$
in the five series. Use both divisor sums and both ratios for
every $c$, in any combination. Under the same external input,
$\pi$ and $\log b$ are algebraically independent over the field
generated by all these values and the modular field. In particular
no rational function in this whole collection with algebraic
coefficients can give the digits of $\pi$ after carrying, even
up to finite changes. This statement concerns the values at
$x=1/b$. In the preceding two evaluations simply remove the
factor $\sqrt5$ when using these modified series, and replace
$5(T/S)^2$ by $(T/S)^2$. Each $S(x)$
is positive.

To see this, choose a maximal sublist $c_1,\ldots,c_s$ such
that $\log b,\log c_1,\ldots,\log c_s$ are rationally independent.
For $s>0$ the arguments $t_i=\log c_i/\theta$ are independent
modulo the lattice even over the rational endomorphism algebra.
Indeed they are purely imaginary, and clearing denominators
in a relation would give a relation among those logarithms.
The same reasoning applies to torsion relations. The toric
rank is $s+1$ when all $s$ logarithms of weights are used as
exponential arguments. The lower bound becomes
$$
                     3+1+2s+(s+1)=5+3s .
$$
This is exactly the number of generators
$\pi,\log b,E_2,E_4,E_6$ and the $s$ triples
$\log c_i,P(t_i),Z(t_i)$, using the same normalized model.
For $s=0$ use just the modular bound with rank one.
Thus all these generators are independent.

Let $K$ be the algebraic closure taken after adjoining all
$P(t_i),Z(t_i)$ to the modular field. At any remaining $t=\log c/\theta$
some positive multiple $nt$ is an integer combination of the
$t_i$ and periods. In normalized coordinates the curve and
group law are defined over $K$, and multiplication by $n$
has finite fibers, so $P(t)$ and $\wp'(t)/\theta^3$ are
algebraic over $K$. Translation by $1$ fixes $Z$, and
translation by $\tau$ subtracts one. For non-torsion $t$,
the addition formula gives $Z(nt)\in K$ by adding signed
basis points and translating by periods. Group the terms by
basis point with just one sign on each. Independence keeps
every nonempty partial sum off the lattice. The correction
to additivity is algebraic in the normalized coordinates,
using the tangent formula at a repeated point. Adding $t$
itself $n$ times now gives $nZ(t)-Z(nt)\in K$.

For a torsion argument of exact order $n\ge2$, add up to
$(n-1)t=-t+\lambda$ with $\lambda$ a period. Oddness and
the integral period shifts give $nZ(t)\in K$ as well.
None of the original $t$ is a lattice point since
$0<\log c<2\log b$. Also $t-\rho$ never is one, by its real
part. The same reasoning applies to those half-period
translates. The two evaluations therefore put every modified
pair in $K$, completing the argument.

This leaves unnormalized $S(x)$ and the asymmetric half-theta
series open. In particular it does not exclude the marker gaps
$3n+1$ or imply a new recurrent digit.
