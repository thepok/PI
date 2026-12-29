# Mahler measure of long digit windows of π

**Label — proof sketch**, using [interval rank](20261227-interval-rank.md)
and, for the measure assertions, the
[sparse quotient theorem, §2](https://github.com/Zzi-Wang/boyd-mahler-measure-limit-lean4/blob/69e7934322e5a206bc3eca7ad1419d844f1a94f7/manuscript/en/boyd_sparse.tex#L1-L18)
of [Hexagon 2612.05457v1](https://hexagonmath.org/2612.05457v1).
The latter is an external preprint. The application uses its theorem
for two polynomials with bounded joint logarithmic integral, without
any assertion about the first limit point of the spectrum.

Fix an integer base $b\ge2$ and let $d_n$ be the fractional digits
of $\pi$ indexed from zero. Write $a_n=d_n$ or use **any** integer
affine recoding $a_n=A d_n+B$, $A\ne0$, even with $A,B$ chosen
separately for each interval in the first assertion. Fix $C>1$.
For each interval $I=[l,r]\subset[0,CN]$ of at least $N$ integers
set
$$
       P_I(z)=\sum_{n\in I}a_n z^n,\qquad P_I^*(z)=P_I(z^{-1}).
$$
All circle integrals use probability Haar measure. Write
$m(P)=\int\log|P|$. Then

1. **Every window.** Uniformly in the interval,
   $\int\log^+|P_I|\to\infty$ as $N\to\infty$. In particular
   $\int |P_I|^p\to\infty$ for every fixed $p>0$, even below one.
   The same assertion holds after changing any bounded number of
   coefficients arbitrarily to integers.
2. **All but boundedly many centers.** Use one common recoding and
   consider intervals with $a_l a_r\ne0$. Let
   $R_I=P_I/\gcd(P_I,P_I^*)$ in the integral Laurent ring, defined
   up to signed monomial. For each fixed $H$, there are only
   $O_{b,C,H}(1)$ distinct center sums $l+r$ among intervals with
   $m(R_I)\le H$. This includes every interval with $m(P_I)\le H$.
   In particular the result for $a_n=1+d_n$ requires no endpoint
   restriction. For the raw digits with zero endpoints one can trim
   to their actual supports, losing $o(N)$ positions by interval rank.
   For raw prefixes this gives $m(P_{[0,n-1]})\to\infty$ outside
   a set of $n$ of natural density zero.

The second assertion discounts every reciprocal polynomial divisor,
including all cyclotomic factors. There is no conclusion about all
centers individually. The same proof works for $1/\pi$ by the
curve-period version of interval rank. The input supplies no
prescribed target sign. The [sparse three-pair control](20261227-sparse-subspace.md)
also passes these tests under its stated arithmetic input.

## A product cannot concentrate on short intervals

For any fixed $K$ take a nonzero Laurent polynomial $D$ with at
most $K$ terms at arbitrary integer exponents. The support of
$D P_I$ cannot be contained in $K$ integer intervals of total
length below $N/2$ for all sufficiently large $N$. Indeed look on
the translate of $I$ by the least exponent of $D$. Remove those
intervals and cut at all endpoints of the translates of $I$ by
the other exponents. Some remaining interval has length
$\gg_K N$ and a fixed nonempty set of active translates. On it
the vanishing coefficients give a nontrivial affine relation among
at most $K$ distinct shifts of the digit stream, all input positions
in $[0,CN]$. This contradicts
[interval rank](20261227-interval-rank.md) with a single row interval
and singleton column intervals. The argument is uniform in $A,B$
and uses no restriction on the magnitudes of the exponents of $D$.

The cited sparse quotient theorem says that nonzero integral Laurent
polynomials $P,Q$ with $\int\log\max(|P|,|Q|)\le H$ have a
representation $P/Q=U/V$ by nonzero integral Laurent polynomials
with $\|U\|_1+\|V\|_1\le K(H)$, where the norm sums the absolute
coefficients. In particular these representatives have boundedly
many terms. With $Q=1$ the first assertion follows at once, since
$V P_I=U$ is impossible. Boundedly many edits add boundedly many
terms to the right after moving the edit polynomial across. The
edited polynomial cannot itself vanish by the product argument
with $D=1$. The $p$th moment claim follows from
$\log^+ x\le x^p/p$.

## Comparing reflections

On the unit circle $|P_I|=|P_I^*|$. Divide both by their integral
Laurent gcd. The joint logarithmic integral of the resulting pair
is $m(R_I)$, at most $m(P_I)$ by Jensen's formula for the integral
gcd. Thus for every qualifying interval
$$
                V_I P_I=U_I P_I^*
$$
with both multipliers having at most $K=K(H)$ terms. Suppose
intervals $I,J$ have endpoints pairwise within $\delta N$ and
put $E=P_J-P_I$. The support of $E$ is contained in the two
intervals of changed endpoints, each of length at most $\delta N$.
Eliminating $P_I^*$ gives
$$
       (U_I V_J-U_J V_I)P_I=U_I U_J E^*-U_I V_J E.
$$
The right side is supported in at most $4K^2$ intervals of length
at most $\delta N$. Choose $\delta<1/(8K^2)$. The product
observation forces $U_I V_J=U_J V_I$. Thus
$P_I/P_I^*=P_J/P_J^*$, and taking orders at zero gives equality
of the center sums because the endpoints are nonzero. A bounded
grid of side $\delta N$ for the two endpoints proves the claim.

For raw prefixes in each dyadic length range $[N,2N)$, trimming
loses uniformly $o(N)$ places, and the left endpoint is fixed.
Apply the center bound at scale $\lfloor N/2\rfloor$.
Hence for each fixed $H$ only $o(N)$ lengths have $m(P_I)\le H$.
Let $H$ tend to infinity sufficiently slowly over the dyadic ranges
to get a single exceptional set of natural density zero.

## At least half the degree survives reciprocal cancellation

This additional conclusion uses interval rank alone. Fix one left
endpoint and one common recoding. For fixed $0<\epsilon<1/2$ at most
$O_{b,C,\epsilon}(1)$ lengths $n\ge N$ in range, with both endpoint
coefficients nonzero, can satisfy
$$
       r_n:=\operatorname{span}(R_I)<(1/2-\epsilon)n .
$$
Here span means largest minus smallest exponent. Thus on the other
lengths at least $(1/2-\epsilon)n$ zeros counted with multiplicity
are off the unit circle, after ignoring the initial monomial.
Indeed every unit-circle zero belongs to the gcd with at least its
original multiplicity by complex conjugation. Moreover some
nonreciprocal irreducible factor has degree $\gg_{b,\epsilon}n/\log n$
for the raw digits or for $1+d_n$. The reduced part consists entirely
of nonreciprocal irreducibles. Their number with multiplicity is
$O_b(\log n)$ by [Smyth's lower bound, (15)](https://webhomes.maths.ed.ac.uk/~chris/papers/Smyth240707.pdf#page=7)
for monic factors, the trivial bound of two for factors with
absolute leading coefficient at least two, and
$\exp m(P_I)\le b\sqrt n$ by Jensen and Parseval.

To prove the assertion, fix an integer $k>10/\epsilon$ and then
$0<\delta<\epsilon/(20(k+2))$. Suppose $k$ distinct exceptional
lengths $n_i$ lie between $L=\min n_i$ and $L+\delta L$.
Shift the common start to zero. Write $P$ for the first $L$
coefficients as a polynomial, $\widehat P=X^{L-1}P(X^{-1})$ and
$P_i=P+X^L Q_i$ for the prefixes of lengths $n_i=L+e_i$.
Put $J_i=X^{e_i-1}Q_i(X^{-1})$, taking zero if $e_i=0$.
The Laurent polynomials $H_i=X^{-e_i}J_i$ are distinct by their
least exponents and the nonzero endpoints. After cancelling
the ordinary gcd of $P_i$ and $X^{n_i-1}P_i(X^{-1})$, we have
nonzero polynomials $A_i,B_i$ of degree at most $r_{n_i}$ with
$$
             A_i X^{e_i}(\widehat P+H_i)=B_i(P+X^LQ_i).
$$
Write $D_i=A_i X^{e_i}$. For any Laurent coefficients $F_i$
supported in $[-k\delta L,\lfloor\epsilon L/8\rfloor]$, we claim
$$
          \sum_i F_iD_i=0\quad\Longrightarrow\quad
                         \sum_i F_iD_iH_i=0 .
$$
Multiply all $F_i$ by $X^{\lceil k\delta L\rceil}$ so they are
polynomials. Summing the equations gives
$$
             P\sum_i F_i B_i\equiv\sum_i F_iD_iH_i\pmod{X^L}.
$$
Both the multiplier of $P$ and the right side are polynomials of
degree $\le h=\lfloor(1/2-\epsilon/2)L\rfloor$ by the choice of
$\delta$, since $D_iH_i=A_i J_i$. A nonzero multiplier would give
a nonzero recurrence on the $L-h-1$ output positions $h+1,\ldots,L-1$
with width $h+1$, impossible by interval rank with linear slack.
Hence the right side vanishes, proving the claim.

Now there are nonzero lists $(F_i)$ of ordinary polynomials of
degree at most $\lfloor\epsilon L/8\rfloor$ with $\sum_i F_iD_i=0$.
Indeed there are more than $L$ unknown coefficients and the degree
of the sum is below $L$. Repeatedly apply the implication, replacing
$F_i$ by $F_iH_i$ at each step. The support condition holds through
step $k-1$ since $H_i$ has support in $[-\delta L,-1]$ or is zero.
This gives $\sum_i F_iD_i H_i^j=0$ for $0\le j<k$. The Vandermonde
matrix over $\mathbb Q(X)$ is invertible, a contradiction. Covering
the admissible lengths by boundedly many such short ranges ends
the proof.
