# The exact dyadic common divisor of the actual Salikhov numerators

**Label** — proof sketch with exact finite checks. With $R_n=P_n/4^n$
from [Salikhov gcd](20261228-salikhov-gcd.md), where $P_n$ denotes the
**unreduced** normalized numerator in that note, we have
$$
          \gcd_{N\le n<2N} R_n=8\qquad (N\ge2).                 \tag{1}
$$
Including $2N$ also works for $N=1$. The original proof required
$[N,20N]$ and recorded experimental results for $[N,2N]$.
The factor two cannot be decreased uniformly. At $N=2^m$, every
term on $[N,2N-2)$ is divisible by 16, by the binary digit sum
bounds (2) of that note. On $[N,2N)$ there is always an index
$2^j-1$ with exact two-valuation three, and all terms are divisible
by eight. Thus only odd primes remain.

One consequence concerns the **actual normalized recurrence**.
If a candidate column on this window is already known to be
proportional to $R$ and takes values in $8\mathbb Z$, the multiplier
must be integral. In particular with $y_n=R_n/g_n\to\pi$ only
multiplier one can give ratios in $[3,4]$ at large indices.
This shortens the last arithmetic step of
[grid rigidity](20261228-grid-rigidity.md). It does not show
proportionality on this shorter window, or cancellation of the
[cutoff score](20261229-cutoff-score.md).

## Odd prime seeds

Call $t\ge1$ a seed for an odd prime $p$ when
$p^{\lfloor\log_p(4t)\rfloor}a_t$ is a unit at $p$.
[Odd-prime transport](20261228-salikhov-gcd.md#transport-at-odd-primes)
then gives $p\nmid R_{qt}$ for every power $q$ of $p$, including 1.
For each prime we take $q$ to be its largest power at most $N$
and write $u=N/q\in[1,p)$. A seed in $[u,2u)$ suffices. We may
also take a seed in $[pu,2pu)$ if $q\ge p$, using $q/p$.

For $p\ge131$, $p\ne1409$, use these ranges.

* For $u=1$ use $t=1$. For $1<u\le2$, take $t=2$ unless $p=677387$,
  since $6156093056=128\cdot71\cdot677387$. For this exception
  with $1<u\le3/2$, we have $q\ge p$ and use $2p-1$ at the finer
  scale, as proved below. For $3/2<u\le2$ take $t=3$ in the
  exceptional case, since the numerator of $a_3$ reduces to 500941.
* For $2<u\le7$, let $j=\lceil u\rceil$. Use one of
  $j,\ldots,2j-2$, since the gcd of their reduced $a_t$
  numerators is a power of two for $j=3,\ldots,7$.
* Write $J=\lceil p/4\rceil$. For $7<u\le J/2$ choose
  $h$ among $\lceil u\rceil,\ldots,\lceil u\rceil+4$ with
  $p\nmid Q(h)$ for the primitive quartic $Q$ in
  [backward transfer](20261228-salikhov-gcd.md#propagating-through-the-quartic).
  Some $t\in[h,h+2]$ is a seed. Indeed $4(h+2)<p$, so simultaneous
  vanishing would propagate back to $a_1,a_2$, which are not both
  zero modulo $p$. Also $t<u+7<2u$.
* For $J/2<u\le J$ use $J$ itself. At $t=J$ the only primitive
  denominator divisible by $p$ in the
  [rational companion formula](20260906-salikhov-mod5-support.md#full-rational-companion-and-local-pair)
  is the polynomial term of denominator $p$, since $3J<p$.
  Its coefficient $D_{J,(4J-1-p)/2}$ equals 1 if $p\equiv3\bmod4$,
  and $87J+25\equiv361/4$ if $p\equiv1\bmod4$. Both are units,
  as is $5J_p$ by Frobenius in that formula.
* For $J<u\le(p-24)/2$ use the same choice of $h$ and triple
  as before. If all three $p a_t$ vanished modulo $p$, transfer
  back to $J$ would contradict the preceding seed. Indeed all
  $p a_j$ in this range are integral at $p$, the quartic
  cancellation works with any lower endpoint, and the factors
  of $L(i)$ for $J\le i<h$ are units since $2i+5<p$.
* For $(p-24)/2<u\le p/2$ at least one of $p-24,p-25$ is a
  seed by the primitive calculation below. Both are in range.
* For $p/2<u<p$ use $p$ by transport from $1$.
  Here $a_1=-8\cdot1409/3$.

For the remaining odd primes ($p<131$ or $p=1409$) the exact check
uses the rational recurrence. The cases $N\le3$ are checked directly.
For $u>1$ a seed $t$ covers $(t/2,t]$ in the variable $u$.
The checker extends coverage from 1 to $p$ by sorted right endpoints,
allowing equality between a new left endpoint and the preceding
right endpoint. For $p=7,71$ include also $(t/(2p),t/p]$ when
$q\ge p$, and check the integer cases $4\le N<p$ directly when
$q=1$. At $u=1$ the seed $1$ works except for $p=1409$, when
$q\ge p$ and $t=1762$ works at the finer scale.

This reduces (1) to the promised primitive calculation.

## Transferring the rational primitive just before a prime multiple

For every prime $p\ge5$,
$$
 p a_{p-1}\equiv
 \begin{cases}
  17027/6 & p\equiv1\pmod4,\\
  11789/2 & p\equiv3\pmod4
 \end{cases}
 \pmod p.
$$
Both numerators are primes by trial division through 131. Each is
in the opposite residue class modulo four, so both cases give units.

Put $G=x^4+6x^2+25$, $D=25-x^2$, $B=x^2G^2/D^3$,
$F_n=5B^n/D$, $\zeta=-1+2i$, and $\sigma=(-1)^{(p-1)/2}$.
Write $\mathcal P(F)$ for the rational part of a primitive of a
rational function $F$, integrating all polynomial and partial fraction
terms except simple poles and ignoring the additive constant.
Over characteristic zero we have
$$
 a_n=i(-1)^{n+1}
  \left(\mathcal P(F_n)(\zeta)-\mathcal P(F_n)(\bar\zeta)\right)
$$
by the partial fraction formula.

## Transfer of a rational primitive

Work over $\overline{\mathbb F}_p$. Every rational function of $x$
has a unique decomposition $\sum_{a=0}^{p-1}x^a U_a(x^p)$, by the
basis of the rational function field over the subfield generated
by $x^p$. Set $\mathcal C F(X)=U_{p-1}(X)$.
This map is linear over constants, with
$\mathcal C(B(x^p)F)=B(X)\mathcal C F$. For any integer $j$,
$$
 \mathcal C((x-z)^j)=
 \begin{cases}
   (X-z^p)^{(j+1)/p-1}&p\mid j+1,\\
   0&\text{otherwise}.
 \end{cases}
$$
This follows by splitting $j$ into a multiple of $p$ and a
remainder in $[0,p-1]$.

Suppose a characteristic-zero partial fraction expansion has
integral coefficients and pole locations at a place above $p$,
and all exponents in its monomial and pole terms $(x-z)^j$
satisfy $|j+1|<p^2$. Multiplying its rational primitive by $p$ and
reducing retains exactly the terms with $j+1$ nonzero and divisible
by $p$. Their primitive coefficients are divided by $(j+1)/p$.
The same terms are obtained by taking the rational primitive after
applying $\mathcal C$ and evaluating at $X=x^p$. Simple poles are
skipped on both sides. Thus, up to an additive constant,
$$
             p\mathcal P(F)(x)\equiv
                 \mathcal P(\mathcal C F)(x^p)\pmod p .
$$
This applies at any argument integral at the place whose reduction
avoids the poles.

In particular take $t=mp-k$, $m,k\ge1$, $p>\max(5,4m,4k)$.
All partial fraction coefficients of $F_t$ are integral at $p$,
since the two poles $\pm5$ stay distinct. The required absolute
values are below $4mp<p^2$. The endpoint $\zeta$ is sent to
$w=\zeta^p=-1+2\sigma i$, so for $V=\mathcal P(\mathcal C F_t)$
we have
$$
             p a_t\equiv\sigma i(-1)^{m-k+1}
                (V(\zeta)-V(\bar\zeta))\pmod p.                \tag{2}
$$

## Computation at $mp-k$

In characteristic $p$,
$$
 F_t=B(x^p)^m H_k(x),\qquad H_k(x)=\frac{5D^{3k-1}}{x^{2k}G^{2k}}.
$$
The proper function $H_k$ has only poles of order $2k<p$ at zero
and the four roots $\pm\zeta,\pm\bar\zeta$ of $G$. Its residue
at zero vanishes by evenness. Compute the residue at $\zeta$ over
$\mathbb Q(i)$ by
$$
 r_k=[u^{2k-1}]\frac{5D(\zeta+u)^{3k-1}}
                 {(\zeta+u)^{2k}(G(\zeta+u)/u)^{2k}}.
$$
The other residues follow by conjugation and odd reflection.
The higher pole terms are killed by $\mathcal C$, giving
$$
 \mathcal C F_t(X)
  = B(X)^m\left(\frac{2r_kw}{X^2-w^2}
              +\frac{2\bar r_k\bar w}{X^2-\bar w^2}\right)
  =\frac{X^{2m} G(X)^{2m-1}(A X^2+B_0)}{D(X)^{3m}},
$$
where $A=4\Re(r_kw)$ and $B_0=-4\Re(r_kw\bar w^2)$
are computed over $\mathbb Q(i)$ before reduction.
Thus the calculation for each fixed $m,k$ requires just two
rational primitives, one per residue class of $p$ modulo four.
For $m=1,2$ one may find them by equating coefficients in
$$
 \mathcal C F_t=V'+g/D,\qquad
 V=\sum_{j=0}^{2m-1}c_j X^{2j+1}
     +\sum_{j=1}^{3m-1}f_j X/D^j .
$$
Indeed the polynomial part has degree $4m-2$ at most and the
integrand is even with only opposite poles $\pm5$. The remainder
$g/D$ has only simple poles. Integrating the partial fractions uses
only denominators prime to $p$, since $4m<p$. Substituting in (2)
uses the rational number
$$
             2\sigma(-1)^{m-k}\operatorname{Im} V(\zeta)
$$
for $p a_{mp-k}$. A nonzero reduction makes this index a seed for
odd-prime transport, since $p\le4t<p^2$.

## The seed $p-1$

For $k=1$ the residue is
$$
 r_1=\left.\frac{5D^2}{x^2G'^2}
       \left(-\frac{4x}{D}-\frac2x-\frac{G''}{G'}\right)
        \right|_{x=\zeta}=-7/8+17i/16 .
$$
Set $m=1$ and write $V=cX^3+dX+eX/D+fX/D^2$. The following
identities can each be checked by differentiation and multiplication
by $D^3$.

| $\sigma$ | $A$ | $B_0$ | $c$ | $d$ | $e$ | $f$ | $g$ | $\operatorname{Im} V(\zeta)$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $1$ | $-5$ | $-60$ | $5/3$ | $465$ | $7920$ | $-37000$ | $-18065$ | $17027/12$ |
| $-1$ | $12$ | $25$ | $-4$ | $-997$ | $-15200$ | $65000$ | $37525$ | $-11789/4$ |

All denominators are units at $p>5$. Substitution in (2) proves the
claim for those primes. The only other case with $p>4\max(m,k)$
is $p=5$, $m=k=1$. The published recurrence gives
$a_4=-11635755330873327616/585$, so $5a_4\equiv2\equiv17027/6$
modulo five as well. Together with odd-prime transport this proves
$p\nmid P_{q(p-1)}/4^{q(p-1)}$ for every power $q$ of $p$, including
$q=1$.


## The two further checks

Denote the rational from (2) by $T(m,k,\sigma)$. For either sign
the two reduced numerators for $T(1,24,\sigma),T(1,25,\sigma)$
have gcd $17\cdot53\cdot59\cdot61\cdot67\cdot71$.
Their denominators have prime support in $\{2,3,5\}$.
Thus for all primes $p\ge131$ at least one of $p-24,p-25$ works.
Finally $T(2,1,-1)=3044506288/35$, a unit at $677387\equiv3\bmod4$.
This proves the remaining seed assertion and hence (1).

Run `python workflows/experiments/pi_dyadic_gcd.py` with assertions
enabled. It uses exact Gaussian rational Taylor division for $r_k$.
The primitive coefficients are obtained by solving at
$X^2=0,1,\ldots,5m-1$. After multiplying by $D^{3m}$ both sides
have degree at most $5m-1$ in $X^2$, so those values certify the
identity. The script also checks the finite prime covers using
the same initial data and recurrence as the earlier gcd note.
