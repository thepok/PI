# A fixed central arc for actual normalized observations

**Label — proof sketch.** Use the [all-primes version](20261229-shell-residues.md#other-tradeoffs)
of the residue test. Write $z(j,p)=R_j\bmod p$ in $[0,p)$,
with every unit in the normalization retained. For **each**
sufficiently large prime $p$ there is an odd $m\asymp p^2$ such that
$$
       z(m,p) z(m+1,p)\ne0,\qquad
       \frac{z(m+1,p)}{z(m,p)}=\frac{299}{2}\pmod p.             \tag{1}
$$
In particular the quotient in $[0,p)$ divided by $p$ is
$1/2+299/(2p)$. On the actual unscaled observations we have
$$
  \max_{j=m,m+1}\left|\frac{z(j,p)}p-\frac12\right|\ge\frac1{602}.
                                                               \tag{2}
$$
Indeed, for the two odd errors $X_j=2 z(j,p)-p$,
$2X_{m+1}-299X_m$ is an odd multiple of $p$.
The same proof excludes a simultaneous hit at odd multiples of
$2^{-v}$ with radii less than $1/(301\cdot2^v)$ for every common
$v\ge1$. There is no multiplier averaging.

One can alternatively force (2) simultaneously on every prime
dividing a prescribed squarefree integer $P$ coprime to a fixed
constant, on one pair of rows with $m\asymp P^2$. Nonvanishing
is not required in this version. Some single row then avoids the
arc at primes of total log weight $\gg\log m$.

The [single-prime result](20261229-single-shell-prime.md) near
$4m$ has shrinking arcs. Here the prime range changes and the arc
is fixed. These primes belong to the all-primes test, outside the
strip $3m<p<4m$. Neither linear row weight nor a fourth pair follows.

## Freezing the normalization

Use the quadratic
$$
  m=180u^2+23u,\qquad u\equiv1\bmod L,\qquad
  L=2\cdot37\cdot61\cdot47\cdot9\cdot25.
$$
For all sufficiently large $u$ we have $D_{m+1}=D_m$ and
$\Phi_{m+1}=\Phi_m$. Indeed, an entry or exit in the latter
product would require a prime above $\sqrt{3m}$ dividing one of the
following [three slots](20261229-shell-ratios.md#reducing-the-unknown-units).
$$
 \begin{aligned}
 2m+1&=(36u+1)(10u+1),\\
 3m+1&=(60u+1)(9u+1),\\
 3m+2&=(45u+2)(12u+1).
 \end{aligned}
$$
The first factors are divisible by $37,61,47$ respectively.
Each prime factor of all six expressions is therefore below
$\sqrt{3m}$. The integers $4m+1,4m+3$ have exact valuations one
at $3,5$ respectively, $m+1$ is divisible by three, and $4m+2$
has a nontrivial odd factor. No new prime power enters the lcm.
Also $m$ is odd and coprime to $15$. No prime dividing $m$ is
selected by $\Phi_m$, since $\{m/p\}=0$.

## A congruence modulo the whole index

On these rows, in fact
$$
                      2R_{m+1}\equiv299R_m\pmod m.             \tag{3}
$$
Here are details which also give a second choice of moduli.
Use $F_j=5B^j/(25-x^2)$ and $B=x^2(x^4+6x^2+25)^2/(25-x^2)^3$
from the [rational primitive](20261229-dyadic-gcd.md#transferring-the-rational-primitive-just-before-a-prime-multiple).
Take $r=0$ or $1$, $s=m-r$. The rational function
$b_r F_{r+1}+b_{r+1} F_r$ has a rational primitive $A$, since
the simple pole coefficients cancel by the alternating sign in the
[formula for $b_j$](20260906-salikhov-mod5-support.md#source-and-normalization).
We have
$$
 b_r F_{m+1}+b_{r+1}F_m=(B^s A)'-s B^{s-1}B' A.
$$
The first primitive vanishes at both endpoints $-1\pm2i$.
For the second integrand the pole orders are at most $3m+4$ and
the polynomial part has degree at most $4m+2$. Indeed these bounds
for $A$ alone are $3r+3,4r+3$. All partial fraction coefficients
are integral away from $2,3,5,7$ by the fixed primitive, the pole
separation $10$ and the leading coefficient of $25-x^2$. For
$r=0$ one may omit $7$ since the integration indices for $A$
are at most three. The endpoints stay away from the poles at all
these good primes.

Taking rational primitive differences and clearing integration
denominators therefore gives
$$
 D_{m+1}(b_r a_{m+1}-b_{r+1}a_m)\equiv0\pmod s
$$
locally at every good prime dividing $s$. Since $m$ is odd the
normalization $R_j=-2^{2-2j-\lfloor5j/2\rfloor}D_j a_j/\Phi_j$
changes its power of two by $-5$. For $r=0$, use $b_0=1/4$,
$b_1=1196$ and $32b_0=8$ to get (3), including all prime powers.
For $r=1$, every prime $p>7$ dividing $m-1$ is also unselected
since $\{m/p\}=1/p$. Thus $b_2=18662336$ gives
$$
                   598R_{m+1}\equiv291599 R_m\pmod p .         \tag{4}
$$
In particular there is another fixed arc as in (2), now of
radius $1/(2(598+291599))$.

## Every sufficiently large prime, with both entries nonzero

For (3) take $u=vP$ with $1\le v<L$ inverse to $P$ modulo $L$.
This proves the simultaneous assertion. For $P=p$ prime write
$m=A p^2+C p$, $A=180v^2$, $C=23v$. Both coefficients range
over fixed finite sets. For all sufficiently large primes,
$v_p(D_m)=2$ and
$$
                 p^2 a_m\equiv4b_C\,a_A\pmod p.               \tag{5}
$$
To verify this, use the [Cartier extraction](20261229-dyadic-gcd.md#transfer-of-a-rational-primitive)
$\mathcal C$. For fixed $t$ and $p>4t+5$, only the simple
poles of $F_t$ survive, hence
$\mathcal C F_t=4(-1)^t b_t F_0$. Frobenius then gives
$$
 \mathcal C F_m=F_{Ap+C},\qquad
 \mathcal C^2 F_m=4(-1)^C b_C F_A.
$$
All integration indices have absolute value below $p^3$.
After multiplying the primitive by $p^2$, the surviving indices
are precisely the nonzero multiples of $p^2$, divided now by
their quotient by $p^2$. This gives the rational primitive after
the double extraction at $x^{p^2}$. Both endpoints are fixed
under this Frobenius power. The signs cancel since $m-A$ has
the parity of $C$, proving (5).

The finitely many rational values $4b_C a_A$ are nonzero.
Indeed [denominator growth](20260906-salikhov-mod5-support.md#signed-asymptotic-for-the-actual-integral) gives
$b_j\ge1196\cdot10^{4(j-1)}$ for $j\ge1$. On the integration
segment $|x|^2\le5$, $|25-x^2|\ge20$ give $|B|\le4$, whence
$|a_j+b_j\pi|\le4^j$. This proves (1).

## Primes above the square-root cutoff

For $\gg U$ admissible $u\in[U,2U]$, (4) holds at a prime
$p>100U>\sqrt{3m}$. Indeed $f(u)=m-1$ is irreducible of
discriminant $1249$. Let $T$ count the progression in this interval.
The log product of its $f(u)$ is $2T\log U+O(T)$, with natural logs.
Primes up to $100U$ account for $(1+o(1))T\log U$. For primes
away from $2\cdot 180\cdot1249 L$ the number of roots modulo every
power of $p$ is $1+(\frac{1249}p)$ by Hensel lifting. The count at
each power is this number times $T/p^j$ with error $O(1)$.
The weighted rounding errors total $O(U)$ by the prime number
theorem, as each prime costs $O(\log U)$. The main term follows
by partial summation from the prime number theorem in fixed
progressions. The finitely many omitted primes cost $O_L(T+\log U)$
in total, since a fixed separable quadratic has boundedly many
roots modulo powers of a fixed prime (complete the square and
remove the fixed valuation of its nonzero discriminant).
Each row supplies at most $O(\log U)$, proving the assertion.

One may require many simultaneous observations of both kinds.
In the preceding positive proportion of rows, all but $o(U)$
have the product of primes above $301$ dividing $u$ at least
$U^{1-o(1)}$. Indeed summing $\log p$ for each prime power
$p^j\mid u$ with $j\ge2$ costs $O(U)$ over the entire interval,
since $\sum_p\log p/(p(p-1))$ converges.
Discard rows where this cost exceeds $\sqrt{\log U}$. Removing
the finitely many small prime factors once more costs $O(1)$
in log per row. Thus (3) gives arc escape of total prime
weight $\gg\log m$ across the pair at primes dividing $u$, in
addition to the prime from (4) dividing $m-1$.

## Rounded controls

The two exclusions can fail simultaneously for general rounded
integers with the actual denominators. In the
[arbitrary-array argument](20261229-single-shell-prime.md)
use instead the product of all odd primes dividing $m(m-1)$,
which is only polynomial in $m$. Prescribe the residues
$(p-1)/2$ on both rows. These residues are inside both central
arcs on the respective primes just obtained, since $p>301$ for
(3) and $p>292197$ for (4) when $U$ is sufficiently large. For every sufficiently large such $m$
one can take a common $x\in[3,4]$ with any prescribed first
$\lfloor.70m\rfloor$ decimal places, and $r_j\in8\mathbb Z$
within $10^{-1.17m}$ of $g_jx$. An irrational control on unbounded
scales follows by nesting open intervals. The control does not
keep the exact primitive identity or impose the three-pair menu.
