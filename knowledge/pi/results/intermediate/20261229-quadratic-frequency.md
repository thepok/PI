# More frequent short words in products of quadratic digit series

**Label** — `proof sketch`. Take $w=Axy+Bx+C'y+F'$ with rational
coefficients and $A\ne0$, using the two irrational degree-two
morphic digit models of
[growing quadratic words](20261229-growing-quadratic-words.md).
Use the same base $b$, and put $T=\log\log N$. There are fixed
$c,\kappa,K>0$ such that for every integer
$$
 1\le s\le \exp(cT^{2/3}),\qquad
 V(s)=\exp\big(K(\log(2+s))^{3/2}\big),\qquad
 D_s=\frac{\exp(\kappa L_s - V(s))}{\log N},
$$
every word of length $s$ occurs at least $ND_s$ times between
positions $N/5$ and $2N/3$ for all large $N$. Here
$$
 L_s=\max\left(T^{1/(1+r_0/2)},\,
 (T/(s+1)^{r_0/4})^{1/(1+r_0/4)}\right),
$$
where $r_0$ is the fixed degree of the
compositum used for simultaneous prime rotations in the cited proof.
The conclusion at this $N,s$ allows up to $\sqrt N D_s$ digit
substitutions through $N$ in **each** input, with arbitrary later
digits. The constants are uniform in the changes.

The main gain is the frequency at short lengths. At the coarser
scale of errors and counts involving $\exp(-(\log N)^\eta)$,
[polynomial products](20261229-polynomial-products.md) already give a
longer range by decreasing the exponent. The last section below
combines that argument with an extra prime pool to give the gain
$\exp(\kappa'\sqrt T)$ over $N/\log N$ even up to
$c_1 T^{1/9}/(\log T)^{5/9}$ digits for a single bilinear product.

In particular for any fixed $0<\eta<1$, decreasing $c$ gives
frequency at least $N\exp(- (\log N)^\eta)$ and permits
$\sqrt N\exp(- (\log N)^\eta)$ edits, simultaneously for
all lengths in the stated range. For
$s\le\exp(c'(\log T)^{2/3})$ with $c'$ small, the count is
at least $N\exp(\kappa L_s/2)/\log N$.
For a single bilinear product there is only one form,
so $r_0=2$ and $L_s=\max(\sqrt T,T^{2/3}/(s+1)^{1/3})$.
All the conditional applications to $\pi^2$ of the cited note
follow with these parameters, by setting both inputs to $\pi$.
No quadratic digit model of $\pi$ is asserted.

## Small positive logarithms

For each integer $j\ge1$ there are positive integers $U_j,V_j$
with
$$
 2^{-j-1}\le \log(U_j/V_j)\le 2^{1-j}.
$$
Each side of the ratio is a product of at most
$\exp(O((\log(2+j))^{3/2}))$ positive integers of at most that size.

To prove this choose a large integer $d$, put $n=10d^2$, and
find integers $|c_i|\le n$, $1\le i\le n$, not all zero, with
$\sum_i c_i i^k=0$ for $0\le k<d$. Take differences of two
vectors in $\{0,\ldots,n\}^n$ with identical moments, possible
since the number of moment lists is at most
$\prod_{k<d}n^{k+3}<(n+1)^n$.
Let $m\ge d$ be the first order with nonzero moment. We have
$$
                  m\ll d\sqrt{\log d}.
$$
Indeed $m<n$ by Vandermonde. For $P_0(z)=\sum_i c_i z^i$
the mean of $\log|P_0(e^{\mathrm i\theta})|$ is nonnegative,
by factoring the integer polynomial and using the elementary
circle mean $\log\max(1,|a|)$ for $\log|e^{\mathrm i\theta}-a|$.
The latter follows by the logarithm series inside the disk,
factoring out $a$ outside, and the integrable logarithmic limit
at the boundary. The log is at most $2\log n$ everywhere.
On $|\theta|\le m/(10n)$, Taylor expansion in the real
variable $\theta$ through order $m-1$ gives absolute value
at most $n^2(n|\theta|)^m/m!\le n^2e^{-m}$ for the polynomial.
Thus $m^2/n\ll\log n$.

Write
$$
 F(u)=\sum_i c_i\log(1+iu),\qquad
 L(v)=\max_{0\le u\le v}|F(u)|\qquad(0<v\le n^{-10}),
$$
where $i$ inside $1+iu$ is the integer index. Uniformly
$$
 \frac{v^m}{2m(4e)^{2m}}\le L(v)\le 2n^2(nv)^m,
 \qquad \max_{[0,v]}|F'|\ll m^3 L(v)/v.                 \tag{1}
$$
In fact the Taylor polynomial $P$ through degree $2m$ has
coefficient of $u^m$ of absolute value at least $1/m$.
Every coefficient of $P(vx)$ is at most
$(4e)^{2m}\|P\|_{[0,v]}$ in absolute value. Interpolating on
$x=l/a$, $0\le l\le a=2m$, the sum of the coefficient bounds
for the basis polynomials is at most
$\sum_l 2^a a^a/(l!(a-l)!)\le (4e)^a$.
The error $|F-P|+v|F'-P'|$ is $O(n^2(nv)^{2m+1})$ by the
logarithm series, negligible against $v^m/(m(4e)^{2m})$.
For the derivative bound expand $P(v(1+\cos\theta)/2)$ in
cosines through degree $2m$. Each coefficient is bounded by
$2\|P\|_{[0,v]}$, and the derivative of $\cos(l\theta)$
with respect to $\cos\theta$ has magnitude at most $l^2$
by the sine addition formula. These bounds prove (1).

Set $f(d)=d(\log d)^{3/2}$. For a fixed sufficiently large $C_1$,
(1) gives $L(n^{-10})\ge e^{-C_1 f(d)}$. Also
$L(\exp(-C_2(\log d)^{3/2}))\le e^{-C_2 f(d)/2}$ for large $d$.
Choose $C_2>8C_1$. Taking $d$ over powers of two covers all
large $j\log 2$ between $C_1 f(d)$ and $C_2 f(d)/2$.
By continuity take the first $v$ with $L(v)=2^{-j}$, so
$|F(v)|=2^{-j}$.
With $t=\lceil1/v\rceil$ we have $0\le v-1/t\le v^2$.
By (1) the relative change is $O(m^3v)=o(1)$.
But $F(1/t)=\sum_i c_i\log(t+i)$ since $\sum_i c_i=0$.
Invert if necessary. There are at most $n^2$ factors per side,
each $\le n+1+\exp(C_2(\log d)^{3/2})$, giving the claim.
For finitely many smaller $j$ take the ratio $1+2^{-j}$.

## Placing the leading digits

Use the notation of the cited proof for the series
$B_0w=\sum_{l\ge0}(A_l+E_l)b^{-l}$, the fixed floor
denominator $D$ and the nonzero axis-free starting shell
$S(a_0)$. For the desired word take the midpoint $z_*$ and
$\rho=b^{-B_0(s+1)}/4$ of its translated-cell construction.
Every point within $2\rho$ of $z_*$ modulo one gives the word
after a prescribed offset $k_j\le B_0(s+1)$ when translated
by $j/B_0$ for any $0\le j<B_0$.

Let $p=\lfloor\lambda L_s\rfloor$ with $\lambda>0$ small
and fixed. The shell multiplier before choosing the word will be
$C=2^{p+1} S(a_0)$. We can choose
$$
 M=\left\lceil\exp(K_0(\log(2+s))^{3/2})\right\rceil,
 \quad 1\le m_i\le M\quad(1\le i\le M)
$$
with fixed sufficiently large $K_0$, and an integer
$h=O(p+M\log M)$ with $b^{-h}=o(\rho)$, so that
$$
                C b^{-h}\prod_i m_i\equiv z_*+\xi\pmod1,
                 \qquad |\xi|<\rho.                         \tag{2}
$$
Indeed take $J=O_b(1+B_0(s+1))$ with $2^{1-J}<\rho/4$
and $R=\lceil10+4\log b\rceil$.
Start with $L=b^{B_0(s+1)}\prod_{j=1}^J V_j^R$.
By replacing copies of $V_j$ by $U_j$ one can increase
$\log L$ by any amount in $[0,\log b]$ up to a deficit of
at most $2^{1-J}$. Greedily use each scale in order,
since the first logarithm is at least $1/4$ and the ratio
of each logarithm to the next is at most eight. Put $z=1+z_*$ for $C>0$ and $z=2-z_*$ otherwise,
and $h=\lceil\log_b(|C|L/z)\rceil$. Approximate the increase
$\log(zb^h/(|C|L))$. This gives (2) since $z\le2$.
Pad the resulting factor list by ones. The logarithm lemma
bounds both its length and its entries as claimed. The factor
$2^p$ gives $b^{-h}=o(\rho)$ uniformly.

## Additional split primes

Use $M$ distinct primes $P_i$ in $(Z,2Z]$ with
$Z=\exp((\log M)^3)$ as in the small rotations step of
the cited proof. Set
$$
                H_1=a_0\prod_i P_i^{m_i-1}.
$$
In particular $\log H_1\ll M^2(\log M)^3$, even for fixed
$s$ by taking $K_0$ large. Choose $K$ in the statement
so large that $V(s)$ dominates this bound and
$\log(M\log M+2)$ each by a factor at least ten, and
then $c$ so small that $V(s)\le (\log N)^{1/10}$ for large $N$.

Choose $p$ distinct additional split primes from
$$
              \exp(T^4)<P\le\exp(\sqrt{\log N})
$$
with the same coordinate congruences and all required angles
at most $\delta/U$ in magnitude, where
$$
 U=\min(p,C_0\sqrt{p(s+1)})
$$
and $C_0$ is a sufficiently large fixed constant. Take $\delta$ small enough
that total rotation $3\delta$ preserves quadrants at $a_0$.
These primes are disjoint from the $P_i$.
The reciprocal sum $W$ over the whole eligible pool satisfies
$$
                 W\gg T/U^{r_0/2}.
$$
Indeed the shrinking-box proof in the cited note on each
dyadic interval $(Y,2Y]$ here gives
$\gg Y/(U^{r_0/2}\log Y)$ primes, since each complex
embedding pair costs one factor $U$ in volume.
The quoted prime ideal error $O(Y\exp(-c_0\sqrt{\log Y}))$
is uniformly negligible. Sum $1/\log Y$ over the dyadic
intervals. Consequently for $H$ equal to $H_1$ times the
product of an unordered set of $p$ such primes,
$$
 \sum_H \frac{H_1}{H}\ge
 \frac{(W-p\exp(-T^4))^p}{p!}\ge 4^p
$$
for sufficiently small $\lambda$, by choosing distinct
primes successively. Indeed $pU^{r_0/2}/T$ is bounded
by $\lambda^{1+r_0/2}$ when the first term defines $L_s$
and by $C_0^{r_0/2}\lambda^{1+r_0/4}$ in the other case.

Since $\log H\le\log H_1+p\sqrt{\log N}=o(\log N)$,
each $H$ supplies $\gg X/\log X$ final primes
$q\in(X,2X]$ for $X=DN/(4H)$ as before.
All norms $Hq$ are distinct across the choices since $q$
is the unique largest prime factor. They are congruent
modulo $D$, hence their indices $l=\lfloor Hq/D\rfloor$
are distinct as well. The contribution at the selected norm
is
$$
                 B_0 C\prod_i m_i\,(1+\epsilon),
                 \qquad |\epsilon|\le\rho/8.              \tag{3}
$$
In fact the $2^p$ conjugate allocations for the additional
primes give independent uniform signs on their angles for
each form separately. If $U=p$, their total always has
magnitude at most $\delta$. Otherwise, for angles $\theta_i$
and signs $\sigma_i$, the fraction with
$|\sum\sigma_i\theta_i|>\delta$ is at most
$$
 2\exp(-\delta^2/(2\sum\theta_i^2))
       \le 2\exp(-C_0^2(s+1)/2),
$$
with the zero variance case immediate. This follows by
multiplying the bounds $\cosh(t\theta_i)\le
\exp(t^2\theta_i^2/2)$ and optimizing over $t$.
For all other allocations the two remaining rotations
from $q$ and the $P_i$ together cost at most $2\delta$,
so every starting point on the full shells stays in its
original quadrant and keeps its coordinate residues.
On the exceptional allocations the total discrepancy per
allocation is bounded by a fixed constant times the
number of choices for $q$ orientation and the $P_i$
allocations, by the same full-plane factorization and
bounded weights. Divide by the nonzero starting total
and choose $C_0$ large enough to give (3). Since the
absolute unperturbed quantity $|C| b^{-h}\prod_i m_i$
is at most two, (3) costs at most $\rho/4$ after normalization.

## Isolating the centers and allowing errors

Take $R_0=2h+\lceil10\log_b\log N\rceil+10$,
so $R_0=o(\sqrt{\log X})$ uniformly.
The two sieve and tail estimates of growing quadratic words
apply with the following minor changes. In (1) there, the
only cost of prime factors of $H$ is
$\prod_{P\mid H}(1-1/P)^{-1}=O(1)$, by the chosen ranges
and the fixed $a_0$. In the proof of (2) there, replace
$(H,j)\mid a_0$ by $(H,j)\le |j|\ll\log X$, since some
$P_i$ may be small. This costs one extra logarithm in
the divisor sum. Thus all but $o(X/\log X)$ primes per $H$
have no competing norm within $R_0$ indices, and the
mean absolute $A$ tail beyond $R_0$ in units at $l$ is
$O((\log X)^3 b^{-R_0}+X^{-8})=o(1)$.
Discard tails larger than one. There remain at least
$$
                  \gg \frac{N\,4^p}{H_1\log N}               \tag{4}
$$
centers in total.

For the errors it suffices to assume polynomial growth and
$\sum_{l\le N}|E_l|\ll N D_s$ with fixed constants.
Indeed the two original quadratic rows have absolute
coefficient sums $O(\sqrt N)$ through $N$. Convolution
with either edit list of absolute sum $O(\sqrt N D_s)$,
and the product of those lists, meet this bound, as do
the linear terms. Here $D_s=o(1)$ and $ND_s\gg\sqrt N$.
Discard centers with nonzero integral error in $(l-h,l]$
or with $\sum_{i\ge1}|E_{l+i}|b^{-i}>1$.
This costs $O((h+1)ND_s)$ centers by summing the geometric
weights over distinct $l$, with negligible tails past $N$.
This is little-oh of (4) since $h=O(p+M\log M)$,
$\log H_1\le V(s)/10$ and $\kappa$ can be taken below
$\lambda\log(4)/2$.

Now the terms through $l-h$ after scaling by $b^{l-h}$
give an integer divided by $B_0$. By (2) and (3) the remaining
fractional part, before adding that rational, is within
$5\rho/4+O(b^{-h})<2\rho$ of $z_*$ modulo one.
The required word follows at the appropriate offset.
All starts lie in the stated range since $N/4-1\le l\le N/2$
and $h+s=o(N)$. Each occurs for at most $B_0$ centers.
The remaining count from (4) proves the claim uniformly.

## A longer range for the square-root gain

For a single bilinear product, the lower bound
$$
          D_s'=\exp(\kappa'\sqrt T)/\log N
$$
for the fraction of occurrences, and the allowance
$\sqrt N D_s'$ of digit changes per input, both hold for every
$$
            1\le s\le c_1 T^{1/9}/(\log T)^{5/9}
$$
with small fixed $c_1,\kappa'>0$. This complements the stronger
gain for fixed words above. The proof uses
[the polynomial product cost](20261229-polynomial-products.md#products-with-a-prescribed-suffix)
and only the all-orientations case of the additional split primes.

Take $p=\lfloor\lambda\sqrt T\rfloor$, $U=p$, and use
$h_0=C_2(s+1)$ for a sufficiently large fixed integer $C_2$.
We need the approximation (2) only modulo $1/B_0$ since a
translation by an integer multiple of $1/B_0$ is already allowed
in reading the digits. Write $b=2^v b'$ with $b'$ odd.
If $b'>1$, put $h=h_0$. As $r\equiv1\bmod b$ runs through
residues modulo $b^{h_0}$, the values
$$
                   B_0\, C r/b^h \pmod 1
$$
form a translated grid with $\gg (b')^{h_0}$ points.
Indeed $C=2^{p+1}S(a_0)$ and $B_0 S(a_0)$ is a fixed nonzero
integer, so the step has reduced denominator
$b^{h_0-1}/\gcd(b^{h_0-1},B_0 C)$. If $b'=1$ instead take
$h=h_0+\lfloor p/v\rfloor$. Cancelling the corresponding power
of two in $C$ gives a grid of $\gg b^{h_0}$ points by the
same calculation, with bounded remaining power of two in the
numerator. Thus choose a unit $r$ giving error at most $\rho/2$
before the multiplication by $B_0$, modulo $1/B_0$. We have
$b^{-h}\le\rho/100$ by increasing $C_2$.

Represent $r$ modulo $b^{h_0}$ as a product of positive $m_i$
of sum $O(h_0^{9/2}\sqrt{\log h_0})$. The grid value does not
change. In the first prime pool use $Z=\exp(C_3(\log h_0)^2)$
and angles less than $\delta/h_0^6$. As in
[the transfer proof](20261229-polynomial-products.md#transfer-to-growing-words),
take $C_3$ sufficiently large and $h_0$ above a fixed threshold
for the shrinking boxes. Hence
$$
     \log H_1\le C_4 h_0^{9/2}(\log h_0)^{5/2}
                        \le (\lambda/10)\sqrt T
$$
for sufficiently small $c_1$ and all large $N$.
This pool lies below the additional primes. Their reciprocal
sum estimate and (4) still hold since $r_0=2$ and $U=p$.
Now **all** orientations retain the required quadrants, so (3)
has no error, regardless of the size of the unscaled product.

Use the same sieve and tails, discarding future tails greater
than one from either list. The term $O(b^{-h})$ then has
absolute value at most $2b^{-h}/B_0$. Here $h=O(\sqrt T)$,
so $(h+1)ND_s'$ is negligible compared with (4) if
$\kappa'<\lambda/2$. This gives the asserted count and edit bound.
