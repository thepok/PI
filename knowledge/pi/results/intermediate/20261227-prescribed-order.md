# Forcing a prescribed prime divisor of the order in a short-period return

**Label** — `proof sketch`, using the one-term estimate (3) from
[multiplier sampling](20261227-multiplier-sampling.md#joint-sampling-at-boundedly-many-shifts)
conditional on the cited Darling preprint.

Let $N=2^k$, let $J\to\infty$ be an integer with $J^5=o(N)$,
and fix $0<\delta<1/4$. For **every prime** $P$ with
$J^{1+\delta}\le P\le 2J^{2+\delta}$ there are
$N\le n<2N$, a prime power $q$, and integers $m>0,p$ such that $(qm,10)=1$ and
$$
      |qm10^n\pi-p|<1/J,\qquad (p,qm)=1,\qquad
      P\mid\operatorname{ord}_q(10),\qquad
      \operatorname{ord}_{qm}(10)\le P J^{3+\delta}.          \tag{1}
$$
Either $q$ is a prime congruent to one modulo $P$, or $q$ is a
power of $P$ of exponent at least two. The latter is unnecessary
except for $O(J^{2+\delta/2})$ primes, by the proof below.

In particular, for any fixed $0<\gamma<1/8$ we may take
$J=\lceil k^{1/8-\gamma}\rceil$, $P\in[J^{1+\delta},2J^{1+\delta}]$
and $\delta$ small enough that $(4+2\delta)(1/8-\gamma)<1/2$. Then the **entire** denominator
divides $10^T-1$ for some $T\le\sqrt k$, the error is at most
$k^{-1/8+\gamma}$, and the prescribed prime divides the order of
the distinguished factor even after reduction. For **prime** $q$
one may take $J=\lceil k^{1/10-\gamma}\rceil$ with $0<\gamma<1/10$
and $(5+2\delta)(1/10-\gamma)<1/2$ for almost any prime $P\in[J^{2+\delta},2J^{2+\delta}]$, since
the prime number theorem gives $\gg J^{2+\delta}/\log J$ choices.

This changes the family in the [short-period test](20261227-short-period.md).
The factor $q$ is selected by an order divisor and can differ from the prescribed ternary denominator.
The remaining factor can include powers of three. There is no
cancellation estimate here for $p10^j/(qm)$ on intervals much
shorter than its period. In particular (1) does not give a new
digit of $\pi$. The point is to make the unknown multiplier itself
have small period while preventing an accidental return with only
small-order factors in its reduced denominator.

## A start far from all the short periods

Put $x_i=10^i\pi$, $v=\lceil J^{\delta/4}\rceil$, $U=Pv$ and
$L=2Jv$. In the middle third of $[N,2N)$ choose a start $c$ with
$$
          \|B x_c\|>10^{-3L}\qquad(1\le B\le10^L).        \tag{2}
$$
Otherwise each start has a rational approximant within $10^{-3L}$
of denominator at most $10^L$. Consecutive approximants must be
exact multiples by ten, by the separation of two different rationals.
Their errors multiply by ten, forcing $\|s10^i\pi\|<10^{-N/4}$
at the first start $i$ for some $s\le10^L$. This contradicts
the cited estimate with one term, $C=2,\rho=1/2$, since $L=o(N)$.
This is the only arithmetic input on $\pi$.

For $1\le h\le4Jv$ put
$$
                 F_h=\frac{10^{Ph}-1}{10^h-1}.
$$
Suppose $10^{Ph}-1$ divides $D$ and $F_h$ does not divide $p_0$.
Choose a prime $r$ whose valuation in $F_h$ exceeds its valuation
in $p_0$. The denominator of $p_0/D$ in lowest terms retains at
least the power $r^{1+v_r(10^h-1)}$. If $r$ does not divide
$10^h-1$, take $q=r$. Otherwise the geometric sum gives $r=P$,
and take $q=P^{1+v_P(10^h-1)}$. In both cases $q$ divides
$10^{Ph}-1$ but not $10^h-1$, so $P\mid\operatorname{ord}_q(10)$.
In the prime case $q\equiv1\pmod P$. The second case requires
$P$ to divide $\prod_{j=1}^{4Jv}(10^j-1)$, yielding the asserted
exception bound by taking logarithms.

## The two tests

On each side of $c$ take the $J+1$ starts
$$
           c\pm tU,\qquad 2\le t\le J+2 .
$$
They lie in the stated time window by $J^5=o(N)$. On either
side two fractional parts lie in the same one of $J$ equal cells.
Write their starts $i,i+rU$ in increasing order. Then
$$
                  |(10^{rU}-1)x_i-p_0|<1/J,\quad 1\le r\le J.
$$
If $F_{rv}\nmid p_0$ on either side, reduce the fraction. This gives
(1) with period dividing $rU$, since reduction only decreases the
error. Otherwise, on both sides,
$$
            \|(10^{rv}-1)x_i\|< 1/(J F_{rv}).
$$
Hence at the two selected earlier starts $i_-<c<i_+$ we have
$$
        \|B x_{i_\pm}\|<10^{-0.9U},\qquad
        B=\operatorname{lcm}(10^{rv}-1:r=r_-,r_+)\le10^L .
$$
Indeed multiplication costs at most $10^L$ while
$F_{rv}\ge10^{(P-1)rv}$ and $L=o(U)$. Also $B$ divides $10^l-1$
for $l=v\operatorname{lcm}(r_-,r_+)\le vJ^2$.

Write $i_+-i_-=Ph_0$. Shift the right start further by $aP$, with
$0\le a<v/16$ chosen so $(h,l)=1$ for $h=h_0+a$. This is possible
by inclusion-exclusion. The count of coprime choices is the length
of the interval times $\prod_{r\mid l}(1-1/r)$ up to an error
$O(2^{\omega(l)})$, with the product over primes. The product
is at least $2^{-\omega(l)}$, and $4^{\omega(l)}=J^{o(1)}$
uniformly by $\omega(l)!\le l\le vJ^2$. Thus $h\le4Jv$ and
$aP\le U/16$. The shifted right start remains in the time window.
Taking the difference gives a second return
$$
            |B(10^{Ph}-1)x_{i_-}-p_1|<10^{-0.8U}.          \tag{3}
$$
Now $F_h$ cannot divide $p_1$. Otherwise
$\|(10^h-1)B x_{i_-}\|<10^{-0.8U}/F_h$. Since
$(10^h-1)\|B x_{i_-}\|<1/2$, this norm is exactly
$(10^h-1)\|B x_{i_-}\|$. It follows that
$$
      \|B x_c\|\le 10^{c-i_-}\frac{10^{-0.8U}}{10^{Ph}-1},
$$
contradicting (2) since $c-i_-<Ph$. Thus (3) retains a required
prime power even after reduction.

Finally $P$ divides neither $v$ nor $r_-r_+$, so $\gcd(l,Ph)=1$.
Hence $\gcd(10^l-1,10^{Ph}-1)=9$. Their product divides
$9(10^{lPh}-1)$, which divides $10^{9lPh}-1$ by the geometric
sum modulo nine. Consequently the reduced denominator has period
at most $9lPh\le36P v^2 J^3\le P J^{3+\delta}$. This proves (1).

In the second case the error is exponentially small in $U$.
The first case is where the polynomial radius enters, and no
exponential guarantee for both cases is asserted.
