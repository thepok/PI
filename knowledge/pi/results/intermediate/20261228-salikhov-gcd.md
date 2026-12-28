# Common divisors of the Salikhov numerators

**Label** — `proof sketch`. Use the [denominator sieve](20261228-denominator-sieve.md#why-these-are-denominators-for-actual-pi)
with its exact normalization. Put
$$
 w_n=\frac{D_n}{\Phi_n}2^{2-\lfloor5n/2\rfloor-2n},\qquad
 g_n=w_n b_n=F_n u_n,\qquad R_n=-w_n a_n=P_n/4^n .
$$
Here $g_n$ is dyadic, $R_n$ is integral and $R_n/g_n=-a_n/b_n$.
For every integer $N\ge1$,
$$
                     \gcd_{N\le n\le20N}R_n=8 .                    \tag{1}
$$
In particular all the approximations use the coarser grid $8\mathbb Z/g_n$.
The common factor matters when testing one real number on
[many successive grids](20261228-grid-rigidity.md).

## The exact two-part

Let $v=v_2$ with $v(2)=1$, $s(n)$ the number of binary ones
and $k=\lfloor\log_2 n\rfloor$. We claim
$$
 v(R_n)=k+4-s(n)\quad(n\text{ odd}),\qquad
 v(R_n)\ge k+3-s(n)\quad(n\text{ even}).                           \tag{2}
$$
Thus $8\mid R_n$ always and $v(R_{2^j-1})=3$. Every interval $[N,2N]$
contains such an index.

Use the [convergent two-adic primitive](20260906-salikhov-mod5-support.md#linear-depth-two-adic-companion-divisibility).
Write its integrand as $\gamma_n t^{2n}(1-t)^{2n} W_n(t)$,
where $v(\gamma_n)=(9n-1)/2$ and $c_j=[t^j] W_n(t)$ satisfies
$v(c_0)=0$, $v(c_j)\ge j/2$. For odd $n$ and odd $j$ this improves
to $j/2+1$. Indeed the exponents $2n,-3n-1$ in all five linear
factors of $W_n$ are then even. An odd-degree term in their
product uses an odd-degree binomial from at least one factor,
and that binomial is even, also for negative even exponents.
Each linear coefficient already contributes at least $1/2$
per degree after the constant unit is removed.

By integrating each monomial times the fixed polynomial,
$$
 a_n=\gamma_n\sum_{j\ge0}c_j B_j,\qquad
 B_j=\frac{(2n+j)!(2n)!}{(4n+j+1)!}.
$$
This beta integral is a rational identity for polynomials. Grouping
is legitimate by the coefficient bound and logarithmic loss from
the denominators of the primitive. Legendre's formula gives
$$
 v(B_j)=s(4n+j+1)-s(2n+j)-s(n)-1,\qquad v(B_0)=-s(n).
$$
For $j\ge1$, let $h$ be the number of binary carries in
$(4n+j+1)+(j-1)=4n+2j$. Then
$$
       v(c_j B_j)+s(n)\ge j/2-1-s(j-1)+h .
$$
If $j=2m$, the low two bits add as $01+11$ or $11+01$,
so $h\ge2$ and $s(j-1)=1+s(m-1)\le m$. The bound is at least one.
For $j=2m+1$ it is at least $-1/2$ since $s(m)\le m$.
For odd $n$ the extra unit of valuation makes it strictly positive.
Thus for odd $n$ the constant term is uniquely minimal. For even
$n$ the loss is at most $1/2$. Inserting $v(D_n)=k+2$ and the
power of two in $w_n$ gives (2). For even $n$ we have $s(n)\le k$.

## Transport at odd primes

Let $p$ be any odd prime, $q=p^j$, $j\ge0$, $t\ge1$, and
$d=\lfloor\log_p(4t)\rfloor$. Then
$$
      p^{j+d} a_{qt}\equiv(-1)^{(q-1)/2}p^d a_t\pmod p.             \tag{3}
$$
Both sides are $p$-integral. If the right side is a unit then
$p\nmid R_{qt}$, since $v_p(D_{qt})=j+d$ and dividing by $\Phi_{qt}$
cannot introduce a prime factor.

For details take $C_{n,m},D_{n,l},E_m,J_m$ from the
[partial fractions and polynomial part](20260906-salikhov-mod5-support.md#full-rational-companion-and-local-pair).
The notation $D_{n,l}$ denotes a coefficient, distinct from
the lcm $D_n$. In the formula
$$
 a_n=(-1)^{n+1}\sum_{m=1}^{3n}\frac{C_{n,m}E_m}{m}
       +5\sum_{l=0}^{2n-1}\frac{D_{n,l}J_{4n-1-2l}}{4n-1-2l}
$$
all the displayed numerators are dyadic. At $n=qt$ only denominators
divisible by $qp^d$ matter after scaling. Reducing the coefficient
formulas in characteristic $p$ gives
$$
 C_{qt,qm}\equiv C_{t,m},\qquad
 D_{qt,ql+(q-1)/2}\equiv25^{(q-1)/2}D_{t,l}\pmod p.
$$
Indeed $C_{n,m}$ extracts degree $3n-m$ from
$((w-1)^2 H(w)^2/(2-w)^3)^n/(2-w)$ with $H$ from the sieve.
The $q$-th power substitutes $w^q$ and the remaining coefficients
$2^{-1-qr}$ equal $2^{-1-r}$ modulo $p$. For $D_{n,l}$ use the
same substitution in $((1+6y+25y^2)^2/(1-25y)^3)^n/(1-25y)$.
The extra factor is one modulo $p$ for $p\ne5$, and for $p=5$
the whole polynomial contribution vanishes. The indicated index
has $4qt-1-2(ql+(q-1)/2)=q(4t-1-2l)$. Finally Frobenius sends
$i$ to $(-1)^{(q-1)/2}i$ in the Gaussian ring modulo $p$, giving
the same sign on $E_{qm},J_{qm}$ relative to $E_m,J_m$. This
proves (3), including when $p$ divides one of the small denominators.

## Propagating through the quartic

Use the [published recurrence](https://sites.math.rutgers.edu/~zeilberg/tokhniot/oSALIKHOVpi3.txt)
$\sum_{j=0}^3 T_j(n)y_{n+j}=0$ for $a,b$. The source uses
$-I_n/5$, so $a_1=-11272/3,\ a_2=-6156093056/105$ in our convention.
Set
$$
 Q(X)=559455X^4+3399916X^3+7651391X^2+7554302X+2760952 .
$$
Then $T_0(X)=L(X)Q(X+1)$ with
$L(X)=-1024(2X+5)(2X+3)(2X+1)(X+2)(X+1)$.
Define
$$
 M(X)=\begin{pmatrix}
 -T_1&-T_2&-T_3\\ T_0&0&0\\0&T_0&0
 \end{pmatrix}(X).
$$
The matrix $M(n)/T_0(n)$ carries the column of three consecutive
values starting at $n+1$ back one step over $\mathbb Q$.

Every entry of $M(X)M(X+1)$ is a multiple of $Q(X+1)$ in
$\mathbb Z[X]$. This is immediate in the lower rows and for
the last entry of the first row since $Q(X+1)\mid T_3(X+1)$.
The other two checks are the zero remainders of
$$
 T_0(X+1)T_j(X)-T_1(X)T_{j-1}(X+1),\qquad j=2,3,
$$
modulo $Q(X+1)$. The exact calculation is reproduced below.
Also $Q$ is primitive and $Q(X),Q(X+1)$ are coprime over $\mathbb Q$.
For example modulo 7 the Euclidean algorithm has successive
remainders proportional to $5+6X+2X^2+3X^3,\ 4+3X,\ 5$.

It follows that in $M(1)\cdots M(t-1)$ one can cancel
$\prod_{i=2}^{t-1}Q(i)$ from the denominator of the backward
transfer **before specializing** at integers. Indeed start with
$M(X+1)\cdots M(X+t-1)$. For any irreducible factor over
$\mathbb Q$, the indices $i$ where it divides $Q(X+i)$ cannot be
consecutive. Thus the corresponding adjacent matrix pairs
$M(X+i-1)M(X+i)$ are disjoint, giving the full required multiplicity.
Gauss's lemma gives integral quotients. The denominator left for
$t\ge2$ is just $Q(t)\prod_{i=1}^{t-1} L(i)$.

In particular, if $p>4(t+2)$ and $p\nmid Q(t)$, the three values
$a_t,a_{t+1},a_{t+2}$ cannot all vanish modulo $p$. Otherwise
$a_1,a_2$ would both vanish by this transfer (immediate for $t=1$).
Their numerators have gcd 8. This argument allows internal zeros
of $Q$ modulo $p$.

## Finding an index for each odd prime

Let $q$ be the largest power of $p$ at most $N$, including 1.
If $pq\le20N$ and $p\ne1409$, use (3) at $pq$ with seed $t=1$.
Indeed $11272=8\cdot1409$ with $1409$ prime, and the factor of
three in the denominator is exactly accounted for by $d$.
For $p=1409$ and $pq\le10N$, instead use index $2pq$ with seed 2.

Otherwise $p>20$. For $p=23,29,31$ use $2q$, since $N/q<p/20<2$
and $6156093056$ is prime to these three primes. For $p\ge37$
write $h=\lceil N/q\rceil$. We have
$$
                  4(h+6)<p,\qquad (h+6)q\le8N ,
$$
since $N/q<p/20$ (or $p/10$ at $1409$).
Choose $t$ among $h,\ldots,h+4$ with $p\nmid Q(t)$,
possible since $Q$ is primitive of degree four.
At least one $a_u$ for $t\le u\le t+2$ is a unit by the preceding
transfer. Use (3) at $qu$ with $d=0$. This excludes every odd prime
from the gcd and proves (1).

## Checks and scope

Run `python workflows/experiments/pi_salikhov_gcd.py`.
The program verifies the published recurrence by a polynomial
identity under the integral. The residual after clearing the
13 elimination pivots has degree at most 22 in $n$, hence 23
exact evaluations suffice. The primitive vanishes at both
endpoints, and irrationality of $\pi$ separates $a_n,b_n$.
The program also checks the two polynomial cancellations above.

**Label** — `experiment`. Computing the numerators by an integer
recurrence gives gcd 8 for every $1\le N\le100$ even on $[N,2N]$.
The proof above uses $[N,20N]$. No assertion on the decimal digits
of $\pi$ follows from the gcd alone.
