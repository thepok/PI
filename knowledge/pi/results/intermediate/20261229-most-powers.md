# Most powers contain every short word if changes are sparse

**Label** — proof sketch. Fix an integer base $b\ge2$, a positive
integer $p$ and a rational affine image $y=(a\pi+c)/d$, with integers
$a,c,d$ satisfying $a\ne0,d>0$. Count unequal digits at distance
$p$ in its first $X$ fractional digits by $D_p(y,X)$.
Let $H=\lfloor\log_2 X\rfloor$. Suppose along a subsequence
$$
          D_p(y,X)\le H^{3/2+o(1)} .                              \tag{1}
$$
Under Anderson's Theorem 4 as used in the
[signed higher-degree estimate](20261229-signed-powers.md),
for every fixed $0<\eta<1$ there is a set of positive integers $r$
of natural density one on which **every** word of length
$$
             k_r=\lfloor(1-\eta)\log_b\log r\rfloor
$$
recurs in the base-$b$ expansion of $\pi^r$. Leading zeros count.
For each such sufficiently large $r$, each word occurs at least
$\gg_r (H^{3/2}/\log H)^r$ times through $X$ on one common further
subsequence, with constants allowed to depend on the fixed data.
With the integer Subspace Theorem alone, assume instead
$D_p(y,X)\le H^{1+o(1)}$ and use $\gg_r H^r$ occurrences.

In particular the statement applies to sparse changes of $\pi$
itself, with no restriction on which digits change. It also applies
to sufficiently sparse deviations from any one fixed digit, since
each deviation can cause at most two adjacent changes.
Neither (1) nor word coverage of $\pi$ is proved. The
[joint power control](20261229-joint-power-control.md)
explains a limitation of transfer from higher powers.

## Keeping the rational phase

Set $Z=(b^p-1)y$ and $U_n=\sum_{j\ge0}u_{n+j} b^{-j}$ for
$u_n=d_{n+p}(y)-d_n(y)$. Use the site selection in
[signed powers](20261229-signed-powers.md#separated-sites-and-light-neighborhoods)
with any fixed $0<\theta<1$ and put $G=H^{3/2}/\log H$ or $H$
respectively. In the independent version use one sufficiently large
fixed dyadic $h$. This gives $\gg G$ selected positions with
$b^{-p}\le |U_n|\le b$. By successive subdivision of this compact
range and passage to a subsequence, there is a fixed $z\ne0$
such that each fixed neighborhood of $z$ contains at least a
positive proportion of the selected $U_n$ eventually on the
subsequence. Indeed at each step retain a closed half interval
with at least half the preceding proportion infinitely often,
then take a diagonal subsequence.

For any fixed $r\ge2$ and any such positive proportion, the separated
sums $s=n_1+\cdots+n_r$ retain $\gg_r G^r$ witnesses from those sites.
Here and below the constant may depend on the chosen neighborhood.
Indeed both interference counts in the linked proof are $o(G^r)$
under (1) or its independent analogue. The same calculation works
in degree two. In the radius-$W$ interval around $s$, with
$W=\lfloor 2^{(1+\theta)H/2}/(10H^4)\rfloor$, only mixed terms from the indicated neighborhoods
contribute, with $r!$ orders per offset tuple.

Substitute $\pi=(dZ-c(b^p-1))/(a(b^p-1))$ as in that proof but
keep the denominator. At shifts $s-K$, for integers $0\le K\le W/2$,
$$
 b^{s-K}\pi^r\equiv t_K+
        b^{-K}\left(r!\left(\frac d{a(b^p-1)}\right)^r
                  \prod_i U_{n_i}+o(1)\right)\pmod1 .             \tag{2}
$$
The error inside the parentheses tends to zero by the exponential
tail bound there, uniformly in these shifts. The $t_K$ are the
earlier terms through $s-W-1$ after scaling and reduction modulo one.
Their denominators divide $|a(b^p-1)|^r$ and are coprime to $b$
eventually, since earlier terms acquire at least $W/2$ powers of
$b$. The identity $t_{K-1}=b t_K\bmod1$ shows they have a common
reduced denominator $q$ per witness.

## Large denominators already give the words

All possible prime divisors of $q$ lie in a fixed finite set
coprime to $b$. Choose $m$ such that $b^m$ is one modulo each
of these primes and one modulo four if 2 occurs. Put $C=b^m-1$.
Powers of $b^m$ modulo $q$ traverse all residues congruent to
one modulo $\gcd(q,C)$. Indeed for each relevant prime $\ell$,
$v_\ell((b^m)^j-1)=v_\ell(C)+v_\ell(j)$ by binomial expansion
(first use a power coprime to $\ell$, then raise to $\ell$
repeatedly). Hence the order is $q/\gcd(q,C)$ and all those
residues are reached. Multiplying by a unit preserves the spacing.
If $q>4 C b^{k_r}$, varying $K$ in $[W/4,W/2]$ thus visits the
middle half of every length-$k_r$ cylinder, since $q$ is bounded
at fixed $r$ and the mesh is at most $C/q$. The perturbation in
(2) there tends to zero.

## Small denominators and a factorial

Put $w=dz/(a(b^p-1))\ne0$, $x_r=\log_b(r!|w|^r)$,
$K_r=1+\lfloor x_r\rfloor$ and $v_r=b^{\{x_r\}-1}$.
We need the fractional parts of $\pm v_r+t$ to visit every
length-$k_r$ word in a short prefix simultaneously for all the
possible small-denominator shifts $t$.

For $R\le r<2R$ the fractional parts of $x_r$ have interval
discrepancy $O_b(R^{-1/6})$, uniformly in $w$. Here is an elementary
estimate. For integer $1\le h\le R^{1/3}$ the increments
$h\log_b((r+1)|w|)$ of $h x_r$ increase by steps comparable to
$h/R$ over a range of length $O_b(h)$. Discard those within
$\epsilon=\sqrt{h/R}$ of an integer, at cost $O_b(R\epsilon+h)$.
On each remaining interval between successive integers the
exponential sum is $O(1/\epsilon)$. Indeed telescope the successive
differences of $e(hx_r)$, where $e(t)=\exp(2\pi i t)$, against
$1/(e(\Delta)-1)$ at these increments $\Delta$. The reciprocal has
supremum and total variation $O(1/\epsilon)$ on that arc by its
cotangent formula. Thus the normalized sum is $O_b(\sqrt{h/R})$.
Convolve each interval enlarged by $R^{-1/6}$ at both ends with
the Fejér kernel of order $\lfloor R^{1/3}\rfloor$. Its tail outside
that radius is $O(R^{-1/6})$ by the bound
$1/(4\lfloor R^{1/3}\rfloor\|t\|^2)$. The nonconstant Fourier
coefficients are bounded by $1/h$ in modulus at frequency $h>0$.
Summing gives the claimed upper bound and the complement gives the
lower bound. It applies also to interval endpoints.

Take $k=\lfloor(1-\eta)\log_b\log(2R)\rfloor$ and
$L=\lfloor(\log_b R)/10\rfloor$. For a uniform number modulo one,
the chance its first $L$ digits miss some length-$k$ word is at most
$$
                 b^k(1-b^{-k})^{\lfloor L/k\rfloor}
$$
by testing disjoint blocks. Count boundaries of all length-$L$
cylinders as failures too. For each sign and shift, the map
$u\mapsto\{\pm b^{u-1}+t\}$ on $[0,1)$ has image law of bounded
density and pulls back the failure set into $O(b^L)$ intervals
including isolated points. There are $O_C(b^{2k})$ rational shifts
with denominator at most $4 C b^k$. Thus the fraction of $r$ in
the band failing any test is bounded by
$$
    O_{b,C}\left(b^{2k}
       \left(b^k e^{-\lfloor L/k\rfloor/b^k}+b^L R^{-1/6}\right)\right)
           =o(1).
$$
Here $b^k\le(\log(2R))^{1-\eta}$.

Sum over dyadic bands to get density one. Fix any sufficiently
large successful $r$ in its band. Then $K_r>0$ is fixed, and in
(2) we may take $K=K_r$ once $X$ is large. The main contribution
is as close as desired to $\operatorname{sgn}(w)^r v_r$ by choosing
the fixed neighborhood of $z$ sufficiently small. Since the tests
avoid every cylinder boundary for the finite list of small denominators,
all the first $L$ digits transfer for the corresponding shift $t_K$.
This covers every word of length $k_r\le k$. The large-denominator
argument covers all other witnesses. The sums are separated by at least $8W$ for large $X$ and lie below $3X/4$, so the occurrences are disjoint
across witnesses and inside the required prefix. The order of limits
fixes the successful exponent before increasing $X$. It gives no
uniform onset for all exponents.

## A fixed exponent in decimal

In this section put $G=H^{3/2}/\log H$, use Anderson's input and
let $F(X)$ count the first $X$ digits of $\pi$ differing from a
fixed background digit $a$.
A small fixed power also gives an alternative. If just three decimal
pairs recur in $\pi$ and $a$ is the loop digit, then either
$$
        F(X)\gg G(H/\log H)^{1/4}\quad\text{for all large }X
$$
or **at least three digits recur in $\pi^4$**. With $a=3,6$ at
least nine recur under the latter sparsity alternative, and for
$3\nmid a$ all ten do. For these two groups of backgrounds the respective
coverage conclusions already hold from $F(X)=X^{o(1)}$ on a subsequence.

### Nonterminating backgrounds

Use one-based indices. Write $\pi=u+\sum_{v\in A}h_v10^{-v}$,
where $u=3+a/9$, $A$ is the deviation set, and $h_v=d_v-a\ne0$.
When $a\notin\{0,9\}$ the reduced denominator $d$ of $u$ is 3 or 9.
For each fixed $r$, expand $\pi^r$ in sums of $0,\ldots,r$ positions
of $A$. At most $O_r(1+F(X)^r)$ distinct such sums lie through $X$.
In $[X/3,2X/3]$ therefore there is an interval of length $X^{1-o(1)}$
free of sums whenever $F(X)=X^{o(1)}$.

At any shift inside the middle third of this interval the earlier terms
give modulo one a rational phase $j/d^r$ with $3\nmid j$. Indeed after
multiplication by $d^r$ the constant term is a unit modulo three and
the others vanish there. Future terms give exponentially small error
since the absolute coefficient of position $n$ is $O_r((1+n)^r)$.
Thus the digits in this middle third agree with the rational orbit,
since it stays away from decimal boundaries. For $r\ge2$ its cycle
runs through all numerators in a fixed unit class modulo 9. Indeed
$10^{3^j}-1$ has 3-adic order $2+j$ by induction on cubing.
Spacing $9/d^r$ gives every fixed word for all large $r$.
When $r=4,d=3$, the six possible cycles begin with the nine-digit
integers $\lfloor10^9 j/81\rfloor$ padded on the left,
$j=1,2,4,5,7,8$. Each contains nine different digits.

### Terminating backgrounds

When $a=0,9$ the number $u$ is integral. Apply the separated-site
argument above directly to the deviation positions, replacing the
input $D_p$ by $F(X)\le c_4G(H/\log H)^{1/4}$, with $c_4$ small.
The site supply uses multiplier one since a long constant block
of 0 or 9 gives the required approximation to an integer. The
two collision counts only use the set of occupied sites, so apply
unchanged. Here $U_n=\sum_{q\ge0}|h_{n+q}|10^{-q}$ with
$h_i=0$ off the deviation set. Since the fourth power has
positive leading sign, (2) becomes
$$
      10^{s-K}\pi^4\equiv
        10^{-K}\left(24\prod_{i=1}^4 U_{n_i}+o(1)\right)\pmod1
$$
without a rational phase.
On the three-pair tail, every sufficiently late deviation has the same magnitude $t\in[1,9]$
and the deviation bits are isolated beyond a finite prefix. In
the tuple selection restrict to sites with the same following
eight bits by pigeonhole, decreasing $c_4$ by an absolute factor
if necessary. Put $B=10^8$ and let $P/B$ be one plus those
eight decimal bits. Then all $U_{n_i}/t$ lie between $P/B$ and
$(9P+1)/(9B)$. The last display with $K=7$ gives a leading zero and
the decimal digits of $24\prod U_{n_i}$ down through its first
fractional place, up to vanishing perturbation. These eight digits
always contain at least three distinct symbols. Here is the full
integer check, allowing one extra lower value at an exact boundary.

    from itertools import product
    B = 10**8
    for bits in product((0,1), repeat=8):
        if bits[0] or any(x*y for x,y in zip(bits,bits[1:])):
            continue
        P = B + sum(x*10**(7-i) for i,x in enumerate(bits))
        for t in range(1,10):
            a = 240*t**4*P**4
            lo = (a-1)//B**4
            hi = (240*t**4*(9*P+1)**4)//(9*B)**4
            for v in range(lo,hi+1):
                assert len(set(f"{v:08d}")) >= 3

Thus each surviving tuple contains three digits in the fourth
power, enough for recurrence of at least three by finiteness.
The argument leaves V1 for $\pi$ open. The
[joint power control](20261229-joint-power-control.md)
explains why coverage in higher powers alone cannot transfer back.
