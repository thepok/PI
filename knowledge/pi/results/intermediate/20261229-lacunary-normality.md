# Normality and signed graphs for two lacunary series

**Label — proof sketch.** The number
$$
                 x=\sum_{j\ge1}\frac{10^{-2^j}}{j^2}
$$
is normal in base ten, as is the inverse-binomial series below.
For each we obtain discrepancy $O(1/\log L)$, improved to
$O((\log L)^{-5})$ with a finite check, on the first $L$
positions and complete graphs at the parameters of the
[signed graph test](20261229-signed-graphs.md). The first argument
supplies all edges of a complete
graph as in the signed graph test, using a moving **composite**
denominator and longer windows. It uses no estimate for $\pi$
and makes no priority claim. In particular this is a test of the
arithmetic mechanism. The existence of such a graph remains open
for $\pi$.

## Removing most of the denominator

Put $N=2^n$, $A=\lfloor\log_3 n\rfloor$, $a_p=\lfloor\log_p n\rfloor$,
and use the rational partial sum $x^{(n)}$ through term $n$. Define
$$
 T=\operatorname{lcm}\big(3^A,\ (p-1)_{p\le n},\
        (p^{2a_p-1})_{p\le n/3,\ p\ne 3}\big)
$$
where $p$ runs through primes. Then
$$
        \log T=(1/3+o(1))n,\qquad v_3(T)=A.                 \tag{1}
$$
Indeed the distinct primes through $n/3$ contribute $n/3+o(n)$
by the prime number theorem. Extra exponents on primes through
$\sqrt n$ cost $O(\sqrt n\log n)$. The only larger primes outside
the initial range that can enter are $r>n/3$ with $2r+1$ prime.
Their number is $o(n/\log n)$. For any fixed finite list of odd
primes $l$, this condition excludes $r\equiv-1/2\bmod l$ for each,
once $n$ is large. By the [prime number theorem in fixed progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf)
their upper relative density among primes is at most
$\prod_l (1-1/(l-1))$, arbitrarily small. The valuation follows
from $p-1<n$.

Take $i_0=N+n^2$, put $z=10^{i_0}x^{(n)}$ and $Y=(10^T-1)z$.
Write $Y\equiv c/R\pmod1$ in lowest terms. Then
$$
 R=3^{A-2}P,\qquad P\mid\prod_{n/3<p\le n}p,\qquad
 R\mid10^T-1,\qquad \log R\le(2/3+o(1))n.                 \tag{2}
$$
To see this, the denominator of $z$ divides the square of
$\operatorname{lcm}(1,\dots,n)$ with 2 and 5 removed. At three it
has exact exponent $2A$, since on multiplying by $3^{2A}$ the
only surviving terms modulo three are those for $j=3^A$ and,
if present, $2\cdot3^A$. Each contributes 1. Now
$v_3(10^T-1)=A+2$ by lifting the exponent. The other primes
through $n/3$ are removed completely by Euler's theorem, and
at least one power is removed for each larger prime. Every
surviving large prime divides $10^T-1$. This proves (2),
without any hypothesis on how many of the larger primes survive.

In particular for nonnegative integers $j,u$,
$$
             10^{i_0+jT+u}x^{(n)}
           \equiv 10^u(z+jY)\pmod1.                         \tag{3}
$$
Indeed $(10^T-1)^2z$ is integral. Take a fixed $0<\eta\le1$ and
$J=\lfloor(\eta N-2n^2)/T\rfloor$. For $j<J$, $0\le u<T$, the error
in (3) on replacing $x^{(n)}$ by $x$ on the left is $O(10^{-n^2})$.
The key room is
$$
           \log J=(\log 2-1/3+o(1))n>(1/3+0.02)n.           \tag{4}
$$

## Short representatives on a powers-of-ten orbit

Uniformly for divisors $D>1$ of $R$ and units $a$ modulo $D$,
$$
 \frac1T\sum_{u<T}\min\left(1,\frac1{J\|a10^u/D\|}\right)=o(1).
                                                               \tag{5}
$$
In this formula $u$ starts at zero and the norm is distance to
the nearest integer. By (2) these are complete periods. If
$D\le J e^{-0.005n}$ the assertion is immediate. Otherwise
$D$ contains $\gg n/\log n$ primes in $(n/3,n]$ and
$B=\operatorname{ord}_D(10)$ grows faster than any power of $n$.
Indeed if $B\le n^C$ then $B$ has $n^{o(1)}$ divisors by the elementary
divisor bound. Each possible order $s\mid B$ accounts for at most
$O(\sqrt n)$ primes. For $s\le\sqrt n$ count the prime factors
of $10^s-1$, and otherwise use $p\equiv1\bmod s$.

To prove (5) it suffices to show that for any fixed $K>0$ the
orbit has $o(B)$ representatives of absolute value below $KD/J$.
Otherwise take a positive proportion of the orbit with one common
sign and let $U$ be their absolute values. All products in $UU$
are below $D$ by (2),(4), so distinct products remain distinct
modulo $D$. They lie in one coset of the powers of ten, giving
$|UU|\le B=O(|U|)$. But then the prime exponent vectors of $U$
have affine dimension $O(1)$. Indeed triangulate their convex hull
using these vectors as the vertices, inserting any unused points
by subdivision. In dimension $r$ each vertex has degree at least
$r$ and all edge midpoints are distinct. Thus at least
$r|U|/2$ distinct sums occur. Projection onto $r$ suitable prime
coordinates is injective on the affine span. Those exponents
are all $O(n)$, giving $|U|\le O(n)^r$, impossible.
This proves (5) by letting $K$ grow.

## A complete graph of signed projections

Use the $J$ starts $i_0+jT$ and put the rational label
$(j-j')Y$ on each ordered edge. The shifted error has circular
size $O(10^{-n^2})$ for all $T$ shifts by (3). For any fixed
nonzero integer $h$, abbreviate $e(t)=\exp(2\pi i t)$. Then
$$
 \mathbb E_{j,j'<J}\left|
    \mathbb E_{u<T}e\big(h(j-j')10^uY\big)\right|^2=o(1).   \tag{6}
$$
Indeed expand over two shifts $u,v$ and group by $d=v-u$
modulo $T$. Since $10^TY\equiv Y$, the result is
$$
 \mathbb E_{d,u<T}
       \left|\mathbb E_{j<J}e\big(j10^u h(10^d-1)Y\big)\right|^2.
$$
Only $O_h(1/n)$ of the $d$ give an integral phase coefficient
$h(10^d-1)Y$, by the order of ten modulo $3^{A-2-v_3(h)}$.
For every other $d$, reduce the coefficient to denominator $D\mid R$
and use (5) with the geometric sum bound.

Consequently as $m\to\infty$ sufficiently slowly the average
$m$-digit entropy deficit per symbol of the rational edge labels
tends to zero. First fix $m$, use (6) for the finitely many
frequencies needed to approximate each decimal cell from above
and below, and use continuity of finite entropy. Then diagonalize.
Take $m=o(n^2)$. There are at most two possible error prefixes
per edge, so the signed graph cost tends to zero with $H=T$ and
$q=R$. The diagonal pairs in (6) have vanishing weight.

For a direct finish, by Cauchy and (3), the squared Fourier mean
at $h$ over all $JT$ positions is at most
$$
 \mathbb E_{u<T}\left|\mathbb E_{j<J}e(h10^u(z+jY))\right|^2+o(1).
$$
Expanding the square and using (6) shows that this is $o(1)$.
Only $O(T+n^2)=o(N)$ positions of $[N,N+\eta N)$ were discarded.
Thus every fixed word has the uniform frequency on every such
initial fraction of the band. The estimates extend uniformly over
$0\le\eta\le1$ with error $o(N)$ in counts by taking a finite
mesh and using monotonicity. Summing over the dyadic bands gives
normality.

The arithmetic distinction is the exact survival of a growing
prime power and a short period that makes the second difference
integral. No analogous pair of facts has been obtained for $\pi$.

## The inverse-binomial series for the square of pi

The same normality result and signed graphs hold for
$$
      x_* = \sum_{j\ge1}\frac{10^{-2^j}}{j^2\binom{2j}{j}}.
$$
The sum without the lacunary weights is $\pi^2/18$.
Indeed $f(z)=2\arcsin^2(z/2)$ satisfies
$(4-z^2)f''-zf'=4$ with both initial values zero, so its
Taylor coefficients of degree $2j$ are $1/(j^2\binom{2j}{j})$
by the coefficient recurrence. Take $z=1$.

For $T$ include the factors $p-1$ up to $2n$ instead of $n$.
The same proof of (1) works with the finite list of multipliers
$2,4$ in place of just 2 for exceptional primes $r>n/3$,
testing primality of $2r+1$ or $4r+1$.
The ternary valuation of $T$ remains $A$, since if $3^{A+1}$
divided $p-1$ for an odd prime $p$ then $p-1$ would be at least
$2\cdot 3^{A+1}>2n$.
For $p\le n$, writing $e=v_p(j)$ and $b_p=\lfloor\log_p(2n)\rfloor$,
the denominator exponent is at most
$$
 2e+\sum_{k=e+1}^{b_p}
  (\lfloor 2j/p^k\rfloor-2\lfloor j/p^k\rfloor)
 \le e+b_p\le 2a_p+1.
$$
Accordingly replace $p^{2a_p-1}$ by $p^{2a_p}$ **only** for
$p\le\sqrt{2n}$ other than three. This costs $o(n)$ in (1).
For $\sqrt{2n}<p\le n$ the exponent is at most two and
for $n<p\le2n$ at most one. Hence all conclusions concerning
$P$ hold unchanged.

At three the exact denominator exponent of $z$ is
$2A+O(1)$. Here are details preventing hidden cancellation.
Write $Q=3^A$. When $2Q\le n<3Q$ the term $j=2Q$
alone reaches $2A+1$, since $j=Q$ has valuation $2A$
in the denominator and $e<A$ gives $e+b_3\le2A$.
For $Q\le n<2Q$, work modulo 9 after multiplying by $Q^2$.
All the powers of ten reduce to 1. Terms with $e\le A-3$
vanish by the same bound. The remaining nonzero contributions
are given below for $A\ge2$, retaining only $j\le n$.

| $j/Q$ | denominator exponent | contribution modulo nine |
|---|---:|---:|
| $2/3$ | $2A-1$ | $3\cdot8$ |
| $1$ | $2A$ | 5 |
| $14/9$ | $2A-1$ | $3\cdot5$ |
| $5/3$ | $2A$ | 4 |
| $17/9$ | $2A-1$ | $3\cdot4$ |

To check the table, put $j=3^e u$, $3\nmid u$. The quotient
$\binom{6m}{3m}/\binom{2m}{m}$ is a 3-adic unit equal to 1
modulo nine because removing multiples of three leaves pairs
$(3i+1)(3i+2)\equiv2\bmod9$. Thus compute just
$u^2\binom{2u}u$ for $u<18$ after separating the $3^{2e}$
factor. The running totals from $j=Q$ onwards are $2,8,3,6$
modulo nine. This gives denominator exponents $2A$ or $2A-1$.

Consequently $3^{A-2}$ in (2) is replaced by $3^{A+O(1)}$
with exponent at most $A-1$, still dividing $10^T-1$.
All later steps apply unchanged. Removing the lacunary
weights would remove the long intervals in (3) and (4),
so the conclusion does not transfer to the unweighted sum.

## Complete graphs at the original parameters

In fact both examples pass the
[signed graph test](20261229-signed-graphs.md) with its **original**
$H=\lfloor\sqrt n\rfloor$ and $q$ the largest power of three
at most $2n$. This part needs only (1)–(4) with $\eta=1/2$.
Put $Q=3^{v_3(R)}$, so $Q\mid q$ and $Q\asymp n$ for large $n$.
We can find distinct starts in $[N,2N)$ with tails within
$O(10^{-4H})$ on the circle of
$$
          \gamma+l/Q\qquad (0\le l<\lfloor Q^{1/4}\rfloor)
$$
for a common translate $\gamma$.

If $R\le J$ use $u=0$ in (3), since the multiples $jY$
visit every residue with denominator $R$. Otherwise set
$K=10^{4H}$. For each $u$ modulo $T$ choose a reduced rational
$a_u/s_u$ within circular distance $1/(s_u J)$ of $10^uY$,
$1\le s_u\le J$, by pigeonholing the first $J+1$ multiples.
If every $s_u<K$, the rational at the next step must equal ten
times the current one modulo one. Otherwise the distance of the
two rationals is at least $1/(s_us_{u+1})$, while
$10s_{u+1}+s_u<11K<J$. Thus the small signed errors multiply
by ten exactly around the period. They must all vanish, impossible
since $R>J$ and $(R,10)=1$. For a resulting $s_u\ge K$, the
values $10^u jY$ for $0\le j<s_u$ lie within $1/J$ of a full
grid of mesh $1/s_u$. Choose the approximations there and take
$\gamma=10^u z\bmod1$ in (3). The required grid points are
much farther apart than the errors, so the starts are distinct.

Use the complete graph on those vertices with edge labels the
differences of $l/Q$, written over $q$. Every reduced denominator
is at least $Q^{3/4}$. The shifted errors have only the all-zero
or all-nine prefix of any length $m=o(H)$ for the $H$ tested
shifts. Thus the average entropy cost tends to zero for sufficiently
slowly growing $m$ by the
[uniform interval estimate](20261227-signed-lifts.md#proof),
and the normalized least eigenvalue tends to zero.

## Discrepancy and relative frequencies

For either lacunary number $w=x,x_*$, uniformly over intervals
$I\subseteq[0,1)$ and integers $L\ge3$,
$$
 \#\{0\le i<L:\{10^i w\}\in I\}=L|I|+O(L/\log L).
$$
Thus the relative frequency of every decimal word of length $k$
among the first $L$ starts is $10^{-k}(1+o(1))$ uniformly for
$10^k=o(\log L)$.

Use (1)–(5) with $1/n\le\eta\le1$, which leaves (4) unchanged
uniformly. We show that the left side of (5) is $O_\tau(n^{-\tau})$
for every fixed $\tau>0$. As before only $D>Je^{-0.005n}$ needs work.

First $B=\operatorname{ord}_D(10)$ has $\log B>(\log n)^3$
for all large $n$. Indeed $D$ contains $\gg n/\log n$ primes
$p\in(n/3,n]$. At most $O(n^{0.98})$ primes have order
$\le n^{0.49}$ by counting prime divisors of
$\prod_{s\le n^{0.49}}(10^s-1)$. For the others dividing $D$
the order divides $(p-1,B)$, so
$$
 n\ll\sum_{p\le n}\log (p-1,B)
    =\sum_{\ell^v\mid B,\ v\ge1}\log\ell\,\pi(n;\ell^v,1)
$$
where $\ell$ is prime. If $\log B\le (\log n)^3$, the terms with
$d=\ell^v>(\log n)^4$ cost at most $n\log B/(\log n)^4$
by counting positive multiples of $d$. For smaller $d$ the
[Brun–Titchmarsh inequality, Ford, Theorem 2.7](https://ford126.web.illinois.edu/sieve2023.pdf#page=22)
bounds the count by $O(n/(d\log n))$ since $\varphi(d)\ge d/2$.
Their sum is $O(n(\log\log n)^2/\log n)$ even summing
$(\log d)/d$ over all integers in this range. This is a contradiction.

Take $K=n^\tau$ in the short-representative argument. For either
sign, the set $U$ of absolute values below $KD/J$ has
$|UU|\le B$ as before since $K^2 D<J^2$. We claim $|U|<B/K$.
Otherwise take the prime exponent vectors of $U$, all with
coordinates between zero and $O(n)$. Compress successively in
each coordinate, replacing every nonempty parallel fiber of size
$m$ by $\{0,\ldots,m-1\}$ in that coordinate. The sumset does
not increase. For a fixed sum of the other coordinates, the
compressed sum fiber has size the maximum of $m+m'-1$ over
contributing fiber pairs. The original size is at least this
by the one-dimensional sum bound. Compression preserves being
downward closed in earlier coordinates since nested fibers
remain nested.

The resulting downset $V$ has $|V|=|U|$ and $|V+V|\le B$.
Each $v\in V$ supplies $2^{|\operatorname{supp}v|}$ distinct
sums $2v-e$ for binary $e$ supported on $\operatorname{supp}v$.
These are disjoint across $v$ by rounding half the sum upward.
Hence at least half the vectors have support size at most
$\log_2(2K)$. Sums of two such vectors have at most
$(O(n))^{2\log_2(2K)}$ ordered representations by them, since
both summands vanish off the support of the sum and each
coordinate still has $O(n)$ choices. Consequently
$$
        (B/(2K))^2\le B\exp(O_\tau((\log n)^2)),
$$
contrary to the lower bound on $B$. Outside the two short sets
the summand in (5) is at most $1/K$, proving the estimate.

In both models $R\gg n$ from the power of three alone.
Choose $H=\lfloor c n\rfloor<R$ with $c>0$ fixed and small.
For $1\le h\le H$ reduce $hY$ to denominator $D>1$ and
average (3) over $j$ first. The geometric sum bound and (5)
with $\tau=2$ give
$$
 \left|\mathbb E_{j<J,\ u<T}e(h10^{i_0+jT+u}w)\right|
       \ll n^{-2}+H10^{-n^2}.
$$
The [Erdős–Turán inequality, Theorem 1.1.23](https://pure.manchester.ac.uk/ws/portalfiles/portal/224503987/FULL_TEXT.PDF#page=36)
gives discrepancy $O(1/H+n^{-2}\log H)=O(1/n)$.
The omitted $O(T+n^2)$ starts cost $o(N/n)$, and
$\eta<1/n$ costs at most $N/n$ trivially. Summing the resulting
absolute errors $O(2^n/n)$ over full dyadic bands and one
partial band proves the assertion.

### Optional extra prime powers

The same argument gives discrepancy $O((\log L)^{-5})$ and
relative asymptotics for $10^k=o((\log L)^5)$ with a small
finite check. For $p\in\{11,19,61,131\}$ replace the high
$p$-power in the definition of $T$ in both models by
$p^{\lfloor\log_p(2n)\rfloor}$. This makes $v_p(T)$ equal to
that exponent and costs $O(\log n)$ in $\log T$ in total.
By lifting, $a_p+1\le v_p(10^T-1)=a_p+O(1)$.

Write $a=a_p$ and $\delta=0,1$ for $x,x_*$ respectively.
After multiplying the partial sum by $p^{2a+\delta}$,
all terms with $v_p(j)\le a-2$ vanish modulo $p^2$ by the
denominator bounds above. For $j=i p^{a-1}$, $1\le i<p^2$,
the scaled term modulo $p^2$ is
$$
     10^{-2^{i p^{a-1}}}
       \frac{p^{2+\delta}}{i^2\binom{2i}i^\delta}.
$$
Indeed $\binom{2pm}{pm}/\binom{2m}m\equiv1\pmod{p^2}$
as a unit by stripping multiples of $p$ and using
$\prod_{r=1}^{p-1}(kp+r)\equiv(p-1)!\bmod p^2$,
since the inverses of $1,\ldots,p-1$ sum to zero modulo $p$.
The prefix cutoff $\lfloor n/p^{a-1}\rfloor$ runs between
$p$ and $p^2-1$. The following check verifies every such
prefix is nonzero modulo $p^2$ for all large $a$. To compute
the exponent reduce it modulo $p(p-1)$, whose power of two
part divides $2^{i p^{a-1}}$. On its odd part the period of
powers of two divides $s$ in the table, and $p^t\equiv1\bmod s$.
Thus $a=8,\ldots,7+t$ suffice.

~~~python
for p, s, t in [(11,20,2), (19,18,1), (61,60,1), (131,780,2)]:
    q, f = p*p, p*(p-1)
    odd = f
    while odd % 2 == 0:
        odd //= 2
    assert pow(2,s,odd) == 1 and pow(p,t,s) == 1
    for a in range(8,8+t):
        total = [0,0]
        b, m = 1, 0
        for i in range(1,q):
            # Maintain the unit b and valuation m of binom(2i,i).
            r, u = 4*i-2, i
            while r % p == 0:
                r //= p
                m += 1
            if u % p == 0:
                u //= p
                m -= 1
            b = b*r*pow(u,-1,q) % q
            w = pow(10,-pow(2,i*p**(a-1),f),q)
            for d in (0,1):
                v = 2+d-2*(i%p == 0)-d*m
                assert v >= 0
                total[d] = (total[d]+w*p**v*pow(u*u*b**d,-1,q)) % q
                if i >= p:
                    assert total[d]
~~~

Each such prime therefore appears in the denominator of $z$
to exponent between $2a+\delta-1$ and $2a+\delta$.
The residual exponent in $R$ is $a+O(1)$ and at most
$v_p(10^T-1)$. Hence $R\gg n^5$ while its log upper bound
and the large-prime argument are unchanged. Apply the proof
above with $\eta\ge n^{-5}$, $H=\lfloor c n^5\rfloor<R$
and (5) with power saving $n^{-6}$, treating shorter initial
intervals trivially.
