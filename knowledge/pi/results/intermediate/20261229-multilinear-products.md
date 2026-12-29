# Nearly square-root powers of log N for words in quadratic products

**Label — proof sketch.** Let $U=\log N$, $V=\log U$ using natural
logs. Under the hypotheses of [polynomial products](20261229-polynomial-products.md)
fix $0<\beta\le1$ and **any** $0<\alpha<\beta/2$. For all sufficiently
large $N$ each word of length at most
$$
                             (\log N)^\alpha
$$
occurs between positions $N/5$ and $2N/3$, without GRH. This holds
for a single product and the general finite collection of forms.
For $\beta=1$ the count for **each** word is at least $N^{1-\eta}$
for any fixed $\eta>0$. For fixed $0<\beta<1$ it is at least
$N\exp(-U^\beta)$. Thus the exponent can approach $1/2$ at the
first count. Even for a single product this improves the
long-length part of [the RH bound](20261229-edit-sieve.md).
The short-word frequency gain there is a separate issue.

In particular take irrational numbers $x,y$ with degree-two
polynomial-growth morphic expansions in this base and
$w=Axy+Bx+Cy+F$ with rational coefficients and $A\ne0$.
Allow $O(N^{1/2-\epsilon})$ substitutions in each input through
$N$ for fixed $\epsilon>0$, or even
$O(\sqrt N\exp(-2U^\beta))$ in the second count regime.
Here $x=y$ is allowed. As before this gives a conditional
conclusion for $\pi^2$ under a digit model for $\pi$.
No such model is asserted.

## A modular interval from many small prime products

Fix $\delta>0$. For $h\to\infty$ put
$$
     q=b^h,\qquad x=h^{1+\delta},\qquad
     r=\left\lfloor\frac{\log q}{2\log x}\right\rfloor .
$$
For some $\sigma>0$ depending only on $\delta$, **every** interval
of length $q^{-\sigma}$ in $[0,1)$ contains the fractional part of
$(\prod_i m_i)/q$ for $O_\delta(r)$ distinct primes in $(x/2,x)$.
In particular $\sum_i m_i\ll_{b,\delta} h^{2+\delta}/\log h$.

Use [Bourgain's arbitrary-modulus multilinear estimate as stated
in Bourgain–Garaev, Lemma 1, p. 46](https://www.impan.pl/shop/en/publication/transaction/download/product/83636#page=4).
For $\gamma=\delta/(10(1+\delta))$ it supplies $k,\epsilon,\tau>0$,
with $k$ integral. Split the primes in $(x/2,x)$ into $k$ disjoint
pools of equal size $P\gg_k x/\log x$, discarding leftovers. For
each pool let $\mathcal A_i$ consist of all products of exactly $r$
distinct members. All are units modulo $q$ eventually, and
distinct subsets give distinct positive integers below $\sqrt q$.

Here is the required nonconcentration check. For every $Q\mid q$
with $Q\ge q^{3/4}$, each set injects into the residues modulo $Q$.
For any $d\mid Q$, $d>Q^\epsilon$, set
$$
               l=\min(r,\lfloor\log d/\log x\rfloor).
$$
Choose a uniform $r$-subset of a pool by first choosing a uniform
$(r-l)$-subset, then a uniform $l$-subset from the remainder.
Given the first part, the second product is below $d$ and uniquely
determines the second subset. Since the first part is invertible
modulo $d$, at most one second subset hits a prescribed class.
The conditional probability is thus at most
$$
     \binom{P-r+l}{l}^{-1}
         \le \left(\frac{l}{P-r+l}\right)^l < d^{-\gamma}.
$$
Indeed $P/r\gg h^\delta$ and $l\ge(\log d)/(3\log x)$ uniformly
for large $h$, so the negative logarithm is at least
$l(\delta/2)\log h>\gamma\log d$. The same calculation with
$d=Q$ gives $|\mathcal A_i|>Q^\gamma$.

Take independent uniform $a_i\in\mathcal A_i$. For
$1\le j\le q^{1/4}$ let $Q=q/\gcd(j,q)$. The reduced frequency
is a unit modulo $Q$. The lemma therefore gives
$$
 \left|\mathbb E\exp(2\pi i j a_1\cdots a_k/q)\right|
                       \ll Q^{-\tau}\le q^{-3\tau/4}.
$$
By Erdős–Turán the discrepancy is
$O(q^{-1/4}+q^{-3\tau/4}\log q)$. This proves the assertion for
any fixed $0<\sigma<\min(1/4,3\tau/4)$. Only the number of pools
is held constant by the multilinear theorem. The number of primes
in each product is allowed to grow.

**Experiment.** The [finite check](../../../../workflows/experiments/pi_multilinear_products.py)
uses three disjoint pools of seven primes each in $(100,200)$
and takes three primes per pool. For $q=10^{14},2^{48},3^{32},12^{14}$
it checks the binomial upper bound on every divisor class by
integer counts. In each case its 42,875 products hit all 1,000
equal cells in $[0,1)$. The example checks the finite construction
and does not estimate the asymptotic constants.

## Locating the word despite a rational coefficient

Use the [series and nonzero shell](20261229-growing-quadratic-words.md#the-series-and-a-nonzero-starting-shell)
there, with floor denominator $D$, coordinate period $m_0$,
clearing integer $B_0$ and shell sum $S(a_0)\ne0$ satisfying
$B_0S(a_0)\in\mathbb Z$, with no axis points on that shell.
The single-field case includes the
bilinear models because reducing the square factors of the two
quadratic rows gives just one form.

For any requested word of length $s\le c_1 h$, take the
[translated cells](20261229-growing-quadratic-words.md#setting-the-word-for-every-possible-residue).
They give a midpoint $z_*$ and $\rho=b^{-B_0(s+1)}/4$ such that
for each $0\le j<B_0$ every point at distance strictly below
$2\rho$ from $z_*+j/B_0$
modulo one has the word after a fixed offset $k_j=O(s+1)$.
Fix a positive integer $f$ with $|\theta|>2$ for
$\theta=2fS(a_0)$. Inside $0<t<1$ there is an interval of
length $\rho/|\theta|$ with $\|\theta t-z_*\|<\rho$.
For positive $\theta$ center it at $(1+z_*)/\theta$ and
for negative $\theta$ at $(2-z_*)/|\theta|$. The interval
fits for large $h$ even for bounded $s$, since
$2\rho\le z_*\le1-2\rho$.

Choose $c_1>0$ so $B_0 c_1<\sigma$.
The interval length then exceeds $q^{-\sigma}$ uniformly for large
$h$. Take the corresponding product $R$ and write $R/q=t+a$
with $a$ integral. Include $f$ as one extra factor in the list.
Thus
$$
 \frac{2S(a_0)\prod_i m_i}{b^h}
 =\theta(t+a)\equiv z_*+j'/B_0+\xi\pmod1,
              \qquad |\xi|<\rho .
$$
Here $B_0\theta a$ is integral. This is precisely why choosing
the fractional part of $R/q$ works even for nonintegral $\theta$.
Also $b^{-h}=o(\rho)$ uniformly.

## Cost of the rotations

Choose $\alpha<\gamma_0<\beta/2$ and $\delta>0$ so small that
$\gamma_0(2+\delta)<\beta$. Take $h=\lfloor U^{\gamma_0}\rfloor$,
so every required $s$ satisfies $s\le c_1 h$ eventually.
Choose separate distinct split primes $P_i$ to realize
the multiplicities $m_i$ by the
[prime rotations](20261228-multiple-scales.md#rotating-several-forms-at-once).
Keep the fixed coordinate congruences there, including $P_i\equiv1\bmod D$.

Use the compositum boxes of
[polynomial products](20261229-polynomial-products.md#transfer-to-growing-words)
at $Y=\exp(CV^2)$ with angles below $\delta'/U$ for fixed small
$\delta'>0$. There are more than enough distinct $P_i\in(Y,2Y]$
by the same estimate there with large fixed $C$. The total
rotation is $o(1)$ since $\sum m_i=o(U)$. Set
$H=a_0\prod_i P_i^{m_i-1}$, $X=DN/(4H)$. We have
$$
           \log H\ll h^{2+\delta} V^2/\log h=o(U^\beta).
$$
In particular $H\le X^{1/3}$ and $\log X\asymp U$.

## Gaps, carries and counting

For the final primes $p\in(X,2X]$ in the fixed congruences
and fixed small angles of
[growing quadratic words](20261229-growing-quadratic-words.md#small-rotations-with-increasing-exponents)
there are $\gg X/\log X$ candidates. The centers
$l=\lfloor Hp/D\rfloor$ are distinct. At the norm $Hp$ the
cleared contribution is $2B_0S(a_0)\prod_i m_i$ as there.

Use the [gap sieve and carry bounds](20261229-growing-quadratic-words.md#growing-gaps-around-the-selected-norms)
with radius $2h+10=o(\sqrt{\log X})$. The exclusion of primes
dividing $H$ costs a bounded Euler product since $\sum_i 1/P_i=o(1)$.
For the divisor estimate at a nonzero shift $|j|\le C'\log X$
the new primes can be handled even without a lower bound relative to $|j|$.
Instead use $\gcd(a,H)\le |j|$ whenever $a\mid Hp+j$,
so the bound from summing over divisors through
$O(\sqrt{HX})=O(X^{2/3})$ is $O(X(\log X)^2)$.
This gives mean absolute future carry beyond the gap
$O((\log X)^3 b^{-2h})+o(1)=o(1)$, since $V=o(h)$.
The distant tail after $10\log_b X$ is negligible by the
same square-root coefficient bound. Consequently all but
$o(X/\log X)$ candidates have no other nearby norm and
absolute future carry at most one in units at $l$.

For polynomially bounded extra coefficients supported at
$O(N^{1-\nu})$ sites through $N$, discarding centers within
a sufficiently large multiple of $\log N$ of those sites costs
$O(N^{1-\nu}\log N)=o(X/\log X)$. This includes the stated
polynomial substitution errors. For the larger substitution
allowance the corresponding cost is
$O((N\exp(-2U^\beta)+\sqrt N)\log N)=o(X/\log X)$ by multiplying
support sizes as in polynomial products. The remaining future
errors are negligible by geometric decay. Thus at a surviving
center, after multiplication by $b^{l-h}$, all earlier terms
contribute an integer divided by $B_0$ modulo one. Combining
that residue with $j'/B_0$ above gives the requested word after
one of the offsets $k_j$. Each start arises at most $B_0$ times.
The total displacement is $O(h)$ from centers in
$[N/4-1,N/2]$. Finally $\gg X/\log X$ starts suffice for both
stated bounds since $\log H=o(U^\beta)$.

## Short windows with the Hecke input

For the single bilinear model use the Hecke GRH assumption of
[sector windows](20261229-sector-windows.md). Write
$R=\log(W/(\sqrt N\log N))$ there. For $R$ above a sufficiently
large threshold depending on the fixed data, take any fixed
$0<\alpha<\beta/2$ with $0<\beta<1$. Every word of length at most
$R^\alpha$ occurs entirely in the window $[N,N+W)$ at least
$$
                     W\exp(-R^\beta)/\log N
$$
times, allowing $\sqrt W\exp(-R^\beta)/\log N$ edits per input
through $2N$. This includes every $W\ge N^{1/2+\epsilon}$ for
fixed $\epsilon>0$ with $W\le N$. Only the final prime interval
needs the Hecke input.

Indeed replace $U,V$ in the choice of $h$ and the rotation pool
by $R,\log R$. Again $\log H=o(R^\beta)$ as $R$ grows and all
rotations keep the quadrants. Use no supplementary prime pool.
The final interval $X=D(N+W/3)/H$, $Y=DW/(3H)$ now has
$Y\gg\sqrt N\log N$ with arbitrarily large constant. Use (3)
of sector windows with a fixed small angle and its isolation
proof with radius $2h+\lceil10\log_b\log N\rceil+10$.
The product loss over primes dividing $H$ is bounded, and
$h=o(\sqrt{\log N})$ uniformly as $N$ increases. We obtain
$\gg W/(H\log N)$ distinct isolated centers, well inside the
window. As there, with $E$ edits in each input the local
absolute sum of integral error coefficients is
$O(\sqrt W+E\sqrt W+E^2)$, from the number of terms in any
translate of a quadratic row. The length-$h$ removal intervals
are disjoint since distinct surviving centers are isolated.
The later error terms cost at most a constant times the same
sum by geometric summation, and tails beyond the window are
negligible. For the indicated $E$ these costs are absorbed
by taking the threshold for $R$ large. The same translated
cell argument gives the claimed count.


## How far this coefficient prescription can go

There is a matching power obstruction for this particular strategy.
Let $P_i$ be distinct primes, $m_i\ge2$ integers and
$$
     \sum_i(m_i-1)\log P_i\le U.
$$
The number of possible **integers** $\prod_i m_i$, over all such
lists, is at most $\exp(O(\sqrt U/\log U))$ as $U\to\infty$.
Consequently any procedure relying solely on such a total
multiplicity, with at most polynomially many other choices in $U$
per integer (fixed rational translates, shifts and read lengths,
for example), can guarantee all length-$s$ words only for
$s=O_b(\sqrt U/\log U)$. Here each choice must specify one word.
This bound excludes no scheme using extra information such as
the detailed distribution of partial rotations or other centers.

Order by increasing $P_i$. The first $\lfloor U^{1/4}\rfloor$
values $m_i=O(U)$ contribute $\exp(O(U^{1/4}\log U))$ possibilities,
including shorter lists. The remaining $m_i$ have total at most
$M=8U/\log U$, since $\log P_i\ge(\log U)/4$. Splitting into prime
factors with multiplicity can only decrease this sum since $ab\ge a+b$
for integers $a,b\ge2$. The remaining products are thus counted
by prime multisets of total weight at most $M$. For $t>0$ small
their number is bounded by
$$
      e^{tM}\prod_p (1-e^{-tp})^{-1}.
$$
The log of the product is $\sum_{j\ge1}j^{-1}\sum_p e^{-tjp}$.
For $j\le t^{-1/2}$ Chebyshev's bound gives the inner sum
$O(1/(tj\log(1/t)))$ by separating primes at $1/(tj)$ and then
using dyadic intervals above it. For larger $j$ the sum over all
positive integers gives $O(1/(tj))$. The log is therefore
$O(1/(t\log(1/t)))$. Take $t=1/\sqrt{M\log M}$ to obtain the
claimed bound. In the application $U=\log N+O(1)$ is available
because the selected norm is $O(N)$.
