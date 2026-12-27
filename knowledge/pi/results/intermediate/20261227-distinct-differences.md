# A sparse decimal with distinct differences

**Label** — `proof sketch`. Put
$$
 G(N)=\frac{(\log N)^{3/2}}{\log\log N}.
$$
For comparison with the [four-pair and Gram estimates](20261227-many-lags.md),
there exists one irrational $\xi$ with integer part 3 and fractional
digits $d_i\in\{0,1\}$, indexed from zero, with all the following
properties.

* Its support $A=\{i:d_i=1\}$ has $\#(A\cap[0,N))\asymp G(N)$.
  All positive differences of its elements are distinct.
* It satisfies [the full repeated-coefficient estimate (3)](20261227-shifted-blocks.md#a-three-pair-control-for-the-full-repeated-coefficient-estimate)
  for every finite prime set, including the numerator factor.
* It satisfies the [unmarked-band inequalities](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier)
  on **every** tested band $[P,2P)$ for all sufficiently large
  $X\le N$ and all integer bases $2\le b\le P^{1/4}$.

At each positive lag the pair 11 occurs at most once in the entire
expansion. Exactly 00, 01 and 10 recur. Nevertheless the number of
lags through $N$ displaying all four pairs is $\asymp G(N)^2$,
whether both endpoints are restricted to $[0,N)$ or allowed anywhere.
Thus this many lags can arise entirely from pairs of isolated ones.
The construction satisfies the exceptional interval bound below for
every fixed base, with a matching lower bound in decimal. The base cutoff is explicit. No
estimate uniform over unrestricted bases or exponential identity is
asserted for this example.

## A tree of marker choices

In every sufficiently late band $[P,2P)$, $P=2^j$, let $h'_j$ be the
least power of two at least $C\sqrt j/\log j$, for a sufficiently
large fixed $C$. Split the band into $h'_j$ tiles of length $V_j=P/h'_j$.
These lengths are nondecreasing eventually, and $V_{j+1}\le2V_j$.
Use zeros on the finite initial segment. Each tile has one 1 in
its middle third and zeros elsewhere. We retain two possible positions
for this marker after every previous history.

There are $O(j^{3/2})$ preceding markers. To maintain distinct
positive differences, discard a candidate $n$ whenever $n-a=b-c$
for earlier markers $a,b,c$. This removes $O(j^{9/2})$ choices.
Two new differences from $n$ to distinct earlier markers cannot agree.

We adapt the [rational exclusion used for strict comparisons](20261227-strict-comparisons.md#an-irrational-control-attaining-the-exceptional-order).
For a tile $[t,t+V)$ take each power of two $V\le W\le t/4$
and each integer $2\le b\le\sqrt V$. Set
$\lambda=\log_{10} b$ and $e=\lceil(t-W)/\lambda\rceil$.
Discard a candidate if some completion with digits 0 and 1 could have
$$
 \left|\xi-\frac p{q b^e}\right|\le 10^{-5W/2} b^{-e},
 \qquad p\in\mathbb Z,\quad 1\le q\le10^{W/20}.
$$
All completions lie in a decimal cell of length $10^{-t}$.
For fixed $W,b$ the distinct centers have spacing at least
$b^{-e}10^{-W/10}\ge b^{-1}10^{-t+9W/10}$, so at most one qualifies.
The radius is at most $10^{-t-3W/2}$, while completions from different
candidates are separated by at least $(8/9)10^{-t-V}$. Thus at most
one candidate is lost per $W,b$. These $O(\sqrt V\log t)$ exclusions
and the earlier ones together remove $o(V)$ candidates. Keep the
first two remaining positions, making a binary tree.

## The band inequalities and exceptional intervals

Fix an arbitrarily large constant $B$ and choose $C$ sufficiently
large in terms of $B$. Every path satisfies, for all large integers
$i$ and all $2\le b\le i^{1/4}$,
$$
 8\le i/U\le B\sqrt{\log i}/\log\log i
 \quad\Longrightarrow\quad
 \|c b^i\xi\|>b^{-6U}\qquad(1\le c\le b^{U/20},\ c\in\mathbb Z).
 \tag{1}
$$
Indeed, throughout $[\lambda i,2\lambda i]$ the tile lengths are
comparable to $\lambda i\log\log i/(C\sqrt{\log i})$, since
$\log_{10}2\le\lambda\le(\log_{10}i)/4$. Thus they are at least
$\sqrt i$ and at most $\lambda U/2$ for all large $i$.
Choose a dyadic $W$ with $\lambda U\le W<2\lambda U$ and the
first tile start $t\ge\lambda i+W$. Then
$t\le\lambda i+W+\lambda U/2<2\lambda i$, $V\le W\le t/4$
and $b\le\sqrt V$. The tested exponent satisfies
$0\le e-i\le U/2+1\le U$. A failure would give
$$
 \|c b^e\xi\|\le b^{-5U}\le 10^{-5W/2},\qquad
 c\le10^{W/20},
$$
contradicting the test after division by $c b^e$.

For the common-multiplier bands $P\le i<2P$, $P\ge\sqrt X$,
$U=P/h$ with $h\asymp\sqrt{\log X}/\log\log X$, and $K\le U/20$.
Taking $B$ large enough, (1) covers all their tests throughout
$2\le b\le P^{1/4}$.

There is also a direct comparison with the
[exceptional interval estimate](20261227-common-multiplier.md#external-input-and-scope).
For all sufficiently large integers $h$, simultaneously for
$2\le b\le\exp(h^2(\log h)^2)$ and arbitrary positive integer $D$,
the integers
$$
 i>120h(1+\log_b D),\qquad\|D b^i\xi\|\le b^{-i/h}
$$
are covered by $O(h^2\log h)$ intervals $[a,ha)$. Take $U=i/(6h)$,
so $D\le b^{U/20}$. By (1) any such exception has
$i<b^4$ or $\sqrt{\log i}/\log\log i<6h/B$. Either forces
$\log i=O(h^2(\log h)^2)$, using eventual monotonicity in the
second case. Cover this range by consecutive powers of $h$.

The order is necessary for $b=10$ and $D=1$. Fix a small constant
$c>0$. For $c h^2(\log h)^2\le j\le 2c h^2(\log h)^2$ we have
$h'_j\le h/4$ if $c$ is small enough in terms of $C$. Starting at
$i=2^j$ we see at least $V_j/3-1\ge i/h$ zeros before the marker,
so all these $i$ are exceptional. Each interval $[a,ha)$ contains
$O(\log h)$ powers of two. This requires $\gg h^2\log h$ intervals.

## Separation on a whole height range

Give the two children at each tile equal conditional probability.
Almost every resulting path satisfies (3).
Fix a finite prime set $S$, an integer $r\ge1$
and a rational $0<\eta\le1$. Use $s_S,c_S$ for the $S$-part and
remaining cofactor of a positive integer. Put $n=2^k$ and consider
$$
 2^n<H=\max(|p|,|u_1|,\ldots,|u_r|)\le2^{2n},\qquad
 T=\sum_j u_j ,
$$
for nonzero signed integers $p,u_j$. The case $p=0$, $T\ne0$
in (3) is immediate. Write
$$
 \mathcal B(x)=|Tx-p|\,\prod_j c_S(|u_j|)/s_S(|p|).
$$
A failure requires $\mathcal B(\xi)\le2^{-\eta n}$. Take
$\delta=\eta/(3r+3)$ and $L=2^{k+\ell}$ for a fixed integer
$\ell$ with $2^\ell\ge2(r+2)$. Keep the digits in $[0,L)$
and replace all subsequent digits by independent fair bits to
give $Y$. This changes $\mathcal B$ by at most
$r2^{2(r+1)n}10^{-L}=o(2^{-\eta n})$, so a failure gives
$\mathcal B(Y)\le2^{1-\eta n}$.

### Measure constants

Treat the fixed initial segment as one tile without a choice and the
free digits after $L$ as tiles of length one. The maximum tile length
is $g=O_{r,C}(n\log k/\sqrt k)$ for large $k$. Let $f(i)$ count
complete choice tiles in $[0,i)$. The mass of any allowed $i$-digit
cylinder lies between $2^{-f(i)-1}$ and $2^{-f(i)}$. An unfinished
tile distinguishes at most two choices. Also
$f(i)-f(j)\ge\lfloor(i-j)/g\rfloor-1$ for $i\ge j$.

Consequently the law of $Y$ is uniformly doubling at support centers.
For $0<u\le R\le3^{r+1}$, an interval of length $u$ has mass at most
$$
 O_r\big((u/R)^{d}\big)
$$
times the mass of any support-centered ball of radius $R$, with
$d=(\log_{10}2)/g$. Indeed at $10^{-j}\le R<10^{1-j}$ the ball
contains a cylinder of depth $j$ and meets at most 22 such cells.
Compare the analogous cells at scale $u$ using the bound on $f$.
For radii between 1 and $3^{r+1}$ use the full mass one and
absorb the fixed enlargement in the constant. These estimates
transfer to $z=1/Y$ by the derivative bounds on $[3,4]$.
The reciprocal support has diameter bounded away from zero
uniformly in $k$ since the first choice tile is fixed.

Apply the [projection argument (4)–(6)](20261227-shifted-blocks.md#removing-small-subgroups-without-losing-a-failure)
on a ball of radius 1 centered at a point of the reciprocal
support. This ball contains the support. On its enlargement by at most
$3^{r+1}$, the estimates just proved give uniform Federer and goodness
constants with exponent $d$, by the same affine sublevel proof.
The covolume supremum condition holds with
a constant $\rho>0$ independent of $k$ by the diameter bound.
[Kleinbock, Theorem 2.2](https://arxiv.org/pdf/math/0508517#page=9)
therefore bounds the probability of a nonzero vector shorter than
$\lambda\le\rho$ by $O_r((\lambda/\rho)^d)$, uniformly in the
arithmetic choices. Its prefactor is independent of $d$.

### A bounded number of tests

For each prime $v\in S$ round its exponent in every $s_S(|u_j|)$
and in $s_S(|p|)$ **down** to a multiple of
$\lfloor\delta n/(|S|\log_2 v)\rfloor$, positive for large $n$.
Write $w_j,P'$ for the resulting divisors. Each original part
divided by its rounded divisor is at most $2^{\delta n}$. For
$S=\varnothing$ all these divisors are 1. Round each
$\log_2 c_S(|u_j|)$ **up** to a multiple of $\delta n$ and
write $M_j$ for two to that power. All original exponents are
$O(n)$, so there are only $O_{S,r,\eta}(1)$ lists.

Use (4) of the projection argument with weights $w_j$, divisor
$P'$ and scales $H_j=2^{2\delta n}M_j$. The integer vector with
coordinates $u_j/w_j,p/P'$ has horizontal images of modulus at most
$2^{-\delta n}$. For a failure the last coordinate has modulus
$$
 \frac{\prod_j H_j}{Y P'}\,|TY-p|
 \le 2^{1+(3r+1)\delta n-\eta n}
 =2^{1-2\delta n}.
$$
Since $p/P'\ne0$, its projected image survives and has Euclidean
length $O_r(2^{-\delta n})$ by (6).
Summing over lists, the failure probability is therefore
$$
 O_{S,r,\eta,C}(2^{-d\delta n})
 \ll_{S,r,\eta,C}\exp(-c_{r,\eta,C}\sqrt k/\log k)
$$
for some $c_{r,\eta,C}>0$. This is summable in $k$. The height
ranges cover all large heights. Borel–Cantelli and countable
intersection over $S,r,\eta$ prove (3) almost surely, by using a
smaller positive rational exponent for any real exponent.

## Counting lags

Every path has increasing minimum spacing in its tail, hence is
irrational with the stated three recurrent pairs at every fixed lag.
Summing the tile counts gives $\#(A\cap[0,N))\asymp G(N)$.
A lag showing all four pairs needs a difference of two support points.
At a large support point $i$ the next marker is at distance
$\gg i\log\log i/\sqrt{\log i}>\sqrt i$ by the middle-third rule.
All differences at most $N$ therefore come from markers below $2N^2$.
There are $O(G(N)^2)$ such lags even allowing arbitrary starts,
since $G(2N^2)\asymp G(N)$. No lag has a second occurrence of 11.

In fact for fixed $0\le\alpha<\beta<1$, consider lags from $N^\alpha$
through $N^\beta$ with both endpoints in $[\lceil N^\alpha\rceil,N)$.
Choose fixed exponents $\alpha<a<e<\beta$. Each of
$[N^\alpha,N^a)$ and $[N^e,N^\beta)$ has
$\asymp_{\alpha,\beta}G(N)$ markers by summing the full bands.
The differences between the two groups are all distinct and lie
in the required range. For each such
lag, take further support points in $[N/3,2N/3)$ as starts and as
ends. Their number tends to infinity since tiles there have length
$o(N)$. All but at most one in each role give respectively 10 and 01
by uniqueness of the difference. There are also 00 pairs since the
support has density zero. This proves $\asymp_{\alpha,\beta}G(N)^2$
even with these restrictions. In contrast, with starts above $N^\beta$
and lags at most $N^\alpha$, the tile spacing alone rules out 11
for large $N$.

For any such lag, let $H_{xy}$ count ordered pairs $xy$ with both
indices in the interval. The squared-jump Gram determinant is exactly
$4H_{00}H_{01}H_{10}H_{11}$, since the four distinct row vectors have
determinant of modulus two. Here $H_{11}=1$, $H_{00}\asymp N$ and
$H_{01},H_{10}\asymp G(N)$. For the last bounds use markers between
$2N^\beta$ and $N/2$ in either role. Thus the determinant has order
$N G(N)^2$. No larger uniform order follows from these inputs.

At the boundary $D=N^\beta$ with starts at least $D$ and lags at
most $D$, the count is $\asymp_\beta H_0^2$ for
$H_0=\sqrt{\log N}/\log\log N$. Indeed $[D,2D)$ contains
$\asymp_\beta H_0$ markers, giving the lower bound as before.
For the upper bound restrict first endpoints to $[D,N)$ and
group them into $[2^jD,2^{j+1}D)$. Each group has $O_\beta(H_0)$
markers. From there onward successive markers are separated by
$\gg_\beta 2^j D/H_0$, allowing $O_\beta(H_0/2^j)$ later partners
per marker. Sum over $j\ge0$. Starts beyond $N$ cannot contribute
11 since their spacing exceeds $N^\beta$ eventually.

## Arbitrarily sparse supports under the repeated-coefficient estimate alone

**Label** — `proof sketch`. Let $A\subseteq\mathbb N$ be prescribed
positions, indexed from zero. Write $g_A(L)$ for the longest interval
of positions in $[0,L)$ disjoint from $A$. There exists an irrational
$\xi$ with integer part 3, fractional digits 0 or 1, its set of ones contained in $A$,
and [the full repeated-coefficient estimate (3)](20261227-shifted-blocks.md#a-three-pair-control-for-the-full-repeated-coefficient-estimate)
for every finite prime set if and only if $g_A(L)=o(L)$. This assertion
does not impose the band estimates.

For the distinct-lag argument this gives the precise baseline order.
The [three-scale proof](20261227-many-lags.md#blocks-at-three-scales) still supplies $\omega((\log N)^2)$
good lags under (3) alone, in a fixed base and the same finite
window. Indeed for any fixed $M$, partition each full dyadic band
$[P,2P)$ in each of the three ranges
$[N^{(s+t)/2},N^t)$ into $M$ blocks of nearly equal length.
Their central thirds exclude periods $p\le 4N^s$ for all large $N$.
Otherwise at a central start $i$ we would have
$$
 \|(b^p-1)b^i\xi\|\le b^{p-P/(4M)} .
$$
Use (3) with the two signed powers, $S$ the primes dividing $b$,
and $\eta=1/(100M)$. Both cofactors are one and the height is
at most $b^{4P}$ for large $N$. Since $N^s=o(P)$ uniformly,
this contradicts the inequality. There are $\gg_{s,t} M\log N$
blocks in each family. Choosing $M$ sufficiently large covers
the $O(1+\log r)$ late updates, while the other two families
yield $\gg_{\delta,\beta} M^2(\log N)^2$ distinct lags.
The constants here are independent of $M$ and $M$ is arbitrary.

**Necessity of the support condition.** Take $S=\{2,5\}$, $r=1$, $u=10^i$ and $p$
nearest to $10^i\xi$. A run of $l$ zeros starting at $i$ gives
$\|10^i\xi\|\le10^{-l}$ while (3) gives
$\|10^i\xi\|>(4\cdot10^i)^{-\eta}$ for every fixed $\eta>0$
eventually. Thus $l=o(i)$ uniformly, implying the criterion since
irrationality rules out any infinite run. The same applies to the
actual support. In particular its count through $N$ is
$\omega(\log N)$ because the count in each dyadic band tends to infinity.

For sufficiency give all allowed digits independent fair bits.
Use the bounded lists in the preceding proof at $n=2^k$ for fixed
$S,r,\eta$, with the same $\delta,\ell,L$. Choose an integer $a\ge1$
with $2^{-a}\log_2 10<\delta/4$ and put $m=2^{k-a}$. Declare a bad
event if the truncation after $L$ digits has
$\mathcal B(\xi_L)\le2^{1-\eta n}$ for any eligible tuple with
$p\ne0$, even allowing exact equality $T\xi_L=p$. Every actual
failure is detected for large $k$, and on this event the auxiliary
number $Y$ with fresh bits beyond $L$ satisfies
$\mathcal B(Y)\le2^{2-\eta n}$. The factor two extra has no effect
on the projected short-vector bound.

Condition on any allowed prefix of length $m$. Put
$g=1+g_A(L)=o(n)$. Every $g$ consecutive positions from $m$ onward
in $Y$ include a free bit. The same cylinder argument, now counting
free bits from $m$, gives uniform doubling and goodness with
$d=(\log_{10}2)/g$ on the reciprocal ball of radius $10^{-m}$
and its fixed enlargement. For radii exceeding $10^{-m}$ use the full
conditional mass and absorb the fixed enlargement in the constant.
The reciprocal support has diameter at least $10^{-(m+g)}/16$
by varying the first free digit. Thus $\rho=10^{-(m+g)}/40$
works in the projection proof and exceeds $2^{-\delta n/2}$ eventually.
The conditional bad probability is $O_{S,r,\eta}(2^{-d\delta n/2})=o(1)$
uniformly in the prefix, though summability can fail.

Enumerate the parameter triples as $t=1,2,\ldots$. Attach each event
to stage $j=k+\ell_t$, so it is determined by the first $2^j$ digits.
Put $w_t=a_t+\ell_t$. Discard finitely many initial stages per triple
so that $j\ge\max(t,w_t+1)$ and the bad probability is at most
$2^{-w_t-t-2}$ conditional on any prefix through $2^{j-w_t}$ digits.

Let $F_j$ mean avoiding all retained events through stage $j$, with
$F_0$ certain. By induction $\Pr(F_j)\ge\Pr(F_{j-1})/2$. Indeed the
probability lost at stage $j$ is at most
$$
 \sum_{t\ {\rm active}}2^{-w_t-t-2}\Pr(F_{j-w_t})
 \le \Pr(F_{j-1})\sum_{t\ge1}2^{-t-3}
$$
by conditioning and the preceding induction bounds. Each $F_j$
is a nonempty finite union of cylinders. Compactness gives a point
in their intersection. It is irrational since a rational would have
arbitrarily large exact equalities with $p\ne0$. Taking smaller
rational exponents covers every real exponent.

In particular for any nondecreasing function $f(N)\to\infty$ the
number of lags through $N$ displaying four pairs anywhere can be
$O(f(N)(\log N)^2)$, with no lag displaying a second 11. In band
$[2^j,2^{j+1})$ partition into
$m_j=\min(j,\max(1,\lfloor\sqrt{f(2^{j-1})}\rfloor))$ nearly equal
tiles, taking one allowed position in each middle third by the
distinct-difference rule. The $O(j^6)$ forbidden positions cannot
exhaust a tile. The resulting $A$ has $g_A(L)=o(L)$.
For the count of differences at most $N$, pairs starting below $N$
have both endpoints below $2N$, contributing
$O(f(N)(\log N)^2)$. Pairs starting above $N$ and below $2N^2$
have first endpoint in one of $O(\log N)$ dyadic bands with
$O(\log N)$ markers per band. More sharply, in a band of scale
$P\ge N/2$ each marker has $O(N\log N/P)$ later partners within
$N$ by tile spacing. Summing gives $O((\log N)^2)$ for this part.
Later starts cannot contribute. Under the separate band hypotheses
the marker count must instead respect their stronger constraints.
