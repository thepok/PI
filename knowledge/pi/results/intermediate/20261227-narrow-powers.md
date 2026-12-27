# Mixed powers in a narrower band

**Label** — `proof sketch`. All logarithms without subscripts are natural.
We use the [curve-period irrationality exponent theorem](https://math.mit.edu/~drew/leopoldt/#CurvePeriodApproximation),
[Darling, Theorem B (1), p. 1](https://hexagonmath.org/pdf/2612.03455v1#page=1)
and the digit and Fourier method of [Bourgain, Lindenstrauss, Michel and Venkatesh, §§3.5–3.8](https://www.math.ias.edu/~akshay/research/blmv.pdf#page=7).
The first version is conditional on the cited inputs. The last
section gives a wider-window version using classical estimates.
This sharpens [the original mixed-power estimate](20261227-mixed-powers.md)
in both arc length and relative multiplier width.

Fix $C>0$ and $0<\delta<1$. Take sufficiently large integers
$H\le\tfrac12\log_{10}N$, integers $0\le A,B\le CN$, and any
$H^{-\delta}\le\epsilon\le1/4$. There exist an interval $I$ of $H$
consecutive integers inside $[B,B+N)$ and a number $V>0$ such that
among the pairs
$$
 A\le a<A+H,\quad n\in I,\quad (1-\epsilon/2)V\le3^a10^n\le V
$$
every circle arc of length $R\ge C_\delta(\log H)^{-1/4}$ contains
$3^a10^n\pi\bmod1$ for $\gg_\delta \epsilon H R/\log\log H$ pairs.
The ratio of any two multipliers is at most $1+\epsilon$, hence both
coordinates are separately distinct across distinct pairs.

For any fixed $0<c<1/4$ one can instead choose $I,V$ so that for all
arcs of length $R\ge(\log H)^{-c}$ the count is $\gg_{\delta,c}\epsilon HR$.
This order is optimal for the minimum count over arc centers, since
there are $O(\epsilon H)$ pairs in any such band, as proved below.
It suffices in either assertion to treat the shortest specified length,
by packing disjoint open subarcs.

## Arithmetic and a probability measure

The number $\lambda=\log_{10}3$ is irrational by unique factorization.
It belongs to the real curve-period field, since $\log 3,\log 10$ are
integrals of $dx/x$ on the multiplicative group from $1$ to algebraic
endpoints, and we take their quotient. Explicitly take the affine
curve with coordinate ring $\overline{\mathbb Q}[t,1/t]$, a straight
path on the positive axis and the one-form $t^{-1}dt$. This is a
length-one instance of the iterated integrals in OpenAI's
[challenge definition](https://math.mit.edu/~drew/leopoldt/#CurvePeriodApproximation).
We use the externally checked statement, with no local Lean replay.
Hence the irrationality exponent of $\lambda$
is two. For any $\eta>0$ the convergent denominators satisfy
$q_{j+1}\ll_\eta q_j^{1+\eta}$ by $\|q_j\lambda\|<1/q_{j+1}$, writing
$\|\cdot\|$ for distance to the nearest integer. In any $q_j$ successive
steps of rotation by $\lambda$ or $-\lambda$, the points differ from
a translated uniform mesh by at most $1/q_{j+1}$. Every arc count
therefore differs from length times $q_j$ by $O(1)$. Greedily partitioning
any segment of at most $H$ steps into largest available denominator
blocks takes $O_\eta(H^\eta\log H)$ blocks. Indeed, each size occurs
at most $q_{j+1}/q_j$ times and $q_{j+2}\ge 2q_j$. The absolute error
in every arc count is thus $H^{o(1)}$, uniformly in the initial point.
Taking base-ten logarithms modulo one gives the claimed $O(\epsilon H)$
bound for all bands, since $n$ is unique for each $a$.

By pigeonholing the first $\lceil N/4\rceil$ shifts, choose distinct
$0\le u,v<N/4$ with
$$
 d=\|3^A10^B(10^u-10^v)\pi\|\le4/N,\qquad D=-\log_{10}d.
$$
Order $u,v$ so that the signed expression equals $d$ modulo one.
Then $H\le D\le N/4$. For the upper bound apply Darling's Theorem B
to $\pi,-\pi$, inputs $3^A10^{B+u},3^A10^{B+v}$ and primes $2,3,5$.
Both cofactors are one, the height including the nearest integer is
$\exp(O_C(N))$, and the form is nonzero. Use a sufficiently small
fixed exponent, absorbing bounded heights by finiteness.

Put $\sigma=\epsilon/2$. For integers $0\le s<H/2$ set
$$
 t_s=\lfloor D-\lambda s\rfloor,\qquad
 b_s=3^s10^{t_s}d=10^{-\{D-\lambda s\}}.
$$
Keep $1-\sigma\le b_s\le1$. The rotation estimate gives
$\asymp\epsilon H$ retained indices. Choose an integer $i_0\ge0$ with
$1/9<3^{i_0}\sigma\le1/3$. Put
$L=\lfloor(1-\delta)\log_3 H/2\rfloor$, $M=3^L$.
Each cell of mesh $1/M$ on the circle receives $O(\epsilon H/M)$ values
$3^{i_0}b_s\bmod1$. Indeed the map on the retained rotation arc has
absolute derivative $\asymp1/\epsilon$, image length at most $1/3$, and
$H^{o(1)}=o(\epsilon H/M)$.

Choose $s$ uniformly among the retained indices. Write
$$
 Y_z=3^{A+s+i_0}10^{B+z+t_s}\pi\bmod1,\qquad z=u,v.
$$
The first $L$ ternary digits of $Y_u-Y_v=3^{i_0}b_s\bmod1$ have Shannon
entropy at least $L\log3-O(1)$ by the cell mass bound. Use half-open cells
throughout. The two individual prefixes determine the difference prefix
up to two choices. By subadditivity one $Y_z$ has prefix entropy at least
$\tfrac12 L\log3-O(1)$. Fix this $z$.

## Choosing a block with many conditional values

Read the prefix from right to left, initially reserving the last
$\lceil\sqrt L\rceil$ digits. With $T$ digits already read, take the
preceding $b=\lfloor\log_3(T/10)\rfloor$ digits as a block, with
$Q=3^b\in(T/30,T/10]$. Stop when fewer than $b$ digits remain.
Each block has length $\asymp\log L$, so their number is
$m\asymp L/\log L$. Number them $r=1,\ldots,m$ in reading order.
Then $Q_r\gg r\log L\gg rL/m$. Hence
$\sum_r\log(L/Q_r)=O(m)$ by summing $\log(m/r)$.
Also $\sum_r\log Q_r=L\log3-O(\sqrt L)$.
By the entropy chain rule the sum of the block entropies conditional
on their entire respective suffixes is at least
$\tfrac12L\log3-O(\sqrt L)\ge\tfrac12m\log L-O(m)$.
Thus some block $U\in\{0,\ldots,Q-1\}$ with suffix $Z$ of length $T$
satisfies
$$
 \mathbb E J\ge\tfrac12\log L-C_0,\qquad
 J=-\log p_Z(U),\qquad p_z(b)=\Pr(U=b\mid Z=z).
$$

For the endpoint take $\theta=1/2$. There is an event $E$ determined
by $(U,Z)$ of mass $W\ge 1/\log L$ with
$$
                 \Pr(U=b,E\mid Z=z)\ll W L^{-\theta}               \tag{1}
$$
for every $b$ and every suffix $z$ of positive mass. Indeed put
$D_0=\tfrac12\log L-C_0-4$, so $\mathbb E(J-D_0)_+\ge4$.
The tail bound $\Pr(J\ge x)\le Qe^{-x}\le Le^{-x}$ makes the part of
$\int_0^\infty\Pr(J\ge D_0+t)\,dt$ beyond $2\log L$ equal to $o(1)$.
At some $0\le t\le2\log L$ the event $E=\{J\ge D_0+t\}$ therefore has
mass at least $\max(1/\log L,e^{-t})$, since the integral of this
maximum over that interval is at most three. This proves (1).

In the fixed-$c$ assertion take $2c<\theta<1/2$ and $E=\{J\ge\theta\log L\}$.
Then $W\gg_c1$, since the same tail bound gives
$\mathbb E J\le\theta\log L+2W\log L+O(1/L)$. Again (1) holds.

## One common decimal shift

Let $i$ be the number of prefix digits before this block. Modulo one,
$$
 3^iY_z=U/Q+\gamma_Z+O(3^{-T}),
$$
where $\gamma_Z$ is determined by the suffix. For any $0\le j<Q/9$,
multiplication by $10^j$ leaves an error $e^{-\Omega(\sqrt L)}$.
Write $e(x)=\exp(2\pi\mathrm i x)$ and
$F_j(f)=\mathbb E[1_E e(f10^j(U/Q+\gamma_Z))]$.
For integers $f\ne0$, averaging uniformly over these $j$ gives
$$
 \mathbb E_j |F_j(f)|^2\ll W^2 L^{-\theta}3^{v_3(f)}.             \tag{2}
$$
Indeed, condition on $Z$ and use Cauchy before averaging over $j$,
so the suffix phase cancels. The powers $10^j$ enumerate all residues
$1\bmod9$ modulo $Q$, since $v_3(10^{3^h}-1)=h+2$ by cubing.
Orthogonality leaves only pairs $b,b'$ with $(Q/9)\mid f(b-b')$.
For each $b$ at most $9\cdot3^{v_3(f)}$ values $b'$ survive. Bound
their individual weights by (1) and sum the $b$ weights, whose total
averages to $W$. This proves (2).

Use a triangle of height one supported on the middle half of an arc
of the shortest specified length $R$. Its integral is $R/4$, and
its nonconstant Fourier coefficients are bounded by
$C\min(R,1/(Rf^2))$ independently of the center. The sum of this
bound times $3^{v_3(f)/2}$ over $f\ne0$ is $O(1)$, since the sum of
the bound alone over nonzero multiples of $3^h$ is $O(3^{-h})$ by
integral comparison. By (2) and Cauchy there is a single $j$ for which
the sum of the bounds times $|F_j(f)|$ is $O(WL^{-\theta/2})$.
This is at most $WR/8$ for sufficiently large $C_\delta$ at the endpoint,
or for all large $H$ in the fixed-$c$ case. Thus every arc has mass
$\gg WR$ even after restoring the perturbation, which fits within
the unused margins.

Finally
$$
 a=A+s+i_0+i,\quad n=B+z+t_s+j,\quad
 V=3^{A+i_0+i}10^{B+z+j}/d
$$
give $3^a10^n=Vb_s$. All offsets $i_0,i,j$ are $O(\log H)$, the
$t_s$ span at most $\lambda H/2+1$, and $H\le D\le N/4$, $z<N/4$.
This gives the required ranges and a common $H$-interval. Multiplying
the mass bound by the retained count proves both assertions.

For the [primitive return test](20261227-primitive-return.md) take $N=2^k$, $B=N$,
$H=\lfloor\sqrt{\log k}\rfloor$ and $A=\lceil(3/2)\log_3 k\rceil-1$.
Targeting the arc about $1/3$ gives
$\gg_\delta\epsilon H(\log H)^{-1/4}/\log\log H$ distinct
$q=3^{a+1}=k^{3/2+o(1)}$ with $p\equiv1\bmod3$ and
$|q10^n\pi-p|\ll_\delta(\log\log k)^{-1/4}$. The method allows
the exponent $a$ to vary. It does not give the prescribed exponent,
the error $k/2^k$, or a hit in the unmultiplied decimal orbit.



## A version using only classical arithmetic estimates

For actual $\pi$, let $A=o(N)$, $B=N$ and
$H\le\tfrac12\log_{10}N$, $H\to\infty$. Allow the common
$H$-interval of decimal starts anywhere in **$[N,8N)$**.
Then both estimates above hold with some fixed $\delta>0$
using only classical bounds. For a sequence of values of $H$
specified below, any fixed $0<\delta<1$ is allowed. With the
curve-period exponent for $\lambda$ one gets every such $\delta$
for all large $H$ without using Darling in this wider window.

Indeed, pigeonhole the first $\lceil10^{3H/2}\rceil$ shifts. Thus $u,v=o(N)$ and $D\ge H$.
We have $D<6.2N$ for large $N$ by
[Zeilberger and Zudilin](https://arxiv.org/abs/1912.06345).
In fact the nonzero integer $s=3^A10^N(10^u-10^v)$ has
$|s|=10^{N+o(N)}$, so $\|s\pi\|>|s|^{-6.104}$ eventually.
All resulting decimal indices therefore fit in $[N,8N)$.
Taking an exponent strictly between $7.10321$ and $7.104$
in the same argument even gives $[N,7.104N)$. Using the
curve-period exponent two also for $\pi$ gives $D\le N+o(N)$
and hence $[N,(2+o(1))N)$. Here $\pi$ is in the field by
integrating $dt/t$ from $1$ to $-1$ on a semicircle and dividing
by $i$. The exact cutoff $2N$ in this argument would need more.

For the rotation take the last convergent denominator $Q_*$ of
$\lambda$ not exceeding $H/2$. By
[Baker and Wüstholz as stated in BLMV, Theorem 4.3](https://www.math.ias.edu/~akshay/research/blmv.pdf#page=11),
the next denominator is bounded by a fixed power of $Q_*$,
by applying their lower bound to the convergent and comparing
with the reciprocal product of the two denominators. Thus
$Q_*\ge H^\alpha$ for some fixed $\alpha>0$. Use any
$0<\delta<\alpha$ and take $L=\lfloor(\alpha-\delta)\log_3 H/2\rfloor$.
Any arc of length $w$ contains $O(Hw+H/Q_*)$ rotation points. Use complete $Q_*$-blocks and extend the last partial block to
a complete one. For the retained arc, full blocks alone give
$\gg\epsilon H$ hits. The error in the upper bound is
$o(\epsilon H/3^L)$, which suffices for the entropy step and
the upper bound on the number of pairs. For $H$ twice a
convergent denominator one may use any $\alpha<1$ at large
scales. This proves the claimed variants.

This wider-window version still gives useful information at
the required ternary scale. For $N=2^k$, take
$H=\lfloor\log k/\log\log k\rfloor$ and
$A=\lfloor\log_3(2k)\rfloor-H$. For example, take
$\epsilon=1/4$. Target the open arc immediately to the right
of $1/3$. For $\gg H(\log H)^{-1/4}/\log\log H$ distinct powers
$q=3^{a+1}$ with $k^{1-o(1)}\le q\le 2k$, at distinct starts in a
single $H$-interval, this gives
$$
   0<q10^n\pi-p\ll(\log\log k)^{-1/4},\qquad p\equiv1\bmod3 .
$$
One may prescribe either side and either nonzero residue instead.
This chooses the sign for a mixed power. The multiplier $q$
is still present, and the error does not allow recovery of
arbitrary words by the [depth argument](20261227-period-depth.md).

Even $x=\sum_{j\ge1}10^{-2^j}$ passes the classical wider-window
argument. For any large denominator $b$ truncate at the first
$T=10^{2^j}>4b$, so $T\le16b^2$. The truncation has reduced
denominator $T$ and differs from $x$ by at most $2/T^2$.
Consequently $|x-a/b|\ge1/(bT)-2/T^2\ge1/(32b^3)$ for all
integers $a$. This suffices for the bound on $D$ in the wider
window. The signed mixed-power visits are therefore compatible
with omitting eight decimal digits.
