# Short windows of mixed powers of three and ten

**Label** — `proof sketch`, using [Darling, Theorem B, p. 1](https://hexagonmath.org/2612.03455v1)
and [Bourgain, Lindenstrauss, Michel and Venkatesh (BLMV), Corollary 4.4, p. 11](https://www.math.ias.edu/~akshay/research/blmv.pdf#page=11).
All logarithms without subscripts are natural.

Fix $C>0$ and $0<c<1/4$. For all sufficiently large integers
$H\le\tfrac12\log_{10}N$ and integers $0\le A,B\le CN$, there is
one interval of $H$ integer starts inside $[B,B+N)$ with the following
property. Every open circle arc of length $(\log H)^{-c}$ contains
$$
                 3^a10^n\pi\bmod1
$$
for $H^{1-o(1)}$ pairs with $A\le a<A+H$ and $n$ in that interval.
Both the $a$'s and the $n$'s are distinct. Moreover for any fixed
$4c<\beta<1$ all the pairs used for **all** the arcs can be taken from
one set on which the ratio of the largest to smallest multiplier
$3^a10^n$ is at most $1+\exp(-\Omega((\log H)^\beta))$.

In the [primitive return test](20261227-primitive-return.md) take
$N=2^k$, $B=N$, $H=\lfloor\sqrt{\log k}\rfloor$ and
$A=\lceil(3/2)\log_3 k\rceil-1$. Target the arc about $1/3$.
This gives $H^{1-o(1)}$ distinct $q=3^{a+1}=k^{3/2+o(1)}$ with
corresponding integers $p\equiv1\bmod3$ satisfying
$$
                |q10^n\pi-p|\ll(\log\log k)^{-c}.
$$
Alternatively start at $A=\lfloor\log_3(2k)\rfloor-H$. The
same conclusion holds with $k^{1-o(1)}\le q\le 2k$, a range
compatible with the full-period variant. For these $q$ the
multiplier of π is already one. The error obtained is much too
large to follow even a fixed positive fraction of the $q/9$ shifts
of the rational mesh. The precise exponent and the much smaller
error $k/2^k$ remain open.

The arithmetic separation hypothesis itself is shared by the
[distinct-differences control](20261227-distinct-differences.md)
for the same prime set. All mixed-power conclusions therefore
allow a decimal expansion omitting eight digits.

## A difference of two orbit points

Choose $\eta>0$ so small that $c<\beta(1/4-\eta)$. Put
$h=\lceil\exp((\log H)^\beta)\rceil$ and $\lambda=\log_{10}3$.
By pigeonholing the first $\lceil N/4\rceil$ shifts, there are
distinct $0\le u,v<N/4$ with
$$
 d=\|3^A10^B(10^u-10^v)\pi\|\le4/N,\qquad D=-\log_{10}d.
$$
Here $\|\cdot\|$ denotes distance to the nearest integer. We have
$H\le D\le N/4$. For the upper bound apply Darling's Theorem B
with coefficients $\pi,-\pi$, inputs $3^A10^{B+u},3^A10^{B+v}$
and primes $2,3,5$. Both cofactors are one. The form with a nearest
integer subtracted is nonzero and the height is $\exp(O_C(N))$.
Take a sufficiently small fixed exponent. Bounded heights give only
finitely many nonzero values.

For each $r=0,h,2h,\ldots$ with $r+h\le H$ put
$$
 w_r=\lfloor D-\lambda r-h/10\rfloor,\qquad d_r=3^r10^{w_r}d.
$$
Then $10^{-h/10-1}<d_r\le10^{-h/10}$. The integers $3,10$ are
multiplicatively independent, so BLMV (4.4a) bounds consecutive
relative gaps of $m=3^s10^t$, $s,t\ge0$, by $O((\log m)^{-\kappa})$
for some $\kappa>0$. Take $L=\lfloor(\kappa/2)\log_3 h\rfloor$,
$M=3^L$. Restrict to
$$
                       1-M^{-\eta}\le md_r\le1.                 \tag{1}
$$
This interval is covered up to gaps $O(h^{-\kappa})=o(1/M)$,
including the gaps at its ends. Here $s<h/4$ and $t<h/8$ for large $h$.

For $z=u,v$ form the sets
$$
 Y_z=\{3^{A+r+s}10^{B+z+w_r+t}\pi\bmod1:m=3^s10^t\text{ satisfies (1)}\}.
$$
After interchanging $u,v$ if necessary, $Y_u-Y_v$ contains the
values $md_r$ modulo one. Hence it meets $\gg M^{1-\eta}$ cells of
the grid of mesh $1/M$. Two half-open cells have differences in at
most two cells. Therefore some $Y_z$ meets at least
$M^{1/2-\eta}$ cells for large $h$.

## A common suffix and a short ternary grid

We give the finite argument to track the exponent. It adapts the digit
partition and Fourier method of [BLMV, §§3.5–3.8, pp. 7–10](https://www.math.ias.edu/~akshay/research/blmv.pdf#page=7).
Write $Q=3^\ell$ for the largest power of three at most
$\eta L/10$. The length-$L$ ternary prefixes in $Y_z$ number at least
$3^{(1/2-\eta)L}$. Reserve the last $\lceil\eta L\rceil$ digits,
partition the preceding digits from right to left into complete
blocks of length $\ell$, and leave fewer than $\ell$ initial digits.

For some block beginning after $i$ digits, fix the entire suffix
after it through digit $L$ so that the number $K$ of possible block
values is at least $Q^{1/2-2\eta}$. Otherwise, counting from right to
left gives at most
$$
 3^{\lceil\eta L\rceil+\ell}\,
 3^{(1/2-2\eta)(L-\lceil\eta L\rceil)}
       <3^{(1/2-\eta)L}
$$
prefixes for large $L$. Choose one point per such value. After
multiplying by $3^i$ these points are, modulo one,
$$
            b/Q+\gamma+O(3^{-\eta L}),\qquad b\in U,
$$
with common $\gamma$, $U\subseteq\{0,\ldots,Q-1\}$ and $|U|=K$.
The error stays exponentially small in $L$ after multiplication
by $10^j$ for $0\le j<Q/9$, since $Q/9\le\eta L/90$.

Put $e(x)=\exp(2\pi ix)$. The powers $10^j$ over this range run
through the residues $1\bmod9$ modulo $Q$, since
$v_3(10^{3^m}-1)=m+2$ by cubing. For each integer $f\ne0$,
$$
 \mathbb E_j\left|K^{-1}\sum_{b\in U}e(f10^jb/Q)\right|^2
             \le 9\cdot3^{v_3(f)}/K.
$$
Indeed orthogonality leaves only pairs with $(Q/9)\mid f(b-b')$,
at most $9\cdot3^{v_3(f)}$ choices of $b'$ for each $b$.

Set $R=(\log H)^{-c}$. A triangular function of height one supported
on the middle half of an arc of length $R$ has integral $R/4$ and
Fourier coefficients bounded for $f\ne0$ by
$O(\min(R,1/(Rf^2)))$ by convolution. The sum of this bound times
$3^{v_3(f)/2}$ is $O(1)$, since on multiples of $3^m$ the unweighted
sum is $O(3^{-m})$ by integral comparison. By Cauchy–Schwarz and
averaging, a single $j$ makes the sum of the coefficient bounds
times the absolute Fourier averages $O(K^{-1/2})$. This works for
every arc center, since translating the triangle or adding
$10^j\gamma$ only changes phases. We have
$$
 K^{-1/2}\le Q^{-1/4+\eta}
       \ll(\log H)^{-\beta(1/4-\eta)}=o(R).
$$
Hence every middle half contains a grid image and the true orbit
points hit the desired arcs after restoring the small error.

## One interval for all the targets

For each $r$ the resulting pairs have
$$
 a=A+r+s+i,\qquad n=B+z+w_r+t+j.
$$
Here $i,j=O(\log h)$, so $a\in A+r+[0,h/3)$ and
$n\in B+z+w_r+[0,h/5)$. Keep a common triple $(z,i,j)$ by
pigeonholing. This retains $\gg H/(h(\log h)^2)=H^{1-o(1)}$ values of
$r$, each giving every arc. The ranges of $n$ are disjoint
because consecutive $w_r$ decrease by at least $\lambda h-1$.
They fit inside $[B,B+N)$ since $H\le D\le N/4$, and span fewer
than $H$ starts since $\lambda H+h/5+2<H$. Finally (1) gives
$$
       (1-M^{-\eta})V\le 3^a10^n\le V,\qquad
       V=3^{A+i}10^{B+z+j}/d.
$$
This proves the ratio bound. Once the ratio is below three, distinct
multipliers in this interval automatically have distinct exponents
in both coordinates.
