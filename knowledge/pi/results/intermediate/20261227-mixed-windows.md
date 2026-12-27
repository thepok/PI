# Almost linearly many disjoint rectangles for mixed powers

**Label** — `proof sketch`, conditional on the inputs of the
[mixed-power estimate](20261227-mixed-powers.md), and for the
simultaneous windows the Anderson input of
[common multipliers](20261227-common-multiplier.md).

Fix $0<c<1/4$ and $C>0$. Let $N\ge H\to\infty$ be integers and
$0\le A,B\le CN$ integers. **No logarithmic upper bound on $H$ is
needed.** There is an interval $J$ of $H$ consecutive starts in
$[B,B+N)$ with the following property.

Inside $[A,A+H)\times J$ there are $H^{1-o(1)}$ rectangles, with
pairwise disjoint projections on **both** axes. In each rectangle the
values
$$
                  3^a10^n\pi\bmod1
$$
hit every open arc of length $(\log\log H)^{-c}$. Both sides of
each rectangle are $H^{o(1)}$. Thus each arc has hits with
$H^{1-o(1)}$ distinct exponents on each axis, and different targets
can be assigned independently to the different rectangles.
For fixed arc length one obtains $\gg H$ such rectangles.
These estimates apply to the actual phases without any additional
multiplier. In particular one may take $H=N$ and specify both
windows exactly.

For a second version let $X_0\le X\le N$ with $X_0$ sufficiently
large and $A+H\le N/X$. There are
$\gg (\log X)^{3/2}/\log\log X$ disjoint choices of $J$ in
$[\lceil N/\sqrt X\rceil,N)$, with the same conclusion for each.
The larger intervals containing the choices can be fixed
simultaneously for all such $A,H$.

At small $H$ the earlier $(\log H)^{-c}$ estimate is stronger in
precision. Here the gain is the range of $H$, independent local
targets and the multiplicity across both coordinates. The near-equal
multiplier condition of that note holds on the selected set
inside each rectangle with its local parameter, and no common ratio bound is claimed
between rectangles. The decimal avoider of that note still passes
the first version, so this does not prove a prescribed digit of $\pi$.

## Local criterion

Use natural logarithms except where a base is indicated.
Choose a sufficiently large integer $h$, set $P=10^{2h}$ and
$W=100P$, and assume $H\ge 10^4 W$. With $x(a,n)=3^a10^n\pi\bmod1$
put
$$
 D(a,n)=-\log_{10}\min_{r\in\mathcal R}\|x(a,n)-r\|,\qquad
 \mathcal R=\{p/q\bmod1:1\le q\le10^P\}.
$$
If $D(a,n)<W/2$, the square of side $W$ with lower left corner
$(a,n)$ hits **every** open arc of length $(\log h)^{-c'}$ for any
fixed $c<c'<1/4$ and sufficiently large $h$. Indeed, among the
first $P+1$ decimal shifts there are $0\le u<v\le P$ with
$$
  d=\|(10^v-10^u)x(a,n)\|\le 1/P,
  \qquad 2h\le-\log_{10}d\le D(a,n)<W/2.
$$
The second inequality uses the corresponding rational of denominator
$10^v-10^u$. Apply the
[mixed-power proof after its choice of difference](20261227-mixed-powers.md#a-difference-of-two-orbit-points)
with parameter $h$ in place of its $H$. Only the lower bound on
$-\log_{10}d$ is needed for the construction. All ternary offsets
are below $h$ and the decimal offsets are at most
$P-\log_{10}d+h<W$. It even gives a common subinterval of $h$
decimal starts in this square and the stated local ratio property.

Write $\lambda=\log_{10}3$. A second fact is the exact relation
$$
 D(a+i,n+j)=D(a,n)-\lambda i-j
 \quad\text{if }i,j\ge0,\quad D(a,n)-\lambda i-j\ge 3P.       \tag{1}
$$
Indeed the nearest rational maps to another member of $\mathcal R$
and remains the unique nearest one, since distinct members are
separated by at least $10^{-2P}$. The small signed error scales
without wrapping.

## Packing squares

Suppose there is a point $(a_*,n_*)$ with $D(a_*,n_*)<W/4$ and
with at least $H/3$ positions available in each direction on
both axes of the chosen $H$-square. Put $L=\lfloor H/16\rfloor$.
Consider the square from $(a_*-L,n_*-L)$ to $(a_*,n_*)$.

If any point therein has $D\ge L$, follow a path of unit coordinate
increments to $(a_*,n_*)$. By (1), at the first descent to $L$ or
below we have a point with $L-1\le D\le L$. Use the construction
below at this single point. Otherwise start at the lower left
corner and advance diagonally, using it at each step until the
cumulative advance is at least $L/2$.

At a point $(a,n)$ write $D=D(a,n)$ and
$S=\lceil D\rceil+2W$. Inside its forward square of side $S$ we
can pack $\gg S/W$ squares of side $W$ satisfying the local criterion,
with disjoint projections. If $D<W/2$ take just the original corner.
Otherwise use
$$
 i=0,4W,8W,\ldots,\quad i\le D/2,\qquad
 j=\lfloor D-\lambda i-W/4\rfloor.
$$
The coordinates $i,j$ are nonnegative, the new depth is in
$[W/4,W/4+1)$ by (1), and successive $j$'s decrease by more than
$W$. All the small squares fit and their number is at least
$\max(1,D/(8W))$. In the iterative case advance by $(S,S)$ before
the next step. The forward squares are disjoint on each axis and
stay inside the chosen $H$-square since $S\le L+2W+1$. In either
case we obtain $\gg H/W$ small squares. Inside each keep the local
rectangle of size $h$ by $h$.

Taking $h=\lfloor\log H/\log\log H\rfloor$ gives $W=H^{o(1)}$,
$\log h\sim\log\log H$ and the stated bound. For fixed arc length
take $h$ a sufficiently large constant instead.

## Locating the point

Take $a_*=A+\lfloor H/2\rfloor$. On any run of $M$ consecutive
$n$ with $D(a_*,n)\ge W/4$, the nearest rationals satisfy
$r_{n+1}=10r_n\bmod1$ by their separation. Hence at the first
start $v$ we have for some $1\le q\le 10^P$
$$
                \|q3^{a_*}10^v\pi\|\le 10^{P-(M-1)-W/4}.       \tag{2}
$$
For the first version use the middle quarter of $[B,B+N)$.
Taking $M=N/4+O(1)$ in (2) contradicts Darling's Theorem B with
primes $2,3,5$, cofactor at most $q$, height $\exp(O_C(N))$
and a sufficiently small fixed exponent. Here $P\le N/10^6$.
Thus a suitable $n_*$ exists and one can choose an $H$-interval
around it with the required margins.

For the second version take each packed interval of length $24U$
in the [common-multiplier proof](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier).
On it $K\ge8N/X$, $U\ge20K$, and
$\|m10^v\pi\|>10^{-6U}$ for all $1\le m\le10^K$.
Taking the middle $8U$ starts in (2) contradicts this inequality,
since $P+\lambda a_*\le K$. This gives the claimed distinct windows.

## A classical wider-window version for the original constant

For $0\le A\le N$ and **every** $H\le N$ sufficiently large,
one may instead locate $J$ inside $[N,16N)$, using just the
[classical irrationality measure](https://arxiv.org/abs/1912.06345)
for $\pi$ for the location step. Indeed take $a_*=A+\lfloor H/2\rfloor$
and test $13N$ consecutive positions from $v=\lceil4N/3\rceil$.
If none works, use (2) with $M=13N$. Then
$$
 \log_{10}(q3^{a_*}10^v)\le P+(3/2)N\log_{10}3+v<2.06N
$$
for large $N$, since $P\le N/10^6$. The classical bound makes
the left side of (2) greater than $10^{-6.104\cdot2.06N}$,
contradicting the right side. Both margins are at least $H/3$
and the packing applies. The local mixed-power argument after
finding a difference needs only the logarithm gap estimate of
Baker and Wüstholz used by BLMV. This uses no recent arithmetic
input.

## Retaining the finer precision in short windows

The Anderson intervals also give a separate improvement for the
original short-window estimate. Whenever
$$
                       A+10^H\le N/X
$$
and $H$ is sufficiently large, keep its full $(\log H)^{-c}$ arc
bound, $H^{1-o(1)}$ distinct pairs and near-equal multiplier
conclusion in each of the $\gg (\log X)^{3/2}/\log\log X$
packed intervals, using a possibly different $H$-window in each.
Indeed start at the left endpoint $v$ and pigeonhole the first
$10^H+1$ powers of ten as in the local criterion. The multiplier
$3^A(10^{v'}-10^u)$ with $0\le u<v'\le10^H$ is at most $10^K$.
The resulting depth lies between $H$ and $6U$, so all starts in
the original mixed-power construction fit inside those $24U$ starts.

This also works for $A\le N/X$ and $H\le(\log(N/X))^{1+o(1)}$
by using $H' = \min(H,\lfloor\log_{10}(N/X)\rfloor)$ in place
of $H$, since $A+10^{H'}\le2N/X$ still fits $K$. Use any fixed
$c<c'<1/4$ locally, and increase the local ratio exponent slightly
if needed. Indeed $H'=H^{1-o(1)}$, so the stated count and arc
length survive. An $H'$-window can be enlarged to an $H$-window
inside its packed interval.


## Prescribed subwindows of the mixed orbit on almost every dyadic scale

**Label** — `proof sketch`, using Anderson's Theorem 4 as in
[common multipliers](20261227-common-multiplier.md), the elementary
packing argument above and the [mixed-power proof after its choice of difference](20261227-mixed-powers.md#a-difference-of-two-orbit-points).
Darling is unnecessary for this version.

Fix $0<c<1/4$, $0<\delta<1$, $C>1$, and $0<\sigma<1/2$. Write
$N=2^k$, $W=\lceil N/k^\sigma\rceil$. With at most
$O_{\delta,C,\sigma}(K^{2\sigma}\log^2 K)$ exceptional integers
$k\le K$, the following holds simultaneously for **every** interval
$[B,B+W)\subset[N,2N)$ of integer decimal starts and every exponent
window $[A,A+H)$ satisfying
$$
      0\le A,\quad H\le W,\quad A+H\le N^{1-\delta}.
$$
Both conclusions below apply inside the prescribed rectangle for sufficiently large $H$.

* For $H\le k/8$ the original conclusion holds, including the
  $(\log H)^{-c}$ arc length, $H^{1-o(1)}$ pairs distinct on both
  axes and one common near-equal multiplier range. Only $H$ decimal
  positions in a single subinterval are needed.
* For arbitrary such $H$ the disjoint-rectangle conclusion above holds
  for $(\log\log H)^{-c}$ arcs and $H^{1-o(1)}$ rectangles, and for
  fixed arc length with $\gg H$ rectangles.

For $0<\sigma<1/3$ the same conclusions also hold for
$N/C\le A\le CN$ and any $H\le W$, with the combined exceptional
count $O_{\delta,C,\sigma}(K^{3\sigma}\log^2 K)$. This allows two
independently prescribed full windows of side $W$ at exponents of order
$N$. There is no claim for every $k$, or for the intermediate range of $A$.

For example, take $H=\lfloor\log k/\log\log k\rfloor$ and
$A=\lfloor\log_3(2k)\rfloor-H$. For a set of $k$ of natural
density one, **every** prescribed $W$-window has $H^{1-o(1)}$ distinct
$q=3^{a+1}$ and distinct starts $n$ giving
$$
 k^{1-o(1)}\le q\le 2k,\qquad
       0<q10^n\pi-p\ll(\log\log k)^{-c},\qquad p\equiv1\pmod3 .
$$
Use the arc immediately to the right of $1/3$. Either side and
either unit class can be prescribed. One can even prescribe
$p\bmod 3^d$ for any unit class and replace $q$ by $3^{a+d}$,
$A$ by $\lfloor\log_3(2k)\rfloor-H-d+1$, whenever
$3^d\le(\log\log k)^\nu$ for fixed $\nu<1/4-c$. Use a local
arc exponent between $c+\nu$ and $1/4$ next to that residue divided
by $3^d$. The approximation is still far too coarse for the
primitive-return word test.

### Uniform estimates from a family of integer bases

Work first on $k\in[D,(1+\delta/8)D)$ and put
$s=\lceil(2D)^\sigma\rceil$. Take the base $b=10$. For the
second assertion include the $O_C(s)$ bases $b=3^u10^v$ with
$v=\lceil 10^4(C+1)^2s\rceil$ and
$1\le u\le \lceil(C+2)v\rceil$. For the single base ten use $v=1$.
Let $E=2^{(1-\delta/4)D}$. Outside $O_C(s^2\log^2 s)$ exceptional
$k$ **per base**, we have
$$
 \|d b^i\pi\|>10^{-W/100}\qquad
       (N\le vi<2N,\quad 1\le d\le10^E).                      \tag{1}
$$
Indeed, for each failing $k$ take one witness and multiply its $d$
into a common multiplier $M$. Then $\log_{10} M\le 2DE=o(N/s)$.
With Anderson parameter $h=\lceil10^4(C+3)s\rceil$,
$$
 U_h(1+\log_b M)<2^D/v,\qquad
 i\log_{10}b/h\le 2(C+3)N/h<W/1000
$$
for large $D$, since $\log U_h=O(h\log h)=o(D)$. All chosen $i$
are therefore exceptional for this common $M$. Each covering interval
intersects $O(1+\log R_h)=O(\log h)$ bands $[2^k/v,2^{k+1}/v)$.
Theorem 4 gives (1). Sum over the stated bases and then geometrically
over $D$ to obtain the exceptional counts.

For either $a=A$ in the short-window argument or
$a=A+\lfloor H/2\rfloor$ in the packing argument, we claim there is
an integer $n_0$ within $W/100$ of $B+W/2$ with
$$
 \|d3^a10^{n_0}\pi\|>10^{-W/100}
        \qquad(1\le d\le10^{E/4}).                           \tag{2}
$$
For $a\le N^{1-\delta}$ take the nearest integer to the center and
absorb $3^a$ into the multiplier in (1). Indeed $a=o(E)$.
For $N/C\le a\le (C+1)N$, put $z=B+W/2$, choose $u$ nearest
$va/z$, and use $i=\lfloor a/u\rfloor$, $n_0=vi$. We have
$u\ge v/(3C)$ and
$$
 |vi-z|\le v+z/(2u)\le v+3CN/v<W/100.
$$
Now $3^{a-ui}\le3^u$ is absorbed into the multiplier in (1). This
rounding permits even very short ternary exponent windows.

### Using the estimates

When $H\le k/8$ pigeonhole among the first $10^H+1$ decimal
shifts from $(a,n_0)$. The difference multiplier is at most
$10^{10^H}$, and $10^H=o(E)$ since
$(1+\delta/8)\log_2(10)/8<1-\delta/4$. By (2) the
negative decimal logarithm of the resulting distance lies in
$[H,W/100]$. The original mixed-power construction therefore fits in
the prescribed decimal interval and gives the first assertion.

For the other assertion use the local criterion above with
$h_0=\lfloor\log H/\log\log H\rfloor$, $P=10^{2h_0}=o(E)$ and
local square size $100P$. The depth cannot remain at least $25P$
at all $\lfloor W/16\rfloor$ consecutive starts from $n_0$, since
propagation of the nearest rational would contradict (2) with
$d\le10^P$. The resulting point has at least $W/3$ decimal starts
available on both sides, so an $H$-window can be positioned with
$H/3$ margins there. The square packing applies verbatim.



## Endpoint in the packed windows

One can replace $(\log\log H)^{-c}$ in the disjoint-rectangle
results by $C_1(\log\log H)^{-1/4}$, retaining a suitable hitting
set in each rectangle. Indeed apply the [narrow-band proof](20261227-narrow-powers.md#arithmetic-and-a-probability-measure)
after the local choice of difference with $h$ in place of its
$H$, $\epsilon=1/4$ and fixed admissible $\delta$. Its construction
only needs the lower bound on the resulting depth. The integer
offsets still fit because the depth is below $W/2$ in the local
criterion. The bound is $O((\log h)^{-1/4})$, and
$\log h\sim\log\log H$ in the growing case. The classical rotation
variant in the same note suffices at this fixed relative width.
Similarly the short-window estimates reach $C_1(\log H)^{-1/4}$
with the endpoint count in that note at the scale used to find
the difference. In the padded case this is $H'$ rather than $H$.
For a common ratio tending to one choose $\epsilon=1/\log h$
at the local scale $h$ instead. For short windows with $h=H$
or $h=H'$ this retains $H^{1-o(1)}$ pairs.
All these conclusions still involve a variable exponent of three.
