# The sharp precision for counting all affine lifts

**Label** — `proof sketch`. Use the notation of
[finite binary prefixes](20261227-finite-prefixes.md). Put
$d=\log_{10}2$ and $c_*=2/(1-d)=2.86135311\ldots$.
If $x$ has irrationality exponent two, then for **every** $c>c_*$
and $n(T)\ge c\log_{10}T$,
$$
  \lim_{T\to\infty}N_x(T,n(T))/T
       =\sum_{y\in K\ \mathrm{image}}1/L(y)<\infty .
$$
Thus $2.862\log_{10}T$ suffices for $\pi$ under the
[one-term estimate](20261227-five-adic-sieve.md).
The same class admits a matching count at lower precision.
If $2<c\le c_*$ and $n=\lceil c\log_{10}T\rceil$, then
$$
 T^{3-c(1-d)-o(1)}
 \le \#\{\text{primitive hits at }T,n\}
 \le N_x(T,n)\le T^{3-c(1-d)+o(1)} .
$$
This concerns finite prefixes. It does not force any
exact affine image in $K$, or any prescribed digit of $\pi$.

At $c=c_*$ the limit formula fails for almost every input.
In fact the normalized count then has lower and upper limits
$1/10$ and $1/2$ almost everywhere, whereas almost every
input has exponent two and no exact image.

## Primitive points and their planes

Take $H\ge2$, $1\le D\le H$, and $\varepsilon>0$ with
$\varepsilon D^2\le H^{-\beta}$ for any fixed $\beta>0$.
Count primitive triples with $|u|\le H$, $D\le v<2D$,
$w\in\mathbb Z$ and $y=(ux-w)/v$ within $O(\varepsilon)$ of $K$.
We show
$$
 \#\ \le H^{o(1)}
 \left((HD^2)^d+HD^2\varepsilon^{1-d}
       +H^{(1+d)/2}D^{(3-d)/2}\varepsilon^{(1-d)/2}\right).      \tag{1}
$$
The loss is uniform in $D,\varepsilon$ and may depend on $x,\beta$.
We use two facts from [separated planes](20261228-separated-planes.md).

* For $U,D\ge1$, real $t$ and $s>0$, any $s$-separated family
  of such affine values within $O(s)$ of $K$, with
  $|u-tv|\le U$, $D\le v<2D$, has size $O((UD^2)^d)$.
  Here $u$ may be any integer.
* Within an interval of length $L$, the $O(s)$-neighborhood of
  $K$ meets $O(1+(L/s)^d)$ grid cells of length $s$.

The binary Cantor set satisfies the covering and mass conditions
by decimal subdivision with equal mass on the two children.
Constant changes in separation follow by splitting an ordered
list into a bounded number of residue classes of indices.

Put
$P=\min(H,1/(\varepsilon D^2))$. Divide the ratios $u/v$
into $O(H/P)$ intervals giving $|u-tv|\le P$ for a common $t$
in each interval. In each ratio interval divide the $y$ axis
into grid cells of length $\varepsilon$. Count first the cells
occupied just once. Selecting alternate grid indices gives
$\varepsilon$-separation, so this part costs at most
$$
 \ll (H/P)(PD^2)^d\ll (HD^2)^d+HD^2\varepsilon^{1-d}.
$$

Every other point has a partner in its interval with the same
grid cell. Their triples are independent by primitivity and
distinctness. Their $u/v$ differ since for equal ratios distinct
values are separated by at least $1/(4D^2)>\varepsilon$.
Their cross product gives a primitive plane
$$
 w=uX-vY,\quad X=\ell/a,\quad Y=-b/a,\quad
 a>0,\qquad \gcd(a,\ell,b)=1 .
$$
In fact $a\mid uv'-u'v$, giving $a\ll PD$. Also
$0<|ax-\ell|\ll \varepsilon D^2$, by subtracting the two
identities $y=Y+(u/v)(x-X)$ and using the divisibility.
Group the planes dyadically by $A\le a<2A$ and
$E\le|ax-\ell|<2E$. Irrationality exponent two gives
$$
 AE\ge H^{-o(1)},\qquad E\ll\varepsilon D^2\le H^{-\beta},
 \qquad AE\ll D.                                                \tag{2}
$$
Only logarithmically many scales occur for each parameter.

Now **regroup the partner pairs**, with
$U=\min(H,1/E)$. If $U=H$ take $t=0$. Otherwise use
$O(H/U)$ intervals in $u/v$ as before, allowing
$|u-tv|\ll U$ for both partners by $P\ll U$.
For each such interval we claim
$$
   \#\{\mathrm{planes}\}\le H^{o(1)}(A^2 E)^d .                  \tag{3}
$$

## Counting the normals

Use the coordinates $X$ and $Z=Y+t(x-X)$, so
$y=Z+(u/v-t)(x-X)$. We have
$$
 |X-x|\ll E/A,\qquad
 \operatorname{dist}(Z,K)\ll\varepsilon+UE/(AD)\ll 1/(AD).
$$
Every interval of length $1/(AD)$ in $Z$ contains $O(1)$ normals.
Indeed split the $X,Z$ ranges there into boundedly many
rectangles of widths $\kappa/(AU),\kappa/(AD)$ for a small
constant $\kappa$. For two normals in one rectangle, the
two integral triples witnessing the first plane also lie on the
second. The residual at either triple is at most
$|u-tv||\Delta X|+v|\Delta Z|<1/(2A)$, whereas the second
plane has denominator less than $2A$. Two independent triples
determine the plane.

Partition $Z$ into cells of length $R=\kappa/(A^2E)$.
Here $1/(AD)\ll R$ by (2). We may suppose $R<1$ since
$A^2E\ge H^{\beta-o(1)}$. In any cell the points $(X,Y)$ are
collinear. The determinant of three rows $(1,X,Y)$ equals
the determinant with $Y$ replaced by $Z$, so it is
$O((E/A)R)$, less than $(2A)^{-3}$ for small $\kappa$.
Its denominator is at most $(2A)^3$.

There are $O(R^{-d})$ relevant cells. On a vertical line
$X=p/q$ in lowest terms, $|qx-p|\ll E$, so
$q\ge H^{-o(1)}/E$ by the exponent-two bound. The $a$ are
multiples of $q$ and distinct $Z$ differ by at least
$q/(4A^2)$. Thus a vertical cell contributes only $H^{o(1)}$.
Cells with bounded occupancy are harmless as well.

Otherwise write the line as $u_0 X-v_0Y=w_0$ with primitive
integer coefficients, $v_0>0$. Group cells by occupancy
$\asymp J^d$ with $J$ dyadic and sufficiently large. Put
$m=|u_0-tv_0|$. The $Z$ span is $\ll\min(R,mE/(v_0 A))$,
and distinct points have $Z$ spacing at least $m/(4A^2)$
because $v_0$ divides the cross determinant of their $a,\ell$.
If $m=0$ the occupancy is bounded. Otherwise the local covering
bound at scale $\max(1/(AD),m/(4A^2))$, using the bounded
occupancy at the former scale, gives
$$
 m\le U'=C/(EJ),\qquad v_0\le D'=C AE/J .
$$
Indeed the span must exceed a constant times $Jm/A^2$.

For $M\le v_0<2M$ dyadic with $M\le D'$, the affine value
$y_0=(u_0x-w_0)/v_0$ differs from all $Z$ on this line in
the cell by $O(U'E/(AM))=O(S)$, where $S=RD'/M\ge R$.
In particular $y_0$ lies within $O(S)$ of $K$.
Choose a maximal $S$-separated subset of these values.
The first separated-planes bound gives at most
$O((\max(1,U')M^2)^d)$ members. Each covers
$O((S/R)^d)$ of the original cells by the second bound.
Since $\max(1,U')\ll JU'$ and $U'D'^2\ll R^{-1}J^{-3}$,
the number of cells is at most
$$
   \ll (J U'M D')^d\ll R^{-d}J^{-2d}.
$$
Multiply by $O(J^d)$ and sum over $J,M$ to obtain (3).

## Counting points on each plane

In the regrouped interval a plane has spacing at least
$E/(4D^2)$ and range $O(UE/(AD))$ in $y$. Put
$$
 B=UD/A,\qquad z=\varepsilon D^2/(E B),\qquad
 f(z)=\min(1,z^{1-d}).
$$
The count is $O(B f(z))$. Indeed $B\gg1$ so spacing gives
$O(B)$. For $z<1$ at most $O(z^{-d})$ relevant grid cells meet
the range, with $O(\varepsilon D^2/E)$ points each as
$E\ll\varepsilon D^2$.

If $E>1/H$, then $U=1/E$ and $z=\varepsilon AD$.
Including all regrouped intervals and suppressing $H^{o(1)}$,
the contribution is at most
$$
 \ll HE (A^2 E)^d\frac{D}{AE}(\varepsilon AD)^{1-d}
   =H D^2\varepsilon^{1-d}(AE/D)^d
   \ll H D^2\varepsilon^{1-d}.
$$
If $E\le1/H$, then $U=H$ and there is only one interval.
Since $B^2z=H\varepsilon D^3/(AE)$ and $1-3d>0$,
$$
 \begin{aligned}
 (A^2E)^d B f(z)
 &= (\varepsilon H^2 D^4)^d B^{1-3d}z^{-d} f(z)\\
 &\le H^{o(1)}(\varepsilon H^2 D^4)^d
     (H\varepsilon D^3)^{(1-3d)/2}z^{-(1-d)/2}f(z)\\
 &\le H^{(1+d)/2+o(1)}D^{(3-d)/2}\varepsilon^{(1-d)/2}.
 \end{aligned}
$$
This proves (1). For the limit, use $\varepsilon=10^{-n(T)}\le
T^{-c}$ with $c>c_*$. At every height $H\le T$ and dyadic
$D\le H$, take $\beta=c-2$. All three powers in (1) save over $H$
even after summing over $D$.
Summing dyadically with multiplicity at most $2T/H$ on
$(H/2,H]$ gives a uniformly vanishing normalized tail.
For bounded heights the prefix condition eventually selects
just the exact images and each primitive triple contributes
$\lfloor T/L(y)\rfloor$ copies. Irrationality makes its
primitive representative unique. This proves the limit.

## Matching lower bounds for every exponent-two input

Let $H=\lfloor T\rfloor$, $2<c\le c_*$,
$n=\lceil c\log_{10}T\rceil$, $\varepsilon=10^{-n}$ and
$F=H^3\varepsilon^{1-d}\gg H$. Summing (1) over primitive
heights up to $H$ with their multiplicities gives
$$
 N_x(T,n)\le H^{o(1)}(H+F+\sqrt{HF})\ll H^{o(1)}F .
$$
Indeed at dyadic height $L$ one takes $D\le L$ and multiplies
by $O(H/L)$, using $3d<1$ in the first term.

For the converse, mark each binary prefix interval $Q$ by
$y=(Q+1/18)\varepsilon$. The marks are invariant under
$y\mapsto1/9-y$ by binary complementation of the decimal digits.
Fix $0<\kappa<1/1000$. Put $\eta=H^{-\kappa}$ and
$\delta=\eta H\varepsilon$. We remove two small sets of marks.

* Discard marks with $\|vy\|\le\delta$ for some $1\le v\le H$.
  There are $O(H^{2d})$ of these. Indeed for $v\asymp V$ the
  distinct rationals $w/v$ are spaced by $\gg V^{-2}$. Relevant
  ones lie within $O(\varepsilon+\delta/V)=o(V^{-2})$ of $K$.
  Thus there are $O(V^{2d})$ such rationals, each covering
  $O(1+(\delta/(V\varepsilon))^d)$ marks. Sum over dyadic $V$.
* Discard marks within $H\varepsilon$ of an affine value of
  height at most $H^{1/20}$, allowing either sign of $u$.
  There are $O_x(H^{3/20})$ values in a bounded interval
  and at most $O(H^d)$ marks per value.

Both losses are $o(\varepsilon^{-d})$ as $c>2$. For each remaining
mark take the $\asymp H^2$ points $ix-jy\bmod 1$ for
$1\le i,j\le H$, $9\mid j$. Split the circle into
$\lceil1/\delta\rceil$ equal intervals. By Cauchy–Schwarz
there are $\gg\delta H^4$ ordered collisions off the diagonal
since $\delta H^2\to\infty$. Each signed difference occurs at
most $H^2$ times. The first discard excludes $u=0$ and the
exponent-two bound excludes $v=0$ since $\delta\ll H^{1-c}$.
Reverse signs to make $v>0$. Across all marks we obtain
$\gg\delta H^2\varepsilon^{-d}=\eta F$ incidences
$$
 0<|u|\le H,\quad 1\le v\le H,\quad 9\mid v,\quad
 |ux-vy-w|\le\delta .
$$

Write $g=\gcd(u,v,w)$. The second discard forces
$g\le G=H^{19/20}$, since the mark lies within $\delta/v$
of the reduced image. For $D\le v<2D$ put
$L=\max(1,\eta H/D)$. Each image lies within $O(L\varepsilon)$
of $K$ and covers at most $O(L^d)$ marks.
Apply (1) at $H/g,\max(1,D/g)$ and thickness $L\varepsilon$.
This is valid since $g<2D$, $H/g\ge H^{1/20}$ and
$L\varepsilon D^2\ll H^{2-c}$. Summing for $g\ge B$ costs
at most $H^{o(1)}$ times
$$
 (LHD^2)^d G^{1-3d}
 +L HD^2\varepsilon^{1-d}B^{-2}
 +L^{(1+d)/2}H^{(1+d)/2}D^{(3-d)/2}
                    \varepsilon^{(1-d)/2}B^{-1}.               \tag{4}
$$
The three series have powers $g^{-3d},g^{-3},g^{-2}$.
The first term is at most $H^{1-(1-3d)/20}=o(\eta F)$
even with the loss. For $D\le36\eta H$, take $B=1$.
Then $L\ll\eta H/D$ and the other terms are
$O(\eta^2 F+\eta^{(3-d)/2}\sqrt{HF})$. For all $D$ with
$B=\eta^{-2}$ they are $O(\eta^4F+\eta^2\sqrt{HF})$, since
$L\le H/D$. Hence even summing over $D$, only $o(\eta F)$
incidences have $v\le36\eta H$ or $g\ge\eta^{-2}$.

If $u<0$, replace $(u,y,w)$ by $(-u,1/9-y,-w-v/9)$.
This preserves the absolute error and the new gcd divides
$9g$ since it divides $9u,9v,9w$.
The resulting image is within $\delta/v<\varepsilon/36$
of its mark and hence inside the specified prefix interval.
Each resulting triple determines that mark and has at most
two preimages. Each resulting primitive triple accounts for
at most $9\eta^{-2}$ multiples. We obtain $\gg\eta^3 F$
primitive hits, proving the lower bound as $\kappa$ was arbitrary.

## Almost every input at the threshold

For almost every real $x$, uniformly over integers
$(2+\lambda)\log_{10}H\le n\le(3-\lambda)\log_{10}H$
for each fixed $0<\lambda<1/2$,
$$
             N_x(H,n)\sim \tfrac12 H^3\varepsilon^{1-d},
             \qquad \varepsilon=10^{-n}.                       \tag{5}
$$
Take $H$ integral throughout this argument and use $\lfloor T\rfloor$
for a real height $T$. Work on $x\bmod1$ with Lebesgue measure. Use the midpoints
$y=(Q+1/2)\varepsilon$. Discard those with
$\|vy\|\le H\varepsilon$ for some $1\le v\le H$.
The rational spacing argument above gives $O(H^{2d})$ discards
also for these marks, a relative $O(H^{-\lambda d})$.
Their contribution to the expectation is the same fraction
because every $(u,v,Q)$ contributes with probability
$v\varepsilon$.

For the surviving set $Y$, write the corresponding count as
$\sum_{u\le H} f(ux)$ up to null endpoints, with
$$
 f(t)=\sum_{y\in Y}\sum_{v=1}^H
                \mathbf1_{\|t-vy\|<v\varepsilon/2}.
$$
For each $y$ the intervals are disjoint by its survival,
so $0\le f\le|Y|$ and $\mu=\int f=|Y|\varepsilon H(H+1)/2$.
Truncate the Fourier series of $f-\mu$ at frequency $H^9$.
The tail has squared norm $O((H|Y|)^2/H^9)$ by the interval
coefficient bound. After summing the dilates its squared norm
is $O(H^{-5}|Y|^2)$ by the triangle inequality.
For the truncated sum, a frequency $m=uk\ne0$ has at most
$\tau(|m|)=H^{o(1)}$ representations since $|m|\le H^{10}$.
Here $\tau$ is the divisor count, with $\tau(m)\ll_\nu m^\nu$
for each $\nu>0$ by bounding each prime factor $a+1\le p^{a\nu}$
except at finitely many primes, where a constant suffices.
Cauchy–Schwarz per frequency and Parseval bound this part of
the variance by $H^{1+o(1)}\int f^2\le H^{1+o(1)}|Y|\mu$.
Dividing by $(H\mu)^2$ gives $O(H^{-\lambda+o(1)})$ in total.

By Markov and Chebyshev the discarded count and remaining
fluctuation are each $o(H\mu)$ almost surely on a mesh of
$O(\log H)$ integer heights per dyadic band with relative gaps
$O(1/\log H)$, for all indicated $n$. Indeed the probabilities
for relative errors above $1/\log H$ are summable over these
heights and the $O(\log H)$ choices of $n$ per band.
Use $\lambda/2$ on the mesh and interpolate monotonically in
height at fixed $n$ to get (5). Intersecting over rational
$\lambda$ suffices for all $\lambda$.

At $n=\lceil c_*\log_{10}T\rceil$, (5) gives
$N_x(T,n)/T=\frac12 5^{-(n-c_*\log_{10}T)}+o(1)$.
The exponent offset approaches both $0$ and $1$ along
subsequences because $c_*\log_{10}T$ increases unboundedly
with vanishing increments on integer $T$. Almost every $x$
has exponent two by Dirichlet and Borel–Cantelli, and almost
every $x$ has no exact image since $K$ is null and there are
countably many affine maps. This proves sharpness.
