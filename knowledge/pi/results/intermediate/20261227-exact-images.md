# Summability of exact affine hits for every irrational input

**Label** — `proof sketch`. The [affine incidence estimate](20261227-affine-diagonal.md)
uses an irrationality exponent input to control a shrinking
neighborhood of the binary decimal Cantor set
$$
 K=\left\{\sum_{j\ge1}e_j10^{-j}:e_j\in\{0,1\}\right\}.
$$
For **exact** membership the following estimate is uniform over
all irrationals, including $\pi$. Put
$$
 d=\log_{10}2,\qquad
 \beta=\frac{3d}{2(2-d)},\qquad
 \alpha=(7/2-\beta)d=0.97359851\ldots .
$$
For $H\ge2$ and every irrational $x$, the number of triples
$$
 1\le u,v\le H,\quad w\in\mathbb Z,\quad
 \gcd(u,v,w)=1,\quad y=(ux-w)/v\in K
$$
is $O(H^\alpha)$. In particular the sum of
$1/\max(u,v)$ over all such triples converges, with tail beyond
$H$ of order $O(H^{\alpha-1})$ by dyadic summation.

The key is to view two tails of every exact image simultaneously.
The proof gives no bound on how far one must shift to align them.
It therefore cannot be applied directly to a finite prefix test.
The sum can be positive, for example whenever $x$ itself lies in
$K$. Vanishing for $\pi$ remains open.

## Aligning two views

Write $v=h v_0$ where $h$ has only prime factors 2 and 5 and
$(v_0,10)=1$. Work with $h$ fixed and with $U\le u<2U$ and
$D\le v_0<2D$ in dyadic ranges. There are $O((1+\log H)^4)$
classes. Index the finite family in one class by $i$. We may
assume it is nonempty. For sufficiently late $n$ put
$P_n=\{10^n x/h\}$ and $y_i(n)=\{10^n y_i\}\in K$. Then
$$
           y_i(n)=(u_i P_n-z_i(n))/v_{0,i}
$$
with $z_i(n)$ a bounded integer, since $h\mid10^n$.
Two distinct starts have the same entire vector of integers $z_i$.
No $y_i$ is rational. Advance both starts together until the first
place where the leading digits of some pair of corresponding
tails differ. The formulas still hold with the same integers on
the two sides. Indeed before that place each step multiplies both
$P$ values by ten **without reduction** and updates $z_i$ by
$z_i\gets10z_i+v_{0,i}e_i$ for the common leading digit $e_i$.

Call the final parameters $P,P'$, the integers $z_i$, and set
$$
 \lambda=U/D,\qquad t_i=u_i/(\lambda v_{0,i}),\qquad
 s_i=(u_iP-z_i)/v_{0,i},\qquad \kappa=\lambda(P'-P).
$$
Then $1/2\le t_i\le2$ and $(s_i,s_i+\kappa t_i)\in K^2$.
Distinct first digits give a difference at least $4/45$ for one
pair, so $|\kappa|\asymp1$. One may subtract a common integer
from $P,P'$ and adjust the $z_i$ accordingly.

Each point $(t_i,s_i)$ comes from $O(h^d)$ triples. Indeed
coincidence forces equal slopes and equal first aligned tails.
The original values then differ by a terminating rational with
denominator dividing $\operatorname{lcm}(v_i,v_j)$, hence dividing
$h$. They are distinct for distinct primitive triples by irrationality.
Packing $1/h$-separated points in $K$ proves the assertion.

## Lines in the decimal product set

Put $S=\{(t,s):(s,s+\kappa t)\in K^2\}$. In any square of side
$R$, at most $O((R/r)^{2d})$ grid squares of side $0<r\le R$
meet $S$ there. On any line in that square an $r$-separated
subset of $S$ has size $O((R/r)^d)$. Indeed $K$ itself has local
exponent $d$ by subdividing decimal intervals with two choices
per step. Use both coordinates, or only the coordinate with
greater variation on the line. The distortion of the linear map
and its inverse is bounded.

Here is the additional estimate we need. In a square of side $R$
take lines with directions separated modulo $\pi$ by $\gg1/F$,
$F\ge1$. On each line select $\delta R$-separated points of $S$,
where $0<\delta\le1/F$. The total number of incidences satisfies
$$
                         M\ll F^{1-d}\delta^{-d}.            \tag{1}
$$
First take maximal $R/F$-separated subsets on the individual
lines. Each selected representative accounts for at most
$O((F\delta)^{-d})$ original points by the line bound. It suffices
to prove that there are $O(F)$ representatives in total.

Pass to the coordinates in $K^2$, keeping angular separation up to
a constant. For $R<1$ split into boundedly many classes by the
common initial digits of each coordinate through level
$\lfloor\log_{10}(1/R)\rfloor$. Removing those digits in each
class is a translation and uniform dilation. We are reduced to
points of $K^2$ separated on each line by $\gg1/F$.

Swap coordinates in one of two groups so that the slope $s$ has
$|s|\le1$. Put $n=\lceil\log_{10}(C F)\rceil$ for a sufficiently
large constant $C$. Distinct representatives on a line have distinct
length-$n$ first-coordinate prefixes. Slopes with $|s|\le10^{-n}$
cost $O(2^n)$ points since there are $O(1)$ such lines. Group the
rest by an integer $0\le j\le n$ so that
$1/\sqrt{10}\le10^j|s|\le\sqrt{10}$. On one line the second
coordinates have diameter at most $\sqrt{10}\,10^{-j}/9$, so share
their first $j$ digits. Drop these digits, independently on each
line. Within the group slopes remain $\gg1/F$ apart.

For two points on a normalized line the first digit where they
differ is the same in both coordinates. Indeed a first difference
at position $i$ gives absolute difference between $(8/9)10^{-i}$
and $(10/9)10^{-i}$. Unequal positions force a ratio outside the
normalized range.

If a line has $m\ge2$ representatives, follow a larger child at
each split of their first-coordinate binary prefix tree. The
discarded counts sum to $m-1$, so at some split each child has at
least $(m-1)/n$ points. Keep this node and remove the common
prefix in both coordinates through the level just before the
split. This preserves the slope and the distinctness of length-$n$
first-coordinate prefixes. We obtain at least $(m-1)^2/n^2$
cross-child pairs with first-coordinate distance at least $8/90$.

Encode each such ordered pair by the two lists of signed digit
differences through length $n$, oriented from the left child to
the right. Each code pins the slope to within $O(10^{-n})$,
so is used on at most $O(1)$ lines of this group. On one line it
allows at most $2^Z$ pairs, where $Z$ is the number of positions
with both differences zero. In fact, given the preceding digits
of the first endpoint, either nonzero difference fixes its next
digit in that coordinate, and hence in the other coordinate by
the common first-difference property. Two zero differences allow
at most two choices. The second endpoint's prefixes follow from
the code. The prefixes identify the representatives uniquely.

There are at most $9^n$ codes and their total weight $2^Z$ summed
over codes is $10^n$. Thus in this group there are $O(9^n)$ lines
with $m\ge2$, and the sum of $(m-1)^2$ over them is $O(n^2 10^n)$.
By Cauchy–Schwarz the total number of their representatives over
all groups is $O(n^2\sqrt{90^n})=O(F)$, since $\sqrt{90}<10$.
The lines with one representative cost $O(F)$ by separation.
This proves (1).

## Lines forced by the integer determinant

Use squares of side $\rho=c_0/(D\sqrt U)$ for a sufficiently
small absolute $c_0>0$. Each contains collinear points. Indeed
the determinant of three rows $(u_i,v_{0,i},z_i)$ has absolute
value equal to $\lambda\prod_i v_{0,i}$ times the absolute
determinant of rows $(t_i,1,s_i)$. This is $O(UD^2\rho^2)<1$,
so the integer vanishes. Squares with at least two distinct
points therefore give lines
$$
   a u+b v_0+c z=0,\qquad A t+b-cs=0,\qquad A=\lambda(a+cP)
$$
with primitive integer normal $(a,b,c)$. Put $B=\max(|A|,|c|)$.
We have $B\ge1/2$, since for $c=0$ the nonzero integer $b$
equals $-At$. The cross product of the integer rows of two
distinct points on the line is a nonzero integer multiple of the
normal. Dividing by the product of their $v_0$ values gives
separation $\gg B/(UD)$ in $(t,s)$ coordinates. In detail the
two differences are proportional to $(c,A)$ with absolute factor
at least $1/(\lambda v_{0,1}v_{0,2})$.

Set
$$
                  B_0=H^\beta\sqrt{U/H}.
$$
By the local coverings, singletons and squares giving $B>B_0$
contribute, including multiplicity,
$$
  \ll h^d(D\sqrt U)^{2d}\left(1+(\sqrt U/B_0)^d\right)
                    \ll H^{(7/2-\beta)d},                  \tag{2}
$$
using $hD\le H$, $U\le H$. If $B_0<1/2$ this already suffices.

## Small normals

Group $B\le B_0$ into dyadic ranges $B\asymp M_0$ with
$1/2\le M_0\le B_0$. Cover $S$ in the bounded region of interest
by $O(M_0^{2d})$ squares of side $1/M_0$. For fixed $a,c$ only
$O(1)$ integer intercepts $b$ can occur per square by the size of
$A,c$. In units of the square side the separation along a line is at least
$$
          \delta=c_1 M_0^2/(UD)
$$
for some small absolute $c_1>0$.

For $c=0$ there are $O(M_0/\lambda)$ nonzero choices of $a$.
Using the line covering bound and restoring multiplicities and
squares gives
$$
 \ll (hUD)^d M_0/\lambda
 \ll H^{2d+\beta}(U/H)^{d-1/2}
 \ll H^{2d+(2-2d)\beta}=H^\alpha .
$$
Here $U/H\ge H^{-2\beta}/4$ since $B_0\ge1/2$.

For $c\ne0$, group $g=\gcd(|a|,|c|)\asymp G$ dyadically, so
$1\le G\ll M_0$. There are $O(G)$ possible lines per direction in
a square because the reduced integer pair is unique up to sign.
Distinct directions have angular separation $\gg1/F$, where
$$
              F=\max(1,M_0^2/(\lambda G^2)).
$$
Indeed the normal determinant in the plane has magnitude
$\lambda |ac'-a'c|\ge\lambda gg'$ for different directions.
Apply (1) with $R=1/M_0$ in $O(G)$ groups, one line per direction
in each. We have $\delta\le c_1 H^{2\beta-1}/D$ and
$F\le1+H^{2\beta-1}D$. Thus $\delta F\le1$ for small $c_1$.
Including squares and multiplicity gives at most
$$
 O\!\left((hUD)^d G F^{1-d}\right)
 \ll H^{2d}\left(H^\beta+H^{2\beta(1-d)}\right)
 \ll H^\alpha .
$$
Here $M_0^2/\lambda\le H^{2\beta-1}D\le H^{2\beta}$ and
$G^{2d-1}\le1$.

## Summing the ranges

One can sum without paying logarithmic losses. Bound (2) retains
the factor $h^{-d}(hD/H)^{2d}(U/H)^d$ relative to $H^\alpha$.
All three sums converge geometrically, using the powers of two
and five in $h$ separately. For $c=0$ sum $M_0$ up to $B_0$
and then $D\le H/h$ in $(hUD)^d B_0/\lambda$. Relative to
$H^{2d+\beta}$ this leaves $O(h^{-1}(U/H)^{d-1/2})$.
Sum from $U/H\ge H^{-2\beta}/4$ upward for the stated exponent.

For $c\ne0$, summing $G$ and $M_0$ geometrically gives
$$
       \ll (hUD)^d\big(B_0+(B_0^2/\lambda)^{1-d}\big).
$$
Indeed $G$ runs up to $O(M_0)$ and the two terms use powers one
and $2d-1<0$ of $G$. The first term after summing classes is at
most $O(H^{2d+\beta}(1+\log H)^4)=O(H^\alpha)$.
The second term divided by $H^\alpha$ is
$h^{d-1}(hD/H)(U/H)^d$, summable as in (2).
