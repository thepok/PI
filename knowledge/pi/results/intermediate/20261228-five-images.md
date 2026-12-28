# Five nearby images that force three recurrent digits

**Label** — `proof sketch`. Put $X_i=\{10^ix\}$ and $P=17\cdot10^L+1$
for any positive integer $L$. Let $Tz=\{10z\}$ and take $x$ irrational. Suppose arbitrarily late one finds five
starts whose images $\{PX_i\}$ lie on an arc of length
$0<\delta\le1/32768$, with the original $X_i$ at pairwise ordinary
distances greater than $(25/9)\delta$. Then at least three decimal
digits recur. Both $L$ and $\delta$ may vary. There are no restrictions
on the integer numerators of the four approximate signed lifts.
For $Q=3^A$, $A\ge2$, taking $10^L\equiv17^{-1}(Q-1)\bmod3Q$
gives $v_3(P)=A$ with $L\asymp Q$ if desired. The powers of ten run
through the full subgroup congruent to 1 modulo 9 by lifting the exponent.

## Exact exceptions and a quantitative bound

Suppose all late digits are from a two-element alphabet of gap $h$.
Let $B$ be the set of decimals with signed digits $-1,0,1$. For any
late difference $\Delta=X_i-X_j$ one has $\Delta=hY$ with $Y\in B$,
and $P\Delta\equiv h(Y+17U)\bmod1$ where $U$ is the signed tail of $Y$
after $L$ places. Allow $U$ to range independently in $B$. Define
$$
 H_x=\{Y\in B:\exists U\in B,\ h(Y+17U)=x\},\qquad
 E_h=\bigcup_{x\in\mathbb Z} hH_x .
$$
The following estimate has a sharp uniform constant. Individual
entries $C_h$ in the table are upper bounds only.
$$
 \operatorname{dist}(\Delta,E_h)\le C_h\|P\Delta\|_{\mathbb R/\mathbb Z}.
$$
Here $g_h$ is the least nonzero absolute value of $a+b-c$ in $E_h$
and $s_h$ is the largest cardinality of a set with differences in $E_h$.
The [exact rational check](../../../../workflows/experiments/pi_five_images.py) prints all positive
exceptions. The union over $h$ has 63 elements, including both signs
and zero. Before multiplication by $h$ there are 37.

| $h$ | $\# E_h$ | $C_h$ | $g_h$ | $s_h$ |
|---|---:|---:|---:|---:|
| 1 | 3 | $25/9$ | $1/9$ | 2 |
| 2 | 5 | $25/9$ | $1/45$ | 2 |
| 3 | 3 | $10/3$ | $1/3$ | 2 |
| 4 | 9 | $19/2$ | $1/225$ | 2 |
| 5 | 9 | $25/9$ | $1/18$ | 4 |
| 6 | 5 | $10/3$ | $1/15$ | 2 |
| 7 | 15 | $4955/468$ | $2/1287$ | 4 |
| 8 | 17 | $19/2$ | $1/1125$ | 2 |
| 9 | 7 | $455/4$ | $1/11$ | 3 |

Use the graph on integers $|x|\le2h$ with transitions
$z=10x-h(y+17u)$ for $y,u\in\{-1,0,1\}$. Infinite paths exactly
describe solutions at $x$ by summing the recurrence. After at most
three shifts $x/h$ has denominator dividing the largest divisor $h'$
of $h$ coprime to ten. On these states each vertex has at most one
predecessor since the nine labels $y+17u$ are distinct modulo ten.
Thus infinite paths in this part are cycles. The script follows paths
up to the first repeated vertex and sums the resulting periodic tail.

For the estimate start at an integer $x$ nearest $h(Y+17U)$, following
the true signed digits as long as each next state has nonempty $H_z$.
If this never fails the error is zero. At the first failure, reuse
$x,Y,U$ for the current state and remaining tails. If $H_x$ is
nonempty we bound $h\operatorname{dist}(Y,H_x)$ by
$C_h |h(Y+17U)-x|$. If $H_x$ is empty this is already the first
step, and we use the whole union of the $H_z$ as targets instead.
Any matching solution at the current state appends to the initial
path, and both errors scale back by the same power of ten.

For completeness the finite check starts with each failing digit pair.
After $k$ digits the two tails belong to a rectangle with center
$(p,q)/w$, half-width $1/(9w)$ and $w=10^k$. Subdivide if
$|h(p+17q)-wx|\le2h$. All branches stop by $k=4$. Otherwise the
denominator has constant strict sign throughout. Fix the allowed
target closest to $p/w$ and check the ratio at all four corners.
The absolute affine numerator divided by a positive affine denominator
is bounded by the maximum corner ratio.

The uniform constant $455/4$ cannot decrease. Take $h=9$, $x=16$,
$Y=41/450$, $U=223/2250$ (signed decimals starting $1,-1,1,1,\ldots$
and $1,0,-1,1,1,\ldots$). Prepend many copies of $(-1,1)$, the
self-loop at 16. The nearest projected exception is then $-1$, giving
ratio $9|Y+1/9|/|9(Y+17U)-16|=455/4$. For large $L$, any prescribed
finite prefixes of the two independent tails can be placed at 0 and
$L$ in a single signed row. Its positive and negative supports give two
binary rows, realizable arbitrarily accurately at late starts of one
irrational on digits 0 and 9.

## Packing

In the five-point test the separation factor can be reduced from
$455/4$ to **$25/9$**, keeping $0<\delta\le1/32768$.
Suppose the images are in the prescribed arc. For any positive pair
difference $\Delta=hY$ let $x$ be an integer with
$|h(Y+17U)-x|\le\delta$, so $|x|\le2h$. If
$\Delta\le(455/4)\delta$, then
$$
          |17hU-x|\le(459/4)\delta<13/2250 .
$$
This forces $x=0$ or $(h,|x|)=(9,17)$. Indeed by symmetry it suffices
to exclude the other positive integers. With signed three-digit
prefix $p$ we have $|U-p/1000|\le1/9000$. The minimum lower bound
for $9000|17hU-x|$ over the excluded cases is 52 by direct enumeration
in the script.



Put $V=U-x/(17h)$. This is either $U$ or $U\pm1/9$. In the latter
case its digits all have one sign or are zero, with magnitudes at
most two. If the first nonzero digits of $Y,V$ are at $j,m$,
respectively, then
$$
 8/9\le 10^j|Y|\le10/9,\qquad 8/9\le10^m|V|\le20/9.
$$
Thus $17|V/Y|\ge34/25$ for $m\le j+1$, and $17|V/Y|\le17/40$
for $m\ge j+2$ or $V=0$. Consequently
$$
          \delta\ge h|Y+17V|\ge(9/25)\Delta .
$$
With pairwise separation greater than $(25/9)\delta$ the small
difference case is therefore impossible. All positive differences
exceed $(455/4)\delta$ and have positive nearest exceptions.
On each triple these exceptions add exactly since
$3C_h\delta<g_h$ by the table. Anchoring at the least phase gives
five distinct points with all differences in $E_h$, contradicting
$s_h\le4$. To compute $s_h$ one only tests subsets of positive
exceptions after translating the least point to zero.

**Sharpness of the separation factor.** Take $h=7$ and independent
binary decimal tails $Z,W$ for the original and shifted positions.
The following pairs of repeating six-digit blocks give
$7(Z+17W)\equiv1/11\bmod1$ in all four rows.
$$
\begin{array}{c|c}
 Z&W\\ \hline
 000111&110001\\
 010101&101010\\
 011100&000111\\
 110001&011100
\end{array}
$$
Fix a sufficiently large $r\equiv4\bmod6$. In the last three rows
change digit $r+1$ of $Z$ from zero to one. In the first row retain
the digits of $Z$ through position $r-1$ and of $W$ through position
$r$. Make two copies, giving their remaining contributions to
$(Z,W)$ in units of $10^{-r}$ the respective values
$(10/9,1/90)$ and $(0,1/10)$. These use only binary digits.
In the same units the old remainder in $Z+17W$ was
$10T^{r-1}Z+17T^rW=100/77$. The new remainders are $13/10$ and
$17/10$, giving changes of $1/770$ and $309/770$. These bracket
the change $1/10$ in the other three rows.

The five images thus fit in an arc of length
$7(2/5)10^{-r}$. The minimum original separation in $7Z$ is
$7(10/9)10^{-r}$ between the two copies, since the four initial
$Z$ values are distinct. Their ratio is $25/9$.
For any smaller proposed factor choose $\delta$ slightly larger
than the arc length, preserving strict separation and the upper
limit on $\delta$. For large $L$, prescribed long prefixes of each
$Z,W$ can be placed at offsets zero and $L$ in a single binary
row. The image depends modulo one only on the two tails through
$7(Z+17W)$. Thus the strict conditions persist with sufficiently
long prefixes, realizable arbitrarily late in one irrational
decimal on digits 0 and 7 containing every legal word infinitely often.

Four starts cannot replace five in general. For $h=5$ take binary
phases $0,1/90,1/10,1/9$, and use the same four phases after $L$
places. The independent targets give integer images since $5(1+17)=90$.
Arbitrarily long agreeing prefixes are realizable as above. The same
obstruction works for any $a10^L+b$ with $a+b$ divisible by 18.

**Label** — `experiment`. With the tracked fractional digits of $\pi$,
use $N=2^k$, $A=3+\lfloor(k-13)/2\rfloor$ and the least positive
solution $L$ of the displayed congruence. Scan $[N,2N)$ in order,
grouping by $\lfloor32768\{PX_i\}\rfloor$. Retain each phase more
than $1/256$ away from every previously retained phase in that bin.
The first bin to reach five at $k=14,\ldots,21$ was respectively
$21081,11218,10579,8683,31755,12795,3262,7774$. At $k=13$ none reached five.
For example $k=19$ gives $L=110$ and offsets
$334,415,2757,6217,7144$. The script uses 24-place enclosures at offsets zero and $L$
for both bin membership and separation. Run it from the repository
root with Python 3.10 or later.
Every two-digit control fails. The missing input for $\pi$ is
simultaneous separation of five original phases inside one such bin.
