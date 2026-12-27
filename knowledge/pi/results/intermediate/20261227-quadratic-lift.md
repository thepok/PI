# A quadratic feature separator for two decimal digits

**Label** — `proof sketch`. This is a sufficient test for three recurrent
digits. The required upper bound on the actual orbit of π is open here.

For any finite sample of fractional parts $x$ with nonnegative weights
summing to one, write $M_j=\mathbb E\,e^{2\pi ijx}$ and
$$
 E=|M_1|^2+\tfrac12|M_2|^2.
$$
The following estimates are independent of sample length.

* If the first decimal digits all belong to **one pair** $\{a,b\}$,
  then $E\ge (9+\sqrt5)/38>0.29568$. The constant is optimal for
  arbitrary samples under this restriction.
* If the first **two** decimal digits of every sample point both belong to
  the same pair $\{a,b\}$, then $E>0.3418$.

In particular, take $x_n=\{10^n\pi\}$. If $E\le0.3418$ on windows with
arbitrarily late starts, at least three decimal digits of π recur. The
window lengths can be fixed or variable. Indeed, otherwise all digits
beyond a common cutoff belong to some pair, including the digit just
after each window. For a finite experiment with $L$ consecutive starts,
the two-digit test concerns the corresponding $L+1$ digits.

## The lifted linear functional

Assume $a<b$ and set $h=b-a$. Suppose the sample is contained in the
union of two closed intervals of equal length $w$, whose centers are
$c-h/20$ and $c+h/20$. In the one-digit case take
$$
 c=(a+b+1)/20,\qquad w=1/10.
$$
In the two-digit case the possible second digits range from $a$ to $b$,
so the two intervals may be taken as
$[d/10+a/100,d/10+(b+1)/100]$, $d=a,b$, giving
$$
 c=(11(a+b)+1)/200,\qquad w=(h+1)/100 .
$$
Let $t=\pi h/10$, $v=\pi w$, $p=\cos(t+v)$, $q=\cos(t-v)$.
Since $0\le t-v\le t+v\le\pi$, the coordinate $z=\cos(2\pi(x-c))$
lies in $[p,q]$. The curved constraint $(z-p)(z-q)\le0$ becomes
linear after lifting to $(z,2z^2-1)$:
$$
 2(p+q)z-(2z^2-1)\ \ge\ 1+2pq.
$$
Take expectations. With $X=\Re(e^{-2\pi ic}M_1)$ and
$Y=\Re(e^{-4\pi ic}M_2)$ the result is
$2(p+q)X-Y\ge1+2pq$. By Cauchy–Schwarz in the coordinates
$(X,Y/\sqrt2)$,
$$
 E\ \ge\ \frac{(1+2pq)^2}{4(p+q)^2+2}
 =D(C,u):=\frac{(C+2u)^2}{2+8(1+C)u},
 \qquad C=\cos(2v),\quad u=\cos^2t.
$$
Here $1+2pq=C+2u>0$ in both cases. This explicitly constructs a separating
hyperplane in the four real coordinates of the two complex harmonics.
No fitting or training data is needed.

## Checking the constants

For one digit $C=(1+\sqrt5)/4$. The possible $u$, in increasing order,
are $0,(3-\sqrt5)/8,(5-\sqrt5)/8,(3+\sqrt5)/8,(5+\sqrt5)/8$.
The first three give $(3+\sqrt5)/16$, $(9+\sqrt5)/38$ and $9/28$.
For larger $u$ the expression increases, since the derivative has the
sign of $1+(1+C)(2u-C)$. This proves the first bound.

For sharpness take $h=4$, so $p=0$, $q=\cos(3\pi/10)$. Put total mass
$1/(1+2q^2)$ at the two inner endpoints of the intervals and the remaining
mass at the two outer endpoints, splitting each mass equally by reflection.
Then $X=q/(1+2q^2)$, $Y=-1/(1+2q^2)$ with zero centered imaginary parts.
This realizes equality on the closed intervals. Approximating endpoints
from inside and weights by rationals gives the same infimum for finite,
equally weighted samples with the usual half-open decimal convention.
This is not a claim of sharpness for a dynamical orbit.

For two digits $D(C,u)$ increases with $C$ for $0\le u\le1$, $C>0$.
Indeed its derivative has the sign of $4+16u(1-u)+8Cu$. By reflection
$h\mapsto10-h$ the value of $u$ is unchanged, so checking $h=5,\ldots,9$
suffices, since the larger gap gives the smaller $C$. Here are rational
enclosures. Each last entry is a strict lower bound obtained by inserting
$C_0$ in both places, $u_-$ in the numerator and $u_+$ in the denominator.

| $h$ | $u_-$ | $u_+$ | $C_0$ | Lower bound |
|---|---:|---:|---:|---:|
| 5 | 0 | 0 | .929776 | .4322 |
| 6 | .095491 | .095492 | .904826 | .3475 |
| 7 | .345491 | .345492 | .876306 | .3418 |
| 8 | .654508 | .654509 | .844326 | .3977 |
| 9 | .904508 | .904509 | .809015 | .4542 |

To reproduce these bounds use $2.236067<\sqrt5<2.236068$ and
$y=2(3.1416)(h+1)/100$. Then
$C\ge\cos y\ge1-y^2/2+y^4/24-y^6/720>C_0$.
The bound $\pi<3.1416$ follows, for instance, from Machin's formula
using five terms of the alternating series for $\arctan(1/5)$ and
two terms for $\arctan(1/239)$.

## Finite escape counts

Let $m=\sqrt{0.3418}$. For any fixed pair, let $\eta$ be the weight
of sample points whose first **or** second digit is outside the pair.
Divide the separating functional by $\sqrt{4(p+q)^2+2}$. Its value is
at least $m$ on the retained points and at least $-\sqrt{3/2}$ everywhere
by Cauchy–Schwarz, since each point's full feature vector has squared
norm $3/2$. Consequently
$$
 \eta\ \ge\ \max\left(0,\frac{m-\sqrt E}{m+\sqrt{3/2}}\right).
$$
For $L$ successive equally weighted starts at least $\eta L/2$
of the $L+1$ digits lie outside the chosen pair, since each such digit
can affect at most two starts. The analogous one-digit bound uses
$m=\sqrt{(9+\sqrt5)/38}$ and counts $\eta L$ digits directly.

The separator detects an energy deficit if one is proved. A lower
bound on the number of digit changes alone cannot give this deficit.
For example, the alternating decimal $0.1212\ldots$ changes at every
step and obeys the two-digit lower bound on every window.


## A testable input and its limits

**LIFT64** — `conjecture`. There are arbitrarily late starts $n$ at which
the 64 consecutive shifts of $\pi$ have $E\le0.3418$. This would imply
three recurrent decimal digits and therefore at least four recurrent
pairs. The converse is not claimed. A sufficient way to prove LIFT64 is
to bound the mean window energy below the threshold on an unbounded
sequence of long intervals going to infinity. That stronger premise can
be approached by **signed** correlations. For any $L$ one has exactly
$$
 E(n,L)=\frac{3}{2L}+\frac{2}{L^2}
 \sum_{j=1}^{L-1}\sum_{a=0}^{L-1-j}
 \left(\cos(2\pi t_{a,j})+\tfrac12\cos(4\pi t_{a,j})\right),
 \quad t_{a,j}=(10^j-1)10^{n+a}\pi.
$$
This follows by expanding the two squares. It displays the specific
arithmetic input still missing. A deficit from the maximal value $3/2$
is too weak. The [independent 11/12 block example](20261227-pi-growing-rank.md)
passes the late rank and [affine span](20261227-pi-affine.md) tests while
violating LIFT64 at every start. Conversely, an individual small energy
does not prescribe a word. The periodic orbit of $0.\overline{037}=1/27$
has vanishing first and second means on a complete period (its three
shifts differ by thirds), hence $E(0,64)=1.5/64^2$, yet omits 9.

### Finite calibration

Label — `experiment`. Run `python workflows/experiments/pi_lift_audit.py`
from the repository root with NumPy installed. For each shift use
the first four fractional digits and a rational trigonometric table.
The table is rounded to units of $10^{-5}$. The script checks the
cosine Taylor error and the $\pi$ enclosure by exact comparisons.
Each real or imaginary component differs by less than .00128,
including arbitrary unseen digits. The resulting bound on the absolute
energy error is .006. For the tracked 4,700,000-digit input the following
are upper bounds for **every** sliding window with four digits available
at its last start. The offset is the zero-based maximum of the
approximation, which need not maximize the exact energy.

| Length | Windows | Offset | Upper bound |
|---:|---:|---:|---:|
| 32 | 4,699,966 | 118,913 | .456936 |
| 64 | 4,699,934 | 3,396,802 | .207247 |
| 128 | 4,699,870 | 1,235,060 | .122497 |
| 256 | 4,699,742 | 3,291,083 | .060062 |

At length 32 the approximate maximum exceeds .45 even before adding
the error allowance. At length 64 the upper bound is below .3418.
No finite sample can verify or disprove the arbitrarily-late
quantifier. An eventual periodic tail appended after this data can
reverse its behavior. In particular there is no conjecture here that
**all** 64-windows must pass.

## Which transfers from the new math papers survive?

Source snapshot — [openai/math, December 26 merge](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/history.md#december-25-2026).
This is a check of the cited interfaces, with no claim to have
verified the manuscripts.

* The interpolation behind [family 017](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/017.md)
  has a concrete descendant in Darling's marked-scale estimate. It is
  used for the two companion notes. The exponent alone gives no such
  control over specified digit classes.
* In [Polynomial window increments](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L9823-L9852)
  the input variables must be fresh ring variables. Moreover, the cost
  uses only **nonconstant** coefficients. Writing a target of length
  $l$ and value $a$ as $0\le 10^{n+l}\pi-(10^lj+a)<1$ for some integer
  $j$ illustrates both gaps. Changing $a$ or $j$ leaves that polynomial
  cost unchanged, even if the variable hypothesis could be met.
* The December 25 [positive Hermite interpolation theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex#L1793-L1855)
  permits sparse frequency nodes, but the **support** needs intervals
  of arbitrary length. A discrete decimal orbit cannot itself be this
  support. Using powers of ten as frequency nodes instead can construct
  a smooth interpolant from suitable smooth data. Evaluation at the
  point $\pi$ is an atomic measure, and its Fourier samples have modulus
  one, whereas transforms of the smooth integrable inputs tend to zero.
  This prevents a direct substitution on the infinite node sequence.
  A quantitative finite-node approximation preserving the energy bound
  would require a new estimate.
* [Periods, heights and regulators](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/build/main.tex#L127-L151)
  compares leading coefficients via period determinants. The stated
  comparison supplies no estimate here for the signed correlations
  above. This observation concerns that comparison only.
