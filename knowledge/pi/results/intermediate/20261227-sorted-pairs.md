# Sorted digit pairs and two Fourier terms

**Label** — `proof sketch`. The arithmetic input for $\pi$ is
[Anderson, Theorem 4, via the common multiplier argument](20261227-common-multiplier.md).
We give a rank bound for mixtures of the larger and smaller digits
and a signed estimate that would force a fourth recurrent pair.
The sign for $\pi$ is open. The
[absolute jump result](20261227-absolute-jumps.md) controls ranks
at many moving lags. The missing comparison here is at a fixed lag.

For zero-based fractional decimal digits $d_n$ and lag $r\ge1$ put
$$
 H_n=\max(d_n,d_{n+r}),\quad L_n=\min(d_n,d_{n+r}),\quad
 S_n=H_n+L_n,\quad T_n=H_n-L_n .
$$
For any such stream $a$ let
$a[n]=\sum_{j\ge0}a_{n+j}10^{-j-1}$. In particular
$S[n]=x_n+x_{n+r}$ with $x_n=\{10^n x\}$ for the real $x$ under
study. Write $w(t)=1-\cos(2\pi t)$, $q=10^{3r}-1$ and
$$
 W=\sum_{n\in I}w(q S[n]),\qquad
 F_n=w(q S[n])-w(q T[n])
 =2\sin(2\pi qH[n])\sin(2\pi qL[n]).
$$
All pairs are counted by starts in the integer interval $I$.

## How many fourth pairs does a signed sum certify?

For any fixed set of three ordered digit pairs, let $e$ count
the starts in $I$ whose lag-$r$ pair is outside that set. Then
$$
 \sum_{n\in I}|F_n|\le 4\pi(16e+15r+1/9). \tag{1}
$$
In particular if $f_4$ denotes the fourth-largest pair count then
one can take $e\le97f_4$ by keeping the three most frequent pairs.

To prove (1), view the three allowed pairs as directed edges.
We claim that for some $C\in\{H,L\}$ at most $16e+15r$ starts in
$I$ have $C_n\ne C_{n+3r}$.

* If a strongly connected component has a vertex with two outgoing
  edges inside that component, it uses at least one edge more than
  its number of vertices. Thus it consists of both crossings on two
  digits and one loop, using all three edges. Either $H$ or $L$
  is the loop digit on every allowed edge. Only $2e+3r$ starts
  can fail the claim's equality.
* Otherwise every component containing a cycle is a simple cycle of
  length at most three. Follow the $r$ residue classes through $I$.
  Cutting at the $e$ exceptional starts gives at most $e+r$ runs
  of allowed edges. Each run uses at most three edges between
  components, since once it leaves a component it cannot return.
  Mark these edges and all exceptional starts. Unless one of
  $n,n+r,n+2r,n+3r$ is marked or outside $I$, these four edges lie
  on the same simple cycle. Both sorted digits agree at the first
  and last starts. A two-cycle has the same sorted pair on both
  edges, which is why the shift $3r$ suffices. The count of possible
  failures is at most $4(e+3(e+r))+3r$.

Modulo one, $q C[n]\equiv C[n+3r]-C[n]$. Thus
$|F_n|\le4\pi\sum_{j\ge0}|C_{n+j+3r}-C_{n+j}|10^{-j-1}$.
Each failure within $I$ contributes at most one to the sum after
removing the factor $4\pi$, since the digit difference is at most
nine. The tails beyond $I$ add at most $\sum_{j\ge1}10^{-j}=1/9$.
This proves (1).

## A signed test for $\pi$

Take $I=[\lceil N^{3/4}\rceil,N)$ and
$G(N)=(\log N)^{3/2}/\log\log N$. For $\pi$ and every positive integer
$r\le\sqrt N$, the arithmetic input gives $W\gg G(N)$ uniformly.
Indeed $qS[n]\equiv q(1+10^r)x_n$ modulo one, with
$q(1+10^r)<10^{4r+1}\le10^{8\sqrt N}$. Use the multiplier conclusion
on the packed intervals for $X=\sqrt N$ in the linked note, giving
one start per interval with distance from an integer at least $1/11$.

**SORT** — `conjecture`. For every fixed $r\ge1$ and all
sufficiently large $N$ the signed sum satisfies
$$
                  \sum_{n\in I}F_n>W/50 . \tag{2}
$$
By (1) this would give $f_4\gg G(N)$ at the given lag, in particular
four recurrent adjacent pairs for $r=1$. An unbounded subsequence
at one fixed lag already suffices for recurrence there. The proved
bound concerns $W$ alone. The unknown comparison is with the
absolute-difference stream $T$.

## Model and controls

For independent uniform decimal digits, (2) holds almost surely
eventually at each fixed $r$. The mean of $w(q S[n])$ is one by
uniformity of $x_n$. Write $\mathrm e(t)=\exp(2\pi i t)$,
$Z_n=T_n/10+T_{n+1}/100$ and $\phi=\mathbb E\,\mathrm e(Z_n)$.
The digits used by $Z_n$ and $Z_{n+3r}$ are disjoint, even for
$r=1$. Hence $\mathbb E\cos(2\pi(Z_{n+3r}-Z_n))=|\phi|^2$.

The probabilities for $T_n=j$ are $1/10$ for $j=0$ and
$2(10-j)/100$ for $1\le j\le9$. They give
$$
 |\mathbb E\,\mathrm e(T_n/10)|=\cot(\pi/10)/10>0.3,\quad
 \mathbb ET_n=3.3,\quad \mathrm{Var}(T_n)=5.61,\quad
 \mathbb E|T_n-3|=1.94.
$$
For $r=1$, conditioning on the shared digit $a=d_{n+1}$ makes
$T_n,T_{n+1}$ independent. The conditional means of $T_{n+1}$
are $(a(a+1)+(9-a)(10-a))/20$, with average absolute deviation
from $3.3$ equal to $0.64$. For $r>1$ the jumps are independent.
Expanding $\mathrm e((T_{n+1}-3.3)/100)$ through its linear term,
with remainder bounded by half the squared angle, gives
$$
 |\phi|\ge0.3-(2\pi/100)0.64-(2\pi/100)^2\,5.61/2>0.24 .
$$
The discarded tail $T[n]-Z_n$ differs from $1/300$ in expected
absolute value by at most $1.94/900$. Thus
$$
 \mathbb E F_n\ge 0.24^2-4\pi\cdot1.94/900>1/50 .
$$
Averages approach their means by truncating at any fixed number
of terms, applying the strong law on disjoint strides and letting
the uniform tail error tend to zero. Discarding $o(N)$ initial
terms and intersecting over countably many fixed lags preserve the
conclusion.

For $r=1$ the periodic cycles $0011$ and $0099$ have the same pair
graph up to relabeling but opposite signs in (2), as checked below.
The distinction persists for irrational examples. For either cycle
$v$, concatenate independent fair blocks $v^J0$ and $v^J1$ in the
first example, or $v^J0$ and $v^J9$ in the second, for a sufficiently
large fixed $J$. Each whole block has $J$ times the periodic
sums up to bounded error by geometric convergence and the fixed
Lipschitz constants. Incomplete end blocks cost $O(J)$. Hence the
first example passes and the second fails (2) on every sufficiently
long interval, although all four binary pairs have positive lower
frequency in both. The aligned cylinders give a positive-dimensional
Ahlfors regular measure, so the [all-base approximation bounds](20261227-common-multiplier.md#an-all-base-control-with-no-exceptional-exponents)
also hold almost surely. By comparison, the
[lag-two sufficient test](20261227-lag-bounds.md#part-ii-a-nearly-sharp-lag-two-test-for-four-recurrent-pairs)
cannot pass on any interval of the first example. All phases
$x_n$ lie in $[0,1/9]$, so projecting at the midpoint bounds its
relative cancellation by $1-\cos(\pi/9)<0.061$.

Independent fair blocks $11,12$ give only three adjacent pairs.
The lower sorted channel is identically 1 and $F_n=0$ for $r=1$,
even though the same all-base approximation bounds apply.

## Rank for mixtures of the sorted digits

**Label** — `proof sketch`, under the same arithmetic input.
For a unit vector $u=(u_1,u_2)\in\mathbb C^2$ form the matrix with
rows indexed by $n\in I$ and columns $0\le j<k$,
$$
 X_u(n,j)=\Delta(u_1 H+u_2 L)_{n+j},\qquad
 \Delta a_n=a_{n+1}-a_n .
$$
Write $\sigma(u)$ for its least singular value. The common-multiplier
construction gives $B\gg G(N)$ disjoint $25U$ intervals of starts
in $I$, packing $\lfloor h/25\rfloor$ of them per unmarked band
rather than $\lfloor h/24\rfloor$. For $k,r\ge1$ and
$\ell=2k+r\le\sqrt N$, simultaneously for all unit $u,v$,
$$
 \sigma(u)+\sigma(v)\ \ge\
 \frac{\sqrt B\,2^{2-2k}|\det(u,v)|}
 {\sqrt{2k}\,(10\ell)^{\ell-1}} . \tag{3}
$$
In particular at most one projective direction can fail full rank.
It must be rational, since the rank minors in the slope are rational
polynomials, one nonzero, and every algebraic conjugate would give
another failure. Taking $v=\bar u$ in (3) also gives an explicit
bound for every nonreal slope, for example $H+iL$ after rescaling.

For the proof use minimizing unit column vectors for $X_u,X_v$ as
coefficients of polynomials $P,Q$ of degree less than $k$. With $E$
the forward shift, apply $P(E)Q(E)\Delta$ to the identity
$$
 \det(u,v)S=(v_2-v_1)(u_1H+u_2L)+(u_1-u_2)(v_1H+v_2L).
$$
On the union of the first $24U$ starts of each packed interval,
the right-hand side has Euclidean norm at most
$\sqrt{2k}(\sigma(u)+\sigma(v))$ by the triangle inequality and
the coefficient $\ell^1$ bounds for $P,Q$. Indeed each extra shift
is at most $k-1<U$, and for each shift the sampled indices are
distinct in $I$.

On the left the digit filter is
$C(z)=(z-1)(1+z^r)P(z)Q(z)$ of degree at most $\ell-1$.
Its coefficient norm is at least $2^{2-2k}$. To see this, for a
polynomial with leading coefficient $a$ and roots $\rho$ put
$M=|a|\prod_\rho\max(1,|\rho|)$. Its coefficient $\ell^2$ norm
is at most $2^{\deg} M$ by expansion, and at least $M$ by replacing
each factor $z-\rho$ with $1-\bar\rho z$ when $|\rho|<1$.
This preserves modulus on the unit circle and hence the coefficient
norm by Parseval, while the constant term now has modulus $M$.
Use multiplicativity and $M((z-1)(1+z^r))=1$.

On each of the $24U$ subintervals the length-$\ell$ digit windows
have full affine span by the common-multiplier proof, since
$\ell\le K/8$. Thus $\ell$ rows of digits give a nonsingular integer
matrix. Its largest singular value is at most $10\ell$ and its
absolute determinant at least one. Its least singular value is at
least $(10\ell)^{1-\ell}$. Applying this to $C$ and combining the
$B$ disjoint row sets proves (3). The three-pair example shows why
a single exception cannot be discarded.

## Rank at proportional window lengths

There is a separate bound using [Darling, Theorem B, via the
consecutive-row rank estimate](20261227-polynomial-features.md#two-arithmetic-inputs-from-one-separation-estimate).
Fix $C>0$. Use $3k+r$ consecutive starts from any $0\le i\le Ck$,
with $1\le r\le Ck$. As $k\to\infty$ the rank of $X_u$ is at
least $k-o(k)$ uniformly in these choices and all complex
projective directions $u$, with at most one exceptional direction
per matrix family. That exception, if present, must be rational.

Indeed let $\nu$ be the nullity of the square digit matrix
$(d_{i+j+s})_{0\le j,s<\ell}$ with $\ell=2k+r$.
The linked estimate gives $\nu=o(k)$ uniformly. Suppose two distinct
directions have positive nullities $h_1,h_2$. For any polynomials
$P,Q$ from the respective kernels the preceding determinant identity
puts $(z-1)(1+z^r)PQ$ in the digit kernel. On the first $\ell$ starts
all required extra shifts, at most $k-1$, fit in the original rows.
These products span a space of dimension at least $h_1+h_2-1$.
Choose bases with strictly increasing degrees in both kernels.
Taking the first basis against the first member of the second, then
the last member of the first against the remaining members of the
second, gives this many distinct degrees. Thus $h_1+h_2-1\le\nu$.

Consequently at most one direction has nullity greater than $\nu$.
The corresponding rank-minor conditions are rational polynomials
in the slope and cannot all vanish identically, so a unique
exception is rational. In particular $H+iL$ always has rank
$k-o(k)$ in this range.

## Finite calibration

**Label** — `experiment`. Run [pi_sorted_audit.py](../../../../workflows/experiments/pi_sorted_audit.py) from the repository root
with NumPy. The script checks the stored digit digest. It computes
$1-\sum_{n\in I}w(qT[n])/W$ on $I=[N^{3/4},N)$ for fourth powers
$N$. It uses the difference between streams starting at $n+3r$ and
$n$, reducing modulo one. Four terms leave an error at most $2/10^4$
in the phase for $S$ and $1/10^4$ for $T$. The degree-20 Taylor
polynomial of $w$ with $\pi$ rounded down to 14 decimal places
gives the lower grid values. Rounding down again in units of $10^{-8}$
and adding two units for the upper bound covers the Taylor remainder
and angle error, checked with rational Machin bounds. The table
gives outward enclosures over $r=1,2,3,7,28,100$.

| $N$ | Ratio at lag 1 | Enclosure over six lags |
|---:|---:|---:|
| 10,000 | [0.0974, 0.1010] | [0.0818, 0.1124] |
| 160,000 | [0.0925, 0.0961] | [0.0901, 0.0979] |
| 1,048,576 | [0.0913, 0.0949] | [0.0910, 0.0969] |
| 4,477,456 | [0.0922, 0.0959] | [0.0906, 0.0959] |

For the cycles $0011,0099,0001$, use the exact rational phases
and the same Taylor bounds. Their ratios are respectively in
$[0.159689,0.159690]$, $[-0.702086,-0.702085]$ and
$[-0.000001,0.000001]$. These finite calculations do not prove
(2) at arbitrarily late starts or a fourth recurrent pair of $\pi$.
