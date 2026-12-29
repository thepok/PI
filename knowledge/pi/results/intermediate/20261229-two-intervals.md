# Nine earlier sums or distant changes in the square

**Label** — proof sketch with an exact finite check. Work in decimal.
Suppose $\pi$ has just three recurrent pairs and no recurrent
rectangular lag. Use the two alternatives of
[fixed rectangles](20261229-fixed-rectangles.md), with one-based fractional
positions. Let $A$ consist of the isolated markers in the divergent-gap
case. In the gap-three case take the start of each exceptional gap 2
or **one past** the start of each exceptional gap 4. Ignore a fixed
prefix. Write $J(n)=|A\cap[1,n]|$.

If $\pi^2$ also has just three recurrent pairs and no recurrent
rectangle at any lag $\ge8000$, **every sufficiently late $n\in A$**
has an offset
$$
       1\le k\le\lceil\log_{10} J(n)\rceil+8400
$$
for which $n+k$ has **at least nine** representations by two
distinct members of $A$ strictly below $n$, ignoring order.
The [previous local test](20261229-marker-alphabets.md) gives four for
divergent marker gaps under just two recurrent digits in the square.
The nine here uses actual digits of $\pi$, and the square hypothesis
is quite different from [full word coverage](20261229-joint-power-control.md).

More precisely, at any sufficiently late $n\in A$ without the nine
representations, for **each** $p=1,2,3$ the digits $y_i$ of $\pi^2$
have $y_{n+j}\ne y_{n+j+p}$ at some $j$ in **each** of
$$
                   [1,186],\qquad [8191,8386].                  \tag{1}
$$
This needs no hypothesis on $\pi^2$. To get the preceding claim, if
the largest rectangular lag $R$ in the square is below 8000, apply
the classification there, setting $R=0$ if none. For the appropriate
$p$ the late $p$-changes form clusters separated by diverging gaps
of diameter at most $R+3$. Indeed for $p=1,2$ their positions are
markers or omissions, or those positions shifted back by $p$. For
$p=3$ each change is within one position of the start of a defective
gap, and the first and last such starts in a cluster differ by $3H$
with $R=3H-1$ for $H>0$. The two changes in (1) are at distance at
least 8005 and at most 8385, impossible eventually.

The local assertion (1) separates a sparse arithmetic control.
Take $x=3+\sum_{s\in S}10^{-s}$ with distinct positive differences
and $S\subset9000\mathbb N_{>0}$. Its square has digits 6 from linear
terms and 1 or 2 from pair sums, with no carry since the sums are
unique up to order. All these positions are multiples of 9000, so
both tests fail at every $n\in S$ and the earlier-sum count is at most
one. As in [the Sidon control](20261229-sidon-square.md), dilating a
distinct-differences branch by 9000 and using the prescribed-support
assertion preserves the option of the sparse integer Subspace Theorem
property under its cited input.

## Expanding at the defect

Write
$$
       K\pi=u+c\sum_{n\in A}10^{-n},\qquad
       (K,c,d)=(1,h,9)\quad\text{or}\quad (999,9h,1),
$$
where $1\le |h|\le9$ and $d10^L u$ is integral for some fixed $L$.
In the second case the triple sums of the marker bits minus one
have a single common nonzero sign on $A$ and vanish elsewhere
after a prefix. Multiplication by $9$ gives the formula since
$9(1+10+100)=999$. The successive gaps in $A$ diverge in both cases.

For $n\in A$ let $r_j$ count the earlier distinct-summand pairs
at $n+j$, and let $e_j$ count the earlier diagonal pair, if any.
The [marker expansion](20261229-sidon-square.md) gives
$$
  10^n(K\pi)^2\equiv\theta_n+2cK\pi+
       c^2\sum_{j\ge1}(2r_j+e_j)10^{-j}+o(1)\pmod1,
       \qquad d^2\theta_n\in\mathbb Z.
$$
Indeed earlier linear terms have denominator dividing $d$ by the
preceding gap, and later markers contribute $o(1)$ by the next gap.
For $B=10^p-1$ put $v_j=y_{n+j+p}-y_{n+j}$. The left side is
$K^2/B$ times an integer plus $K^2/B\sum_{j\ge1}v_j10^{-j}$.
Consequently, with $t=K h/c$ equal to $1$ or $111$,
$$
 \sum_{j\ge1}r_j10^{-j}
 =-t\pi/h+m/D +\frac{K^2}{2c^2 B}\sum_{j\ge1}v_j10^{-j}
                  -\frac12\sum_{j\ge1}e_j10^{-j}+o(1).          \tag{2}
$$
Here $m$ is integral and $D$ may be any multiple of
$2c^2\operatorname{lcm}(d^2,B/\gcd(B,K^2))$. For $p=1,3$ use
$D=2h^2\cdot2997$ if $t=1$, and $D=2h^2\cdot81$ if $t=111$.
For $p=2$ use $D=2h^2\cdot891$ in both cases.

## Two tests for the same rational phase

Take $(a,l)=(0,180)$ or $(8190,190)$. For every listed $h,t,D$
and $m\bmod D$ there are two indices $i\in[a,a+l)$ differing by
at least three such that
$$
     \left\{10^{i-a}(-10^a t\pi/h+m/D)\right\}
                     \in[0.91,0.99).                            \tag{3}
$$
Suppose $v_j=0$ throughout $[a+1,a+l+6]$. After multiplying (2) by
$10^a$, absorb all earlier rational corrections through $a$ into
the numerator $m$ in (3). There is at most one diagonal in the
test interval for large $n$, since two would give bounded separation
near $n/2$. Choose one of the two indices avoiding a diagonal at
$i$ or $i+1$. Diagonals through $i-1$ now give integers after
the further scaling by $10^{i-a}$. The remaining diagonal sum
costs at most $\tfrac12\sum_{s\ge2}10^{-s}=1/180$.
The $v_j$ tail costs less than $0.001$, since
$K^2/(2c^2 B)<700$ and $|v_j|\le9$. Thus the fractional part of
the left of (2) multiplied by $10^i$ lies strictly above $0.903$
and below $0.997$ for sufficiently large $n$. But if all the
tested counts are at most eight, it is at most
$$
  8/9 + J(n)10^{i-\lceil\log_{10}J(n)\rceil-8400}/9 <0.89,
$$
using $r_j\le J(n)$ everywhere. This proves (1).

## Exact check

Run `python workflows/experiments/pi_two_intervals.py` with NumPy from the repository root, using the existing
Machin enclosure $|P-\mathrm{SCALE}\,\pi|\le\mathrm{ERROR}$.
Each active residue is kept until its second robust digit at least
three positions after the first. Initializing $m$ freely at $a$
allows all the rational corrections above. All NumPy array entries and
intermediates fit in signed 64 bits. Machin arithmetic uses larger
Python integers. The largest numbers of steps
needed for $p=1,3$ are 174 and 176 in the two intervals, and for
$p=2$ they are 179 and 187.

## Independent result on fixed linear combinations of powers

Call a stream sparse here if exactly three pairs recur and only
finitely many lags have a recurrent rectangle, in a fixed base $b$.
For fixed $r$ take all nonzero $m\in\mathbb Z^r$ for which
$$
       y_m=m_1\pi+\cdots+m_r\pi^r+q_m
$$
is sparse with **any** rational translate $q_m$ chosen separately.
If the set is nonempty write $d$ for its rational rank. Put
$\alpha=\log_b((1+\sqrt5)/2)$. In any axis-parallel box of side $H\ge2$
the number of such vectors is $O(H^{d\alpha})$. If the last rectangular
lag is bounded by a fixed $R$ (zero allowed) it is $O_R((1+\log H)^d)$
in any such box, and $O_R((1+\log H)^{d-1})$ there for primitive
vectors. The constants can depend on the fixed family. In dimension
one the bounded-$R$ multipliers lie in a **finite union of geometric
progressions of ratio $b$**. In particular only finitely many powers
of a multiplicatively independent integer can occur even with
independently chosen rational translates.

Here is the simultaneous constraint behind these counts. Select a sparse
basis from the family, and pass to simultaneous two-sided local limits
of digits about common positions $n\to\infty$, using a diagonal
subsequence for the countable family. Each limit $u_j(m)$ has
$u_{j+6}(m)-u_j(m)$ supported on a finite interval by the classification.
Define
$$
         L(m)=\sum_{j\in\mathbb Z}
                     (u_{j+6}(m)-u_j(m)) b^{-j}.
$$
This preserves every rational linear relation among the vectors $m$.
Indeed, for integer coefficients $c_m$ of a relation the number
$z=(b^6-1)\sum c_m y_m$ is rational. The circle limits of $b^{n+a}z$
for fixed integers $a$ are given by the tails of this formula on
$j>a$, weighted by $b^a$ and summed with coefficients $c_m$. This
follows by bounded convergence of the digit series. They are periodic
in $a$ by rationality and vanish for large $a$. Taking $a$ sufficiently
negative gives $b^a\sum c_m L(m)\in\mathbb Z$ tending to zero, proving
the assertion.

These rational forms span the full dual, **even if one prescribes any
sequence of proportional windows** $[N,2N]$, taking centers there.
Otherwise a nontrivial integer combination of basis streams, again
multiplied by $b^6-1$, gives an irrational $z$ with
$\|b^n z\|\to0$ uniformly throughout those windows. Indeed every
subsequential profile has zero weighted total, and the part on $j\le0$
is integral. Once the distances are below $1/(2b)$ they grow by $b$
at each step, forcing $\|b^N z\|\le b^{-N}$, contrary to
[joint separation](20261229-reused-coefficients.md) for the nonconstant
rational polynomial in $\pi$. Without prescribed windows, full rank
needs only rational independence with one, since an irrational orbit
cannot tend to zero.

Choose $d$ independent forms. Each has a fixed denominator on the
ambient integer lattice after rational extension. A nonzero value is
$C b^k$ for integral $k$ and an integer $C$ whose last nonzero
coefficient in the displayed difference expansion is a digit difference
of absolute value in $[1,b-1]$. Thus $b\nmid C$. The fixed denominator
bounds $k$ below, by considering a prime dividing $b$ with valuation
in $C$ below its valuation in $b$. After multiplying each form by a
fixed power of $b$ we may assume $k\ge0$. Modulo $b^l$ there are only
$O_b(\varphi^l)$ possible values, $\varphi=(1+\sqrt5)/2$. Indeed shift
the local digit profile to put the least nonzero coefficient at
exponent $k$, then read $l+6$ digits to get the residue. There are
boundedly many choices of alphabet and the marker bits have no
adjacent ones. Take $b^l$ larger than the variation of each form in
the box, of order at most $H$. Injectivity proves the first bound.

For bounded $R$ the nonzero difference supports have uniformly bounded
diameter by the same classification, so the possible $C$ form a finite
set. On any interval of length $O(H)$ each fixed nonzero geometric
progression has $O(1+\log H)$ members, since the span of $j$ members
is at least a constant times $b^{j-1}-1$. This gives the logarithmic count. For primitive $m$, one of the
scaled forms must be nonzero with $k$ bounded, since a fixed integer
matrix applied to the forms gives $D m$ for a fixed positive integer
$D$. This saves one logarithm. The exponents for centered boxes are
sharp for general independent inputs. Use $r$ disjoint infinite sets
of marker positions with diverging gaps in their union, putting ones
on the respective sets and zeros elsewhere. Independence with one
follows from the first nonzero term after a long gap in any integer
combination. For $m_i$ with binary digits and no adjacent ones in
base $b$, the combined stream is eventually made of isolated copies
of these digit words and is sparse. Taking each $m_i$ a power of $b$
gives $R=0$, and fixing $m_1=1$ also gives primitivity.
