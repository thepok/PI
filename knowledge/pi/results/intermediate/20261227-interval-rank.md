# Exact rank on unions of digit intervals

**Label** — `proof sketch`. The arithmetic input is the
[integer Subspace Theorem for curve periods](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200).
The deductions here have no local formalization.
Write $d_n$ for the fractional digits
of $\pi$ in any fixed integer base $b\ge2$, indexed from zero.
Fix $C,\epsilon>0$ and positive integers
$s,t$. For all sufficiently large $N$ take any $I,J\subseteq[0,CN]$
of integers, unions of at most $s,t$ integer intervals respectively.
For $u\in I$ let
$$
       v_u=(1,(d_{u+v})_{v\in J}),\qquad H=(d_{u+v})_{u\in I,v\in J}.
$$

* If $|I|\ge|J|+\epsilon N$, the $v_u$ span the entire space
  $\mathbb R^{1+|J|}$. In particular no exact real affine prediction
  holds on these rows. The transpose gives full row rank of $H$
  if $|J|\ge |I|+\epsilon N$. In all cases
  $\operatorname{rank}H=\min(|I|,|J|)-o(N)$ uniformly.
* For a fixed integer $D\ge1$, if $|I|\le D|J|-\epsilon N$, **all** the
  $v_u^{\otimes D}$ are independent. Any assignment of real labels
  to these starts can be interpolated exactly by a polynomial of
  degree at most $D$ in the selected digits. In general their rank
  is at least $\min(|I|,D|J|)-o(N)$.

The intervals may vary with $N$ and need no spacing condition. For
example almost $2k$ consecutive starts of length-$k$ words permit
quadratic interpolation on every one of them, with any fixed
fraction of slack. The affine assertion also allows erasing whole
intervals of rows so long as the remaining count has the stated
margin over the number of columns.

## An estimate for a bounded number of terms

The following estimate suffices. For fixed numbers of terms take
integers $q_j,B_l,n_j,v_l$ and set
$$
 z=\sum_j q_j b^{n_j}\ne0,\qquad W=\sum_l B_l b^{-v_l},\qquad
 P_0=\prod_j\max(1,|q_j|)\prod_l\max(1,|B_l|).
$$
Suppose $n_j,v_l\ge0$ are $O(N)$, the coefficients have modulus
$b^{O(N)}$ or less, and $|W|\le |z|b^{o(N)}$. Then along every
such sequence, for every fixed $\gamma>0$ and all large $N$,
$$
 \|\pi z+W\|P_0>b^{-\gamma N}. \tag{1}
$$

Otherwise along an infinite sequence let $p$ be the nearest integer to
$\pi z+W$. Pass diagonally to a subsequence so each rational linear
relation among the sequences $p,q_j b^{n_j},B_l b^{-v_l}$ holds
eventually or fails eventually. Take a rational basis among them
modulo eventual equality. Express $z,W-p$ by fixed rational rows
$F,G$ on the basis. Some basis element $v$ with $F_v\ne0$ has
$|v|\gg |z|$ along a further infinite subsequence.

Clear the basis by a common power of $b$ with exponent $O(N)$.
Use coordinate forms at all primes dividing $b$ and at infinity.
The product of absolute values is at most $P_0\max(1,|p|)$ since
all powers of $b$ cancel. At infinity replace the coordinate for $v$
by $\pi F+G$, keeping independence since $\pi F_v+G_v\ne0$.
The coefficients used at infinity belong to the curve-period field
since $\pi=4\int_0^1(1+x^2)^{-1}\,dx$. The finite forms are rational.
This replacement multiplies the product by $\|\pi z+W\|/|v|$, giving at most
$b^{-\gamma N+o(N)}$ since $|p|\le|z|b^{o(N)}$. The integer vector
has size $b^{O(N)}$. In dimension one the product is bounded below
by a positive constant by the product formula. Otherwise the
[integer Subspace Theorem](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)
forces a fixed rational dependence on an infinite subsequence,
contrary to the diagonal choice of basis.

## The linear assertion

Suppose the affine span fails, and assume $J$ nonempty. Put
$$
 L=1+\max I,\qquad d=\lceil N^{3/4}\rceil,\qquad
 P=\left\lceil b^{N^{1/4}(\log(N+2))^2}\right\rceil .
$$
Let $J'$ be $J+[0,d]$ with gaps of at most $d$ missing integers
filled in. Then $|J'|\le|J|+O_t(d)$, still in at most $t$ intervals.
Use rows $0\le n<L$ for which $[n,n+d]\subseteq I$. These number
at least $|I|-sd$. The original affine relation shifted by
$0,\ldots,d$ gives $d+1$ relations on these rows with columns $J'$.
Their linear parts are independent, since they are distinct shifts
of one nonzero polynomial. Thus the digit matrix on these rows
has rank at most $m-d$ with $m=|J'|$.

Using coefficient lists in $[0,P]^m$ on a basis of rows gives at most
$((b-1)mP+1)^{m-d}<(P+1)^m$ images for large $N$, since
$d\log P\gg N(\log N)^2$. Subtraction gives a nonzero polynomial
$A(X)$ supported on $J'$ with integer coefficients bounded by $P$,
such that $(A(E)d_\bullet)(n)=0$ on the retained rows, with $E$ the
forward shift.

Write $J'$ as disjoint intervals $[n_j,n_j+m_j)$ and
$A=\sum_j X^{n_j}A_j$ with $\deg A_j<m_j$.
If $A(b)=0$ then every $A_j(b)=0$. Indeed, beginning with the
earliest interval, its value at $b$ must be divisible by the power
of $b$ given by the distance to the next start. Its modulus is at
most $m_jPb^{m_j}$, strictly below that power by the gap and
$\log_b P=o(d)$. Continue to the last interval.

Discard any retained row interval shorter than
$\lceil\log_b((b-1)mP+1)\rceil=o(d)$. The remaining row set $I'$
is a union of at most $s$ intervals with $|I'|\ge |I|-O_s(d)$.
Whenever $A(b)=0$, divide every $A_j$ by $X-b$. The integer
coefficients do not increase in maximum modulus, by solving from
the constant term. The new sequence still vanishes on all of $I'$.
Indeed on any of its intervals the successive values grow by a
factor $b$ at each step from the first start through the step after
the last start, but their absolute values are at most $(b-1)mP$.
The first integer value must be zero, hence so are all the others.
Iterate until $z=A(b)\ne0$, keeping the same interval decomposition.
The degree decreases at every division.

Set $q_j=A_j(b)$ using the final polynomials and
$a(n)=(A(E)d_\bullet)(n)$. Then
$$
 z=\sum_j q_j b^{n_j}\ne0,\qquad
 \sum_j\log_b\max(1,|q_j|)\le |J|+o(N).
$$
On each gap $[a_l,v_l)$ of $[0,L)\setminus I'$ let
$$
 B_l=-\sum_{n=a_l}^{v_l-1}a(n)b^{v_l-1-n},
 \qquad W=\sum_l B_l b^{-v_l}.
$$
There are at most $s+1$ gaps. Since $|a(n)|\le(b-1)mP$,
$$
 \sum_l\log_b\max(1,|B_l|)\le L-|I|+o(N),
 \qquad |W|\le b^{o(N)}\le |z|b^{o(N)}.
$$
Summing against $b^{-n-1}$ gives
$$
 \|\pi z+W\|\le b^{-L+o(N)} ,
$$
since the digit combination vanishes on $I'$ and $W$ cancels
the other initial terms. Multiplying by the product of the
coefficient bounds gives at most
$b^{|J|-|I|+o(N)}\le b^{-\epsilon N+o(N)}$, contradicting (1)
with exponent $\epsilon/2$ and zero padding to fix the numbers
of terms. This proves the affine assertion. In the balanced case trim a terminal portion of
one index set to leave any fixed positive margin if needed, giving
the $o(N)$ version.

## All rows for polynomial interpolation

The case $D=1$ follows by transposition. Suppose $D\ge2$ and
$|I|\le D|J|-\epsilon N$. Choose a small $\xi>0$ depending only
on $D,C,\epsilon$ with
$$
 c_0=1/D+\xi<1/(D-1),\qquad
 \lceil c_0|I|\rceil\le |J|-\epsilon N/(2D)
$$
for all large $N$. Put $h_j(S)=\dim\operatorname{span}
\{v_u^{\otimes j}:u\in S\}$ for $S\subseteq I$. Then
$$
                         h_1(S)\ge c_0|S|. \tag{2}
$$
Indeed, take a cyclic consecutive slice of $\lceil c_0|I|\rceil$
rows in the sorted list $I$ meeting at least that fraction of $S$,
by averaging. The slice is a union of at most $s+1$ intervals, so
its rows are independent by transposition of the affine assertion.
The empty case is immediate. Also for any fixed $K$ every set of
at most $K$ rows is independent for large $N$ by the same assertion
using at most $K$ singleton intervals. This remains true at each
tensor degree by contracting extra factors against the first coordinate.

Apply the [tensor partition inequality](20261227-polynomial-features.md#a-tensor-rank-argument)
to $v_u\otimes v_u^{\otimes(j-1)}$. It partitions $S$ into groups
with independent spans, each nonsingleton group $G$ dependent as
a family and satisfying
$$
              h_j(G)\ge h_1(G)+h_{j-1}(G)-1 .
$$
In particular $|G|>K$. Thus for $1\le j<D$, induction using (2)
gives $h_j(S)\ge(jc_0-(j-1)/K)|S|$. A singleton contributes one,
and a nonsingleton absorbs the loss of one using $|G|/K$.
Take $K$ so large that $Dc_0-(D-1)/K>1$. At degree $D$ any
nonsingleton group would then have rank greater than its size.
Hence every row is independent. A terminal trim as above gives the
uniform asymptotic bound, and the interpolation assertion is the
row-rank criterion for solving the polynomial evaluation equations.

The [sparse integer-Subspace-Theorem control](20261227-sparse-subspace.md)
satisfies the same estimates by the proof of (1), using transcendence
of the input and the stated integer theorem. Thus these ranks leave
the fourth recurrent adjacent pair open.
