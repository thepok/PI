# Exact rank from one filtered digit stream

**Label** — `proof sketch`, under the arithmetic input to the
[interval-rank theorem](20261227-interval-rank.md). The decimal
digits $d_n$ of $\pi$ are indexed from zero. The same filter works
for every defect set. Its input at a defect uses earlier digits
without resetting at the previous defect.

Fix $0<\lambda<1$ and $0<\epsilon<1-\lambda$. Given $N$
and $1\le k\le\lambda N$ put $D=k+\lceil\epsilon N\rceil$.
Take a **truncated** linear filter with indeterminates $X_1,\ldots,X_D$,
$$
 U_n=1+\sum_{j=1}^D d_{n-j}X_j,
 \qquad F(n)=u_n U_n,
$$
where $u_n$ are arbitrary real numbers independent of the filter.
Call $n$ a defect if $u_n\ne0$. Let $H$ have rows
$$
          (1,F(n),F(n+1),\ldots,F(n+k-1)),\quad N\le n<2N .
$$
Use rank over the rational function field in the $X_j$ over
$\mathbb R$. Uniformly for all sufficiently large $N$ we have

* **One central defect suffices.** If there is a defect in
  $[N+k-1,2N)$ then $H$ has full column rank.
* **Exact rank for $2k\le N$.** In this range the rank equals
  $1$ plus the number of offsets $0\le j<k$ for which
  $[N+j,2N+j)$ contains a defect. All nonzero columns are independent.

This test uses only a short segment of the actual digits before
each start. Allowing an unrestricted look back to the very first
digit would admit a triangular construction relying just on
$d_0\ne0$.

In particular one can take $u_n=f_E(d_n,d_{n+1})$ from the
[90 tests](20261227-jump-phases.md#a-simultaneous-test-for-all-three-pair-tails)
or simply $u_n=\mathbf1_{(d_n,d_{n+1})\notin E}$. Here
$E=\{aa,ab,ba\}$ with $0\le a,b\le9$ distinct. The second version
uses only products of two linear forms in ordered-pair indicators,
since a digit itself is linear in those indicators. The first is
cubic in raw digits. The use of a filtered stream is essential to
the proof.

## A triangular minor

On any $k+1$ consecutive times $v$ beginning in $[N,2N]$,
the linear forms
$$
                    L_v=\sum_{j=1}^D d_{v-j}X_j
$$
can be assigned arbitrary real values simultaneously. Their digit
matrix has row starts $v-D$ and consecutive offsets $D-j$. There
are $D$ columns, exceeding the row count by a fixed positive
fraction of $N$ for large $N$. Apply the transposed interval-rank
theorem. The assertion holds uniformly in $k$.

For a defect $t$ with $N+k\le t<2N$ take the $k+1$ rows starting
at $t-k$ through $t$. In their determinant take the homogeneous
part of degree $k$ in $X_1,\ldots,X_D$. This means replacing
every $U_v$ in a nonconstant column by $L_v$. Assign
$L_{t-k}=\cdots=L_{t-1}=0$ and $L_t=1$. The first row is now
the constant column alone, and the remaining digit entries form
an anti-triangular matrix with diagonal $u_t\ne0$. Entries after
time $t$ are immaterial. If $t=N+k-1$ use instead the rows
$t-k+1,\ldots,t+1$ and assign $L_t=1$,
$L_{t+1}=\cdots=L_{t+k}=0$, giving the reversed triangle.

The result can be implemented with integer filters. For a list
of $m$ masks one can choose **one common vector** of weights from
$\{0,\ldots,mk\}^D$ so that every central-defect test passes.
Indeed multiply the nonzero minors above, one for each such mask.
Their product has degree at most $mk$ and cannot vanish on that
whole grid, by induction applying the univariate root bound.
For weights drawn independently from $\{0,\ldots,L-1\}$ the
probability of losing any such test is at most $mk/L$ by the
same induction on the highest coefficient in the last variable.
For the 90 binary masks, this gives polynomially bounded integer
features. To impose the boundary ranks as well, use nonnegative
weights, as these preserve the exact support.

## Boundary defects

Suppose $2k\le N$ and there is no central defect. Write positions
relative to $N$. All defects in the sampled range belong to
$[0,k-1)$ or $[N,N+k-1)$. If $a$ is the last in the left part,
rows $0,\ldots,a$ of the nonconstant columns span exactly the
coordinate subspace on columns $0,\ldots,a$, by a nonzero
anti-diagonal at $a$. If $b$ is the first in the right part,
the last $N+k-1-b$ rows similarly span the coordinate subspace
on columns $b-N+1,\ldots,k-1$. An empty part contributes nothing.
The two sets of rows are disjoint, with at least one unused row
on which all nonconstant entries vanish. Hence the constant
column adds one dimension. The union of the two column ranges
is precisely the set of nonzero columns. This boundary argument
uses only the support.

The half-window threshold is sharp asymptotically for arbitrary
masks. If $2k\ge N+3$ and $k<N$, take only two defects at relative
positions $a=k-2$ and $a+k-1$. Every column sees a defect, but
columns $0$ and $k-1$ are supported on the same single row $a$.

## What this says on each scale

For $2k\le N$ all 90 matrices simultaneously have full rank
**if and only if** every one of the $k$ intervals
$[N+j,2N+j)$ contains at least four distinct ordered pairs at
its starts. At most one menu is deficient. In fact a length-$N$
interval in this range with at most three pairs must use exactly
one of the indicated triples. In the directed graph of its pairs
there must be a strongly connected component with internal
branching. Otherwise the walk is made of boundedly many periodic
pieces of bounded period and transitions. A piece of length
$\gg N$ contradicts the interval-rank theorem. An internally
branching component with at most three edges requires two vertices,
both crossings and one loop. Two candidate clean intervals overlap
in at least $N-k+1$ starts, so different triples are impossible
by the same argument on their intersection.

For every fixed $0<\lambda<1$ and $1<c<2/(1+\lambda)$, the
following two statements are equivalent.

1. At least four adjacent pairs recur in $\pi$.
2. For arbitrarily large integers $X$, all 90 filtered tests have
   full affine rank for **every** $X\le N\le cX$ and
   **every** $1\le k\le\lambda N$.

Indeed choose $1<h<2/(c(1+\lambda))$. Under statement 1 there
are arbitrarily large $M$ for which $[M,hM)$ sees at least four
pairs. Otherwise consecutive such intervals eventually carry the
same triple by their long overlaps, forcing a three-pair tail.
Take $X=\lceil hM/2\rceil$. For the stated $N,k$ the entire
interval $[M,hM)$ lies in $[N+k-1,2N)$ for large $M$. Each
menu therefore has a central defect. Conversely if statement 1
fails, one triple eventually accounts for the whole tail and its
filtered test vanishes. No fourth recurrent pair is proved here.

## A limitation of quadratic tests in raw digits

The [integer Subspace Theorem control](20261227-sparse-subspace.md)
shows why a direct replacement by a fixed finite-window quadratic
in the raw digits can fail. Choose the permitted positions
$6j+3$ for $j\ge0$. Their gaps are bounded, so a control with the
stated integer theorem exists. Add the rational decimal with ones
exactly at $6j,6j+1$, preserving the coefficient field and creating
no carries. The blocks now have form $110e00$ with $e\in\{0,1\}$.
All four binary pairs recur, but the original test for
$E=\{00,01,10\}$ is just $\sqrt2\,d_nd_{n+1}$, periodic of
period six.

More generally let a quadratic on a fixed finite window vanish
on every binary word without consecutive ones. Evaluating at zero,
unit vectors and pairs of nonadjacent unit vectors shows it is a
linear combination of $x_i^2-x_i$ and $x_ix_{i+1}$. On this
control its output is periodic as well. This also covers a
constant output on the allowed words by subtracting that constant.
Thus interval rank and the underlying integer theorem alone cannot
give the same conclusion for this class of raw quadratic tests.
