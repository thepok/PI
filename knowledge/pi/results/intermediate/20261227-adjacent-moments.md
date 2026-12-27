# A two-moment certificate for adjacent products

**Labels** — `proof sketch` and `experiment`. Use the fractional
decimal digits, numbered from zero. At each $k\ge2$ set $w=k-1$ and
$$
t_n=2d_n-9,\qquad z_n=(6t_n,t_nt_{n+1}),\qquad
H=((z_{n+j})_{0\le j<w})_{k\le n<5k}.
$$
Thus $H$ has $4k$ rows and $2w$ columns. Set
$$
G=H^\top H,\qquad T=\operatorname{tr}G,\quad
V=\operatorname{tr}(G^2),\qquad S_k=\frac{T^2}{kV}.
$$
Both channels are integer-valued. The factor 6 nearly balances the variances for uniform random digits.
Here is a sufficient condition for the adjacent lag alone to give full
gain in [the rank dichotomy](20261227-rank-gap.md).
$$
                  \limsup_{k\to\infty} S_k>1.               \tag{1}
$$
This remains a **conjecture for $\pi$**. Even $k(S_k-1)$ unbounded above suffices
for full gain. Indeed $\operatorname{rank} H\ge T^2/V$ by Cauchy, and
all columns belong to the span of the constant, the $k$ digits and
the $k-1$ adjacent products. If this particular lag fails full gain,
the single-lag argument yields a fixed filter relation with periodic
remainder, so that span has dimension at most $k+O(1)$.

## What one successful scale forces

Write $L(a)=\max(0,T-\sqrt{aV})$. Every matrix $Y$ of rank at most $a$
satisfies
$$
                 \|H-Y\|_F^2\ge L(a).                         \tag{2}
$$
Indeed projection $P$ onto the column space of $Y$ captures energy
$\operatorname{tr}(PHH^\top)\le\sqrt{aV}$ by Cauchy. One changed
digit can affect at most $w$ entries of the first channel and $2w$
of the second, by at most 108 and 162 respectively. Thus at least
$$
              \frac{L(a)}{w(108^2+2\cdot162^2)}
$$
digit edits are needed to reduce the rank to $a$ or below. For
$S_k\ge 1+\delta$ with fixed $\delta>0$ this is $\gg_\delta k$ for
any $a=k+O(1)$ and sufficiently large $k$, since $T\ge37\cdot4kw$.

For any three pair labels, let $e$ count the starts in $[k,6k-2)$
outside those labels. Then
$$
e\ge\min\left\{
  \frac{L(k+1)}{324^2 w},\quad
  \frac14\left(\frac{L(3\lceil w/5\rceil)}{5\cdot9477w}-3\right)
  \right\}.                                                   \tag{3}
$$
In particular $S_k\ge1+\delta$ forces a fourth pair occurring
$\gg_\delta k$ times in that same window for large $k$, by taking
the three most frequent labels and dividing the bound by 97.

To prove (3), view a label as a directed edge between digits.
A strongly connected component with branching requires the three
edges $aa,ab,ba$, since a branching component on at least three
vertices would need at least four edges. With $A=2a-9$, replace each
second channel by $A(t_n+t_{n+1})-A^2$ at the corresponding start.
The rank is at most $k+1$, and the residual $4(d_n-a)(d_{n+1}-a)$
has magnitude at most 324 and is supported on at most $we$ entries.
Apply (2).

Otherwise the cyclic edges are disjoint simple cycles. A consecutive
run of labels contains at most three noncyclic edges, since each
can occur only once in the run. At most $e+3(e+1)$ starts therefore
fail to be cyclic edges. Group the offsets into $\lceil w/5\rceil$
successive groups of length at most five. In each row zero the
entire group if it encounters any such failed start. A surviving
group has only three possible nonzero row patterns, determined
by its first edge. Thus the new rank is at most $3\lceil w/5\rceil$.
At most $w(4e+3)$ row groups were erased, at energy cost at most
$5(54^2+81^2)=5\cdot9477$ each. This proves the other bound.

## A lower threshold controls every subinterval

Even $S_k\ge\eta$ for a fixed $\eta>0$ has a local consequence.
For every interval of $2m$ pair starts in $[k,6k-2)$ with
$C_\eta k^{3/4}\le m\le w$, the fourth most frequent pair in
that interval occurs $\gg_\eta m^4/k^3$ times. The label can vary
with the interval. This uses no rank dichotomy.

Indeed write $s$ for the interval start. Take $m$ consecutive rows
and $m$ consecutive offset blocks so the first entry uses $z_s$.
This is possible since the sums of the two allowed initial indices
fill the entire range of starts of length $2m-1$ intervals. The
same holds at $s+1$. Every submatrix has operator norm at most
$V^{1/4}$, and its two Gram moments are at most $T,V$ respectively,
by using either Gram matrix when deleting rows or columns.

Let $e$ again count starts outside three chosen labels, now on this
interval alone. In the branching case use the preceding residual,
weighted by
$c_j=m^{-1}\#\{0\le i,l<m:i+l=j\}$ at start $s+j$.
These weights sum to $m$ and are at most 1. The weighted sum of
either channel at $s$ or $s+1$ has modulus at most $V^{1/4}$ by
testing the submatrix on two normalized all-ones vectors. Hence
$$
324e\ge A^2m-(1+|A|/3)V^{1/4}\ge m/2
                    \quad(m\ge3V^{1/4}),
$$
since $|A|\ge1$.

Otherwise use the first submatrix, with energy at least $37m^2$
and rank at most $m$, so $V\ge37^2m^3$. Group its offsets as in
(3), now in groups of length at most
$g=\lceil24 V/(37^2m^3)\rceil$. For $m\ge3V^{1/4}$ we have
$g\le m$ and $\sqrt{3\lceil m/g\rceil V}\le37m^2/2$. Thus
$$
9477gm(4e+3)\ge37m^2/2,\qquad
e\ge\frac{37^3m^4}{200\cdot9477 V}-\frac34.
$$
Finally $V\le(4\cdot9477)^2 k^3/\eta$ by the premise. Choose
$C_\eta$ sufficiently large and apply these bounds to the three
most frequent labels. This proves the assertion.

In particular, for **four recurrent pairs alone** it suffices to
conjecture that $T^2/V$ is unbounded, however slowly. Indeed along
such scales $V=o(k^4)$, so take $m=w$ in the two displayed bounds.
This same condition excludes a digit fixed eventually along any
arithmetic progression. In the triangular test, modulate each of
the two all-ones vectors by phases of modulus 1. It follows that
$$
\left|\sum_j c_j t_{s+j}\exp(2\pi i\theta(s+j))\right|
\le V^{1/4}/6=o(k)
$$
uniformly in $\theta$ when $m=w$. Averaging with the character
weights of a fixed residue class isolates its sum. That class has
total triangular weight $m/q+O(1)$ for fixed modulus $q$, and no
$t_n$ is zero.

The weaker condition cannot by itself force full gain for general
sequences. Use the stationary three-state chain with transitions
$P\to P$ or $M_1$ equiprobably, $M_1\to M_2$, $M_2\to P$.
Emit digit 7 at $P$ and 2 elsewhere. The stationary weights are
$1/2,1/4,1/4$. For $b_n=1_{M_1}(n)$ one has
$$
X_n=t_n/5=1-2(b_n+b_{n-1}),\quad
Y_n=t_nt_{n+1}/25=1-2(b_{n+1}+b_{n-1}).
$$
Thus $(1+E)Y=(1+E^2)X$ for forward shift $E$, and digit squares
are affine in the digits. The joint rank is at most $k+O(1)$.
Yet almost surely $\limsup S_k>0$. Both channels are centered.
For four channel entries at ordered starts $s_1\le\cdots\le s_4$,
the expectation of their product is
$O(\theta^{\max(s_2-s_1,s_4-s_3)})$ for some $\theta<1$, by
separating the first or last centered factor. Indeed a fixed power
of the transition matrix is strictly positive, giving geometric
contraction in total variation, and each channel uses at most two
successive states. Summing over starts gives $O(k^2)$, with two
free starts and two summable gaps. Each term in $V$ has multiplicity
$O(k)$ for prescribed starts and channels, since one row index
determines both offsets and then the other row, up to permutations.
Thus $\mathbb EV=O(k^3)$, and Fatou gives $\liminf V/k^3<\infty$
almost surely. Use $T\ge37\cdot4kw$ to conclude.

## Calibration

For independent identically distributed digits symmetric about 4.5,
write $v=\mathbb E t_n^2$, $a=36v$, $b=v^2$. Almost surely
$$
          S_k\longrightarrow
          \frac{16(a+b)^2}{16(a^2+b^2)+4(a+b)^2}.
$$
The limit is $2116/1589$ for uniform decimal digits and $14884/11405$
for fair choices of 2 and 7. Thus even a two-digit alphabet can
pass this test.

For the proof allow any $N\asymp k$ consecutive rows and $w\asymp k$
consecutive offsets. Then
$$
\mathbb ET=Nw(a+b),\qquad
\mathbb EV=N^2w(a^2+b^2)+Nw^2(a+b)^2+O(k^2).
$$
The first term of $\mathbb EV$ comes from the diagonal Gram entries,
whose variances are $O(N)$ by one-dependence. For distinct columns
the product of the two entries on one row is a monomial whose set
of odd-exponent sites is nonempty. On a different row this finite
set is translated by a nonzero amount, so the cross expectation
vanishes by symmetry. On a single row the expectation of the squared
product factors except for $O(w)$ pairs with overlapping support.

We have $\operatorname{Var}T=O(k^3)$ by grouping equal starts and
using one-dependence. To see $\operatorname{Var}V=O(k^5)$, index terms
by the two channels and four starts $j,j+d,j+f,j+d+f$. There are
$O(k^3)$ such triples $(j,d,f)$ with multiplicity $O(k)$ each.
Call a triple regular if all four starts are mutually separated by
at least two. Only $O(k^2)$ triples are irregular, since then one
of $d,f,d+f,d-f$ has absolute value at most one. Nonzero covariance
with a regular triple requires equal odd-exponent sets. Given any
term, there are only $O(1)$ regular matches, since the four starts
must belong to its odd-exponent set of size at most eight.
Each irregular triple has only $O(k)$ irregular matches with
intersecting support, since there are $O(k)$ choices of the two
constrained gaps and then $O(1)$ choices for the start. Disjoint
supports are independent. This gives $O(k^3)$ contributing pairs
before multiplicities and proves the variance bound.

Chebyshev now gives almost sure relative convergence to both means
on geometric scales. To fill gaps, for consecutive scales $K<J$
of ratio tending to $1+\epsilon<2$ bracket all $K\le k\le J$ by
the submatrix on rows $[J,5K)$ of width $K-1$ and the supermatrix
on rows $[K,5J)$ of width $J-1$, with widths in offset blocks.
Both moments are monotone under adding rows or columns, using either
Gram matrix. Apply the same estimates to these two rectangles, then
take a countable sequence $\epsilon\downarrow0$.

## Exact experiment

The accompanying script uses a constant number of integer correlations
and $O(k)$ additional arithmetic operations. It never needs a dense
Gram matrix for large $k$. Let $J$ shift coordinates down by one
two-column block, $P$ project onto the last block and $W$ have
successive diagonal blocks $wI_2,(w-1)I_2,\ldots,I_2$. For any $F$,
$$
\operatorname{tr}F=\operatorname{tr}\big(W(F-JFJ^\top)\big).
$$
Put $D=G-JGJ^\top$. Then
$$
 G^2-JG^2J^\top=GD+DG-D^2-JGPGJ^\top.
$$
The first block row and column of $D$ equal those of $G$. On the
remaining square it equals $uu^\top-vv^\top$ with
$u=(z_{5k},\ldots,z_{6k-3})^\top$ and
$v=(z_k,\ldots,z_{2k-3})^\top$, by telescoping the row sum.
For entries touching the first block, the trace sum for
$GD+DG-D^2$ uses $2G_{ij}D_{ij}-D_{ij}^2=G_{ij}^2$ with weight $W_{ii}$.
Elsewhere insert the two outer products, padding the vectors by an
initial zero block. Thus the needed quantities reduce to the first
and last block columns of $G$, applications of $H$ to the padded
vectors and their weighted copies, and dot products. The script
forms correlations by shifting to nonnegative coefficients, packing
into 64-bit limbs with a checked carry bound, and removing the shifts
by prefix sums. The final dot products use arbitrary-precision integers.

On the tracked file of 4,700,000 fractional digits, the exact
certificate at $k=524288$ gives
$$
T=2501354298740048,\qquad V=8966631024822658537953136.
$$
Here $S_k\approx1.330918$, the rank is at least 697785, at least
9906 digit edits are needed to reach rank $k+1$, and at least 6054
pair starts lie outside any three labels. These are finite statements.
As sparse controls use zeros with runs of 1, 2 or 5 ones starting at
$4j^2$ for $j\ge3$. At $k=64,4096,65536$ each has rounded-up rank
lower bound 2. In general changing $o(k)$ digits of the all-zero
window gives $L(1)=o(T)$ by (2), hence $T^2/V\to1$ and $S_k\to0$.
At $k=65536$ the seeded fair two-digit and chain controls give
$S_k\approx1.304934$ and $0.633984$, respectively. Both use only
2 and 7. The chain starts at $P$, which amounts to conditioning
the stationary law on a positive-probability event. These synthetic
controls require no arithmetic hypotheses. Thus this proposal tests
adjacent pairs and rank growth only. It cannot certify disjunctivity.

Run the [integer check](../../../../workflows/experiments/pi_adjacent_moments.py)
from the repository root with Python and NumPy. The default compares
the fast method with direct matrix products at small sizes.
Use gmpy2 2.2 or newer and the following command for all reported
values, including the seeded controls at their full lengths.

~~~sh
python workflows/experiments/pi_adjacent_moments.py --full
~~~
