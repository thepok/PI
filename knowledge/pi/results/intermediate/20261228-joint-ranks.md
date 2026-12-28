# Joint ranks for digits, powers and moving convolutions

**Label** — `proof sketch`. The input is the
[integer Subspace Theorem for curve periods](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200)
([external verification record](https://math.mit.edu/`drew/leopoldt/#CurvePeriodSubspace)).
The deductions here have no local formalization. They extend
[interval rank](20261227-interval-rank.md) to several streams at
once, including the case of more columns than rows.

## Two consequences for π

Number fractional digits from zero in a fixed integer base $b\ge2$.
Fix $r\ge1$, $C>0$ and $\epsilon>0$. Use $L$ consecutive starts
in $[0,CN]$ and $w$ consecutive offsets starting at zero, with
$1\le w\le CN$. Both $L$ and $w$ may grow with $N$.

* At each start concatenate the length-$w$ digit words of
  $\pi,\pi^2,\ldots,\pi^r$. For all large $N$, if $L\ge rw+\epsilon N$,
  these rows affinely span $\mathbb R^{rw}$. If $L\le rw-\epsilon N$,
  they are linearly independent. The effective number of coordinates
  is the **sum** of the widths. Different widths and separated
  intervals are allowed below.
* Using just the digits $d_n$ of $\pi$, set
  $D(X)=\sum_{n\ge0}d_n X^n$ and replace stream $j$ by
  $c_{j,n}=[X^n]D(X)^j$. The same conclusions hold. In particular
  the $w$ columns from $c_{2,n}=\sum_{i=0}^n d_i d_{n-i}$ contribute
  exactly $w$ additional dimensions beyond the digits and constant
  when $L\ge2w+\epsilon N$. The tall case still works when the
  convolution starts after discarding a moving prefix, at a cost
  specified below.

Indeed the numbers represented by the streams in the first case
are the fractional parts of $\pi^j$. In the second they are
$b^{j-1}\{\pi\}^j$. Each list together with one is rationally
independent by transcendence. All belong to the curve-period field
since $\pi=4\int_0^1(1+t^2)^{-1}\,dt$. The convolution coefficients
are polynomially bounded for each fixed $j$.

The quadratic sum ranges over **all** splits of a position. A
fourth recurrent adjacent pair would follow from a suitable rank
gain for [adjacent products](20261227-adjacent-moments.md).
That gain remains open. The [sparse control](20261227-sparse-subspace.md)
obeys the same joint rank conclusions for its powers and convolutions
by the very same argument, while having only three recurrent pairs.

## General statement

Fix an integer base $b\ge2$ and $r\ge1$ integer streams $d_{j,n}$
with $\log_b(1+|d_{j,n}|)=o(n)$. Suppose
$$
 \alpha_j=\sum_{n\ge0}d_{j,n}b^{-n-1}
$$
belong to the real curve-period field and $1,\alpha_1,\ldots,\alpha_r$
are linearly independent over $\mathbb Q$. In particular the growth
condition allows polynomially bounded streams.

Fix $C,\epsilon>0$ and a bound on the number of intervals in each
of $I,J_1,\ldots,J_r\subset[0,CN]\cap\mathbb Z$. Each set is a union
of integer intervals. Put
$$
 M=\sum_j|J_j|,\qquad H=(d_{j,n+v})_{n\in I,\ (j,v):\ v\in J_j},
 \qquad x_n=(1,H_{n,\bullet}).
$$
Uniformly for all sufficiently large $N$ the following hold.

* If $|I|\ge M+\epsilon N$, the matrix with rows $x_n$ has full
  column rank. If $M\ge |I|+\epsilon N$, $H$ has full row rank.
* For every fixed integer $p\ge1$, if $pM\ge |I|+\epsilon N$,
  the tensors $x_n^{\otimes p}$ are independent. Arbitrary real
  labels on $I$ can therefore be interpolated by a polynomial of
  total degree at most $p$ in the $M$ entries of a row of $H$.

Without any margin, the rank of $H$ is $\min(|I|,M)-o(N)$ and
the tensors span a space of dimension at least $\min(|I|,pM)-o(N)$.

## Two forms of separation

Use boundedly many terms $q_i b^{u_i}$ and $B_i b^{-v_i}$ with
nonnegative integer exponents $O(N)$ and integer coefficients of
size $b^{O(N)}$. Let $P_0$ be the product of $\max(1,|c|)$ over
these coefficients. Each term is charged once. Group the first
terms into sums $z_j$ or one sum $z$, and the second into one sum
$W$ or sums $W_j$. Assume $|W|$ or all $|W_j|$ are at most
$b^{o(N)}$. For each fixed $\gamma>0$ along any such sequence,
eventually
$$
 P_0\left\|\sum_j\alpha_j z_j+W\right\|>b^{-\gamma N}
                         \qquad ((z_j)_j\ne0).                  \tag{1}
$$
For any fixed nonempty subset of the streams, indexed below by $j$,
we also have
$$
 P_0\prod_j\|\alpha_j z+W_j\|>b^{-\gamma N} \qquad(z\ne0)       \tag{2}
$$
provided all the individual distances tend to zero.
Here $\|\cdot\|$ denotes distance to the nearest integer.

Suppose either estimate fails infinitely often. Include the nearest
integer $p_0$ or the nearest integers $p_j$ alongside the individual
terms. Pass diagonally to a subsequence so that each rational linear
relation holds eventually or fails eventually, fixing all counts
and groupings. Choose a basis $y$ among these sequences over
$\mathbb Q$ modulo eventual equality. All original quantities are
fixed rational rows on $y$. Clear denominators of the basis vector
by a common power of $b$ with exponent $O(N)$. With coordinate forms
at infinity and all primes dividing $b$, the product of absolute
values is at most $P_0$ times the product of $\max(1,|p_j|)$ over
the nearest integers, since the powers of $b$ cancel.

In (1) write $F_j y=z_j$, $G y=p_0-W$ and put $Z=\max_j|z_j|$.
Some coordinate $y_i$ with a nonzero $(F_j)_i$ has $|y_i|\gg Z$
on a further subsequence. Replace its form at infinity by
$\sum_j\alpha_j F_j-G$. Its coefficient there is nonzero by
independence. The replacement multiplies the product by the distance
in (1) divided by $|y_i|$, and $|p_0|\le Zb^{o(N)}$.

In (2) write $Fy=z$ and $G_jy=p_j-W_j$. Pass to limits of
$|y_i|/|z|$ in $[0,\infty]$ and retain the indices with positive
limit for choosing the replacement coordinates. On these indices
$F,G_j$ remain rationally independent. Indeed any rational dependence,
evaluated on $y$ and divided by $z$, would give a dependence among
$1,\alpha_j$, since discarded coordinates contribute $o(1)$ and
$G_jy/z\to\alpha_j$. The restricted rational rows thus have full
real row rank. Consequently the rows $\alpha_j F-G_j$ there have
a nonsingular minor of their full row size. Replace the corresponding
coordinate forms at infinity by these error forms on the full basis.
Each removed coordinate has modulus $\gg |z|$, absorbing its share
of the cost of the $|p_j|\le |z|b^{o(N)}$. The errors in the new
product are precisely the factors of (2) before the common clearing
factor, which cancels in each replacement ratio.

In either case the forms remain independent and the product is at most
$b^{-\gamma N+o(N)}$ at integer vectors of size $b^{O(N)}$. Bounded
vectors and dimension one are impossible since the products are
nonzero and in dimension one the product formula gives a fixed
lower bound. Otherwise the cited theorem gives a fixed rational
relation on an infinite subsequence, contradicting the choice of basis.

## Producing small integer relations

Suppose a claimed linear rank fails. In the tall case start with
an affine relation across $J_j$ and in the wide case a row relation
across $I$. Ignore the trivial cases of no columns in the tall case
or no rows in the wide case. In the wide case drop streams with
$|J_j|<\epsilon N/(2r)$, keeping at least half the margin and
reindexing the remaining streams.

Call the sets supporting the coefficients $S$, meaning $J_j$ in
separate blocks in the tall case and just $I$ in the wide case.
Call the sets where the relation holds $R$, meaning just $I$ in
the tall case and $J_j$ separately in the wide case. Define
$$
 T=\log_b\left((N+2)\max_{j,\ 0\le n\le(2C+2)N}
                          (1+|d_{j,n}|)\right),\quad
 d=\lceil N(T/N)^{1/4}\rceil,\quad P=\lceil b^{\sqrt{NT}}\rceil .
$$
Then $T=o(N)$, $d=o(N)$, $T+\log_b P=o(d)$ and
$d\log_b P/(NT)\to\infty$.

Enlarge each $S$ to $S+[0,d]$ and fill any remaining gaps of at
most $d$ missing integers, adding $O(d)$ positions in total. In
each $R$ keep those $n$ with $[n,n+d]\subseteq R$, discarding also
remaining components shorter than $d$. Write $R'$ for the result.
The loss is $O(d)$ and each $|R'|\gg N$.

With $m$ enlarged coefficient positions, the matrix of the retained
equations has rank at most $m-d$. Indeed shifting the original
relation by $0,\ldots,d$ gives $d+1$ relations whose linear parts
are independent by looking at the shifts of one nonzero polynomial
block. In the tall case this argument first includes the constant
column and then deletes it. Lists from $[0,P]^m\cap\mathbb Z^m$
give at most $b^{(m-d)(\log_b P+O(T))}<(P+1)^m$ images on a basis
of equations by integrality and the stream bound. Subtraction gives
nonzero integer coefficients bounded by $P$ annihilating the
retained equations, now with no constant term.

Write these coefficients as polynomials $A_j$ on the enlarged
$J_j$ or one polynomial $A$ on the enlarged $I$. With $E$ the
forward shift, the vanishing outputs and corresponding real numbers
are respectively
$$
 a(n)=\sum_j (A_j(E)d_{j,\bullet})(n),\quad
 Z=\sum_j A_j(b)\alpha_j
$$
or
$$
 a_j(n)=(A(E)d_{j,\bullet})(n),\quad Z_j=A(b)\alpha_j .
$$

## Removing zero evaluations and gaps

For each polynomial write its interval pieces as $X^u Q(X)$
where $u$ starts an interval of length $l$ and $\deg Q<l$.
If the polynomial vanishes at $b$, every $Q(b)$ vanishes. The
first piece value after removing $b^u$ must be divisible by the
power of $b$ given by the distance to the next start, while
$|Q(b)|\le lPb^l$ is smaller by the gap. Continue in order.

While all polynomial evaluations vanish, divide every piece by
$X-b$, preserving integrality and the coefficient bound by solving
from the constant term. On each component of $R'$ the new output
grows by a factor $b$ per step through the step after its last
index. Its modulus is bounded there by $b^{O(T+\log_b P)}<b^d$,
so its first integer value is zero and vanishing persists.
Degrees decrease, leaving some nonzero evaluation. The final
values $Q(b)$ give coefficients of the first type in (1) or (2),
with total logarithmic cost at most $\sum_S |S|+o(N)$ in base $b$
by the interval lengths. In (2) the shared polynomial is charged once.

For each output separately put $L=1+\max R$. Using $a$ for that
output, for each gap $[u,v)$ of $[0,L)\setminus R'$ take
$$
 B_{u,v}=-\sum_{n=u}^{v-1}a(n)b^{v-1-n},\qquad
 W=\sum_{[u,v)}B_{u,v}b^{-v}.
$$
These coefficients cost at most $L-|R|+o(N)$ in logarithms and
$|W|\le b^{o(N)}$. Summation against $b^{-n-1}$ gives
$\|Z+W\|\le b^{-L+o(N)}$ for the corresponding $Z$. Indeed each
forward shift contributes an integer correction, the gaps cancel,
and the tail obeys this bound by subexponential growth. Explicitly
$|d_{j,n+v}|\le b^{o(1)(n+v+1)}$ uniformly for $n\ge L\gg N$
and offsets $v=O(N)$, so a geometric sum suffices.

Multiplying the distances and all coefficient costs gives at most
$$
 b^{\sum_S|S|-\sum_R|R|+o(N)}\le b^{-\epsilon N/2+o(N)},
$$
contradicting (1) or (2). The sums here use the original sets
after any stream deletions.

## Polynomial interpolation

The case $p=1$ follows from the wide result. For $p\ge2$ choose
$c>1/p$ sufficiently close to $1/p$ that $c<1/(p-1)$ and
$\lceil c|I|\rceil\le M-\epsilon N/(2p)$. For $S\subseteq I$ put
$h_j(S)=\dim\operatorname{span}_{n\in S}x_n^{\otimes j}$.
By averaging, a cyclic slice of $\lceil c|I|\rceil$ successive
rows of the ordered set $I$ meets at least $c|S|$ points of $S$.
It has at most one extra interval and its rows are independent
by the wide result. Thus $h_1(S)\ge c|S|$. Every bounded number
of rows is also independent by using singleton intervals, uniformly
for large $N$, and this persists at every tensor degree by contraction
against the first coordinate.

Apply the [tensor partition inequality](20261227-polynomial-features.md#a-tensor-rank-argument)
to $x_n\otimes x_n^{\otimes(j-1)}$ on $S$. The groups have
independent tensor spans. Every nonsingleton group $G$ is dependent
as a family and satisfies
$h_j(G)\ge h_1(G)+h_{j-1}(G)-1$.
Fix $K$ so large that $pc-(p-1)/K>1$. Every nonsingleton group
has size greater than $K$. Induction therefore gives
$h_j(S)\ge(jc-(j-1)/K)|S|$ for $j<p$, since a singleton suffices
and larger groups absorb the unit loss. At $j=p$ any nonsingleton
group would have rank exceeding its size. This proves independence
and the polynomial interpolation claim by the evaluation matrix.

Finally, trimming at most $\lceil\eta N\rceil$ terminal positions of the smaller side to
leave margin $\eta N$ or exhaust that side proves the uniform rank
estimate for $H$ (trim the concatenated column blocks if necessary).
For the tensor lower bound keep up to $pM-\eta N$ rows for any
fixed $\eta>0$, with the bound trivial if this is nonpositive.

## Exact leading order for common recurrences

For the first $N$ entries let $q$ be the least order of a real
recurrence
$$
      d_{j,n+q}=c_j+\sum_{v=0}^{q-1}a_v d_{j,n+v}
                 \qquad(0\le n<N-q,\ 1\le j\le r).
$$
The coefficients $a_v$ are common, and the constants may differ.
Then
$$
              q=\left(\frac{r}{r+1}+o(1)\right)N .
$$
The same holds if all $c_j$ are required to vanish. Indeed
differencing a proposed recurrence produces one nontrivial row
relation at offsets $0,\ldots,q+1$ across $r(N-q-1)$ columns.
This contradicts the wide assertion when $q$ is a fixed positive
fraction of $N$ below the threshold. Conversely, above the threshold
by such a margin, the $q$ rows at offsets $0,\ldots,q-1$ already
span all $r(N-q)$ columns by the tall assertion. Thus the row at
$q$ is a linear combination of them, as required.

## Moving the start of the convolution

Return to the digits of $\pi$. Choose any $0\le s\le CN$ and write
$P_s(X)=\sum_{i<s}d_i X^i$, $D_s=X^{-s}(D-P_s)$.
At each of the $L$ consecutive starts $n$ take the $rw$ entries
$[X^{n+v}]D_s^j$ with $0\le v<w$ and $1\le j\le r$. The rows
affinely span the entire space as soon as
$$
             L\ge rw+\binom r2 s+\epsilon N
$$
for sufficiently large $N$, uniformly in $s$. Indeed expand
$(D-P_s)^j$ at position $n+v+js$. The term containing no $D$
vanishes, the term of degree $j$ in $D$ gives $c_{j,n+v+js}$,
and the lower powers $D^h$ use offsets in $[hs,rs+w)$.
The original columns on these enlarged intervals are independent
together with the constant by the tall assertion, since their total
width is $rw+\binom r2 s$. In any proposed dependence the highest
power with nonzero coefficients therefore gives a contradiction.

The same translation to small lags cannot be inferred. For any
integer bound $H(k)=o(k)$ on lags take allowed marker sites beginning
at a positive index and recursively put the next site after $n$ at
$n+1+\max_{1\le j\le n}H(j)$. The largest gap through $N$ is $o(N)$.
The [sparse construction](20261227-sparse-subspace.md) permits a
transcendental binary-digit decimal supported on these sites which
satisfies the same arithmetic input with its own field. On $[k,6k]$
every positive-lag product through $H(k)$ is zero, and squaring a
digit returns the same digit. All the preceding conclusions for
convolution powers still hold.
