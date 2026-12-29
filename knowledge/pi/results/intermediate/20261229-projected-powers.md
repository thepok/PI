# Every linear projection of a tuple of powers has the expected recurrence order

**Label — proof sketch.** Fix the base $b\ge2$ and distinct nonzero
integers $a_1,\ldots,a_d$. Let $x_n$ be the row of zero-based
fractional digits at position $n$ in $\pi^{a_1},\ldots,\pi^{a_d}$.
Take any rank-$k$ matrix $B\in\mathbb C^{d\times k}$,
$1\le k\le d$, and put $y_n=x_nB$. The matrix may be chosen
after reading the digits and may change with $N$.

Fix $C,\epsilon>0$. For $s\ge0$, $m,h\ge1$ with $s,m,h\le CN$,
concatenate the $h$ successive rows $y_{s+i},\ldots,y_{s+i+h-1}$
for each $0\le i<m$. For all sufficiently large $N$, uniformly
in these choices, the resulting $m$ by $kh$ matrix has

* full column rank if $m\ge kh+\epsilon N$, even with a ones column
  adjoined,
* full row rank if $kh\ge m+\epsilon N$.

In particular the least order of a common scalar recurrence on
$y_s,\ldots,y_{s+N-1}$, allowing a different additive constant per
coordinate, is
$$
                         (k/(k+1)+o(1))N.                         \tag{1}
$$
The same holds with no constants. For example **every** mixture
$d_n(\pi)+\lambda d_n(1/\pi)$ has order $(1/2+o(1))N$, simultaneously
for all $\lambda\in\mathbb C$. Likewise every two-dimensional
projection of the three streams for $\pi,\pi^2,\pi^3$ has common
order $(2/3+o(1))N$. Given any $m$ consecutive starts with
$m\ge kh+\epsilon N$, a nonzero affine relation between the original
$d$ length-$h$ windows must have a $d$ by $h$ coefficient matrix of
rank greater than $k$, by factoring any matrix of rank at most $k$
through such a $B$.

These statements also apply to the first $d$ convolution powers
of the **single** digit sequence of $\pi$, as in
[joint ranks](20261228-joint-ranks.md). Here the $j$th entry is
$[X^n]\,(\sum_{i\ge0}d_i(\pi)X^i)^j$. The assertion for $k=d$ in the
digit example follows already from joint ranks. The gain for $k<d$
is the projected width $kh$ with no restrictions on the projection.
[Mixture rank](20261229-mixture-rank.md) treats shifts of one digit
stream.

For (1) a recurrence of order $q$ on the $N$ terms means that
$y_{n+q}=c+\sum_{j<q}u_j y_{n+j}$ for $s\le n<s+N-q$.
Above the proposed order by a fixed fraction of $N$, the $q$ rows
indexed by $j<q$ span all $k(N-q)$ columns by the tall assertion
applied with $m=q,h=N-q$. Below it by such a fraction, difference
the equations to obtain a nonzero relation among $q+2$ rows
of width $k(N-q-1)$, contradicting the wide assertion.

## A matrix criterion

Use polynomially bounded integer streams $x_{j,n}$ with
$\sum_{n\ge0}x_{j,n}b^{-n-1}=f_j(\pi)$ for fixed rational functions
$f_j\in\mathbb Q(T)$. For the examples take
$T^{a_j}-\lfloor\pi^{a_j}\rfloor$ or
$b^{j-1}(T-\lfloor\pi\rfloor)^j$. Fix $u,k\ge1$ and form
$$
    Y_n=\sum_j x_{j,n}B_j,\qquad A(T)=\sum_j f_j(T)B_j,
    \qquad B_j\in\mathbb C^{u\times ku}.
$$
Assume the following square matrix is invertible over
$\mathbb C(T_0,\ldots,T_k)$ in independent variables,
$$
   \mathcal S_A=
   \begin{pmatrix}
        A(T_0)&-I_u\\
        A(T_1)&-I_u\\
        \vdots&\vdots\\
        A(T_k)&-I_u
   \end{pmatrix}.                                               \tag{2}
$$
Then the $um$ by $kuh$ block Hankel matrix
$(Y_{s+i+j})_{0\le i<m,\,0\le j<h}$ has full column or row rank
under exactly the respective margins above, uniformly in all such
$B_j$. Without a margin its rank is $u\min(m,kh)-o(N)$ by trimming.
The tall conclusion remains valid with $u$ extra constant columns, one per block row coordinate. Indeed taking differences of a nonzero relation with
constants produces a homogeneous relation of width $h+1$ on $m-1$
starts, with a nonzero polynomial part.

For $u=1$ the criterion holds for every indicated projection, since
the $k$ entries of $A(T)$ and 1 are independent over $\mathbb C$.
Their evaluation vectors span $\mathbb C^{k+1}$, proving (2).
For a separate example with $u=2,k=1$, set
$$
            Y_n=\begin{pmatrix}
                 d_n(\pi)&d_n(\pi^2)\\
                 d_n(\pi^2)&d_n(\pi^3)
               \end{pmatrix}.
$$
The determinant of $A(T)-A(U)$ is $-TU(T-U)^2$, so the square block
matrix has rank $2N-o(N)$ on $m=h=N$. In particular two common real
filters $P,Q$ of degrees below $(1-\epsilon)N$ cannot make both
$P(E)d(\pi)+Q(E)d(\pi^2)$ and $P(E)d(\pi^2)+Q(E)d(\pi^3)$ constant
on the same $N$ consecutive starts unless both filters vanish.
Here $E$ denotes forward shift.

The graph viewpoint comes from
[Hong–Li, arXiv:2612.32774v1, Theorem A, p. 2](https://arxiv.org/pdf/2612.32774v1#page=2).
Their stated theorem concerns a fixed algebraic matrix.
We use (2) to control graph intersections for moving coefficients.
The arithmetic input is the
[integer Subspace Theorem for curve periods](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200),
with rational coordinate forms at primes dividing $b$.

## Reducing to small integer blocks

Suppose a rank assertion fails infinitely often, starting with the
homogeneous statement. Write the matrix or its transpose as
an $M$ by $H$ array of blocks, choosing the orientation with a
nonzero column kernel. Thus
$$
\begin{array}{c|c|c|c}
 & M & H & \text{margin}\\ \hline
\text{original} &m&h&M-kH\ge\epsilon N\\
\text{transpose}&h&m&kM-H\ge\epsilon N .
\end{array}
$$
Enlarge $H$ by $a=\lfloor\epsilon N/(4(k+1))\rfloor$ and shorten
$M$ by $a$. The $a+1$ shifts of the relation are independent, by
viewing its column coefficients as one nonzero vector polynomial.
Keep the letters $H,M$ for the changed sizes. The margins now
hold with $\epsilon/2$.

Apply the [small rank specialization](20261229-small-rank-point.md)
to the oriented enlarged array with parameters all entries of the
$B_j$, allowing a loss of at most $a/2$ in nullity (take a fixed
sufficiently small fraction of $N$). Preserve a nonzero coefficient
in the numerator of $\det\mathcal S_A$ after clearing the fixed
rational-function denominators. Thus (2) still holds and the
parameters lie in a common number field of bounded degree $D$ with
heights $O(\log N)$. Use the
[integer multiplication matrices](20261229-mixture-rank.md#integer-matrices-for-the-weights)
in a common rational basis, with a common clearing scalar.
The resulting integer blocks have polynomial size. The column
nullity is multiplied by $D$ on restriction of scalars. Condition
(2) remains true with $u$ replaced by $uD$, since over the complex
numbers the multiplication representation splits into all the
embeddings. Each copy has the nonzero determinant coefficient
preserved under that embedding and the same common nonzero scaling
on all its $A$ entries. Transposing the restricted blocks, if
needed for the transpose orientation, preserves the corresponding
rank by transposing the entire array. Fix $D$ along a subsequence
and absorb it in $u$.

The resulting column kernel contains a nonzero integer vector
polynomial $Q(X)$ of degree $<H$ and height at most $b^{\sqrt N}$.
Indeed feed integer lists in $[0,\lfloor b^{\sqrt N}\rfloor]$ to a
basis of the rows. The rank deficiency is $\gg N$ and each output
has at most $b^{\sqrt N+O(\log N)}$ values, so two lists coincide
on the basis. Write $\widetilde Y_n=Y_n$ or $Y_n^t$ according to
orientation and likewise $\widetilde A$. We have
$\sum_{j<H}\widetilde Y_{s+i+j} Q_j=0$ for $0\le i<M$.
If $Q(b)=0$, divide all entries by $X-b$. The coefficients stay
integral and no larger in absolute value by solving from the
constant coefficient. The new outputs satisfy $v_{i+1}=bv_i$
for $0\le i<M$ and $|v_M|\le b^{o(N)}$. As $M\gg N$, this forces
$v_0=0$ and all the equations persist. Repeat until $Q(b)\ne0$.
Summing the equations with weights $b^{-i-1}$ and bounding the
tail yields integer vectors $z=b^sQ(b)\ne0$ and $p$ with
$$
  |z|,|p|\le b^{s+H+o(N)},\qquad
               |\widetilde A(\pi)z-p|\le b^{-M+o(N)}.           \tag{3}
$$
Indeed shifting each integer stream by $s+j$ multiplies its value
by $b^{s+j}$ modulo integers, and the block matrices are integral.

## Intersections with the moving graph

Pass to a further subsequence where each rational polynomial
expression in the entries $g$ of the integer $B_j$ and in $z,p$
is eventually zero or eventually nonzero. This is possible by
countability. Modulo eventual equality the resulting sequence
ring is a domain. Use its fraction field, and within it
$K=\mathbb Q(g)$. Every fixed nonzero element of $K$ has rational
values of height $O(\log N)$ on this subsequence. Condition (2)
persists over $K(T_0,\ldots,T_k)$ by clearing the fixed denominators
and using the finitely many determinant coefficients.

Choose a maximal $K$-independent sublist of the entries of $z$,
then complete to a basis of the span of $z,p$ with entries of $p$.
Let the sizes of these two lists be $r,l$, respectively, and put
$t=r+l$. In this basis the coordinate column $(z,p)$ is represented
by a matrix $U$ over $K$ with $t$ independent columns. Its $z$
rows vanish on the last $l$ columns and its selected $p$ rows give
the last $l$ coordinate rows.

Write $\kappa$ for the rank over $K(T)$ of
$$
                [\widetilde A(T),-I]U .
$$
It is at least $l$ by the selected $p$ rows. We also have
$$
 \kappa\ge t/(k+1)\quad\text{in the original orientation},
 \qquad \kappa\ge kt/(k+1)\quad\text{in the transpose}.            \tag{4}
$$
In the original case stack the $k+1$ matrices in independent
variables. The rank of the stack is $t$ by (2). In the transpose
case the $k+1$ graph subspaces
$\{(x,A(T_i)^t x)\}$ are in direct sum over the common rational
function field. Indeed the matrix whose columns concatenate their
bases is $\mathcal S_A^t$ up to swapping block rows and a sign.
Each graph meets the image of $U$ in dimension $t-\kappa$, proving
$(k+1)(t-\kappa)\le t$.

## From moving to fixed linear forms

Take $\kappa$ independent rows of the symbolic error matrix.
Multiply by a common nonzero polynomial in $g$ clearing all $K$
denominators in $U$. The entries are now combinations of monomials
in $g$ of degree at most some fixed $a_0$, with coefficients in
$\mathbb Q(T)$. Let $V_j$ be the rational span of monomials of
degree at most $j$ in $g$ as sequences, $v_j=\dim V_j$.
Choose nested monomial bases. For arbitrarily small fixed $\eta>0$
we can fix $j$ with $v_{j+a_0}\le(1+\eta)v_j$, by polynomial growth.

Use the integer coordinates consisting of all products of the $t$
chosen entries of $z,p$ by the basis monomials for $V_{j+a_0}$.
These $t v_{j+a_0}$ sequences are rationally independent by
construction. Multiply the cleared error rows by every basis
monomial of $V_j$. They are now $\kappa v_j$ fixed linear forms
on these coordinates with coefficients in $\mathbb Q(T)$.
They are independent there. Indeed a dependence grouped by the
selected error rows would give a relation over $K(T)$, forcing
all grouped coefficients to vanish. The basis monomials remain
independent over $\mathbb Q(T)$ since $T$ is an indeterminate.
Specialization at $\pi$ preserves a nonzero minor by transcendence.

Use these forms at infinity, completing by coordinate forms.
At each prime dividing $b$ use all coordinate forms. Each of the
$r v_{j+a_0}$ coordinates coming from $z$ is divisible by $b^s$.
Consequently (3) bounds the base-$b$ logarithm of the product
of all the absolute values by
$$
 t v_{j+a_0}H + l v_{j+a_0}s
             -\kappa v_j(s+H+M)+o(N).
$$
With $v_{j+a_0}$ replaced by $v_j$, the $s$ term is nonpositive
because $\kappa\ge l$. By (4) the remaining terms are at most
$-t v_j\epsilon N/(2(k+1))$ in either orientation.
Since $H,s=O(N)$, choosing $\eta$ sufficiently small retains a
fixed negative multiple of $N$. The integer vectors have size
$b^{O(N)}$. The cited Subspace Theorem gives a fixed rational
dependence along an infinite subsequence, contrary to stabilization
and independence. In dimension one the product formula gives the
contradiction directly. This proves the criterion.

The argument uses transcendence and the Subspace Theorem over
$\mathbb Q(\pi)$. It does not force any particular recurrent digit
or a fourth pair. In particular the
[sparse control](20261227-sparse-subspace.md) with the same arithmetic
input for its own field still passes the rank test.
