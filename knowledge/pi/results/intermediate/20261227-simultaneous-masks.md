# Simultaneous targets on linearly many occurrence masks

**Label** — `proof sketch`, using Darling's Theorem B as in
[shifted-block separation and coverage](20261227-shifted-blocks.md).
Write $d_n$ for the fractional decimal digits of $\pi$, indexed
from zero. For a finite word $w$, let
$$
 Y_w(i)=\sum_{j\ge0}\mathbf1_{\{w\text{ starts at }i+j\}}10^{-j-1},
 \qquad x_i=\{10^i\pi\}.
$$

## Result

Fix $\eta,\alpha,\beta>0$ and $\delta\ge0$ with
$\alpha+\max(\beta,\delta)<\eta$. The first argument treats the
range $\alpha+\beta+\delta<\eta$. The last section gives the full range.
Set $S=\lfloor\delta i\rfloor$, $A=\lfloor\alpha i\rfloor$,
$T=S+A$ and $B=\lfloor\beta i\rfloor$. There is a sequence
$K_i=o(i)$ depending only on $\eta$ such that the following holds
for every sufficiently large $i$.

Partition the integer offsets $[S,T)$ into any consecutive blocks
$[l,r)$. For each block take the word $w_r$ beginning at $i+r-1$
of **any** length at least $K_i$. Prescribe

* $r-l$ leading decimal digits of $\{mY_{w_r}(i)\}$ for each block,
* $B$ leading digits of $\{m x_i\}$, the digits of $m\pi$ at offset $i$.

For any interval of $M\ge10^{\eta i}$ consecutive integer multipliers
the number satisfying **all** prescriptions is
$$
 M\,10^{-A-B}\big(1+O(10^{-ci})\big)
$$
for some $c>0$ depending only on the four fixed parameters.
All targets may include leading zeros. More generally one may use
arbitrary half-open circle arcs of the corresponding lengths.
The error is uniform over the partition, word lengths, targets
and starting multiplier.

Singleton blocks give $A$ distinct masks with independently prescribed
first digits and one common multiplier. Taking $\delta=0$ allows
$\alpha+\beta$ arbitrarily close to $\eta$. At $M=\lceil10^{\eta i}\rceil$
the counting bound would preclude all targets if $\alpha+\beta>\eta$.

The [individual occurrence-mask estimates](20261227-occurrence-masks.md)
apply simultaneously to many masks but concern one marginal at a time.
The [shifted-block coverage estimate](20261227-shifted-blocks.md)
controls one sum with a fixed number of coefficients. Here the number
of mask restrictions on a single multiplier can grow linearly in $i$.
The masks are selected by their actual first occurrence at specified
offsets. The argument does not give a logarithmic upper bound on
$K_i$, prescribe the words occurring in $\pi$, or select $m=1$.

## A first occurrence fixes a multiplier grid

Put $P=\lceil(2\eta+2)i\rceil$ and take $K_i$ one larger than the
longest common prefix of any two digit tails starting at distinct
positions in $[i,i+P)$. This is $o(i)$ by the
[two-shift estimate](20261227-shifted-blocks.md#separation).
Indeed a match of length $\epsilon i$ would give
$\|(10^n-10^{n'})\pi\|\le10^{-\lfloor\epsilon i\rfloor}$,
contrary to that estimate with coefficient sizes one and exponent
$\epsilon/2$. Consequently all selected words have distinct prefixes
of length $K_i$, and
$$
 Y_{w_r}(i)=10^{-r}+\theta_r,\qquad 0\le\theta_r\le10^{-P}/9 .
$$

First assume $\alpha+\beta+\delta<\eta$. Fix $\beta<\mu<\eta-\alpha-\delta$ and take
$Q=\lfloor10^{\mu i}\rfloor$, $N=10^T Q$. First count within
an arbitrary interval $m=m_0+u$, $0\le u<N$. For each block
the mask phase is exactly
$$
 m_0Y_{w_r}(i)+u\theta_r+u/10^r .
$$
At each $u$ test the entire grid of phases obtained by replacing
the last term by $j/10^r$, $0\le j<10^r$. As $u$ increases the
common translation moves monotonically by at most
$N10^{-P}/9<10^{-T}$. Each of the two arc endpoints can therefore
change the grid membership at most once. This works for arbitrary
$m_0$ since its contribution is kept exact. Cutting at every change
for every block gives at most $2A+1$ consecutive pieces.

On any one piece the tests thus specify fixed residue sets, evaluated
at $j=u\bmod10^r$. Start with all $10^S$ residues modulo $10^S$.
For a block $[l,r)$,
each surviving residue modulo $10^l$ has $10^{r-l}$ extensions
modulo $10^r$. Their phase values are an equally spaced circle
grid, so exactly one lies in the arc of length $10^{l-r}$.
Induction leaves exactly $10^S$ admissible residues modulo $10^T$,
even for $S=0$.

## The remaining digits control the $\pi$ target

For each retained residue $u_0$ in $[0,10^T)$, write
$u=u_0+10^T j$. On one piece the admissible $j$ form a consecutive
interval. Then
$$
 m x_i\equiv(m_0+u_0)x_i+j x_{i+T}\pmod1 .
$$
Fix $\beta<\nu<\mu$ and split the $j$ interval into batches of length
$Q_0=\lfloor10^{\nu i}\rfloor$ with at most one shorter remainder.
Use the [real-phase version of coverage](20261227-shifted-blocks.md#simultaneous-targets-at-nearly-the-average-spacing)
with one coefficient, scale $i$, exponent $\nu$, offset $i+T=O(i)$
and target exponent $\beta<\nu$. Absorb the translation and the
batch start into the target arc. Each full batch contributes
$Q_0 10^{-B}(1+O(10^{-c_1i}))$ for some $c_1>0$. Extending the
remainder to a full batch bounds its contribution by $O(Q_0 10^{-B})$.

On a piece of length $U$ each retained residue contributes
$U/10^T+O(1)$ indices before testing the $\pi$ target. Summing over
the pieces and the $10^S$ residues per piece therefore gives
$$
 N10^{-A-B}(1+O(10^{-c_1i}))
 +O((2A+1)10^S Q_0 10^{-B}).
$$
The last error relative to the main term is $O((2A+1)Q_0/Q)$,
exponentially small.

Split the original interval into intervals of length $N$ and one
possible remainder. Extend the remainder to a full interval to
bound its contribution by $O(N10^{-A-B})$. Since
$N/M\le10^{-(\eta-\mu-\alpha-\delta)i}$ this preserves an
exponentially small relative error. The proof uses only the cited
separation estimates and hence is compatible with the
[three-pair control](20261227-sparse-subspace.md).

## Free lower digits need not reduce the target length

**Label** — `proof sketch`. In the preceding theorem one can replace
$\alpha+\beta+\delta<\eta$ by the two separate conditions
$$
 \alpha+\delta<\eta,\qquad \alpha+\beta<\eta .
$$
We may assume $\delta>0$. Choose $0<\mu<\eta-\alpha-\delta$ with
$\delta+\mu>\beta$, and keep $P,Q,N$ and the same division into
pieces. The estimates on the mask grids are unchanged.

On each piece the final $10^S$ allowed residues are a union of
at most $A+1$ integer intervals in $[0,10^T)$. Indeed at the step
$[l,r)$ the shifted grid selects a cyclic interval of $10^l$
consecutive residues modulo $10^r$. Passing from a residue modulo
$10^l$ to its unique representative there amounts to cutting
$[0,10^l)$ at one position and translating the two parts by
multiples of $10^l$. To see this, list the cyclic interval starting
at a representative $b\in[0,10^r)$. The cut is at $b\bmod10^l$,
and any wrap at $10^r$ also occurs at a multiple of $10^l$.
At most one previously retained interval splits. Start with one
interval at step $S$.

Write $u=a+10^T j$ with $0\le a<10^T$ and $0\le j<Q$. Intersect
each allowed $a$ interval times $[0,Q)$ with the piece in $u$.
There is a rectangle for the complete rows of $j$, and at most
two partial rows, themselves rectangles. Over all pieces we obtain
$O((A+1)^2)$ disjoint integer rectangles. Their side lengths are
at most $10^S$ and $Q$. Before imposing the $\pi$ target the total
number of lattice points is $10^S(Q+O(A+1))$, by counting each
allowed residue on each piece as before.

On each rectangle we test
$$
 a x_i + j x_{i+T}\pmod1
$$
against an arc of length $10^{-B}$, absorbing $m_0x_i$ into the arc.
Here is the [shifted-block lattice argument](20261227-shifted-blocks.md#simultaneous-targets-at-nearly-the-average-spacing)
with unequal sides and an absolute error that also covers short rows.
Choose $\lambda>0$ with
$$
 \lambda<\min(\delta,\mu),\qquad 3\lambda<\delta+\mu-\beta .
$$
Put $U=10^{(\delta-\lambda)i}$ and $V=10^{(\mu-\lambda)i}$.
Use the determinant-one lattice of points
$$
 (a/U,j/V, UV(a x_i+j x_{i+T}-p)),\qquad a,j,p\in\mathbb Z .
$$
For every small fixed $\epsilon>0$ its shortest nonzero sup norm is
at least $10^{-\epsilon i}$ for large $i$. Indeed any shorter
vector has $(a,j)\ne(0,0)$ and $a+10^T j\ne0$ since $|a|<U<10^T$.
In [Darling's estimate](20261227-shifted-blocks.md#separation)
use the nonzero terms among $a10^i,j10^{i+T}$. The product of
the cofactors is at most $UV$ and the height is $10^{O(i)}$, so
$\|a x_i+j x_{i+T}\|>10^{-\epsilon i}/(UV)$, a contradiction.

By the same successive-minima and cell argument, the lattice count
is bounded by the volumes after expanding or contracting each face
by at most $3\cdot10^{2\epsilon i}$. A contracted box with an empty
side has volume zero. For our rectangle scaled by $1/U,1/V$ and
the lifted arc scaled by $UV$, the first two side lengths are at most
$10^{\lambda i}$, and the third is
$UV10^{-B}\ge10^{\lambda i}$. Hence, taking $2\epsilon<\lambda/2$,
the absolute error from rectangle area times $10^{-B}$ is
$$
 O\big(10^{2\epsilon i}10^{\lambda i} UV10^{-B}\big)
 =O\big(10^{-\lambda i/2}10^S Q10^{-B}\big).
$$
This remains exponentially small relative to the total main term
after summing over the polynomial number of rectangles. The final
remainder of the multiplier interval is handled as before.
