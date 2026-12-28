# Alternating binary positions in the decimal index

**Label** — `proof sketch`, using the [integer Subspace Theorem for
curve periods](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200).
No local formalization. Index the fractional digits from zero.

Put $A_m=\{\sum_{j<m}e_j4^j:e_j\in\{0,1\}\}$ and $B_m=2A_m$.
Each $0\le u<4^m$ decomposes uniquely as $u=a+c$, $a\in A_m,c\in B_m$.
For the decimal digits of $\pi$, the following matrix has real rank
tending to infinity, uniformly for $0\le s\le C4^m$:
$$
                   (d_{s+a+c})_{a\in A_m,c\in B_m}.             \tag{1}
$$
This excludes for instance any three-pair tail whose isolated digit
is determined by a fixed finite table of a color of the even binary
places of the index and a color of its odd binary places. Both colorings
are completely arbitrary. The result holds on translated windows and
the colorings can even change between windows. For a fixed rank bound,
the minimum number of individual entry changes needed to reach that
rank tends to infinity too, since each change costs at most one rank.
For a fixed coloring model on a tail, this gives $\omega(\log N)$
digit disagreements through $N$, by summing disjoint windows at
relative starts $4^m$ where the high binary places are fixed.
If the coloring uses the absolute index on an arbitrarily translated
window, restrict to an aligned subwindow of length $4^{m-1}$ inside
it. This fixes the high bits and the shift bound still holds with
a larger constant.

The assertion holds in any fixed integer base $b\ge2$, simultaneously
for **every nonzero real linear combination** of the digit streams
of $\pi,\pi^2,\ldots,\pi^t$ with $t$ fixed. The coefficients may
change with the window. More generally take real curve periods
$\alpha_1,\ldots,\alpha_t$ linearly independent together with one
over the algebraic numbers. The periods can be algebraically dependent.


For the individual digit stream, the rank diverges uniformly over
all fields of characteristic zero or prime characteristic $p\ge b$.
Indeed a matrix over an alphabet of $b$ digits with rank $r$ in
such a field has at most $b^r$ distinct rows by projection on $r$
independent columns. Thus its real rank is at most $b^r$ too.
For a three-pair tail recoded by its marker bit the same conclusion
holds in every characteristic, since recovering the digit stream
from the bits increases real rank by at most one.

## Polynomial separation at distinct late starts

Let $u_1<\dots<u_k\le CL$ be integers with $u_1\ge\epsilon L$ and
all gaps at least $\epsilon L$. Put $x_{ij}=\{b^{u_i}\alpha_j\}$.
For fixed $k,t$, every nonzero integer polynomial $P$ of bounded degree
and coefficient heights $b^{o(L)}$ satisfies
$$
                          |P(x)|\ge b^{-o(L)}.                  \tag{2}
$$
Here height means maximum absolute coefficient. The conclusion persists
for the normalized length-$L$ blocks $\lfloor b^Lx\rfloor/b^L$ by
rounding. The gaps need only separate **individual starts**, even if
many sums of starts coincide.

First note the [Taylor estimate](20261228-cauchy-rank.md#arithmetic-estimate-at-the-actual-tails)
gives (2) whenever the value is nonzero, even for
$P=\sum_{l=1}^v c_l P_l$ with fixed $c_l\in K=\mathbb Q(\alpha_1,\ldots,\alpha_t)$
and integer polynomials $P_l$ as above. Indeed use separate variables
$Z_{ij}$ and all coefficient vectors of
$$
 Q_l(Z)=P_l((b^{u_i}Z_{ij}-\lfloor b^{u_i}\alpha_j\rfloor)_{ij}).
$$
At each multi-index $a$ the coefficient is divisible by $b^{w_a}$
for $w_a=\sum_{ij}a_{ij}u_i$. Its matching Taylor coefficient at
$Z_{ij}=\alpha_j$ is at most $b^{w_a+o(L)}$. All these Taylor forms
are fixed over the curve-period field, triangular with diagonal one
in descending degree. On a minimal rational subspace supporting
infinitely many coefficient vectors take independent coordinate
forms greedily in that order. Their matching Taylor forms are a
basis on that space too. Replace one archimedean form by the
nonzero evaluation $\sum_l c_l Q_l(\alpha)$ keeping independence.
Use the selected coordinates at all primes dividing $b$. The
product is at most $|P(x)|b^{o(L)}$ by the divisibilities, while
the integral vectors have height $b^{O(L)}$. An exponential saving
contradicts the cited theorem by minimality, or the product formula
in dimension one.

It remains to exclude zero. Suppose a sequence of these evaluations
vanishes. Choose a transcendence basis for $K$ and extend the partial
derivations $\delta$ uniquely through its finite separable extension.
Differentiate the equality **in the field**, so all integer parts
are constants. The result is
$$
   (\delta_{\rm coeff}P)(x)+
   \sum_i b^{u_i} (D_{i,v}P)(x)=0,\qquad
   D_{i,v}=\sum_j v_j\partial_{X_{ij}},\quad v_j=\delta\alpha_j .
$$
Each parenthesized value is bounded by $b^{o(L)}$ and if nonzero
is bounded below by $b^{-o(L)}$ by the preceding paragraph, since
only fixed coefficients in $K$ are introduced. The largest nonzero
term would dominate. Hence vanishing is preserved eventually by
each operator separately. This property iterates for any fixed
finite list of operators. Commuting $\delta_{\rm coeff}$ with
$D_{i,v}$ gives $D_{i,\delta v}$.

The vectors $(\tau\alpha_j)_j$ for all **nonempty** words $\tau$
in the derivations span $K^t$. Otherwise their orthogonal complement
is nonzero and stable under every derivation by the product rule.
In its reduced row echelon basis each differentiated row stays in
the space but has zero pivot coordinates, so it vanishes. Thus each
basis entry is constant under all derivations, hence algebraic over
$\mathbb Q$ by characteristic zero. Such a row gives an algebraic
combination of the $\alpha_j$ killed by all derivations, contradicting
the hypothesis with one. For the powers of $\pi$ the first $t$
ordinary derivatives in $\pi$ already give a triangular basis.

Take a finite spanning list. All coordinate partial derivatives thus
preserve eventual vanishing. Applying derivatives through the fixed
degree bound forces the polynomial to be zero, a contradiction.

The same separation proof applies to integer streams $d^{(j)}_n$
growing as $b^{o(n)}$ whose sums $\sum_n d^{(j)}_n b^{-1-n}$
are the indicated periods up to integer constants. Use the
integer prefix of the series instead of the floor, so $x_{ij}$
is the series tail after shifting. The tails are $b^{o(L)}$
and truncation costs $b^{-L+o(L)}$, sufficient for every
fixed degree. Thus the characteristic-zero compression arguments
also apply, for example, to the convolution powers of the decimal
digit series $F(z)=\sum_{n\ge0}d_n z^n$ of $\pi$. Take
$d_n^{(j)}=[z^n]\,z^{j-1}F(z)^j$ so that $\alpha_j=(\pi-3)^j$.

## Compressing the two index sets separately

Fix the desired rank $r$. Choose $f$ fixed and large so that $A_f$
and $B_f$ admit $t$ disjoint groups of $r$ rows and $r$ columns,
all row indices positive. Put $L=4^{m-f}$. On group $q$ take as
entries the normalized length-$L$ blocks at
$$
                    s+L(a+c),\qquad a\in A_f,\ c\in B_f.
$$
All $tr^2$ starts are distinct, at least $L$ and mutually separated
by at least $L$. For stream $j$ write the resulting square matrix
as $W_{qj}$. These matrices are compressions of (1). Indeed for
low parts $a'\in A_{m-f}$ and $c'\in B_{m-f}$, the weight of the entry
at $(La+a',Lc+c')$ is $b^{-1}b^{-a'}b^{-c'}$, a product of row and
column weights. Thus compression does not increase rank.

For $t=1$ the determinant is nonzero by (2). For the simultaneous
statement form the $t$ homogeneous polynomials
$$
              H_q(Y)=\det\Big(\sum_j Y_j W_{qj}\Big).
$$
At degree $D=t(r-1)+1$ their multiples by degree-$(D-r)$ monomials
span all degree-$D$ forms. Indeed this is true formally at the
specialization $W_{qj}=\mathbf1_{q=j}I_r$, since every monomial at
degree $D$ contains some $Y_j^r$. Hence a maximal minor of this
coefficient matrix is a nonzero integer polynomial in the block
entries. By (2) that minor remains nonzero on the actual blocks.
The $H_q$ have no common nonzero root, establishing (1).

## Different partitions in the same sum

A stronger conclusion allows each summand to choose its own
partition of the bits. Use a word of length $2^m$ at $0\le s\le C2^m$.
Write $d^{(j)}$ for the individual streams above.
Fix integers $f,\ell,R$ with $1\le 2\ell\le f$, $R\ge1$.
For each $r$ partition the $m$ index bits into $A_r,B_r$ so
that at least $\ell$ of the **most significant $f$ bits**
belong to each side. The partitions may depend on $m,s$.
The values of the following expression may be arbitrary complex
numbers, with each factor an arbitrary table on its indicated bits:
$$
       \sum_{r=1}^R U_r(i|_{A_r}) V_r(i|_{B_r}),\qquad 0\le i<2^m .
$$
For all sufficiently large $m$, to obtain any nonzero linear
combination $\sum_j c_j d^{(j)}_{s+i}$ this way requires at least
$$
                   2^f-t-R(2^{f-\ell}+2^\ell-1)                   \tag{3}
$$
individual entry changes. The coefficient vector must be nonzero.
The bound is useful when its right side is positive.
For instance if $R$ is fixed and one can choose arbitrarily
large fixed $f$ with $\ell$ tending to infinity, the required
number of errors tends to infinity too.

To prove this, compress the bottom $m-f$ bits of the index with
weights $b^{-1-i_{\rm low}}$. This is a product over bits up
to a common factor. Each summand thus gives a product of two
tables on the top $f$ bits, with a total of at most
$2^{f-\ell}+2^\ell$ parameters. Each changed entry affects
only one compressed coordinate. Drop the first coordinate, leaving
$D=2^f-1$ normalized blocks of length $L=2^{m-f}$ in each stream
at starts $s+L,\ldots,s+DL$.

Suppose $E$ changes are made. Normalize one $c_j$ to one by
rescaling all terms. Also normalize a nonzero entry of the first
table in each compressed product to one using the opposite factor,
and represent a zero product with the opposite table zero.
Regard the other $t-1$ block streams as free. Solving for the
remaining stream would then parametrize all $tD$ coordinates
by polynomials over $\mathbb Q$ in at most
$$
          (t-1)D+(t-1)+R(2^{f-\ell}+2^\ell-1)+E
$$
variables. If $E$ is below (3) this is strictly less than $tD$.
There must be a nonzero integer polynomial relation on the image.
Indeed the monomials up to degree $d$ in the $tD$ outputs outnumber
the monomials in the inputs up to a constant times $d$ for large
$d$. There are only finitely many projected partitions, pivots
and error supports for these fixed parameters, independent of $m$.
Estimate (2) forbids all these relations on the actual blocks.
This proves (3). It even excludes limits of sums with the same
parameters, since polynomial zero sets are closed.

For a concrete consequence, consider a classifier for the isolated
digit of a putative three-pair tail. It computes a vector $u(a)$
from the even bits and a vector $v(c)$ from the odd bits, both
in a fixed Euclidean dimension and of norm at most one. Suppose
it outputs a bit from the sign of their inner product, with
absolute inner product at least a fixed $\delta>0$ on every input.
The maps can have arbitrary nonlinearity. Two different predicted
rows require vectors $u$ at distance at least $2\delta$. By packing
the unit ball there are only boundedly many different predicted
rows. This reduces to the finite-table obstruction above. A fixed
additive bias can be included by adding one coordinate and rescaling.
The argument needs the uniform margin and the separate inputs.


## A control beyond linear relations among any fixed number of shifts

Let $A=\bigcup A_m$, $B=2A$, and take independent fair bits
$U_a,V_c$ on those sets. Set
$$
                  y_{2(a+c)}=U_a V_c,\qquad y_{2n+1}=0 .
$$
Multiplication by two swaps the parity of binary places, so (1)
at $s=0$ has rank at most one for this word. Almost surely it has
exactly three recurrent pairs $00,01,10$ and factor complexity
$\exp(\Theta(\sqrt n))$ at length $n$. An aligned block of length
$2\cdot4^m$ depends on $2\cdot2^m$ independent bits. Every pattern
of these bits occurs on infinitely many such blocks by choosing
disjoint high coordinates in both sets. Nonzero binary outer products
distinguish both factors, giving the lower bound. Every arbitrary
block fits in two consecutive aligned blocks of comparable size,
giving the upper bound.

Yet almost surely for every fixed $t,C$ and all large $L$, the
length-$L$ words at **any** $t$ distinct starts $s_j\le CL$ give
the constant column and $t$ word columns of full rank. Indeed among
the rows $(y_{n+s_j})_j$, $0\le n<L$, each unit vector has probability
at least $2^{-2t}$ on rows with the corresponding parity. The active
coordinates are distinct edges of a bipartite graph. Set just the two
endpoints of the desired edge to one and the other involved bits to
zero. The zero vector has the same bound. Each bit participates in
$O_{C,t}(\sqrt L)$ rows because the opposite set has that many
indices in the range. Greedily choose $\gg_{C,t}\sqrt L$ independent
rows for each required vector. The failure probability is
$O_t(\exp(-c_{C,t}\sqrt L))$, summable even after counting all
$O_{C,t}(L^t)$ choices of starts. Apply Borel–Cantelli, then take
the countable intersection for integral $t,C$.

This excludes the indicated family of three-pair tails of $\pi$,
without deciding the unrestricted fourth-pair question.
