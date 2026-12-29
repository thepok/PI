# A uniform approximation estimate for moving matrices

**Label** — `proof sketch`. Fix an integer base $b\ge2$ and a finite
set of primes $S$. Use the [integer Subspace Theorem for curve
periods](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200).
The inputs below are ordinary rationals and integers. No Subspace
Theorem over varying number fields is required.

Let $\mathcal R$ consist of sequences of bounded sums of rational
$S$-units of logarithmic height $O(N)$ times rational factors of
logarithmic height $o(N)$. The bounds on term counts can depend on
the sequence. Take a fixed-size square matrix $M$ with entries in
$\mathcal R$, invertible with
$\|M^{-1}\|\le b^{o(N)}$ in the ordinary archimedean norm.
Let $q\ne0,p$ be integer columns of that size with
$H=\|q\|_\infty\le b^{O(N)}$. Then
$$
                \|\pi Mq-p\|_\infty\ge H^{-1}b^{-o(N)}.          \tag{1}
$$
This is a sup norm of a vector, with arbitrary integer corrections
$p$. For example one can take $M=\sum_i b^{s_i} M_i$ with boundedly
many terms, nonnegative $s_i=O(N)$, $S$ containing the prime divisors of $b$,
and rational matrices $M_i$ of
sublinear logarithmic height and the indicated inverse bound. The
exponent of $H$ is one regardless of dimension and term count.
It is sharp even for a fixed identity matrix by ordinary rational
approximation to $\pi$.

## The coefficient field along a bad subsequence

Suppose instead the left side is below $H^{-1}b^{-\epsilon N}$
for some fixed $\epsilon>0$ infinitely often. All the entries of
$p$ then have logarithmic height $O(N)$. Fix a finite list of
generators $g$ for the entries of $M$, each a rational $S$-unit
times a small rational as above. Work along a subsequence on which
each fixed rational polynomial expression in $g,p,q$ either vanishes
eventually or is eventually nonzero with a limiting rate
$$
                     \lambda(a)=\lim N^{-1}\log_b|a|.
$$
This is possible by countability and the height bounds. Modulo
eventual equality the ring is a domain. Use the same rate on
fractions and set $\lambda(0)=-\infty$. Rates add under products
and the rate of a sum is at most the maximum. Use the maximum entry
rate for a matrix or vector. Write $K=\mathbb Q(g)$ inside this
fraction field. All uses of independence over $K$ refer to sequences.

Write $V_l$ for the rational span of monomials in $g$ of degree
at most $l$ and $h_l=\dim V_l$. For any fixed $a$ and $\eta>0$
we can take $l$ so that $h_{l+a}\le(1+\eta)h_l$ by polynomial
growth. Use nested monomial bases. By the
[monomial rate estimate](20261229-reused-coefficients.md#monomials-and-rates)
a nonzero rational combination of basis monomials has rate equal to
the largest participating rate. This uses the Subspace Theorem on
the monomials, with the small rational denominators cleared.

## Two choices of basis

Let $r\ge1$ be the dimension over $K$ spanned by the entries of
$q$. Choose a basis $q^*$ from those entries with maximal determinant
rate relative to any initial basis. Then
$$
                      q=U q^*,\qquad \lambda(U)\le0
$$
by Cramer's rule, and $U$ contains the identity among its rows.
Now work modulo that span and choose in the same manner a basis
$p^*$ of the images of the entries of $p$. If its size is $s$, write
$$
                   p=V p^*+Bq^*,\qquad \lambda(V)\le0.
$$
Here $U,V,B$ are over $K$ and $V$ contains the identity among its
rows. There is no bound needed on the fixed rate of $B$.

If $s<r$, there is an $(r-s)$-row matrix $R$ over $K$ such that
$$
          RV=0,\qquad \lambda(R)\le0,\qquad
          \lambda(y R M U)\ge\lambda(y)                          \tag{2}
$$
for every row $y\in K^{r-s}$. To see this, put $A=M U$. It admits
a left inverse of rate at most zero by projecting $M^{-1}$ onto
the identity rows of $U$. Extend the columns of $V$ by the
standard coordinate vectors at the nonpivot rows. Both the resulting
square matrix and its inverse have rate at most zero. In these
coordinates write $A$ with upper $s$ rows $A_1$ and lower rows $A_2$.
There are still left inverse blocks of rate at most zero, so
$L_1A_1+L_2A_2=I_r$.

Choose $r-s$ independent rows $Z$ annihilating $L_1$, normalized
to contain an identity submatrix and have rate at most zero using
a maximal-rate minor. Then $ZL_2A_2=Z$. Use $ZL_2$ composed with
the lower-coordinate projection in the new coordinates as $R$.
Thus $RMU=Z$, proving (2). This also works for $s=0$.

## Rational coordinates and the places

Choose a fixed nonzero polynomial $D$ in $g$ clearing denominators
of $R$ and $RB$, if needed. Let $a$ be a sufficiently large fixed
integer to cover the degrees of the entries of $M,DRM,DRB$.
For $l$ large take a rational basis of the span of
$$
          w q_j,\qquad w\in\text{the basis of }V_{l+a},
$$
choosing from this list. Its size $n_q$ satisfies
$$
              r h_l\le n_q\le r h_{l+a+c}
$$
for a fixed $c$, since clearing one common polynomial denominator
of $U$ embeds this span in the sum of $r$ spaces of monomials of
degree at most $l+a+c$ times the entries of $q^*$.
Add the $s h_l$ coordinates $v p_i^*$ for the basis monomials
$v$ of $V_l$. These are independent modulo the preceding span
by the choice of $p^*$.

Clear a common denominator of these rational coordinates. It has
an $S$-part of logarithmic size $O_l(N)$ and a remaining part
of logarithmic size $o_l(N)$. This gives integer vectors of size
$b^{O_l(N)}$. Use coordinate forms at the primes of $S$. For a
coordinate $wq_j$ the product with its ordinary coordinate at
infinity costs at most $H b^{o_l(N)}$ since the smooth factors
cancel. For $v p_i^*$ replace its archimedean form by
$v(p_i^*-\pi (M q)_j)$ with $j$ the corresponding original index.

Here and below forms on the cleared vector acquire the same
common denominator. This replacement is triangular with diagonal
one in the $p^*$ coordinates. Its product with the finite factors
costs at most
$$
                      H^{-1}b^{-\epsilon N+o_l(N)}.
$$
This suffices already for $s\ge r$.

## Additional replacements when $s<r$

For each basis monomial $v$ of $V_l$ take all $r-s$ rows
$$
                   vD R(p-\pi M q)
                   =vD R Bq^*-\pi vD R M q .                   \tag{3}
$$
These are fixed linear forms on the rational $q$ coordinates alone.
We can replace $(r-s)h_l$ of their archimedean coordinate rows by
(3), with each new row paired to a column $wq_j$ satisfying
$$
                       \lambda(w)\ge\lambda(v)+\lambda(D).        \tag{4}
$$
Indeed order the monomials $v$ by decreasing rate. At a threshold
$\tau$, take the rows with $\lambda(v)\ge\tau$ and the columns
with $\lambda(w)\ge\tau+\lambda(D)$. The rational matrix of the
**coefficients of $\pi$** in (3) still has full row rank on these
columns. Otherwise some nonzero rational combination, grouped into
a row $y$ of combinations of the selected $v$, would express
$D y R M q$ using lower columns only. In the $q^*$ basis its
coefficient vector has rate at least $\lambda(D)+\tau$ by (2)
and the monomial rate estimate. A lower column has strictly
smaller coefficient rate since $\lambda(U)\le0$, a contradiction.

Extend a pivot set one threshold at a time for this rational
coefficient matrix. Previously independent columns remain independent
on adding rows. This supplies a full minor with (4). In the actual
matrix the corresponding determinant has this nonzero leading
coefficient as a polynomial in $\pi$, so is nonzero by transcendence.
Together with the $p^*$ replacements this gives independent forms.

Each row in (3) has absolute value before clearing bounded by
$|vD|H^{-1}b^{-\epsilon N+o_l(N)}$. Paired with the finite
factors of the removed coordinate, it therefore costs at most
$H^{-1}b^{-\epsilon N+o_l(N)}$ by (4) and integrality of $q_j$.

In both cases we have made at least $r h_l$ replacements and
at most $n_q$ unreplaced coordinate factors remain. The full
product is at most
$$
     H^{r(h_{l+a+c}-h_l)} b^{-\epsilon N r h_l+o_l(N)}.
$$
Fix $l$ with dimension ratio close enough to one in terms of
$\epsilon$ and the given height bound on $H$. This is exponentially
small. The forms have coefficients in $\mathbb Q(\pi)$ at infinity
and are rational at the finite places. The cited theorem contradicts
the rational independence of the coordinate sequences, since
a fixed rational dependence even on an infinite subsequence
contradicts the initial stabilization. Dimension one follows
directly by the product formula. This proves (1).

## Affine terms and smaller costs

In (1) one can replace $H$ **on the right hand side only** by
$$
     H_S=\max\big(\{1\}\cup\{c_S(q_j):q_j\ne0\}\big),
     \qquad c_S(z)=|z|\prod_{\ell\in S}|z|_\ell.
$$
Indeed, the ordinary and finite factors for each untouched
$w q_j$ together cost at most $c_S(q_j)b^{o_l(N)}$. Use $H_S$
in the assumed smallness and all product bounds, retaining the
original height bound throughout.

One can also replace $Mq$ by $T=Mq+u$ with $u$ a vector over
$\mathcal R$, provided $T$ is a nonzero **integer** vector.
Here allow $q=0$ and use $H=\max(1,\|q\|_\infty)$. Include the
generators for $u$ as well. Choose the $q$ basis modulo $K$,
and the $p$ basis modulo $K$ plus the span of $q$. Thus
$q=Uq^*+u_0$ and $p=Vp^*+Bq^*+p_0$ for vectors $u_0,p_0$ over
$K$. For $r>0$ the same projections give (2). Include first the
entire monomial basis of $V_{l+a}$ as coordinates, of total cost
$b^{o_l(N)}$, before choosing the $n_q$ further coordinates.
Clearing a common denominator of $U,u_0$ now gives
$$
       r h_l\le n_q\le(r+1)h_{l+a+c}-h_{l+a}.
$$
Include $R p_0$ in the denominator clearing for $D$, and enlarge
$a$ to cover $u,DRu,DRp_0$. Use the residual $p-\pi T$ in all
replacements. The rank test for (3) on the $q$ columns still
works after projecting away the monomial coordinates, since the
coefficient vector on $q^*$ is unchanged. The additional cost
exponent $h_{l+a+c}-h_{l+a}$ is absorbed by the same slow growth.

For $r=0$ every entry of $T$ belongs to $K$. Write a nonzero
entry as $F/G$ with $F,G$ polynomials in the generators, and
let $p_j$ be its corresponding correction. In a hypothetical
failure, $\max(1,|p_j|)\asymp |F/G|$. Apply the
[reused coefficient bound](20261229-reused-coefficients.md#one-product-for-a-common-denominator)
to $F,p_jG$, whose only possible nontrivial literal cofactor
comes from $p_j$. This gives
$$
   |\pi F/G-p_j|\ge |F/G|\max(1,|p_j|)^{-1}b^{-o(N)}
$$
and rules out that failure.
