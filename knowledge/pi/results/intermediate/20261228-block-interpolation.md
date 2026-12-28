# Polynomial interpolation modulo powers of actual π blocks

**Label** — `proof sketch`. Fix an integer base $b\ge2$, a positive
integer $t$ and $C>0$. Read $t$ length-$L$ blocks of fractional
digits of $\pi$, at zero-based starts
$$
      0\le s_1<\cdots<s_t\le CL,\qquad
      g_i=s_{i+1}-s_i,\qquad Q=b^L,\qquad
      W_i=\lfloor Q\{b^{s_i}\pi\}\rfloor .
$$
Let $D$ be the unique positive solution of
$$
            2D+\sum_{i<t}\min(D,g_i)=L,
   \qquad   A=\min(\{D\}\cup\{g_i:i<t\}).                       \tag{1}
$$
With $t=1$ both are $L/2$.

## What can be encoded in the blocks

For an integer polynomial $P$ of total degree at most $d\ge1$
in $t$ variables, record
$$
  \mathcal J(P)=
   \left([X^\alpha]P(W+X)\bmod Q^{d-|\alpha|}\right)_{|\alpha|<d}.
                                                                   \tag{2}
$$
All coefficients of $P$, including the constant, are independently
chosen in $\{0,\ldots,M-1\}$. Let $M_{\rm inj}$ be the largest
$M$ giving distinct records for all these polynomials and
$M_{\rm onto}$ the smallest $M$ realizing **every** possible tuple
of residues. Then
$$
 \log_b M_{\rm inj}=d(A+o(L)),\qquad
 \log_b M_{\rm onto}=d(D+o(L)).                                  \tag{3}
$$
The errors inside parentheses are uniform in the starts **and in
$d$**, including unbounded $d$. No effective onset is claimed.

* For $d=1$ the record is just $c+\sum_i h_i W_i\bmod Q$.
  For $d=2$ it consists of $P(W)\bmod Q^2$ and every first
  derivative at $W$ modulo $Q$.
* If all gaps are at least $L/(t+1)$ then $A=D=L/(t+1)$.
  Both thresholds agree in leading exponent with the counting
  bound. Indeed there are $m=\binom{d+t}t$ input coefficients and
  $Q^{dm/(t+1)}$ output tuples, by symmetry among the $t+1$
  exponents of a degree-$d$ monomial after homogenization.
* For **two** blocks at distance $g<L/3$ the thresholds split.
  Their exponents per degree are $g+o(L)$ and $(L-g)/2+o(L)$.
  For $g\ge L/3$ they both equal $L/3+o(L)$, even with substantial
  overlap. The [earlier coverage estimate](20261227-shifted-blocks.md#simultaneous-targets-at-nearly-the-average-spacing)
  concerned arcs using linear combinations of blocks. Here the
  constant coefficient fills the final gaps, and one can prescribe
  all the higher Taylor residues simultaneously.

## The linear lattice

For $d=1$ the kernel is the full lattice
$$
 \Lambda=\{(c,h)\in\mathbb Z^{t+1}: c+\sum h_i W_i=0\bmod Q\},
                 \qquad \det\Lambda=Q .
$$
For the sup norm, the base-$b$ logarithms of the successive minima
are, as a multiset up to uniform $o(L)$,
$$
      D,\ D,\ \min(D,g_1),\ldots,\min(D,g_{t-1}).                \tag{4}
$$
The number $D$ is where the total length of
$\bigcup_i [s_i,s_i+D)$ reaches $L-D$.

Here is the arithmetic step. Fix $\epsilon>0$. Suppose a nonzero
lattice point has size $b^u$ with $0\le u\le D-\epsilon L$.
Writing $z=\sum_i h_i b^{s_i}$, we have
$$
                   \|\pi z\|\le(t+1)b^{u-L},                     \tag{5}
$$
by replacing $W_i/Q$ by the true tail. Merge indices into consecutive
groups, cutting at each gap $g_i>u$. In each group extract the
power of $b$ at its first start. The integer coefficient left has
absolute value at most $t b^{u+\text{last start}-\text{first start}}$.
The product of these bounds is at most
$$
      t^t b^{u+\sum_i\min(g_i,u)}.
$$
If $z\ne0$, [interval rank, estimate (1)](20261227-interval-rank.md#an-estimate-for-a-bounded-number-of-terms)
with $N=L$ and zero rational correction gives a lower bound
$b^{-\epsilon L}$ for $\|\pi z\|$ times this product for all
sufficiently large $L$. This uses the [integer Subspace Theorem
for curve periods](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200).
But (1) and (5) bound that product with the norm by
$O_t(b^{-2\epsilon L})$. Thus $z=0$.

For $g_i<L$ let $r_i$ be the integer formed by the last $g_i$
digits of $W_{i+1}$. The overlap gives the kernel polynomial
$$
                     B_i=X_{i+1}-b^{g_i}X_i-r_i .
$$
Every point as in (5) with $z=0$ is an integral combination of
these $B_i$ with $g_i\le u+O_t(1)$. Indeed at the largest index
$j$ with $h_j\ne0$, cancellation in $z$ implies
$|h_j|b^{g_{j-1}}\le t b^u$. Subtract $h_j B_{j-1}$, eliminating
that variable and increasing the bound by at most a fixed factor.
Iterate at most $t$ times. A remaining constant multiple of $Q$
must be zero by the size bound.

Sort the list (4) as $\mu_0\le\cdots\le\mu_t$. The dimension bound
just proved gives $\log_b\lambda_j\ge\mu_j-o(L)$ for the ordered
minima $\lambda_j$ with indices from zero. Otherwise $j+1$ independent
vectors would have to lie in the span of at most $j$ overlap forms.
By Minkowski's second theorem on the unit cube,
$\prod_j\lambda_j\le Q$. Since $\sum_j\mu_j=L$, every lower bound
is sharp to $o(L)$. This proves (4).

## Passing to all degrees

Use homogeneous degree $d$ in $X_0,\ldots,X_t$, dehomogenizing
at $X_0=1$. The monomials of degree $d$ in the linear forms
$$
                   Q X_0,\quad X_i-W_i X_0\quad(1\le i\le t)
$$
are an integral basis of the kernel of (2). In fact, in translated
coordinates this says exactly that the coefficient of $X^\alpha$
is divisible by $Q^{d-|\alpha|}$, vacuously for $|\alpha|=d$.
Thus products of $d$ lattice forms always lie in the degree-$d$
kernel.

Choose independent linear forms $F_j\in\Lambda$ at the successive
minima. Their column matrix $F$ has index $I=|\det F|/Q$ in the
linear lattice, with $1\le I\le (t+1)!$. Indeed expand the determinant
and use the product bound. Divide column $j$ by $b^{\mu_j}$.
The normalized matrix and its inverse have entries $b^{o(L)}$
in absolute value or smaller, by (4) and its determinant of absolute
value at least one.

Write a degree-$d$ form uniquely as $P=\sum_{|\alpha|=d}c_\alpha
F^\alpha$ using these $t+1$ forms. For the maximum coefficient norm,
$$
  b^{-o(L)d}\max_\alpha |c_\alpha| b^{\mu\cdot\alpha}
  \ \le\ \|P\|_\infty\ \le\
  b^{o(L)d}\max_\alpha |c_\alpha| b^{\mu\cdot\alpha}.            \tag{6}
$$
This follows by applying the normalized substitution and its inverse.
In fixed dimension the sum of absolute coefficients of a product
is bounded by the product of those sums, and the number of degree-$d$
monomials is at most $(t+1)^d$. This proves the claimed uniformity
in $d$. For any integral $P$ in the kernel of (2), every
$I^d c_\alpha$ is integral, because $I\Lambda$ is in the span of
the $F_j$ over $\mathbb Z$.

In particular the shortest nonzero kernel vector has size
$b^{d(A+o(L))}$, by (6) and by taking $F_0^d$. Its size is exactly
$M_{\rm inj}$ since differences of coefficient boxes realize the
whole centered box of radius $M-1$. More generally the logarithms
of all the successive minima equal the sorted $\mu\cdot\alpha$
to within $o(L)d$, by the same dimension argument and the
independent products.

More precisely, normalize each column by $\lambda_j$ itself.
The entries now have absolute value at most one and the determinant
still has absolute value at least one, so the inverse has entries
$O_t(1)$. With $\mu_j$ replaced by $\log_b\lambda_j$ in (6) the
error in the logarithms is only $O_t(d)$, independent of $L$.

In particular, when the smallest gap $g\le D-\epsilon L$ for
fixed $\epsilon>0$, one has $\lambda_0=b^g$ exactly for large $L$.
The overlap form gives the upper bound. Any smaller vector would
have $z=0$, but at the first nonzero $h_j$ reduction modulo $b^g$
after removing $b^{s_j}$ would force $b^g\mid h_j$. Thus
$\log_b M_{\rm inj}=dg+O_t(d)$ in this range.

To see surjectivity, take any integral polynomial with the desired
record, which exists by translation. Subtract the center of the
coefficient box and round its coordinates in the product basis
$F^\alpha$ to the nearest integers. Subtract just this rounded
kernel vector from the original polynomial. By (6) the integral
result lies within $b^{d(D+o(L))}$ of the center. This proves
the upper bound for $M_{\rm onto}$.

Conversely take the linear functional $\phi(P)=I^d c_{d e_t}$,
where $e_t$ denotes the coordinate at a largest minimum. It is
integer valued on the kernel. By (6),
$$
                 |\phi(P)|\le b^{-d(D-o(L))}\|P\|_\infty .
$$
Since $D\ge L/(t+1)$, it takes a nonzero value of absolute size
less than $1/3$ on some ordinary monomial. An integer multiple has
value modulo one in $[1/3,2/3]$. That record is missed by every box
with $M\le b^{d(D-\epsilon L)}$ for large $L$, proving (3).

## A distinction between word coverage and interpolation

The arbitrary residues in (2) are produced by varying a polynomial.
No prescribed word of the original stream follows. The proof uses
a small-value estimate that controls the arithmetic of entire
blocks. The exact overlap gives short relations, and the estimate
excludes other relations below the stated scale. This is compatible
with digit restrictions, including the [sparse example](20261227-distinct-differences.md)
for the corresponding repeated-coefficient estimate.

## Finite checks

**Label** — `experiment`. Run
`python workflows/experiments/pi_block_interpolation.py`.
The script certifies the input digits using alternating bounds in
Machin's formula. It counts the images exactly and compares both
counting methods with direct enumeration for all pairs of inputs
modulo three and four at box sizes two and three.

For $b=10,L=6,s_1=39,d=1$ the first block is 169399.
The last two columns give exact integer box sizes.

| Gap | Second block | Largest injective size | Smallest surjective size |
| --- | --- | --- | --- |
| 1 | 693993 | 10 | 1094 |
| 2 | 939937 | 83 | 118 |
| 6 | 375105 | 58 | 157 |

For $b=2,L=4,s_1=27,g_1=1,d=2$ the two block integers are
$4,8$. The thresholds are $4,16$ for the joint record modulo
$256,16,16$. Such small cases illustrate the two questions
and do not certify the asymptotic exponents.

The multiplicative constant for powers of overlap forms matters.
For $b=3,L=4,s_1=4,g_1=1,d=2$ the values $37,32$ give
$M_{\rm inj}=11>3^2$. The guess $M_{\rm inj}\le b^{gd}$
for a short gap fails because mixed coefficients of the power
can exceed the $d$-th power of the largest coefficient.
The sum of absolute coefficients gives $(2b^g)^d$ as a valid
upper bound for $g<L$.
