# Quadratic relations on overlapping windows of π

**Label** — `proof sketch`. Fix the base $b\ge2$, a number $t\ge3$
of windows, and $C>0$. Use zero-based fractional digits $x_j$ of
$\pi$. Write $m=t-1$, $D=\binom{t+2}{2}$. Choose integers $s,g,h$
with $0\le s,\ 1\le g,h,\ s+mg\le CN$. Put
$$
     F_i(z)=\sum_{j\ge0}x_{s+ig+j}z^j,\qquad 0\le i\le m.
$$
Take the $N$ rows of coefficients modulo $z^N$ of the following
$Dh$ columns, using ordinary series multiplication.
$$
         z^l,\quad z^l F_i,\quad z^l F_i F_j
         \qquad (0\le l<h,\quad 0\le i\le j\le m).
$$
Their rank over the reals is, uniformly,
$$
  \boxed{\min\{N,\ Dh,\ (2t+1)h+mg,\ 3h+3mg\}+o(N).}             \tag{1}
$$
The minimum is an exact upper bound for **every** input stream.
Allowing the empty family at width zero, the largest $h$ with
independent columns for the digits of $\pi$ is
$$
                  \min\{N/D,\ 2g/t\}+o(N).                       \tag{2}
$$
For $t=3$ this is $\min(N/10,2g/3)+o(N)$. Thus the full dimension
threshold holds as soon as the starts are $0.15N$ apart. The
intermediate slope in (1) comes from genuine algebraic relations
among overlapping words, even before a shift by the entire gap
is available.

The [previous independence criterion](20261228-cauchy-rank.md#several-windows)
does not treat this configuration. Already $F_0F_2$ and $F_1^2$
have the same sum of starts even for disjoint blocks. The key input
here is an exterior square of a lattice built from the **actual**
length-$g$ blocks between starts. It gives the optimal height of
a quadratic passing through the decimal tails. We then need a
second, separate estimate on small nonzero values.

## An exterior square for the intervening words

Write
$$
 X_i=\{b^{s+ig}\pi\},\quad Q=b^g,\quad
 A_i=QX_i-X_{i+1}\in\{0,\ldots,Q-1\}\quad(0\le i<m).
$$
Use $A$ as an $m$-vector. For $0\le u\le g$ the lattice
$$
       (a,r)\mapsto (a,b^{u-g}(a\cdot A+Qr)),\qquad
                   (a,r)\in\mathbb Z^m\times\mathbb Z
$$
has all $t$ successive minima $b^{u/t+o(N)}$ in the sup norm.
The determinant is $b^u$. To see the lower bound assume a nonzero
point of size at most $H=b^{u/t-\epsilon N}$ with $H\ge1$.
Then $a\ne0$, $\sum_{i<m}a_i Q^i\ne0$ by the first nonzero
coefficient, and
$$
       \left\|\sum_{i<m}a_i X_i\right\|\ll H b^{-u}.
$$
Here the norm is distance to the nearest integer. The real-phase
estimate in [shifted blocks](20261227-shifted-blocks.md#separation)
bounds it below by $H^{-m}b^{-o(N)}$, a contradiction.
Minkowski's second theorem gives the other bounds. This argument
also permits $u$ real.

On the exterior square the lattice map in coordinates is
$$
        (C_0,k)\mapsto
           (C_0,b^{u-g}(C_0 A+Qk)),                              \tag{3}
$$
where $C_0$ is an integral skew $m$ by $m$ matrix and $k$ an
integral $m$-vector. This follows by wedging the columns, using
the strict upper triangle as coordinates of the first component.
All its minima are $b^{2u/t+o(N)}$. Indeed take independent columns
at the original minima. Their index is $b^{o(N)}$ by the determinant
bound. After dividing them by $b^{u/t}$ the matrix and its inverse
have norm at most $b^{o(N)}$. The same holds for the induced
exterior-square matrices. Coordinates of an arbitrary lattice
bivector in the basis of pairwise wedges have denominator dividing
the square of the index. This gives both the lower bound for
nonzero bivectors and the matching independent family.

### Shortest exact quadratic on the actual tails

For $s=O(g)$ and $g\to\infty$ the minimum coefficient height of
a nonzero integral polynomial of degree at most two vanishing at
$(X_0,\ldots,X_m)$ is
$$
                            Q^{2/t+o(1)} .                         \tag{4}
$$
For the lower bound it suffices to consider heights $H=o(Q)$.
Substitute $X_i=Q^i X_0-\text{integer}$ into the relation.
Since $X_0$ is transcendental the coefficient of $X_0^2$ vanishes.
Grouping the quadratic monomials by index sum $i+j$, their coefficients
in each group must sum to zero. Indeed each group sum has modulus
below $Q$ for large $g$, so successive reductions modulo $Q$ suffice.
Use the minors
$$
         M_{ij}(Y)=Y_iY_{j+1}-Y_{i+1}Y_j,\qquad 0\le i<j<m.
$$
They are the consecutive differences in each group. Thus the
quadratic part is uniquely $\sum_{i<j}(C_0)_{ij}M_{ij}$ with
$C_0$ integral skew and $\|C_0\|_\infty\ll H$. Evaluating gives
$M_{ij}(X)=A_iX_j-A_jX_i$.

Write the affine part as $v\cdot Y+d$. The exact vanishing condition
is
$$
           v=(C_0 A+Qk,0)-(0,k),\qquad d=-k\cdot A              \tag{5}
$$
for integral $k$. Indeed all affine relations are generated over
the integers by $QX_i-X_{i+1}-A_i=0$, eliminating the last variable
first with unit coefficient. In (5) one has $\|k\|_\infty\ll H$
recursively from the first coordinate, so $\|C_0 A+Qk\|_\infty\ll H$.
Apply (3) at $u=g$ and $N=g$ to obtain the lower bound.

Conversely choose a shortest nonzero point in (3) at $u=g$.
The two components are bounded by $Q^{2/t+o(1)}$, as is $k$
by division by $Q$. Skew symmetry gives
$Q k\cdot A=(C_0 A+Qk)\cdot A$, so the constant in (5) satisfies
the same bound. The resulting polynomial is nonzero by uniqueness
of the minor expansion and (5). This proves (4).

## Exact upper bounds on rank

Use the word polynomials $B_i=F_i-z^gF_{i+1}$ of degree below $g$.
For any skew polynomial matrix $C_0$ and polynomial vector $k$
with entries of degree below $h$, impose
$$
                     C_0 B+k=0\bmod z^g .
$$
There are $mg$ scalar conditions on $\binom{t}{2}h$ unknowns.
Equation (5) with $Q=z^{-g}$, $A=z^{-g}B$ gives an exact relation
on the full series. Its coefficients are polynomials of degree below
$h$. In particular $k\cdot B=0\bmod z^g$ by skew symmetry. The map
to relations is injective by the quadratic part and then (5).
This gives rank at most $(2t+1)h+mg$.

For $h>g$ take, for every sum $1\le l\le2m$, one pair
$i+j=l$ with $i>0$ and the relation
$$
              z^g F_i F_j-F_{i-1}F_j+B_{i-1}F_j=0.
$$
Use all its shifts through $h-g-1$. These $2m(h-g)$ relations
are independent modulo the preceding ones. Sum the quadratic
coefficients within each index-sum group and read from $2m$
downwards. The minor relations vanish in this test and a last
nonzero group cannot cancel. Subtracting these further relations
gives the bound $3h+3mg$. For $h\le g$ this bound is redundant.
Together with row and column counts these prove the upper half
of (1). In particular full independence requires $h\le2g/t$.

## Lower bounds on rank

Let $R(h)$ be the minimum of the three affine expressions in $h$
in (1), without $N$. It suffices to obtain rank at least
$R(h)-o(N)$ when $R(h)\le N$, and full independence with fixed
linear slack below both bounds in (2). For $R(h)>N$ shorten
$h$ to the largest integer with $R(h)\le N$, losing at most
$D$ in the target since all slopes are at most $D$.

Fix small $\delta>0$ and delete the top $\lceil\delta N\rceil$ shifts of
**each selected family**, deleting a family if necessary.
We will prove independence of these remaining columns. Use the
monomials of degree at most two, or the equivalent basis where
one quadratic representative is kept per index sum and the other
quadratic directions are the minors $M_{ij}$. All choices are
fixed independently of $N$. The full number of columns selected
before trimming in each range is $R(h)+O_t(1)$.

Suppose there were a real dependence. By
[the small-coefficient argument](20261228-cauchy-rank.md#from-real-dependence-to-small-integer-coefficients)
enlarge each surviving range at its top by $\lceil N^{2/3}\rceil$
and obtain an integral dependence with polynomial coefficients
of size $b^{o(N)}$, not all vanishing at $z=1/b$. Indeed the same
shift and pigeonhole argument works with any lower endpoints,
and division by $1-bz$ preserves these endpoints. Write this
dependence as $U(z,F)=0\bmod z^N$. Put
$$
        H_0=h-\lceil\delta N\rceil+\lceil N^{2/3}\rceil,
        \qquad P(Y)=b^{H_0}U(1/b,bY).
$$
All shifts are below $H_0$ and $H_0>0$ if anything remains.
This is a nonzero integral polynomial of height at most
$b^{h-\delta N+o(N)}$. Since $F_i(1/b)=bX_i$, the geometric
tail estimate gives
$$
                         |P(X)|\le b^{h-\delta N-N+o(N)}.         \tag{6}
$$

In each case we exclude zero first, then contradict
[the Taylor estimate (3)](20261228-cauchy-rank.md#arithmetic-estimate-at-the-actual-tails).
With zero divisibility exponents throughout, the evaluation times
the product of the other Taylor coefficients in the support down-set
(each of those factors replaced by the maximum of one and its modulus)
has modulus at least $b^{-o(N)}$. All heights below are $b^{O(N)}$.

### First range, $h\le 2g/t$

Select all $Dh$ columns. If any survive then $g\gg_\delta N$,
so (4) excludes zero. Each of the other $D-1$ factors in the
Taylor estimate costs at most $b^{h-\delta N+o(N)}$. Together
with (6) the exponent is at most $Dh-N-D\delta N+o(N)$, impossible.
This proves (2) as well, by starting with the largest integer
satisfying both upper bounds, and then taking $\delta$ arbitrarily
small.

### Middle range, $2g/t<h\le g$

Select the affine families and one quadratic representative per
index sum at full width $h$. For each of the $\binom m2$ minors
select only the **last** $q$ shifts in $[0,h)$, where
$$
                       q=\left\lfloor\frac{2(g-h)}{t-2}\right\rfloor .
$$
Thus the count is $3t h+\binom m2 q=(2t+1)h+mg+O_t(1)$.
After trimming, in the chosen basis the representative and affine
coefficients of $P$ have size at most $H=b^{h-\delta N+o(N)}$.
The minor coefficients are at most $B_*=b^{q-\delta N+o(N)}$
since their shifts begin at $h-q$.

If $P(X)=0$, reducing the leading powers of $Q$ as before forces
all representative coefficients to vanish. For the minor matrix
and the affine coefficients, (5) gives
$\|C_0 A+Qk\|_\infty\ll H$. If no minors survive, the affine
relation is impossible by $H=o(Q)$ and reduction modulo $Q$.
Otherwise use (3) at $u=g+q-h$. Both components there are at most
$b^{q-\delta N+o(N)}$ whereas $2u/t=q+O_t(1)$. This contradicts
the lower bound for nonzero bivectors.

For the nonzero estimate eliminate the minors at the point $X$,
replacing them by their linear values. The first $m$ linear
coefficients may now be as large as $O_t(QH)$. Successively at
$i=0,\ldots,m-1$ reduce the coefficient of $X_i$ modulo $Q$,
replacing each $QX_i$ by $A_i+X_{i+1}$. Each carry has size
$O_t(H)$. The resulting polynomial has the **same value** and
is supported on the affine and representative families. Its
first $m$ linear Taylor coefficients cost $O_t(Q)$ each, its
last one and $2t-1$ quadratic coefficients cost $O_t(H)$ each.
The constant coefficient can be large but the evaluation already
has (6). The resulting exponent is at most
$$
            (2t+1)(h-\delta N)+mg-N+o(N),
$$
again impossible. This is where accounting for the new linear
coefficients, even after proving exact nonvanishing, is needed.

## Last range in every fixed degree, even for irregular starts

A more general statement covers $h\ge g$ in (1). Take arbitrary
starts $s=s_0<s_1<\cdots<s_m\le CN$, let $r_i=s_i-s$, $S=r_m$,
and use $F_i$ at these respective starts. For any fixed $d\ge1$
include all monomials of total degree through $d$ and shifts
$0\le l<h$. If each successive gap is at most $h$, the rank is
$$
          \min\left(N,(d+1)h+\binom{d+1}2 S\right)+o(N).         \tag{7}
$$
In particular the inner gaps disappear from this formula. For $d=2$
and the original starts this gives exactly the last piece of (1).

For the upper bound write $F_i=z^{-r_i}(F_0-L_i)$ with
$\deg L_i<r_i$ the intervening prefix, $L_0=0$. Substitute
$z^{-r_i}(Y-L_i)$ as a formal expression for each variable.
In the resulting space of Laurent polynomial combinations
$\sum T_j(z)Y^j$, each $T_j$ has top degree less than $h$.
If all $T_j$ with $j>k$ vanish, $T_k$ has order at least $-kS$.
Indeed take the coefficient of $V^k$ after replacing $Y$ by
$F_0+V$. Each of the $k$ new factors costs at most $S$ negative
places, and all other terms use ordinary power series. Thus the
quotient at level $k$ of this filtration has dimension at most
$h+kS$. Sum these bounds and apply evaluation and truncation.
This upper bound is universal.

For the lower bound assume first $(d+1)h\le N$. Choose an integer
$0\le W\le dS$ so that
$$
      \sum_{k=0}^d (h+\min(kS,W))
$$
is at most the minimum in (7) and within $d$ of it, by increasing
$W$ one unit at a time. At each total degree $k$ a monomial of
weight $w=\sum_i r_i\alpha_i$ and shifts $l\in[0,h)$ covers
the integer interval of exponents $w-l$. Their union covers
$[-h+1,kS]$. Indeed one can use only weights $jS+r_i$ with
$0\le j<k$, padding the remaining factors by the first variable,
and at degree zero just zero. Consecutive weights are within $h$.
Partition $[-h+1,\min(kS,W)]$ among these intervals in increasing
order, assigning to each successive monomial only the still
uncovered part up to its right endpoint. Thus each selected family
has consecutive shifts and at fixed degree the exponent intervals
are disjoint.

Trim the right ends of the **shift** intervals as before. If there
is a dependence construct $P$ by the same small-coefficient argument.
Specialize its variables to $b^{r_i}Y-\lfloor b^{r_i} X_0\rfloor$,
where $X_0=\{b^s\pi\}$, and call the resulting integral polynomial
$T(Y)$. It is nonzero. At the highest surviving total degree,
the leading terms have disjoint exponent ranges after multiplication
by $b^{H_0}$. More explicitly, the coefficient contributed by an
original interval of exponents $[a,c]$ is divisible by
$b^{H_0+a+\lceil\delta N\rceil-\lceil N^{2/3}\rceil}$
and has size at most $b^{H_0+c+o(N)}$.
The first nonzero contribution therefore cannot be canceled by later
ones. Transcendence gives $T(X_0)\ne0$.

For $1\le k\le d$ the coefficient of $V^k$ in $T(X_0+V)$ is
bounded by
$$
             b^{H_0+\min(kS,W)+o(N)} .
$$
Each original term of shift $l$ contributes at most
$b^{H_0-l+\min(kS,w)+o(N)}$, since only the $k$ differentiated
factors supply powers of $b$ and all $X_i$ are bounded. Use
$w-l\le W$. The univariate Taylor estimate at $X_0$ and (6) now
contradict the choice of $W$ since the product has exponent at most
$-(d+1)\delta N+o(N)$. This proves (7) by letting $\delta$ decrease.
If $(d+1)h>N$ use just the first series at width
$\lfloor N/(d+1)\rfloor$ with the same trimming and the
[one-window result](20261228-cauchy-rank.md#one-window).

## Recurrent pairs and limitations

For $b=10$, if only three decimal pairs recur in $\pi$, they are $aa,ac,ca$ with
$a\ne c$. Then all these series rank conclusions hold also after
replacing the digit stream in **each** window by an arbitrary real
observable of the successive pairs that is nonconstant on this
triple. The observables may differ between windows. In fact each
coded series is affine in its own $F_i$ over $\mathbb R(z)$ with
nonzero slope. Interpolate on the three pairs to obtain the terms
$1/(1-z)$, $F_i$ and $(F_i-x_{s_i})/z$, with a polynomial correction
of uniformly bounded degree for any exceptional early pairs (use
$s_i=s+ig$ in (1)). Clearing the common denominators in a fixed
degree changes shift widths by $O(1)$. More explicitly, on the full
monomial lists the substitution and its inverse are polynomial
matrices after multiplication by polynomials of bounded degree.
Multiplication by such a nonzero polynomial modulo $z^N$ loses
at most its degree in rank. This transfers (1) and (7).

For (2), a proposed dependence maps injectively to a nonzero formal
polynomial by the same substitution. Alternatively, in the
independence range leave a fixed linear slack before transferring.
For the opposite bound beyond that range the upper rank in (1)
is strictly below the column count by a linear amount for any
fixed linear excess. This proves the claimed width threshold.

For example, $3+\sum_{j\ge2}10^{-2^j}$ has just three recurrent
pairs but fails (1). At $s=2^j$, $N=2^{j-2}$, $t=3$,
$g=\lfloor N/5\rfloor$ the windows are all zero, giving rank
only $h$ at $h=\lfloor N/10\rfloor$. Excluding this kind of
degeneracy does not force any prescribed digit or rule out every
three-pair tail. The estimates on actual digits use the
[integer Subspace Theorem for curve periods](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200)
via the two linked arithmetic estimates. There is no local Lean
verification.

## Finite checks

**Label** — `experiment`. Run
`python workflows/experiments/pi_quadratic_windows.py` with
Python 3.10 or later. Machin enclosures certify the digits.
The rank calculation uses a polynomial relation basis modulo the
prime 32749. Thus each modular rank is a lower bound over the
reals. The universal upper bounds certify equality when attained.

For three windows at each of the starts $0,17,200$ the largest
independent widths in the test were as follows.

| $N$ | Seven consecutive gaps $g$ | Widths in that order |
|---:|---:|---|
| 180 | 24 through 30 | 16, 16, 17, 18, 18, 18, 18 |
| 300 | 42 through 48 | 28, 28, 29, 30, 30, 30, 30 |

Among the 1,147,500 ranks for $1\le N\le300$, $1\le g\le50$,
$1\le h\le g$ and these starts, the only exceptions to **exact**
equality in (1) had $s=17$, $N=10$, $h=1$ and $g=11,22$.
Both have rank nine. Indeed $22-3F_0+2F_i$ vanishes modulo $z^5$
for the series at position 39, so its square vanishes modulo $z^{10}$.

A different exception persists at every precision $N\ge19$.
With $s=14,g=3,h=2$ the rank is 19 out of 20. The word
polynomials start with the digits 323 and 846. Direct substitution
gives the exact relation
$$
 (-2+3z)(F_0F_2-F_1^2)+18F_0+(-25+16z)F_1+(6-5z)F_2+18=0.
$$
This illustrates why (1) allows a sublinear error.
