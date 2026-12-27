# Polynomial features of digit windows of π

**Label** — `proof sketch`. The arithmetic input is conditional on the
preprint cited below. The argument gives an asymptotic rank bound and
locates the missing information for a fourth recurrent pair. There is
no local Lean formalization or priority claim.

Fix an integer base $b\ge2$ and let $d_n$ be the fractional digits
of $\pi$, indexed from zero. For $k\ge1$ put
$$
 v_n=(1,d_n,\ldots,d_{n+k-1})^t,\qquad
 H_j(S)=\dim_{\mathbb R}\operatorname{span}\{v_n^{\otimes j}: n\in S\}.
$$
These are the ranks of the polynomial kernel matrices
$((v_m^tv_n)^j)_{m,n\in S}$. Equivalently, take columns for all digit
monomials of total degree at most $j$ and one row per start.

**Claim.** For each fixed integer $d\ge1$ and fixed $C>0$, uniformly
for $0\le i\le Ck$ and $S\subset [i,i+dk)$,
$$
                  H_d(S)\ge |S|-o(k). \tag{1}
$$
In particular $2k$ consecutive windows supply at least $k-o(k)$
independent quadratic columns beyond the affine ones. Adding another
degree gives the corresponding bound on $3k$ starts. An independent
set of $dk-o(k)$ lifted rows permits arbitrary real labels on that set
by a polynomial of degree at most $d$. Allowing a fixed fraction of
the rows to be removed gives a polynomial lower bound on the margin.

For four recurrent pairs the crucial issue is **which** quadratic
columns contribute. We give an exact test below involving only squares
and products of neighboring coordinates. A decimal with only three
recurrent pairs can satisfy (1) at every fixed degree.

## Two arithmetic inputs from one separation estimate

Use the real-phase estimate in the [shifted-block note](20261227-shifted-blocks.md), obtained from [Darling, *Linear Forms with Curve-Period Coefficients
and Separation of Digit Blocks*, v1, Theorem B](https://hexagonmath.org/2612.03455v1).
For fixed $t,C'>0$ with $t$ integral, $\alpha\ge0$, $\epsilon>0$,
and sufficiently large $k$, it gives
$$
  0\ne T=\sum_{\nu=1}^t a_\nu b^{s_\nu},\quad
  0\le s_\nu\le C'k,\quad |a_\nu|\le b^{\alpha k}
  \quad\Longrightarrow\quad
  \|T\pi\|>b^{-(t\alpha+\epsilon)k} . \tag{2}
$$
The coefficients and offsets are integers. Zero terms can be omitted
by taking the maximum of the finitely many thresholds. Only real
phases are used, so there is no rounding constraint on $\alpha$.

Here is a common cancellation step. Let $E$ denote forward shift.
Suppose a nonzero integer polynomial $A$ satisfies
$(A(E)d)_{i+t}=0$ for $0\le t<k$, with coefficient sum in absolute
values $\|A\|_1$ polynomially bounded in $k$. If $A=(X-b)B$,
then $B$ has integer coefficients and
$(b-1)\|B\|_1\le\|A\|_1$ by the reverse triangle inequality.
Writing $y_t=(B(E)d)_{i+t}$ gives $y_k=b^k y_0$. Since
$|y_k|\le (b-1)\|B\|_1<b^k$, integrality gives $y_0=0$ and all
the same cancellations for $B$. Divide repeatedly until $A_*(b)\ne0$.
Summing the shifted decimal or base-$b$ tails now gives
$$
 \|b^i A_*(b)\pi\|\le\|A_*\|_1 b^{-k}. \tag{3}
$$
Indeed the first $k$ digits in the linear combination cancel
position by position. The subscript in $A_*$ denotes the final
polynomial after the divisions.

**Bounded sets of rows.** For every fixed $t$, any $t$ distinct
starts in $[0,C'k]$ give independent digit rows for all sufficiently
large $k$, even without the leading 1. Otherwise a dependence can be
chosen integral with coefficients bounded in terms of $b,t$ alone.
There are only finitely many possible subsets of the $b^t$ column
types, each defining a rational kernel. Use the coefficients on the
chosen start exponents to form $A$, with $i=0$ in (3). The divisions
preserve a constant bound on $\|A_*\|_1$, hence also on the number of
nonzero coefficients since they are integers. Apply (2) to $A_*(b)$
with that fixed term bound and $\alpha,\epsilon$ small enough to make
the exponent less than $1/2$. This contradicts (3).

**Consecutive rows.** The $k$ by $k$ matrix of digits
$(d_{i+t+j})_{0\le t,j<k}$ has rank $k-o(k)$ uniformly for
$0\le i\le C'k$. Suppose its rank is at most $(1-\delta)k$ with
$0<\delta<1$ fixed. Use the first $m=\lfloor(1-\delta/2)k\rfloor$
rows and take integer combinations with coefficients in $[0,M]$,
$M=\lceil k^{4/\delta}\rceil$. On a maximal independent list
of columns of this submatrix the number of images is at most
$(bmM+1)^{(1-\delta)k}<(M+1)^m$ for large $k$, by comparing logarithms.
A collision agrees on every column. Its difference gives $A$ of
degree below $m$ and $\|A\|_1\le mM$. Now
$0<|A_*(b)|\le mM b^m\le b^{(1-\delta/3)k}$ eventually. Apply (2)
with one term, $\alpha=1-\delta/3$, $\epsilon=\delta/6$ and offset
$i$. This again contradicts (3).

## A tensor rank argument

For a finite family $x_n\otimes y_n$ of nonzero real rank-one
matrices there is a partition into groups $G$ with independent
matrix spans across groups, satisfying
$$
 \dim\operatorname{span}_{n\in G}(x_n\otimes y_n)
 \ \ge\ \dim\operatorname{span}_{n\in G}x_n+
          \dim\operatorname{span}_{n\in G}y_n-1. \tag{4}
$$
Choose a basis among the matrices, initially in singleton groups.
Add each remaining matrix by merging all $s$ groups touched in its
unique expansion in that basis. At this step write the new matrix
as $\sum_{j=1}^s T_j$ with each $T_j$ a nonzero matrix from its group.
Let $U_j,V_j$ be the two factor spans there. The block diagonal
matrix with blocks $T_j$ on the external direct sums has rank at
least $s$. Applying the two addition maps onto $\sum U_j,\sum V_j$
on its two factors turns it into the new matrix of rank one. Thus the
sum of the kernel dimensions of the two maps is at least $s-1$.
The new factors already belong to these sums by the column and row
spaces of the new matrix. Adding the previous $s$ inequalities (4)
therefore proves (4) for the merged group. Matrix spans across groups
remain independent because each is spanned by disjoint basis elements.
Moreover every nonsingleton group is dependent as a family of matrices.

Apply this to $x_n=v_n$ and $y_n=v_n^{\otimes(j-1)}$ for
$2\le j\le d$ and any $S\subset[i,i+dk)$. The number of nonsingleton
groups is $o(k)$ uniformly. Indeed every bounded-size family of the
$v_n$ is independent by the arithmetic argument, uniformly with
$C'=C+d$. The same holds for any fixed positive tensor degree by
contracting extra factors against the first coordinate. Thus the
smallest nonsingleton group has size tending to infinity whenever
there is one.

Start with $S_d=[i,i+dk)$ and descend from $j=d$ to $2$. Discard the
singleton groups in the partition of $S_j$ to obtain $S_{j-1}$.
Their rank contribution is exactly their count. By (4),
$$
 H_j(S_j)\ge |S_j\setminus S_{j-1}|+
                   H_1(S_{j-1})+H_{j-1}(S_{j-1})-o(k).
$$
Set $D=dk-|S_1|$. Among the $d$ disjoint consecutive blocks
of $k$ starts at least one lost at most $D/d$ rows. The consecutive
rank bound therefore gives $H_1(S_1)\ge k-D/d-o(k)$. Summing the
preceding inequalities and using monotonicity of $H_1$ gives
$$
 H_d(S_d)\ge D+d H_1(S_1)-o(k)\ge dk-o(k).
$$
Removing any further rows from $S_d$ loses at most their count,
which proves (1).

## A margin for every binary labeling

For each fixed $0<\rho<1$ there is a subset of at least
$(1-\rho-o(1))dk$ starts in $[i,i+dk)$ on which **every** assignment
of labels $y_n\in\{-1,1\}$ admits a unit vector $w$ with
$$
  y_n\left\langle w,\frac{v_n^{\otimes d}}{\|v_n\|_2^d}\right\rangle
  \ \gg_{b,d,\rho}\ k^{-1-d/(2\rho)}
$$
at every selected start. The subset is chosen before the labels.
This measures the ability to fit a finite sample. It gives no
guarantee on the next label.

Choose $m=dk-o(k)$ independent lifted rows and let $G$ be their
unnormalized Gram matrix. Each row vector before taking inner products
has norm at most $B=(1+k(b-1)^2)^{d/2}$. Let $e_s$ be the sum of
order-$s$ principal minors of $G$, with $e_0=1$. The determinant
$e_m$ is a positive integer and $e_s\le 2^m B^{2s}$ by the volume
bound on each minor. With $a=\lceil(1-\rho)m\rceil$, telescoping
the ratios $e_{s-1}/e_s$ over $a\le s\le m$ gives some such $s$ with
$$
 \frac{e_{s-1}}{e_s}
 \le (e_{a-1}/e_m)^{1/(m-a+1)}
 \le 2^{1/\rho} B^{2(1-\rho)/\rho}.
$$
For $|J|=s$ write $G_J$ for the corresponding principal matrix.
Each principal minor of size $s-1$ occurs in $m-s+1$ such matrices.
The cofactor formula therefore gives
$$
 \frac{\sum_{|J|=s} \det(G_J)\operatorname{tr}(G_J^{-1})}
      {\sum_{|J|=s} \det(G_J)}
 = (m-s+1)\frac{e_{s-1}}{e_s}.
$$
Choose $J$ with trace at most this average. Write $F$ for its lifted
row matrix, so $FF^t=G_J$. For each label vector $y$, put
$u=F^tG_J^{-1}y$. Then $Fu=y$ and
$\|u\|_2^2=y^tG_J^{-1}y\le s\operatorname{tr}(G_J^{-1})$.
Taking $w=u/\|u\|_2$ gives margin at least
$1/(B\|u\|_2)\ge 2^{-1/(2\rho)}m^{-1} B^{-1/\rho}$, as claimed.

## Which quadratic columns would force a fourth pair?

For this test use the $4k$ starts $I=[k,5k)$ and $k\ge2$. Define
$R_k$ as the real rank of the columns
$$
 1,\qquad d_{n+j},\quad d_{n+j}^2\ (0\le j<k),\qquad
 d_{n+j}d_{n+j+1}\ (0\le j<k-1),\qquad n\in I .
$$
For all sufficiently large $k$,
$$
 R_k\ge k+2
 \quad\Longleftrightarrow\quad
 \text{at least four different pairs start in }[k,6k-2). \tag{5}
$$
The affine columns alone have rank $k+1$.

Here are the details. For each nonempty subinterval of digit offsets
in $[0,k)$ consider the corresponding restricted list of columns.
Its rank increases strictly under any extension by one neighboring
offset whenever its previous rank is at most $(2-\epsilon)k$,
for any fixed $0<\epsilon<1$ and sufficiently large $k$. Otherwise the
shifted copy of each previous column lies in the span of the previous
columns, with the shift directed toward the new offset. A basis of
$r\le (2-\epsilon)k$ columns then supplies a fixed linear evolution for its
row values for $4k-1$ steps forward or backward through $I$.
Every one of its digit columns has a $2k$ by $2k$ Hankel matrix
of rank at most $r$ on these starts. Indeed the entries have the
form $\ell A^{p+q}z$ in the chosen direction, which factors through
$r$ coordinates. For the backward direction reverse both rows and
columns. This contradicts the consecutive rank bound at length
$2k$, since the initial index is $O(k)$. This argument works for
the affine list alone too. A one-offset affine list has rank two
for the same reason, since a constant digit column gives rank at
most one in the Hankel matrix. Extending proves the affine assertion
and in particular gives rank three on every two-offset interval.

If four pairs occur at one adjacent offset over $I$, their quadratic
lift has rank at least four. Choose three affinely independent pair
points. Their three augmented vectors form a basis. In that basis
their tensor squares are diagonal. The augmented vector of a fourth
distinct point must have at least two nonzero coordinates since all
original first entries equal one. Its tensor square adds a nondiagonal
entry. Extend this two-offset interval to all $k$ offsets. The strict
increase rule gives $R_k\ge k+2$.

For successive offsets $r,r+1$ the pair-start intervals $I+r$ and
$I+r+1$ overlap in $4k-1$ starts and have at least three distinct
pairs in common. Otherwise their common digits satisfy an affine
equation $a+u d_n+v d_{n+1}=0$ there with $(u,v)\ne(0,0)$.
Solving for the next digit when $v\ne0$ gives linear evolution in
dimension two after adjoining 1, and $v=0$ makes the first digit
constant. Either case contradicts the length-$2k$ rank bound.
Consequently, if every offset sees only three pairs, they are the
same three throughout their union $[k,6k-2)$. On three affinely
independent points every quadratic function agrees with an affine
one, so $R_k=k+1$. This proves (5).

The intervals $[k,6k-2)$ also overlap their successors in at least
$4k-1$ starts for large $k$. The same argument forces a common set
of three pairs if $R_k\le k+1$ eventually. Their union then covers a
tail. It follows that **four pairs recur in $\pi$ if and only if
$R_k\ge k+2$ for arbitrarily large $k$**. In the full quadratic lift,
(1) supplies at least $k-o(k)$ extra dimensions. To settle this
weaker problem even one extra dimension from the indicated local
columns would suffice at arbitrarily large scales.

## From Fourier effective rank to local quadratic columns

**Label** — `proof sketch`. Work in decimal under the same arithmetic
input as the polynomial rank argument. Set $N=10^L$, $m=L+1$. Denote
by $\rho$ the [Fourier effective rank](20261227-fourier-tensor.md) at $D=N$ on $[N,2N)$, and by
$Q$ the real rank of the local quadratic columns on $[N,5N)$ at
window length $N$. Put $u=Q-N-1$, the dimension added to the affine
columns. For all sufficiently large $L$,
$$
 u\ge \max\left\{0,\
    \log_5\frac{29\rho}{30F_{L+3}},\
    2L+1-\log_2\frac{300N}{29\rho}\right\}. \tag{6}
$$
Here $F_0=0,F_1=1,F_{i+2}=F_{i+1}+F_i$. In particular, if
$\rho=N^{\gamma+o(1)}$ on a subsequence with
$\gamma>\log_{10}\varphi$, $\varphi=(1+\sqrt5)/2$, then
$u\gg_\gamma L$ there. If $\rho=N^{1-o(1)}$, at least
$2L+1-o(L)$ extra dimensions are forced. Both conclusions concern
the specified squares and adjacent products, even though the full
quadratic feature family could obtain its rank from distant products.

### Counting words with independent monomials

Let $W$ be the set of length-$m$ words on the larger interval
$[N,5N)$ of starts and $M=|W|$. In the smaller interval a proportion
at least $1/M$ of ordered pairs of starts share an $m$-word. Their
Fourier kernel is at least $29/30$, since $N\|x_i-x_j\|\le1/10$.
Thus $M\ge29\rho/30$.

Order all monomials in $m$ variables first by total degree, then
lexicographically. Retain one if its evaluations on $W$ are independent
of all earlier evaluations. The retained exponent vectors form a
downward closed set of size $M$. Indeed, a dependence expressing a
monomial using earlier ones persists after multiplication by any
monomial, since this preserves the order. The evaluations span all
functions on $W$ by interpolation on the digit grid. Each exponent
is at most nine since $\prod_{j=0}^9(X_i-j)$ vanishes identically.

Let $A$ be the coordinates whose squares are retained and $B$ the
edges of the length-$m$ path whose adjacent products are retained.
Write $a=|A|$, $b'=|B|$. Every retained exponent vector has at most
one unit in coordinates outside $A$, and its nonzero coordinates
cannot contain both ends of an edge outside $B$. Therefore
$$
 M\le
 \sum_{\substack{T\subseteq\{1,\ldots,m\}\\
     \{i,i+1\}\subseteq T\ \Rightarrow\ \{i,i+1\}\in B}}
        9^{|T\cap A|}. \tag{7}
$$
All $m+1$ affine columns are independent on $[N,5N)$ by the
strict-extension argument, and so are retained. The local rank on
these $m$ offsets is consequently at least $m+1+a+b'$. Each of the
remaining $N-m$ offset extensions raises rank by at least one whenever
the previous rank is at most $3N/2$. This uses the same $2N$-square
Hankel bound as above. If this threshold is passed, the rank already
exceeds $N+1+a+b'$ for large $L$, since $a+b'\le2m-1$. In either case
$$
                       u\ge a+b'. \tag{8}
$$

### Two bounds on the sum

First allow only binary exponents and forbid all adjacent nonzeros,
giving $F_{m+2}$ supports. Relax the $b'$ edge constraints one at
a time. Each step multiplies the number of supports by at most
$4/3$. In the enlarged family every support containing both endpoints
has four distinct versions obtained by deleting any subset of these
two points, and the versions from different such supports are disjoint.
Now give weight nine instead of one to including each coordinate
in $A$, one at a time. Before each change the total weight of sets
containing that coordinate is at most half the total, by deleting
it. Each change thus costs at most a factor five. This proves
$$
 M\le F_{m+2}5^a(4/3)^{b'}\le F_{m+2}5^u.
$$

For the other bound start with $10^m$ exponent vectors. Restrict
the $c=m-a$ coordinates outside $A$ to binary choices, at cost
$5^{-c}$. Under the uniform law on this product set the coordinates
are independent. For a forbidden edge $e$ let $t_e$ count its
binary endpoints. The probability $p_e$ of respecting the edge is
$19/100,11/20,3/4$ for $t_e=0,1,2$ respectively. In all three cases
$\sqrt{p_e}\le(1/2)(3/2)^{t_e}$. Partition the $f=m-1-b'$ forbidden
edges into two matchings by parity. The probability of respecting
all edges is at most the smaller of the two matching probabilities,
hence at most their geometric mean $\prod_e\sqrt{p_e}$.
As $\sum_e t_e\le2c$, this gives
$$
 M\le10^m 5^{-c}2^{-f}(3/2)^{2c}
 \le10^m 2^{-(c+f)}
 \le10^m 2^{u-(2m-1)} .
$$
Combining the two bounds with $M\ge29\rho/30$ proves (6).

The dependence on the Fibonacci scale in the first estimate has a
concrete source. With no square or adjacent product available, (7)
counts exactly the binary words avoiding 11. Their monomials are
independent on that same set of words, since the evaluation matrix
is triangular with diagonal one when indexed by supports in order
of size. This is sharp for the finite counting step. It makes no
optimality claim for the other constants, or any assertion that
$\pi$ attains a required Fourier rank.

## A control with only three recurrent pairs

Take independent equiprobable decimal blocks 11 and 12. Almost surely
the recurrent pairs are exactly 11, 12 and 21. There is an elementary
check that the two input rank statements hold almost surely for these
decimal digits. Work modulo two, where rank lower bounds imply real
rank lower bounds by integer minors.

Even positions are fixed and odd positions are independent fair bits.
For any nonempty fixed list of distinct starts, the probability that
the sum of those length-$k$ rows vanishes modulo two is at most
$2^{-\lfloor k/2\rfloor}$. Choose a parity represented among the starts
and use offsets making those positions random. As the chosen offsets
increase by two, the rightmost random bit in each equation is fresh.
Other-parity starts contribute constants. The union bound over
$O_{C',t}(k^t)$ possible lists of size at most $t$ is summable.

For the consecutive rank bound let $m=\lfloor(1-\delta)k\rfloor$.
If the first $m$ rows are dependent, some nonempty subset of the
starts of one parity has its mod-two sum constant on all the offsets
where that parity uses random bits. The other parity contributes a
constant at these offsets. For each parity there are at most
$2^{\lceil m/2\rceil}$ subsets and two possible constants. For
each nonempty choice the same fresh-bit estimate applies. After
summing over $O(k)$ first starts the bound is still summable.
Borel–Cantelli and countably many choices of integral $C',t$ and
rational $\delta>0$ give the assertions simultaneously. Hence (1)
and the margin bound hold for all fixed degrees in this control
while $R_k=k+1$ eventually.
The missing local dimension cannot follow from these rank inputs alone.

### Sharpness at the Fibonacci scale under the rank inputs

**Label** — `proof sketch`. A single irrational decimal can satisfy
both arithmetic estimates needed for the polynomial ranks and have,
in the notation of (6),
$$
                 \rho\asymp\varphi^L,\qquad Q=N+1
$$
for every sufficiently large $L$. Thus the exponent at which the
extra local columns first become unavoidable cannot be decreased
using those inputs alone.

Use the decimal digits 0 and 1, starting from a fictitious preceding
zero, with Markov transition probabilities
$$
 A=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad
 v=(\varphi,1)^t,\qquad P_{ij}=\frac{A_{ij}v_j}{\varphi v_i}.
$$
Since $Av=\varphi v$, the rows sum to one. The conditional probability
of a prescribed length-$r$ word given the preceding digit $i$ is zero
if forbidden, and otherwise $v_j/(\varphi^r v_i)$ with $j$ its final
digit. In particular every allowed initial cylinder has mass
comparable to $\varphi^{-r}$. The law $\nu$ of the decimal is Ahlfors
regular of dimension $s=\log_{10}\varphi$. At radius
$10^{-r}\le R<10^{1-r}$ a ball centered on the support contains one
such cylinder and meets at most 22. The law has no atoms, so the
decimal is almost surely irrational. Only pairs 00, 01 and 10 recur.

**Rank inputs.** Here are direct checks of the two instances of
separation used in the polynomial rank proof. Fix $C_0,\epsilon>0$.
First, for every integer $T\ne0$ and $0<v<1/4$,
$\nu\{x:\|Tx\|<v\}\ll v^s$. The intervals of radius $v/|T|$ about
the rational grid $j/|T|$ that meet the support number $O(|T|^s)$
by packing support points separated by at least $1/(2|T|)$.
Each interval has mass $O((v/|T|)^s)$. For a fixed number of terms
and bounded integer coefficients, the sums $T=\sum a_j10^{s_j}$
with $0\le s_j\le C_0 k$ have only polynomially many possibilities.
Summing the bound with $v=10^{-\epsilon k}$ shows that almost surely
all the nonzero sums satisfy $\|Tx\|>10^{-\epsilon k}$ eventually.
Boundary equalities have measure zero.

Second, almost surely for all large $k$,
$$
      D\|D10^i x\|>10^{-\epsilon k}
      \qquad(0\le i\le C_0k,\quad 1\le D\le10^k).
$$
For fixed $i$ group the integers $D$ dyadically into $B\le D<2B$.
A failure puts $x$ within $10^{-\epsilon k}/(B^2 10^i)$ of a
rational $p/(D10^i)$. Distinct centers are separated by at least
$1/(4B^2 10^i)$, so the same packing gives mass $O(10^{-s\epsilon k})$
per group. There are $O_{C_0}(k^2)$ choices of group and offset,
again summable after this bound. Borel–Cantelli and countable
choices of the parameters give both estimates together. These
suffice respectively for bounded sets of rows and consecutive
rows, hence for the polynomial rank conclusions. In particular
the affine rank is $N+1$. The local squares duplicate digits and
the adjacent products vanish, so $Q=N+1$.

**Fourier rank.** For a fixed length-$L$ word, partition the starts
in $[N,2N)$ by residue modulo $L$. In a class of size $h$ the words
are disjoint, and the conditional probability of a hit given all
earlier digits is at most $p=\varphi^{1-L}$. Thus the hit count $Z$
satisfies $\mathbb E 2^Z\le(1+p)^h$ by successive conditioning.
The chance of $Z>3ph$ is at most
$\exp(-(3\log 2-1)ph)$. Since $h\ge\lfloor10^L/L\rfloor$,
the union bound over $L$ classes and at most $2^L$ words is
summable in $L$. Almost surely every count on $[N,2N)$ is eventually
at most $3pN$. The collision probability is therefore at most $3p$.
The Fourier collision comparison gives $\rho\ge1/(12p)$, while the
Fibonacci word count gives $\rho\le5F_{L+2}$. This proves the
claimed order simultaneously with the rank inputs.

## Finite calibration

**Label** — `experiment`. Run `python workflows/experiments/pi_nonlinear_audit.py`
from the repository root with NumPy. For $k=16,32,64,128$ use the
tracked digits of $\pi$ and a deterministic control whose $j$th
two-digit block is $1,(1+(d_j\bmod 2))$. For both samples all three
kernel matrices of degrees $d=1,2,3$ have full rank $dk$ on the $dk$
starts beginning at $k$. The affine rank on $[k,5k)$ is $k+1$ for both.
The local quadratic ranks differ.

| $k$ | $R_k$ for $\pi$ | $R_k$ for the 11/12 control |
|---:|---:|---:|
| 16 | 48 | 17 |
| 32 | 96 | 33 |
| 64 | 192 | 65 |
| 128 | 384 | 129 |

Nonzero minors modulo 1009 or 1013 certify the lower bounds. The row
or column counts give the matching upper bounds, except on the local
control, where $x^2=3x-2$ and $xy=x+y-1$ on its allowed pairs.
This tests only finite samples and does not establish (2) or the
arbitrarily-late inequality.
