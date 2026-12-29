# Recurrence bounds for determinants of digit windows

**Label** — proof sketch. Use base $b$, fractional digits $d_n$ of
$\pi$ indexed from zero and a background digit $a$. Write
$$
 U_s(z)=\sum_{n\ge0}(d_{s+n}-a)z^n .
$$
Take $0\le s_0<s_1\le s_2<s_3\le CN$ with
$s_0+s_3=s_1+s_2$. In particular these may be four terms of an
arithmetic progression with **any** step. Suppose at least one of
$[s_0,s_1),[s_2,s_3)$ has a digit different from $a$. Then the
first $N$ coefficients of
$$
                D=U_{s_0}U_{s_3}-U_{s_1}U_{s_2}
$$
have real linear recurrence order at least $(1/6-o(1))N$,
uniformly at fixed $C$. When $s_1=s_2$ the constant is $1/5$.
Products are ordinary Cauchy products. The equality of the two
start sums is precisely a resonance excluded from the several-window
criterion in [Cauchy rank](20261228-cauchy-rank.md).
For four mutually separated starts, excluding the exact identity
$D=0\bmod z^N$ already follows by
[polynomial separation](20261229-joint-indicators.md#polynomial-separation-at-shifted-powers-of-a-moving-tail)
with one digit stream, taking the earliest tail as the origin and
rounding to $N$ digits. The additional conclusions here concern
linear recurrence order, small gaps and the constants for
[larger arrays](#larger-arrays-and-a-fibonacci-bound).
The arithmetic input throughout is the integer Subspace Theorem
for curve periods used in Cauchy rank. There is no local formalization.

Suppose only three adjacent pairs recur. Take $a$ to be the loop
digit and all starts beyond the exceptional prefix. The remaining
digits are $a$ and an isolated second digit. For each of these four windows
let $M_i$ be the set of offsets of that second digit in $[0,N)$.
Then for $0\le n<N$, $D_n$ up to a common nonzero factor is
$$
 \#\{(x,y)\in M_0\times M_3:x+y=n\}
 -
 \#\{(x,y)\in M_1\times M_2:x+y=n\}.
$$
In particular for four consecutive length-$N$ windows on the tail
at starts $O(N)$ the following description is impossible for all
large $N$. Choose **any** four sets $A_0,A_1,B_0,B_1$ of nonnegative
offsets. Require
$$
       M_{2i+j}=(A_i+B_j)\cap[0,N),\qquad i,j=0,1,
$$
with each sum below $N$ represented uniquely within its cell.
The four generating series would be the four products of the
set polynomials modulo $z^N$, forcing $D=0\bmod z^N$. The digit
condition holds by [two-shift separation](20261227-shifted-blocks.md).
This excludes a nonperiodic class even allowing a bounded number
of corrupted intervals of total length $o(N)$ in these windows,
as shown below. There is no prescribed label conclusion.

## Proof

Put $c=a/(b-1)$, $\theta_i=\{b^{s_i}\pi\}$ and
$v_i=b^{-s_i}(\lfloor b^{s_i}\pi\rfloor+c)$. Then
$$
 U_{s_i}(1/b)=b(\theta_i-c)=b^{s_i+1}(\pi-v_i).
$$
The two products in $D(1/b)$ have equal quadratic coefficients
in $\pi$. The remaining linear coefficient is nonzero. Indeed
$v_1-v_0$ is an integer multiple of $b^{-s_1}$, vanishing exactly
when the first intervening block is all $a$. We have
$|v_3-v_2|<b^{-s_2}$ with the analogous vanishing criterion.
Thus $v_1-v_0\ne v_3-v_2$. In particular $D(1/b)$ is irrational.

For $h_0\ge h_1>0$, set $t$ equal to the number of distinct starts.
There is no nontrivial relation
$$
 A+B D=0\bmod z^N,\qquad \deg A<h_0,\quad\deg B<h_1,\qquad
 h_0+(t+1)h_1\le(1-\epsilon)N
$$
for fixed $\epsilon>0$ and all large $N$. A recurrence of order
$p$ gives such a relation with $h_0=h_1=p+1$ by reversing its
coefficients. In proving the assertion use the integer reduction
from [Cauchy rank](20261228-cauchy-rank.md). The first
$r=\lceil N^{2/3}\rceil$ shifts of a real relation give deficiency
at least $r$ in the matrix with both widths increased by $r$.
Its entries are $O_b(N)$. Pigeonholing lists from $[0,\lceil
b^{\sqrt N}\rceil]$ on a row basis gives a nonzero integer
relation of subexponential height at the increased widths, since
$r\sqrt N\gg N\log N$. Divide out common factors $1-bz$ until
the evaluations at $1/b$ are not both zero. This preserves the
congruence, integrality and coefficient bound by division from
the top.

Form the integer polynomial
$$
 P(X)=(b-1)^2 b^{h_0+r}\left[A(1/b)+b^2 B(1/b)
 ((X_0-c)(X_3-c)-(X_1-c)(X_2-c))\right],
$$
identifying variables for equal starts. Irrationality gives
$P(\theta)\ne0$, and the congruence bounds its modulus by
$b^{h_0-N+o(N)}$. All nonconstant coefficients are divisible
by $b^{h_0-h_1}$ and all Taylor coefficients at $\theta$ have
modulus at most $b^{h_0+o(N)}$.

Use the proof of [estimate (3)](20261228-cauchy-rank.md#arithmetic-estimate-at-the-actual-tails)
with this support, $m_0=0$ and $m_\alpha=h_0-h_1$ otherwise.
One row is saved. In the coefficient vector of
$Q(Z)=P((b^{s_i}Z_i-\lfloor b^{s_i}\pi\rfloor)_i)$ the two top
coordinates are negatives of one another by the equal start sums.
The selected basis on the minimal rational subspace therefore has
size at most $t+2$. Keep evaluation at infinity as in that proof.
Its matched product over places is at most $b^{h_0-N+o(N)}$.
Each of the at most $t+1$ remaining rows contributes at most
$b^{h_1+o(N)}$ by the divisibility and Taylor bounds. This gives
an exponentially small product, the same contradiction there.

For the corrupted-interval assertion pass to a subsequence on
which all endpoints divided by $N$ converge. In an initial
$\delta N$ positions of each cell, for some fixed $\delta>0$,
the changes are confined to the first $o(N)$ positions. Thus in
the preceding proof replace each $U_{s_i}$ by itself plus an
integer polynomial of degree $o(N)$ and bounded coefficients
giving the corrections. Its evaluation adds to $\theta_i$ a
rational of logarithmic height $o(N)$. Clear the common denominator
at subexponential cost. The two top coordinates remain opposites.
The linear coefficient remains nonzero too. Use the same two
digits for the corrected marker words, so all deviations from $a$
have one sign. Separation guarantees a marker within $o(N)$
positions after the initial changes in the first cell. Thus the
corrected $v_1-v_0$ has modulus at least $b^{-s_0-o(N)}$.
Indeed $b^{s_0}(v_1-v_0)$ after correction is the corrected
first block of deviations evaluated with weights $b^{-n-1}$,
up to $O(b^{-N})$ from the correction at $s_1$. By contrast
$|v_3-v_2|$ after correction is $O(b^{-s_2})$. Now apply the same
argument with precision $\lfloor\delta N\rfloor$ and constant
widths to exclude the corrected identity.

## Larger arrays and a Fibonacci bound

Fix $r\ge2$ and $0<\delta<C$. Let
$$
      s_{ij}=u_i+v_j\in[0,CN],\qquad 0\le i,j<r,
$$
where both increasing integer lists have gaps at least $\delta N$.
Consider the series determinant
$$
                   T(z)=\det (U_{s_{ij}}(z))_{i,j<r}.
$$
For all large $N$ its first $N$ coefficients have recurrence
order at least
$$
               (1/B_r-o(1))N,\qquad B_r=\binom{2r}{r}.
$$
For the $2r-1$ windows in arithmetic progression
$s_{ij}=s+(i+j)h$ one may take **$B_r=F_{2r+1}$**, where
$F_0=0,F_1=1,F_{i+2}=F_{i+1}+F_i$. This gives the denominators
$5,13,34,89$ for $r=2,3,4,5$. The two-by-two bound proved earlier
also works with small gaps under its digit condition. Here all
gaps in each list are proportional, with no restriction on
coincidences or close encounters between different sums.

Both bounds persist on adding arbitrary integer polynomials of
degree $o(N)$ and coefficient heights $b^{o(N)}$ to individual
entries. For the Fibonacci bound keep the same corrections at
equal starts. In particular there is no factorization modulo $z^N$
through an inner dimension below $r$, even over real truncated
power series. Such a factorization would give determinant zero
by multilinearity. For any bounded number of corrupted intervals
of total length $o(N)$, the same impossibility follows on a
shorter prefix by the subsequence argument above. Use the general
bound if corrections at equal starts differ.

For example, partition $r^2$ consecutive length-$N$ windows into
an $r$ by $r$ table in row order, starting anywhere at $O(N)$.
In a three-pair tail the isolated digit cannot be placed by
superimposing $r-1$ grids of sumsets, one set per row and one
per column in each grid, with exactly one representation of each
marker and none elsewhere, even with those interval errors.
This choice has $u_i=s+irN$ and $v_j=jN$. No assumption on pair
counts is needed for the recurrence estimates themselves.

### Nonvanishing at the actual tails

First, for every such array, even after the indicated corrections,
$$
                       |T(1/b)|\ge b^{-o(N)}.
$$
This type of nonvanishing is related to
[polynomial separation at shifted tails](20261229-joint-indicators.md#polynomial-separation-at-shifted-powers-of-a-moving-tail).
Here an induction also identifies the nonzero linear coefficient
in $\pi$, needed to handle the polynomial $A+B T$.

Every entry at $1/b$ has form $b^{s_{ij}+1}\pi$ plus a rational,
and absolute value $b^{o(N)}$ at most. From each row $i<r-1$
subtract the last row times $b^{u_i-u_{r-1}}$, and do the same
with columns using $v$. The only remaining entry with a nonzero
coefficient of $\pi$ is the bottom right. The upper left minor
differs in value from the original leading minor by at most
$b^{-\delta N+o(N)}$, since $r$ is fixed. It is nonzero by
induction, with the empty determinant equal to one. Thus $T(1/b)$
is irrational. Applying (3) of [Cauchy rank](20261228-cauchy-rank.md#arithmetic-estimate-at-the-actual-tails)
to the determinant as a polynomial of the tails, clearing the
corrections at cost $b^{o(N)}$, now gives the lower bound. All
Taylor coefficients have size at most $b^{o(N)}$ at those tails.
This completes the induction.

### The number of independent coefficient coordinates

Apply the same real-to-integer argument to $A+B T$ as for four
windows. Use $h_0+(B_r-1)h_1\le(1-\epsilon)N$.
The uncorrected product coefficients through $N$ are polynomially
bounded. In the corrected case the matrix entries may instead be
$b^{o(N)}$. To make the pigeonhole step explicit, let
$L_N\ge\log_b(N+2)$ bound their logarithmic heights with
$L_N=o(N)$. Increase the widths by
$q=\lceil N^{2/3}L_N^{1/3}\rceil=o(N)$ and pigeonhole lists
with entries through $\lceil b^q\rceil$. Here $q^2/(N L_N)$
tends to infinity. The tail of the resulting series
at $1/b$ is $b^{-N+o(N)}$ by the polynomial growth of the
uncorrected coefficients and the correction bounds. Thus after
clearing denominators as before, the evaluation costs
$b^{h_0-N+o(N)}$, each other matched row at most $b^{h_1+o(N)}$.
Use separate variables for each array entry, even for equal starts.
The Taylor argument uses only the coordinate divisibility and
the displayed bounds, so coincident shifts are allowed.

To count rows, put $p_{ij}=\lfloor b^{s_{ij}}\pi\rfloor$ and let
$e_{ij}$ be the correction evaluated at $1/b$. In the substitution
$X_{ij}=b^{s_{ij}}Z_{ij}-p_{ij}$ the determinant becomes a common
scalar times
$$
       \det(Z_{ij}-C_{ij}),\qquad
       C_{ij}=b^{-s_{ij}}(p_{ij}+c-e_{ij}/b).
$$
Indeed the product of the extracted powers of $b$ is independent
of the permutation. The coordinates of the resulting polynomial
are, up to sign and the same scalar, complementary minors of $C$.
The constant coordinate may also include the term from $A$.
Thus for each choice of row and column subsets the corresponding
monomial coefficients agree up to fixed signs, and the coordinate
vector lies in a fixed rational subspace of dimension at most
$\sum_{\ell=0}^r\binom r\ell^2=\binom{2r}r$. The empty choice
already provides a coordinate for the constant term.

For arithmetic progressions $C$ is Hankel. The span of all
order-$\ell$ minors of a symbolic Hankel matrix $(c_{i+j})$
has dimension $\binom{2r-\ell}{\ell}$. Indeed for $\ell>0$
substitute
$$
               c_m=\sum_{j=1}^{\ell} X_j t_j^m .
$$
This is injective on homogeneous forms of degree $\ell$. The
coefficient of $X_1\cdots X_\ell$ is the polarization up to a
nonzero scalar on $\ell$ moment vectors $(1,t,\ldots,t^{2r-2})$,
and those vectors span by Vandermonde. Every minor becomes
$X_1\cdots X_\ell$ times two alternating determinants in the
$t_j$, each of individual degree at most $r-1$. Divide out the
common monomial and squared Vandermonde. What remains is symmetric
of degree at most $2r-2\ell$ in each variable. The number of
multisets of $\ell$ exponents from $0,\ldots,2r-2\ell$ gives the
upper bound. Conversely for $\ell$ indices $m_i$ in $[0,2r-2]$
with gaps at least two, use rows $\lfloor m_i/2\rfloor$ and
columns $\lceil m_i/2\rceil$. The diagonal monomial is leading
lexicographically with $c_0>c_1>\cdots$, by successively taking
the unique smallest index. These $\binom{2r-\ell}{\ell}$
different leading monomials give independence.

The rational linear relations for each size are independent of
the values of $C$. Counting also the empty minor gives
$\sum_{\ell=0}^r\binom{2r-\ell}{\ell}=F_{2r+1}$ by counting
tilings of length $2r$ by singles and dominoes.
In either case at most $B_r-1$ selected rows remain besides
evaluation. This proves the claimed recurrence bounds.

## A comparison passing the two progression tests

Here is an uncountable excluded class. For each $N=2^k$ independently
use $[4N,8N)$ for the four consecutive cells. In each of the four
sets take $K=\lfloor N^{1/32}\rfloor$ independent discrete uniform samples
in $\{0,\ldots,N-1\}$, all choices independent. Place ones at the indicated
sums and zeros elsewhere. Ignore finitely many initial bands.
Almost surely the following properties hold.

* Every fixed proportional subinterval of a band has $\gg K^2$
  markers uniformly for large $k$, with the constant depending
  on its relative length. Indeed each interval in a fixed fine
  rational grid receives a positive proportion of each set of
  samples by the variance bound and summability of $1/K$.
  Any interval of fixed positive length in one cell in normalized
  coordinates contains the sum of two such grid intervals.
* Absorb $(4+2i)N$ into each $A_i$ sample and $jN$ into each $B_j$
  sample, so marker positions are sums of two variables. No
  formally nonzero signed sum of at most eight variables, allowing
  repetitions, is zero on a sufficiently late tail. With largest
  uncancelled scale $N$, there are $O(K^8)$ lists after cancellation,
  since the total number of variables up to that band is $O(K)$.
  Conditioning on the others gives probability at most $1/N$ for
  each. This proves unique representation and shows each nonzero
  difference through this band occurs $O(K)$ times. Indeed the
  signed expression is uniquely determined, with at most one
  common summand cancelled. The same estimate for four variables
  against any fixed bounded target gives gaps tending to infinity.
* Consequently the digits have exactly three recurrent pairs and
  are nonperiodic. Any fixed number of distinct shifts up to $CL$
  gives length-$L$ columns linearly independent together with
  the constant column for large $L$. In each column $\gg_C L^{1/16}$
  ones are available, and at most $O_C(L^{1/32})$ overlap any
  other column. Hence every unit row and the zero row occur.
  The separated-marker lemma of
  [overlapping progressions](20261229-overlapping-progressions.md)
  applies since there is no long proportional period. These
  examples give even literal overlap, with no bound on the number
  of disjoint configurations by the same fixed-grid argument.
* They also pass the individual real rank test for splitting
  [even and odd binary positions](20261228-index-bits.md).
  Differences in one row or column are signed sums of distinct
  powers of four or twice such sums. There are $O(N^{\log_4 3})$
  such integers of modulus at most $8N$ by dominance of the top
  power. The same union bound for four variables costs
  $O(K^4 N^{\log_4 3-1})$, summable. Thus translated index
  matrices on the tail have at most one marker per row and
  column, so rank equals marker count. Finite prefix changes
  have bounded rank cost.

Distinct marker sets give distinct numbers. Each fixed output has
probability zero, since a prescribed marked position in one late
band has probability at most $K^2/N$ and almost surely every late
band has a marker. These comparisons do not assert the full
arithmetic estimates on the examples.
