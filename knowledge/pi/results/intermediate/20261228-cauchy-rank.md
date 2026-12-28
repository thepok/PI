# Sharp order of polynomial relations on a window of π

**Label** — `proof sketch`. Fix an integer base $b\ge2$ and $C>0$.
Let $a_n$ be the fractional digits of $\pi$, indexed from zero. Set
$$
             F_s(z)=\sum_{n\ge0}a_{s+n}z^n .
$$
Only the $N$ digits starting at $s$ matter modulo $z^N$. Powers use
ordinary Cauchy products, so for example the coefficient of $z^k$
in $F_s^2$ is $\sum_{j=0}^k a_{s+j}a_{s+k-j}$.

## One window

For fixed integer $d\ge1$ and $\epsilon>0$, for all sufficiently
large $N$, uniformly over $0\le s\le CN$, let
$h_0\ge h_1\ge\cdots\ge h_d\ge1$ be integers with
$\sum_i h_i\le(1-\epsilon)N$. The columns
$$
       z^j F_s(z)^i \pmod{z^N},
           \qquad 0\le i\le d,\quad 0\le j<h_i                  \tag{1}
$$
are linearly independent over $\mathbb R$. In particular the
minimum possible maximum degree in $z$ of a nonzero polynomial
$P(z,Y)$ of $Y$-degree at most $d$ satisfying
$P(z,F_s(z))=0\bmod z^N$ is
$$
                        \frac{N}{d+1}+o(N).
$$
Indeed, the opposite bound follows by taking more than $N$ columns.
For a quadratic test, even completely arbitrary real coefficients
in $A+B F_s+C_2 F_s^2$ require maximum degree at least
$(1/3-o(1))N$ to cancel all $N$ terms. For all nonincreasing
widths the rank is $\min(N,\sum_i h_i)-o(N)$ by shortening the
widths when necessary.

The [earlier polynomial estimate](20261228-digit-polynomials.md)
also treats growing degree and positive characteristic. Here we
keep degree fixed to obtain the sharp leading constant in
characteristic zero at every start up to $CN$.

## Several windows

Use $t$ starts $0\le s_i\le CN$, $t$ fixed. Let $\mathcal D$
be any fixed nonempty finite down-set of multi-indices, so it
contains every $\beta\le\alpha$ coordinatewise whenever it contains
$\alpha$. Take positive integer widths with $h_\beta\ge h_\alpha$
for $\beta\le\alpha$, and $\sum_{\alpha\in\mathcal D} h_\alpha
\le(1-\epsilon)N$. The same independence holds for
$$
         z^j\prod_i F_{s_i}(z)^{\alpha_i}\pmod{z^N},
         \qquad \alpha\in\mathcal D,\quad 0\le j<h_\alpha,
$$
provided that for distinct $\alpha,\beta\in\mathcal D$ of equal
total degree, ordered by $s\cdot\alpha\le s\cdot\beta$,
$$
             s\cdot(\beta-\alpha)\ge h_\beta+\epsilon N .         \tag{2}
$$
Here the width $h_0$ uses the all-zero index. For two starts it suffices
that they differ by at least $h_0+\epsilon N$. For one start (2)
is vacuous. Very close starts can give exact dependencies via
$F_s-z^g F_{s+g}=\sum_{j<g}a_{s+j}z^j$.

## Arithmetic estimate at the actual tails

Write $\theta_i=\{b^{s_i}\pi\}$ and
$P_\alpha(X)=[U^\alpha]P(X+U)$. Let $P$ have integer coefficients
of size $b^{O(N)}$, supported on $\mathcal D$. Suppose
$b^{m_\alpha}$ divides the coefficient at $\alpha$, with
$0\le m_\alpha\le O(N)$ nondecreasing coordinatewise. Then
$$
 P(\theta)\ne0\quad\Longrightarrow\quad
 \frac{|P(\theta)|}{b^{m_0}}
 \prod_{0\ne\alpha\in\mathcal D}
   \max\left(1,\frac{|P_\alpha(\theta)|}{b^{m_\alpha}}\right)
                           \ge b^{-o(N)}.                        \tag{3}
$$
The error is uniform with all the fixed parameters, including the
height cap. With $m_\alpha=0$ and maximum coefficient $H\ge1$
this gives $|P(\theta)|\ge H^{1-|\mathcal D|}b^{-o(N)}$ whenever
nonzero. For example, for one tail and degree at most $d$ this
is $H^{-d}b^{-o(N)}$ with no dependence on the start within the
stated range. Every nonzero polynomial in one tail evaluates to a
nonzero number by transcendence of $\pi$.

Put $p_i=\lfloor b^{s_i}\pi\rfloor$ and let $q_\alpha$ be the
integer coefficients of
$$
                Q(Z)=P\big((b^{s_i}Z_i-p_i)_i\big).
$$
Two facts hold with $w_\alpha=s\cdot\alpha$. First,
$b^{w_\alpha+m_\alpha}\mid q_\alpha$, by the monotonicity of the
$m_\alpha$. Second, at $\boldsymbol\pi=(\pi,\ldots,\pi)$,
$$
      [U^\alpha]Q(\boldsymbol\pi+U)
                         = b^{w_\alpha}P_\alpha(\theta).         \tag{4}
$$
The left sides are **fixed linear forms** in $q$, independent of the
starts. Their coefficients are in the curve-period field since
$\pi=4\int_0^1(1+x^2)^{-1}\,dx$ and this field is closed under
products.

If (3) fails by an exponential factor along an infinite sequence,
take a rational subspace of smallest dimension containing infinitely
many corresponding $q$. Restrict to that subsequence. Select
coordinate functionals forming a basis on this subspace, greedily
in descending order of total degree with fixed tie breaking. These
coordinates give an integer vector of size at most $b^{O(N)}$.
The corresponding forms (4) are a basis as well. Each differs from
its coordinate by a combination of earlier coordinates, hence of
earlier selected ones. Include evaluation $Q(\boldsymbol\pi)$ in
the archimedean basis, if necessary replacing one form. This works
because evaluation is nonzero on the sequence. In selected coordinates
the change of rational coordinates uses only fixed rational numbers.

At each prime dividing $b$ use just the selected coordinate forms.
For every retained matched pair of rows the product over all
places in use is at most $b^{-m_\alpha}|P_\alpha(\theta)|$ by
divisibility and (4). The unmatched evaluation, or the row at
$\alpha=0$ if selected, contributes at most
$b^{-m_0}|P(\theta)|$ since even the removed row's finite coordinate
is divisible by $b^{m_0}$. Thus the full product is bounded by the
left side of (3).

In dimension one the product is bounded below by a positive constant
by the product formula for the nonzero integer coordinate. In higher
dimension, the [integer Subspace Theorem for curve periods](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200)
gives a finite union of proper rational subspaces in these coordinates,
contradicting minimality. Indeed a bound $b^{-\delta N}$ for a fixed
$\delta>0$ is at most a fixed negative power of the vector size.
This proves (3).

## From real dependence to small integer coefficients

Suppose a dependence exists, writing $F^\alpha=\prod_i F_{s_i}^{\alpha_i}$.
Let $r=\lceil N^{2/3}\rceil$ and enlarge each width to
$h_\alpha+r$. The dependence and its first $r$ shifts remain zero
modulo $z^N$. They are linearly independent coefficient lists by
polynomial multiplication. The enlarged matrix thus has rank at
most $m-r-1$, with $m$ the enlarged column count. Its entries are
integers of size $N^{O(1)}$ by the fixed degree.

Take lists in $\{0,\ldots,B\}^m$ where $B=\lceil b^{\sqrt N}\rceil$.
Their images on independent rows have at most
$(1+B N^{O(1)})^{m-r-1}<(B+1)^m$ possibilities for large $N$ since
$r\log B\gg N^{7/6}$ and $m=O(N)$. Subtracting a collision gives
integer polynomials $A_\alpha(z)$, not all zero, with coefficient
bounds $B$, degrees below $h_\alpha+r$, and
$$
                   \sum_\alpha A_\alpha F^\alpha=0\bmod z^N.    \tag{5}
$$
While every $A_\alpha(1/b)$ is zero, divide every polynomial by
$1-bz$. This preserves (5) since the divisor is a unit at zero.
It preserves integrality and the bound $B$ by division from the
leading coefficient, using $(B+B)/b\le B$. At least one value at
$1/b$ is now nonzero.

## Comparing the orders

Take $H_0=h_0+r$ and apply (3) to
$$
       P(X)=b^{H_0}\sum_\alpha A_\alpha(1/b)b^{|\alpha|}X^\alpha,
                        \qquad m_\alpha=h_0-h_\alpha .
$$
The divisibilities follow from the degrees, and the height and all
Taylor coefficients at $\theta$ are bounded by $b^{h_0+o(N)}$.
As $F_{s_i}(1/b)=b\theta_i$, (5) gives
$$
                         |P(\theta)|\le b^{h_0-N+o(N)} .
$$
Indeed the remaining coefficients of the series in (5) at $n\ge N$
are bounded by $B(n+1)^{O(1)}$ and the evaluation tail is geometric
up to this polynomial loss.

To check nonvanishing consider $Q(Z,\ldots,Z)$ as a polynomial
in one variable. If $P$ has degree $l$, its leading candidate
coefficient is
$\sum_{|\alpha|=l}[X^\alpha]P\ b^{s\cdot\alpha}$.
A single nonzero term suffices. Otherwise the least power among
the nonzero terms cannot cancel. Indeed after removing this power
$b^{s\cdot\alpha}$, all later terms at $\beta$ are divisible by
$b^{s\cdot(\beta-\alpha)+h_0-h_\beta}$, with exponent at least
$h_0+\epsilon N$ by (2). The first coefficient has size at most
$b^{h_0+o(N)}$. Thus this diagonal polynomial is
nonzero, and evaluating it at $\pi$ gives $P(\theta)\ne0$.
Now the left side of (3) is at most
$$
                      b^{\sum_\alpha h_\alpha-N+o(N)},
$$
which is impossible. This proves (1) and the multivariate assertion.

## All starts with one exceptional set of primes

In (1) the same conclusion holds over every field of characteristic
$p$ outside a single set of primes of total log weight $O(\log N)$.
The set covers **all** $0\le s\le CN$ and all the allowed widths.
More precisely let $a_p$ be the greatest $a\ge1$ for which any of
these tests has a relation modulo $p^a$ with some coefficient a unit
modulo $p$, or zero in the absence of one. Then
$$
                         \sum_p a_p\log p=O(\log N).             \tag{6}
$$
In particular all primes larger than some fixed power of $N$ work
simultaneously. The implied constants can depend on $b,d,C,\epsilon$.

Take $l=\lfloor\delta N\rfloor$ with $\delta>0$ small enough that
$(d+1)(d+2)\delta<\epsilon/2$. Round the start down to a multiple
$s'$ of $l$ and every width up to a multiple of $l$. With
$u=s-s'<l$ write $F_s=z^{-u}(F_{s'}-B)$ for $\deg B<u$ (take
$B=0$ for $u=0$). Substitute in the putative relation and multiply
by $z^{du}$. This substitution remains injective on the formal
polynomial modulo $p$, by considering the highest power of its
second variable. It preserves the congruence through order $N$.
At power $j$ the new width is at most the rounded $h_j$ plus
$dl$, by monotonicity of the widths. Enlarge each rounded width by
$(d+1)l$ to allow a further $l$ shifts. The sum is below
$(1-\epsilon/2)N$. There are only boundedly many enlarged matrices.

For each choose a nonzero full-column minor $\Delta$ using (1).
Its log modulus is $O(N\log N)$ by the entry bounds. A relation
to precision $p^a$ contributes $l$ independent coefficient lists
modulo $p$ by shifting in $z$ through $0,\ldots,l-1$. Complete
them to an integral square matrix invertible modulo $p$ and
multiply the minor matrix by it on the right. Then $p^{al}$
divides $\Delta$. Summing valuations over the bounded list of
minors proves (6). Column independence over the prime field
persists under field extension.

## A test on the original adjacent pairs

Suppose only three pairs recur. By strong connectivity of the
recurrent graph and irrationality the labels are $aa,ac,ca$ with
$a\ne c$. At every sufficiently late start the series of any function
of the pair, nonconstant on this triple, is
$$
                 G(z)=u/(1-z)+v F_s(z)
                    +w(F_s(z)-a_s)/z
$$
for scalars with $(v,w)\ne(0,0)$. This is affine interpolation on
three noncollinear points, valid also in characteristic $p>b$.
At earlier starts there can be an additive polynomial correction
of uniformly bounded degree. Substituting this expression into
a relation on $G$ and clearing denominators preserves nonvanishing
as a formal polynomial in $F_s$ since $v+w/z\ne0$. At each power
the width increases by at most a fixed constant by monotonicity,
so (1) with slightly smaller slack applies.

Consequently (1) would hold for **every** such observable, even
with the function chosen separately for each test, over characteristic
zero and all fields outside a common exceptional set of log weight
$O(\log N)$. This includes the indicator of a digit change. A
failure for that indicator in characteristic zero at arbitrarily
large lengths with fixed positive slack and fixed $d$ would force
a fourth recurrent pair. This is a necessary condition under the
three-pair hypothesis, with no such failure established here.

## Scope

This is a statement about exact equations on a window of actual
digits. It leaves the occurrence of prescribed words open. In
particular, multiplication of power series sums over all index
splittings. It does not test the pointwise product of two adjacent
digits. The [sparse construction](20261227-sparse-subspace.md)
also illustrates why the integer Subspace Theorem input alone
cannot settle that question.
