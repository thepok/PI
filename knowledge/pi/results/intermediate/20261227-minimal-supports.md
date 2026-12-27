# Minimal supports under a ten-shift miss

**Label** — `proof sketch`. Let $D$ be the set of fractional decimals
with adjacent digit sums at most nine and $U=\bigcup_{h=1}^9(\pm hD)$
modulo one. Suppose that every sum of ten decimal shifts of $x$
after a fixed cutoff with a fixed minimum spacing lies in $U$
modulo one. In the symbolic decimal orbit closure of $x$, **the support of
every ergodic invariant probability is minimal**. Thus every point
of such a support returns to each of its prefix cylinders with bounded gaps.
In particular an ergodic measure with a periodic point in its support
is supported on that finite orbit.

Consequently, under this miss, every invariant probability is purely
atomic if and only if every minimal subsystem is finite. Indeed an
infinite minimal subsystem carries an ergodic probability and has no
periodic point. In the other direction use [ergodic decomposition, §7.2](https://math.berkeley.edu/~fengt/ergodic_theory.pdf#page=34)
and the countability of periodic points. Whether an infinite minimal
subsystem exists remains open here. This argument gives no ten-term escape for $\pi$. The restriction on arbitrary
[topologically weakly mixing subsystems](20261227-shift-complexity.md#topological-weak-mixing-under-a-ten-shift-miss) is a separate statement.

## The lifted system

Let $\sigma$ be the shift on the compact space of two-sided decimal
sequences. Write $\rho(w)=\sum_{j\ge1}w_j10^{-j}$ modulo one and
$Tz=10z\bmod1$. Write $X$ for the original one-sided decimal orbit
closure. Every prefix of every point in the support of an invariant
probability on $X$ occurs arbitrarily late in $x$. Indeed a cylinder
whose word has only finitely many occurrences in $x$ has uniformly
bounded total visits along every orbit in $X$, by approximation with
shifts of $x$. Its invariant probability is zero.

Fix an ergodic probability on $X$ and project it by $\rho$ to the
circle, obtaining $\lambda$. Take an ergodic lift $\nu$ to the
two-sided decimal shift under $w\mapsto2520\rho(w)$. Such a lift
exists since this is a continuous surjective factor map. Lift first
as a probability, average its shifts and take a weak limit. Since $\lambda$ is ergodic, every invariant-probability
decomposition of a lift projects to $\lambda$ in each summand of
positive weight. Thus an extreme invariant lift is
[ergodic](https://people.math.harvard.edu/~ctm/papers/home/text/class/notes/ergodic/course.pdf#page=36). Write
$W=\operatorname{supp}\nu$.

For any ten points $w_i\in W$, allowing repetitions, put
$$
 S_u=\sum_{i=1}^{9}T^u\rho(w_i)+T^{u-1}\rho(w_{10}).
$$
Then $2520 S_1\in U$ modulo one. Each $2520\rho(w_i)$ lies in
the support of $\lambda$, hence
is approximable by arbitrarily late shifts of $x$. Choose the ten
starts successively farther apart than the prescribed spacing plus
one, stagger the first nine by one, and use closedness of $U$.
As in the word-complexity argument some one of the 54 colors
$A=\pm2520/h,\ c=1000j/h\bmod1$ with $0\le j<h\le9$ satisfies
$$
 A S_u+10^{u-4}c\in D\pmod1\qquad(u\ge4).                   \tag{1}
$$
Indeed divide the initial membership by the signed multiplier,
then apply $T^{u-1}$.

## A restriction on simultaneous returns

Take two cylinders $B,C$ in $W$ given by length-$m$ words starting
at digit one, agreeing in the last nine digits and differing at
some position $b\ge8$. Choose $b$ as the rightmost difference.
There is **no** $\eta>0$ such that for every nonempty relatively
open $P\subset W$ the set
$$
 \{n\ge0:\nu(P\cap\sigma^{-n}B)>0,\quad
              \nu(P\cap\sigma^{-n}C)>0\}
                                                               \tag{2}
$$
has lower asymptotic density at least $\eta$.

Otherwise choose $L>10/\eta$. On $W^L$ fix a color in (1) for
each ordered choice of ten distinct coordinates. The finitely many
such assignments give a closed cover, so one assignment works on
a nonempty open rectangle $\prod_i P_i$. By averaging (2) over
these $L$ sets some common $n$ permits at least ten coordinates
each to reach either $B$ or $C$ independently. Their fixed color,
with $c$ replaced by $10^n c$, must work for all those choices.

This contradicts the [two-choice argument for ten shifts](20261227-shift-complexity.md#two-choices-and-their-tails).
The five digits ending at $b$ have different last digits and are
followed by nine common digits. The timing $u=b-4,\ldots,b-1$ and
truncation error at most $25200\cdot10^{-9}$ apply unchanged. One
of the twenty choices rules out the common color.

## Passing from returns to topological fibers

Use the Kronecker factor $\kappa:W\to K$ of the ergodic system,
an almost-everywhere defined measurable factor onto a compact
metrizable abelian group with Haar probability $m_K$ and dense
rotation by $\alpha$. Its $L^2$ space is the closed span of the
eigenfunctions of the shift. Let $Y\subset K\times W$ be the
support of the law $\gamma$ of $(\kappa(w),w)$, invariant and
ergodic under $(t,w)\mapsto(t+\alpha,\sigma w)$. Write $Y_t$ for
the fiber at $t$.

For the two cylinders above put
$g=\mathbb E_\nu(1_B\mid K)$ and $h=\mathbb E_\nu(1_C\mid K)$.
Then
$$
 E=\{t:Y_t\cap B\ne\varnothing,\ Y_t\cap C\ne\varnothing\}
   =\operatorname{supp}(g\,m_K)\cap\operatorname{supp}(h\,m_K)
$$
since the cylinders are clopen and projection of a compact set
is closed. We claim $m_K(E)=0$.

For any nonempty open $P\subset W$ let
$f=\mathbb E_\nu(1_P\mid K)$ and define the continuous functions
$$
 G(s)=\int_K f(x)g(x+s)\,dm_K(x),\qquad
 H(s)=\int_K f(x)h(x+s)\,dm_K(x).
$$
For fixed $t\in E$ we have $G(t-x)>0$ for almost every $x$ with
$f(x)>0$. Indeed if $A$ is a positive-measure exception, then
$$
 0=\int_A G(t-x)\,dm_K(x)
   =\int_K g(t+z)\left(\int_A f(x+z)\,dm_K(x)\right)dm_K(z).
$$
The inner integral is continuous in $z$ and positive at zero,
contradicting $t\in\operatorname{supp}(g\,m_K)$. The same holds
for $H$. Fubini gives an $x$ with both inequalities for almost
every $t\in E$, since $\int f=\nu(P)>0$. Therefore
$$
 m_K\{s:G(s)>0,\ H(s)>0\}\ \ge\ m_K(E).
$$

The correlations $\nu(P\cap\sigma^{-n}B)$ differ from $G(n\alpha)$
by an error whose mean square over $0\le n<N$ tends to zero.
The same holds for $C,H$. By equidistribution of the dense
rotation, the lower density in (2) is at least the Haar measure
of each open set $\{G>\epsilon,H>\epsilon\}$, $\epsilon>0$.
Letting $\epsilon$ decrease gives the lower bound $m_K(E)$ for
every $P$. The restriction on returns proves the claim.

## Minimality

Outside a single null set of phases, the conclusion for all pairs
of cylinders holds at every integer translate of the phase.
Consequently if two points in $Y_t$ agree on any nine consecutive
digits, they agree on the entire past up to the end of that block.
Indeed include any earlier differing digit as position at least
eight by moving the start of the cylinder far enough to the left.

Each such fiber has size at most $10^9$. Given any larger finite
collection, choose for each pair one position where they differ
and take a nine-digit block later than all those positions. Its
words would be pairwise distinct. Moreover almost surely different
fiber points differ already in digits $1,\ldots,9$. To see this,
the number of distinct nine-blocks in the fiber is nondecreasing
as the block moves to the right, by the past agreement property.
This bounded count has the same distribution at every position
by invariance, hence is constant along almost every orbit of
phases. Far enough to the right it equals the size of the finite
fiber, as just shown.

Let $Z$ be any minimal nonempty compact invariant subset of $Y$.
It projects onto $K$ by minimality of the rotation. The fiber
sizes for $Y,Z$ are constants $N,M$ almost everywhere by
ergodicity of the rotation, with $1\le M\le N\le10^9$. Equivalently
these are the almost sure counts of distinct first nine-blocks.
For each of $Y,Z$ this block count is upper semicontinuous,
because each block is present on a closed set of phases. It can
never be less than its almost sure value since Haar measure has
full support. At a phase where both counts are minimal, shrink
to a nonempty open neighborhood on which no new blocks appear.
Both block lists are then constant there.

Choose a block from the list for $Z$ on that open set. The part
of $Y$ over the open set with that block has positive $\gamma$
measure by full support. For almost every phase there is only one
point of $Y$ with that block, and it belongs to $Z$. Thus
$\gamma(Z)>0$. Ergodicity gives $\gamma(Z)=1$, so $Y=Z$.
Projection gives minimality of $W$ and of $\operatorname{supp}\lambda$.
An infinite minimal circle support contains no rational point,
since a rational has a finite forward orbit. In that case the
original symbolic support projects bijectively and hence
homeomorphically to the circle support. For a finite circle
support there are only finitely many decimal spellings and the
original ergodic measure is supported on a periodic orbit.

## Background on the ergodic argument

Besides the ten-shift split, the proof uses the standard ergodic
decomposition and compactness of invariant lifts, and the following
Hilbert-space facts about the Kronecker factor. One construction
takes a countable list of unit-modulus eigenfunctions, one for each
eigenvalue. Their joint map intertwines the shift with translation
in a product of circles. Modulo the closed subgroup generated by
that translation the map is invariant, hence constant almost
everywhere. Translate this coset to the subgroup $K$. Its law is
Haar by density of the rotation. Characters from the product
span a dense subspace and pull back to eigenfunctions. This gives
the stated factor description. Equidistribution follows by
averaging characters and uniform approximation.

For the correlation estimate write $V$ for the unitary shift on
complex $L^2(\nu)$ and $r=1_B-g\circ\kappa$. The error is
$\langle 1_P,V^n r\rangle$. Its squared modulus is the matrix
coefficient between $1_P\otimes\overline{1_P}$ and
$r\otimes\overline r$ for $(V\otimes\overline V)^n$.
By the [mean ergodic theorem, Theorem 2.22](https://people.math.harvard.edu/~ctm/papers/home/text/class/notes/ergodic/course.pdf#page=26)
its average tends to zero. Indeed
the fixed tensors identify with Hilbert-Schmidt operators
commuting with $V$. Such an operator $J$ annihilates $r$, since
the positive eigenspaces of the compact operator $J^*J$ are
finite-dimensional invariant spaces spanned by $V$-eigenvectors.
Thus $r\otimes\overline r$ is orthogonal to the fixed tensors.
