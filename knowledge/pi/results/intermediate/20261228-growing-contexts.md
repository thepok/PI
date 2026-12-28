# Growing word lengths on aligned grids

**Label** — `proof sketch`. Put $L=\log T$ and fix integer $b\ge2$,
$\rho>0$, $0<\epsilon<1$. Use $[T,T^{1+\rho})$, zero-based fractional
digits of $\pi$, words indexed by their **end** positions and the
aligned block conventions of [rank sums](20261228-rank-sum.md).
Write $N=L$ with the published irrationality estimate, or
$N=L^{3/2}/\log L$ with the [Anderson input](20261227-common-multiplier.md#external-input-and-scope).
Only the disjoint intervals with no short raw recurrence use arithmetic.

## Many individual words

Let $s=b^k$, with $k$ allowed to grow. There are **$k+1$ distinct
length-$k$ words** with the following simultaneous guarantees, taking
$$
      D=E=\left\lfloor c_{\epsilon,\rho,b}\,\frac{kN}{s}\right\rfloor,
      \qquad H=\lfloor\exp(L/(\log L)^3)\rfloor .
$$
Assume $D\ge1$. For each selected word $w$, let $d_{q,w}$ minimize
the real affine dimension of the aligned blocks of its binary occurrence
mask after deleting at most $E$ blocks, over all multiples $m\le H$
of $q=p^j$, $j\ge1$, and all phases. Then
$$
 d_{q,w}>0,\qquad
 \sum_{q:\ d_{q,w}\le D}\frac{\log p}{d_{q,w}}
                    \le (1+\epsilon/4)L.                           \tag{1}
$$
In particular all $k+1$ selected words occur in the window. One may require their
affine span to have dimension at least $(1-\epsilon)k$. For full affine
dimension $k$ one may instead take $D=E=\lfloor c_{\epsilon,\rho,b}N/s\rfloor$.
In either case, to test only a fixed dimension $D_0\ge1$, with $D\ge D_0$,
one may keep the deletion budget and take $H=\lfloor T^{c(D_0)}\rfloor$
with $D_0$ in place of the cutoff in (1).

For the near-full dimension guarantee, $k$ can go through $\log_b N+\log_b\log N-O_{\epsilon,\rho,b,D_0}(1)$
even for the power range at fixed dimension. At every such $k$ the
**union** of bad lengths over the $k+1$ labels has log lcm at most
$(1+\epsilon/4)(k+1)D_0 L$. By [prime compression](20261228-rank-sum.md#almost-all-ordinary-sizes-in-longer-ranges)
there are only $T^{o(1)}$ such lengths. For the growing cutoff and
subpower $H$ the same argument gives at most $H^{1/2+o(1)}$ bad
lengths, or $H^{3/5+o(1)}$ with Anderson. Indeed the union has
log lcm $O((k+1)DL)=O_b(NL)$. For each $d\ge1$ through the tested cutoff ($D_0$ in the power range) there is
also a positive proportion of primes through $(1+\epsilon)(k+1)dL$
whose **every** multiple through $H$ works for all these words at
dimension $d$, by (1) and the prime number theorem. For one selected
word separately the factor $k+1$ disappears.

### Transferring intervals to each mask

Use the $n\asymp_{\epsilon,\rho}N$ disjoint intervals from
[aligned rank](20261228-aligned-rank.md#no-short-recurrence-on-the-later-part-of-each-interval)
with $\eta=\epsilon/40$. All marks are below $T^{1+\eta}$.
Set $B=\lceil H^{1000\log(n+2)}\rceil$, replacing $n+2$ by $D_0+3$
in the fixed-dimension version. Then $s=O_b(N\log N)$ and
$sB+6k\le T^{1/4}$, choosing $c(D_0)$ small in the latter version.
Every second segment, even trimmed by $O(k)$ at either end, excludes
any raw recurrence of order through $T^{1/4}$ by the same strict
arithmetic margins. Use recurrences with both end coefficients
nonzero, allowing order zero for the zero stream.

For a word $w$, count by $n_w$ the second segments on which its mask
admits **no** recurrence of order $\le B$. Then (1) holds whenever
$D,E\le\eta n_w$, with $D_0$ replacing $D$ if testing the fixed cutoff.
Indeed apply the [scalar proof](20261228-rank-sum.md#proof-of-the-simultaneous-bound)
to this mask using just those $n_w$ intervals. No arithmetic property
of the scalar stream enters after the second-segment exclusions.
A zero-dimensional witness would make the mask periodic throughout
one second segment using its surrounding buffers. For positive
dimensions through the cutoff, if every retained interval gives a
recurrent initial stretch, first failures bound the sum by
$(1+\eta)L/(1-3\eta)$. Otherwise the same rank reduction on the
offending initial segment bounds the sum by $32(L/1000+o(1))$.
The filter degree and losses use the original upper bound $n$
or the fixed cutoff, even when $n_w$ is small.

### Finding sufficiently many masks

Call the labels counted in $n_w$ on a given second segment high
there. All other masks obey a common recurrence of order at most
$sB$, by multiplying their annihilators. In particular the high
labels on each segment span $\mathbb R^k$ affinely. Otherwise a
nontrivial affine equation $A$ vanishing on them has its value on
successive words given by a linear combination of the other masks.
Apply the common recurrence and a first difference, killing the
constant. This gives a nonzero raw relation of degree $\le sB+k$
by the nonzero linear part of $A$. Trimming any vanishing end
coefficients costs at most $k$ digits at either end since only
that linear part can introduce them. This contradicts the raw
exclusion. The argument still works if each value of $A$ is a linear
combination of **shifts** of non-high masks through distance $k$
on a segment trimmed by $k$ at both ends, since the same common
recurrence applies there.

Using threshold $n_w\ge n/(2s)$, at most $n/2$ segments have a high
label below threshold. This proves the full affine basis assertion.
For the larger budget call a word frequent if
$n_w\ge\gamma k n/s$, with $0<\gamma\le\epsilon/100$ small.
The total number of incidences of infrequent high labels with
segments is at most $\gamma k n$. We prove that **either the
frequent words affinely span $\mathbb R^k$, or there are more than
$b^{(1-\epsilon)k}$ of them**. In the latter case their affine
dimension exceeds $(1-\epsilon)k$, by projecting injectively to
independent coordinates. For large $k$ this also supplies at least
$k+1$ words, from which we can retain $k+1$ spanning the same flat.
For finitely many small $k$ decrease $\gamma$ and use the full
basis argument.

For large $k$ put $r=\lfloor\epsilon k/8\rfloor$ and group words
by the central substring $C=w[r,k-r)$, indexing from zero. Suppose
at most $b^{(1-\epsilon)k}$ labels are frequent. Call $C$ exceptional
if it has a period $\le2r$ or occurs anywhere in a frequent label.
The total number of length-$k$ words with exceptional center is at most
$$
 b^{2r}\left(\sum_{j=1}^{2r} b^j+(2r+1)b^{(1-\epsilon)k}\right)
                 =o_{b,\epsilon}(s/k).
$$
Hence only $o(n)$ segments have **infrequent** high labels of this
kind. Choose a segment with none, and with fewer than $r$ infrequent
high labels altogether. This is possible since the latter restriction
excludes at most $\gamma k n/r$ segments.

Suppose a nontrivial affine equation $A$ vanishes on the frequent
labels. For exceptional centers the contribution to $A$ comes
entirely from non-high masks by the choice of segment. Fix a
nonexceptional $C$. Each high label can contain $C$ in at most one
position, since two positions would supply period at most $2r$,
and no frequent label contains $C$. Thus some $1\le a\le r$
has **neither** position $r-a$ nor $r+a$ taken by $C$ in a high
label.

Write $w_i$ for the word ending at $i$. On the trimmed segment,
$$
            A(w_i)\mathbf1_{\{w_i[r,k-r)=C\}}
$$
is a linear combination of the non-high masks at $i-a$ and $i+a$.
Indeed either shifted word determines the indicator, as $C$ would
occur at the indicated position, forcing that shifted word to be
non-high. Each digit of $w_i$ is contained in at least one of the
two shifted words. Thus every affine term times the indicator is a
function of one shifted word, vanishing on high labels. Sum over
centers and apply the common recurrence argument above. This
contradiction proves the dichotomy.

### On the shorter packets of the robust grid argument

For fixed $D_0$ use the packet hypothesis of the [robust aligned grid note](20261228-long-grids.md), with $n$ cores of length at least $R$ excluding raw
relations through $\alpha R$, including zero end coefficients,
and overall window length $X$. Assume $sH+6k\le\alpha R$ and
$E+1\le c_{\epsilon,b,D_0}kn/s$. Declare high on a core to mean
having **no period** through $H$ there. The common recurrence
argument and dichotomy just proved apply with $B=H$, padding
the raw relation at either end to cover the trim. For any frequent
word the stopping argument of that note applies to its binary
stream with $K=2^{D_0}$ independently of $k$. A zero-dimensional
witness or bad lcm of log above $400K\log X$ would leave all but
$O_K(E+1)$ cores with period through $H$, impossible for small
$c_{\epsilon,b,D_0}$. Thus $k+1$ individual masks have positive
dimension everywhere and a common bad lcm of log at most
$400(k+1)K\log X$. For the full affine basis take
$E+1\le c_{\epsilon,b,D_0}n/s$ instead. This gives lengths of order
$R/s$ in these packets with a weaker lcm constant.


## One common pair for arbitrary real codes

The [branch dimensions](20261228-branch-dimensions.md) conclusion,
including its single weighted bound over **all** detecting codes,
holds with
$$
     s=b^k,\qquad L^3\le H,\qquad
     s\log H\le c_0 L^{1/3},\qquad
     D_*=E=\lfloor c_{\epsilon,\rho,b}N/s^3\rfloor,              \tag{2}
$$
where $c_0>0$ is an absolute sufficiently small constant.
In particular for $H$ any fixed power of $L$ of exponent at least
three this reaches
$k\le\frac13\log_b L-\log_b\log L-O(1)$.
A single pair of occurring length-$(2k-1)$ words agrees on its
first $k-1$ digits and differs at the next one. A code is any real
function on the length-$k$ contexts. It detects the pair if it
distinguishes the two contexts ending at any one of the last $k$
positions in the two words. Minimizing $d_q$ also over all detecting codes,
$$
     d_q>0,\qquad
     \sum_{q:\ d_q\le D_*}\frac{\log p}{d_q}
                \le (1+\epsilon/8)L .                           \tag{3}
$$
This includes all $k$-word masks inside either word, hence an affine
basis. The small-prime range $(1+\epsilon)dL$ for simultaneous
dimension above $d\le D_*$ has no factor depending on $k$.

We detail the changes needed for uniformity. Use the same edges
and pruning as in branch dimensions. If every edge fails (3),
retain a space $F$ of codes still detecting every edge, with
zero-dimensional witness span $F_0$ preserved. Every proper subspace
containing $F_0$ misses positive witnesses of cost above $L/(4s)$,
charging only the largest missed weight $(\log p)/d$ per $q$.
There are $O_b(s^3)$ edges and $n_0=\lfloor n/M_0\rfloor$ with
$M_0=b^{3(k-1)}\binom b2$, enough to allow $D_*\le\eta n_0$.

Use the same vector stream $Y$ and clean stretch parameters
$$
 X=\lfloor T^{1/(1000s)}\rfloor,\qquad
 B=\lceil H^{1000s\log H}\rceil .
$$
Only $O_b(s^3 n H^2)=T^{o(1)}$ positions are lost to exceptions.
The vector rank descent in branch dimensions applies with unchanged
pivot counts, since $s\le H$. The initial list has order $\sqrt X$.
The log losses are at most
$O(s\log B\log H+s(\log H)^2)=O(s^2(\log H)^3)$ with absolute
constants. Indeed above rank $4sH$ the starting rank is at most
$10sB$, each restriction costs a factor at most $2H$ and lowers
rank by at least the fraction $1/(2s)$. At rank at most $4sH$
there are at most $20s\log H$ restarts with the same loss per step.
The degree plus one grows by at most $H^6$ per restart, still
within $B$. By (2) choosing $c_0$ small leaves at least $X^{1/3}$
starts, so $32(\log X+\psi(H)X^{-1/3})<L/(4s)$ gives the same
contradiction. Thus every initial segment has a recurrence stretch
of length $\lfloor\sqrt X\rfloor$. Since $s\log(B+1)=o(\log X)$,
the alphabet and witness equations still propagate to the two-sided
periodic extension, as in branch dimensions.

### A short period from conditional entropy

We give a different period argument to track the dependence on $s$.
Every periodic scalar projection associated to a retained witness
of dimension $d$ has aligned $m$-blocks in its specified affine
space on the extension. Start $P$ at the lcm of witnessing lengths
for a basis of $F_0$, or at one. Thus $\log P\le s\log H$ initially.
Write $Z=(E^P-1)Y$ using $E$ here for the shift. A scalar witness
projection $z$ of $Z$ has aligned block span of dimension at most
$C=3d+1$, since the translated block is assembled linearly from
two consecutive aligned blocks, and the original block is a third.
The span of the values of $z$ over $\mathbb Q$ has dimension at
most $s$, since they are differences of at most $s$ values of the
original projection.

If a nonzero such projection has Fourier support size $R_z\le m$,
there are at most $C$ distinct multipliers $\lambda^m$ of its
support roots. Indeed Fourier inversion over aligned blocks gives
one vector in the block span per multiplier, independent by
Vandermonde on the $R_z\le m$ roots. The block sequence therefore
has a period $Q$ given by the lcm of the orders of these multipliers.
Its block shifts span dimension at most $C$ over $\mathbb R$.
Projecting injectively onto at most $C$ scalar coordinates of this
real space gives rational dimension at most $sC$ for the rational
span of those shifts. Thus there is a rational annihilator of degree
at most $sC$ and the distinct multiplier orders have totients summing
to at most $sC$ by cyclotomic divisibility.

Replace $P$ by $\operatorname{lcm}(P,mQ)$. The original scalar
projection is killed by the new difference, since any of its
frequencies surviving the old difference had order dividing $mQ$.
The killed subspace increases strictly at most $s$ times. Across
all replacements the sum of totients of the multiplier orders
is $O(s^2 D_*)$. The maximal prime powers in their joint lcm thus
sum to $O(s^2D_*)$ as well, by the elementary totient argument in
branch dimensions. There are $O(s\sqrt{D_*})$ such distinct powers.
At every step, including termination,
$$
 \log P\ll s\log H+s\sqrt{D_*}\log(2sD_*)=o(L/s).
$$
Indeed $s^2\sqrt{D_*}\log(2sD_*)\ll\sqrt{sN}\log L=o(L)$,
including the Anderson choice of $N$.

Suppose this process stops with $Z\ne0$. Let $S$ be its vector Fourier
support and $R=|S|\le B$. Projections of support size below $R/s$
span a proper subspace containing $F_0$, since the union of supports
of at most $s$ such projections misses a frequency. Thus witnesses
with $R_z\ge R/s$ cost above $L/(4s)$. Select one of largest weight
at each contributing prime power $q$. All have $R_z>m$ by termination.

Let $U$ be uniform on $S$, identifying frequencies with roots of
unity. For each selected witness the conditional entropy bound of
[branch grids](20261228-branch-grids.md#a-periodic-sequence-on-grids-of-composite-lengths)
gives
$$
      \mathsf H(U\mid U^q)
            \ \ge\ \frac{(\log q-\log(C+1))_+}{s(C+1)} .
$$
Indeed condition further on membership in the support of $z$,
which has probability at least $1/s$. On that support apply the
fibre proof there with block span dimension $C$ and $R_z>m$.
At most $C$ fibres have size at most $m/(C+1)$ and the large
fibres give the indicated entropy. For $q<2(C+1)$ the selected
weights are $O((\log p)/q)$, summing to $O(\log H)$.
For the remaining powers, $1/d\ll s\mathsf H(U\mid U^q)$.
For each prime the sum of $\log p$ over its powers is at most
$\log H$. Each entropy at that prime is bounded by the conditional
entropy of the prime component of $U$ given all other components.
Those bounds sum to at most $\log R$ by the chain rule. Hence
$$
        L/(4s)\ \ll\ \log H+s(\log H)\log R
                      \ \ll\ s^2(\log H)^3 ,
$$
contradicting (2) for small $c_0$. Thus $Z=0$.

The original decoding and first-failure proof now works with
$b^{k-1}P=\exp(o(L/s))$ states, much less than $\sqrt X$ even
after allowing $H$ preceding alignment steps and $k$ memory places.
The resulting predicted raw period is excluded on every second
segment. Pigeonholing the $M_0$ possible edges and using
$D_*\le\eta n_0$ proves (3). All words and pairs are selected
from the actual window. Neither assertion specifies a word or
implies a fourth recurrent pair.


## Scale of the individual deletion budget

Here is a control for the published irrationality input. For fixed
$b,\rho$ one irrational $x$ of irrationality exponent at most five
has arbitrarily large windows with
$k=\log_b L+\log_b\log L+O(1)$ on which **every** $k$-word mask
has affine dimension at most two at some phase of each $m$ divisible
by $k$, **without deletions**. At all phases the dimension is at
most three, and at most one after deleting two blocks. More generally
for slower growing $k$, a version achieves dimension at most one
after $O_{b,\rho}(1+kL/b^k)$ deletions per choice. This shows the
order of the deletion budget and, at fixed dimension two, the length
threshold up to an additive constant cannot be improved from this
irrationality bound alone. The lcm of such multiples already
contains every prime through $H/k$ when testing through $H$.

Use integer positions $P_j=(1+o(1))2^j$ and runs
$[P_j,P_{j+1})$, grouped in stages $J\le j<AJ$ with $J$ successive
powers of a fixed integer $A>\max(b^2,2+\rho)$. In each large stage
choose $k=\lfloor\log_b J+\log_b\log J\rfloor+C$ for a sufficiently
large fixed integer $C$, and make every run boundary a multiple of
$k$ by rounding. At a shared boundary round to a multiple of both
neighboring lengths. Then $T=P_J+k$ has the required window inside
this stage, including the preceding $k-1$ places. Initial digits
may be arbitrary.

Put $r=\lceil\log_b(2k)\rceil$ and take all length-$k$ tiles
$0^r1\,U\,1$ where $U$ contains no $0^r$. There are
$\asymp_b b^k/k$ tiles by a union bound, and the marker $0^r1$
occurs exactly once cyclically in each. Thus the tiles have least
period $k$ and distinct tiles are not rotations.

Order them so successive tiles differ in just one digit. Indeed for
any remaining length and any $t<r$ preceding zeros, order all allowed
interiors of that length starting at a word independent of $t$.
The empty case is immediate. List nonzero leading digits first,
each followed by the shorter list for state zero, alternating
traversal direction so the final nonzero group uses reverse order.
If $t<r-1$, append the zero-leading group followed by the shorter
list for state $t+1$ in forward order. The common first word of
the shorter lists provides the last join. This proves the induction.

Assign one tile to each run, repeated throughout it, using this list
without repetition since its size exceeds $(A-1)J$. A $k$-word crossing
a change between two tiles is a rotation of one or the other, since
they differ in just one digit. Thus each occurring word $w$ has one
fixed offset and comes from one tile. Its end positions form a
single progression of step $k$ on a consecutive stretch, possibly
extended at either end by the crossing occurrence. For $k\mid m$
this gives only the zero block and one complete pattern except
possibly at the two ends of the progression. Choose the alignment
starting at its first end position to leave at most one partial
block. This proves the dimension claims.

For the slower-growing version, for example $k=\lfloor\alpha\log_b J\rfloor$
for any fixed $0<\alpha\le1$, choose $A$ large enough that $k$ increases
at stage changes. Traverse the list back and forth without repeating
a tile at the turns. Each tile now has $O(1+Jk/b^k)$ runs, with
crossings handled in the same way. Discard at most two partial
blocks per run for $w$ to get the same one-dimensional fit.

The **full affine basis** has a separate sharp threshold. Take
$k=\lfloor\log_b J\rfloor+C$ with large $C$, and use the same
marker tiles of length $k-1$ with boundaries rounded for that
period. Join tiles at Hamming distance one by edges in both
directions. The graph is connected by the ordering above and has
$\asymp_b b^k$ directed edges. Indeed each interior position away
from the ends contributes $\gg_b b^{k-1-r}$ edges changing zero
to one, by fixing both neighbors to one and applying the same
union bound on the remaining letters. Take an Euler tour, which
exists by connectedness and balanced degrees, using successive
vertices for the periodic runs. There are enough edges to avoid
repetition in the stage.

An exterior $k$-word with unequal first and last digits can occur
only across a change. Exactly one such word occurs per change,
since it compares digits $k-1$ apart and just one tile coordinate
changed. Its first $k-1$ symbols give the old tile in rotation
starting at that coordinate, and its last digit gives the new
digit. Hence it determines the directed edge. Every exterior label
has at most one occurrence and mask dimension at most one on
every grid, without deletions. The remaining labels lie in a
proper affine flat. For smaller growing $k$, repeating the tour
gives only $O(1+J/b^k)$ occurrences per exterior label, hence the
corresponding deletion scale for the full basis too.

For all these controls let $y_j$ agree with $x$ up to $P_j$ and continue the
$j$th tile forever, writing $k_j$ for its tile length. Its denominator
is at most $b^{P_j+k_j}$ and $|x-y_j|\le b^{-P_{j+1}}$.
Successive $y_j$ are distinct, also at stage changes because the
least period increases. Given a large $q$ and fixed $\delta>0$,
take the first $P_j\ge(1+\delta)\log_b q$. At least one of $y_j$
and $y_{j+1}$ differs from $p/q$. For its index $i$ we have
$b^{-P_{i+1}}=o(1/(qb^{P_i+k_i}))$ and
$P_i+k_i\le(4+o(1))(1+\delta)\log_b q$.
Fraction separation gives $|x-p/q|\ge q^{-5-4\delta-o(1)}$.
This also excludes rational $x$ by allowing unreduced fractions.
Letting $\delta$ decrease proves the assertion. This control
makes no claim about Anderson's additional input or any prescribed
target word.
