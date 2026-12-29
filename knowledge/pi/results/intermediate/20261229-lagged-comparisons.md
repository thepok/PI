# Simultaneous comparisons on four lagged labels of actual digits

**Label — proof sketch.** Use the [integer Subspace Theorem for curve periods](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200)
as an external input. No local formalization. Write $d_i$ for the
fractional digits of either $\pi$ or $1/\pi$ in any fixed integer
base $b\ge 2$, indexed from zero. Fix
$$
              0<\delta<\min(\beta,1/2),\qquad \beta<1.
$$
For every sufficiently large $N$ there are **at least two distinct
digit values** $a$ with the following property. For each such
$a$, put $u_i=\mathbf1_{d_i=a}$. There are
$$
       \omega\left((\log N)^2\right)
       \quad\text{distinct lags}\quad N^\delta\le r\le N^\beta
$$
such that for $v_i=(u_i,u_{i+r})$ the following holds simultaneously.

* Take any nonconstant real payoff $g$ on $\{00,01,10,11\}$ and
  any two different probability laws on offsets $0,\ldots,
  \lfloor c\log N\rfloor$ with the same mean.
* Translate both by a common start $i$, keeping all the readings
  for the full offset range inside $[N^{\delta/2},N)$.
  The first law gives strictly larger expectation of $g(v_{i+j})$
  at some start and strictly smaller expectation at another.

Here $c>0$ depends only on the fixed parameters. The digits and
lag sets may depend on $N$, and the lag sets may differ between
digits. Both laws and the payoff may depend on the chosen lag and
digits. For example comparing offsets $0,2$ with equal weights
against offset $1$ gives second differences of **both** signs
for every such payoff, including coincidence of two marks.
Every one of the four labels must occur at that lag.

Under the additional interpolation input of
[asymmetric jets](20261229-asymmetric-jets.md) for $\pi$ or
[reciprocal jets](20261229-reciprocal-jets.md) for $1/\pi$,
the lag count is
$$
                     \gg \frac{(\log N)^3}{\log\log N}.
$$
This complements [matched moments](20261229-matched-moments.md)
on adjacent labels and [lagged rank](20261227-lagged-rank.md),
which gives much greater rank for a preassigned quadratic payoff.
Here the payoff and both offset laws are free after choosing the lag.
No alphabet restriction, frequency, spacing or parity hypothesis
is imposed on the digits. On an eventual two-digit tail both
remaining digits qualify, including the isolated digit if only
three adjacent pairs recur. There is no conclusion for a
prescribed lag or a fourth recurring adjacent pair.

## Selecting one digit on five ranges of scales

Fix any one forbidden choice $a_0$ of the marked digit. We
will find a suitable $a\ne a_0$. Use digit positions from zero.
Fix $5(b-1)$ disjoint closed intervals of exponents of positive
length strictly between $\delta$ and $\min(\beta,1/2)$.
Write $H=\lfloor\log_2 N\rfloor$. For a dyadic $P$ with
$\log_N P$ in one of these intervals, divide $[P,2P)$ into
$h$ equal subblocks with $h$ a power of two.

In each range there are $\gg H$ such bands for which on
every subblock the raw digits have no nonzero linear recurrence
of degree at most a tenth of its length holding wherever it fits.
Indeed take $h\to\infty$ sufficiently slowly, $h\le H$.
For fixed $h$ use [interval rank](20261227-interval-rank.md) on
the first half of each subblock with columns through a tenth of
its length, then use a diagonal choice of $h$. This applies to
either number since both are irrational in the same coefficient
field. Under the jet input use
$h\asymp\kappa\sqrt{H/\log H}$, with $\kappa$ sufficiently small.
The [short-window recurrence exclusion](20261228-mask-bases.md#a-short-digit-window)
at parameter $4h$ with the improved exceptional-band counts
discards only $O(h^2\log h)$ bands in all.

In every such subblock some indicator $u_i=\mathbf1_{d_i=a}$,
$a\ne a_0$, has **no period** at most $P/(20bh)$ there.
Otherwise the product of $1-E^{p_a}$ over all $a\ne a_0$, using
a short period $p_a$ for each and $E$ for unit forward shift,
annihilates the digits there. Indeed
$d_i=a_0+\sum_{a\ne a_0}(a-a_0)\mathbf1_{d_i=a}$, and the total
degree is below a tenth of the length. The product works at
every start with room for its full degree.

Pigeonholing first within each band, then among bands and then
among exponent ranges gives one digit $a\ne a_0$ and five ranges
in increasing order. In each, $\gg H$ bands have $\gg h$
subblocks with the asserted absence of short periods for this
same $u$. The choices can vary with $N$, but the exponent ranges
come from a fixed finite list. Choose $\lambda$ strictly between
the third and fourth ranges and $\mu$ strictly between the
fourth and fifth, with fixed positive margins. Thus
$\delta<\lambda<\mu<\min(\beta,1/2)$.

Discard the first and last subblocks and take alternate members of
the retained list in each band. There are still $\gg h$ productive
subblocks per retained band with a full subblock between any two.

## Detecting all the masks with one displacement

Use the common interval of starts
$J=[\lceil N^{3\delta/4}\rceil,\lfloor N/2\rfloor]$.
We first find lags for which **none** of the nonconstant Boolean
functions of $v_i$ is periodic at displacement $M$ on $J$, where
$1\le M\le N^\xi$ is arbitrary with $\xi>0$ sufficiently small.
Call these lags successful, and denote their set in
$[N^\delta,N^\mu]$ by $F$. The choice of $F$ can depend on $M$.

Take $\xi<\delta$ smaller also than the margin from $\mu$ to
the fifth range. A productive subblock in that range lies in
$J$ with room for displacements up to $2N^\mu M$ either way.
Its excluded period bound exceeds $2N^\mu M$.
Thus neither coordinate indicator can be $M$-periodic on $J$.
Nor can exclusive-or. Otherwise
$T_i=u_i\mathbin{\mathrm{xor}}u_{i+M}$ is $r$-periodic on $J$
trimmed by $M$ on the right. The sum modulo two of
$T_i,T_{i+M},\ldots,T_{i+(2r-1)M}$ vanishes throughout the
subblock because the two halves agree. This gives period $2rM$
there for $u$, a contradiction. Thus failure must be witnessed by an $M$-periodic
indicator of one of the four individual pairs, by enumerating the
subsets up to complementation.

Call $x$ a marked site if $(u_x,u_{x+M})=(1,0)$. We may interchange
zero and one throughout to work with the other orientation instead.
Two marked sites $x,y$ with $|y-x|$ in range witness variation of
both $11$ and $00$. If the lag fails we may therefore direct an
edge between the sites so that, for its **signed** step $d$, the
indicator of $10$ at $(i,i+d)$ has equal values on shifting $i$
by $M$. Reversing an edge exchanges $10$ and $01$. All uses of
signed steps below have both ends and their $M$-shifts in $J$.

**Interchanging two steps.** If $x,x+d,x+d+e$ are marked and
the directed steps $d,e$ satisfy the preceding rule, then $x+e$
is marked whenever the positions fit. Indeed $u_{x+e}=1$ by
using step $e$ from $x$ and comparing to its $M$-shift.
Also $u_{x+e+M}=0$ by using step $d$ into $x+d+e$ and comparing
to its shift. The rule depends only on the step.

## A failed multiple of $M$ forces many successes

Suppose two marked sites have distance $r\in[N^\delta,N^\lambda]$
divisible by $M$, with $r\notin F$. One crossing indicator is
$M$-periodic and must vanish throughout $J$. Indeed a nonzero
value repeats at distance $r$ to the right or left in $J$, which
is impossible for a crossing. Thus, complementing for this
argument if needed, $u_i\le u_{i+r}$ throughout $J$.

Take two productive subblocks of one retained band $[P,2P)$
in the fourth range. Each excludes period $r$ since $r=o(P/h)$.
Thus each contains a transition $u_i=0,\ u_{i+r}=1$ with both
ends in that subblock. Use the resulting starts $x<y$ and put
$\Delta=y-x$, so $P/h\le\Delta\le P$. We claim $|F|\ge H^4$.
Otherwise choose both
$$
    q_+=\Delta+k_+r,\qquad q_-=\Delta-k_-r
    \qquad(1\le k_\pm\le H^4)
$$
outside $F$. They lie in range since $H^4r=o(P/h)$ and $P=o(N^\mu)$.
For $q_+$ the starts $x-k_+r,x,x+r$ give $00,01,11$ by
monotonicity. For $q_-$ the starts $x,x+r,x+(k_-+1)r$ give
$00,10,11$. These triples lie in one class modulo $M$, so the
remaining crossing must have $M$-periodic indicator in each case.

For any transition $z$ with room, comparing $z,z+r$ gives
$u_{z+q_-}=0$ from the $01$ test and $u_{z+r+q_+}=1$ from the
$10$ test. There is a transition $z'$ in $[z+q_-,z+q_+]$ with
$z'\equiv z+\Delta\bmod r$. Iterate $r$ times starting at $x$.
All sites used are $O(N^{\lambda+\mu})=o(N)$ and at least $x$.
This gives a later transition in the original class modulo $r$,
contradicting monotonicity.

## Generating enough marked sites

In each of the first three ranges the $\gg H$ retained bands
supply $\gg h$ sites with $u_i\ne u_{i+M}$, spaced by $\gg P/h$
and away from the band ends by that much. Indeed each productive
subblock excludes period $M$. Keep a common orientation in $\gg H$
bands with $\gg h$ sites each in **two** of the three ranges by
pigeonholing first within bands, then among bands and then among
ranges. Call these the early and late ranges, and take this
orientation as marked.

## Increasing the number of choices at a site

Write $B=Hh$ and suppose
$$
                     |F|<c_0 B^2                              \tag{1}
$$
for a sufficiently small fixed $c_0>0$. We first give a way
to increase the number of choices near each of many later sites.

Take $m$ early marked sites with successive ratios at least eight,
all mutual distances in the test range outside $F$. Direct an edge
on each pair as above. Every tournament has a directed path through
all vertices, by inserting each new vertex before the first vertex
it beats, or at the end. Write its directed steps as $d_1,\ldots,
d_{m-1}$. All subset sums are distinct and differ by at least
half the smallest original site. Indeed any difference is a
combination of the original vertices with coefficients of magnitude
at most two, not all zero by independence of the edges of a path
as formal differences. The largest participating vertex dominates
by the ratio eight. Moreover the sum of absolute steps is at most
twice the sum of the sites, hence at most three times their maximum.

Let $y$ be a much later marked site, with distances to all $m$
sites in range outside $F$. Take the middle vertex $w$ of the
path. If the edge goes from $w$ to $y$, append it to the prefix
ending at $w$. Move this long step to the beginning by adjacent
swaps. Now permute the prefix steps freely after it. This gives
the marked sites
$$
                   y-\sum_{j\in A}d_j
$$
for every subset $A$ of the prefix steps. Indeed put the steps
in $A$ last. If instead the edge goes from $y$ to $w$, use the
suffix starting at $w$, moving the long step to the end and
permuting the suffix steps before it. This gives
$y+\sum_{j\in A}d_j$ for every subset of those steps. During
the swaps every position is either an original site or within
three times the maximum early site of $y$. Thus when these
neighborhoods fit in $J$ with room for $M$, we have at least
$2^{\lfloor(m-1)/2\rfloor}$ choices of marked positions near $y$.

### Iterating with a bounded loss

Take $a=\lceil(\log_2 H)/2\rceil$. Use $a$ successive blocks
of the retained early bands, block $j$ containing $\asymp 2^{-j}H$
bands. Use the retained late bands as block $a+1$, containing
$\gg H$ bands. Leave gaps of at least $10\log_2 H$ dyadic indices
between blocks. This is possible by taking sufficiently small
fixed proportions. Retain $\asymp h$ original marked sites per
band with the stated spacing, calling them centers. The number
$B_j$ of centers in each block is $\gg 2^{-j}B$.

Inductively at the start of stage $1\le j\le a$ at least half
the centers of block $j$ have
$$
                 K_{j-1}=2^{16(j-1)}
$$
marked choices each, lying within four times the largest original
center of block $j-1$ of their own center. Initially use just
the center itself. These possible deviations are negligible even
compared with the *smallest* center spacing in block $j$, by
the interblock gaps and $h\le H$.

Divide these available centers in order into $m=40j$ groups
of size $\gg B_j/m$, using whole bands, with gaps of at least
$10\log_2 H$ dyadic indices between groups. Greedy splitting
works since even the last early block has $\gg\sqrt H$ bands
and cutting and spacing the groups loses at most
$O(mh\log H)=o(B_j)$ centers. Choose independently in each
group, uniformly among its centers and then among their $K_{j-1}$
choices.

A distance between choices from two groups determines both
centers uniquely, even if the group pair is not specified.
Indeed the later group is forced by size, and the separation
of its centers exceeds the whole preceding group range plus
all deviations. Knowing that center pins the earlier center
since the deviations are smaller than the minimum spacing.
For fixed centers the distance allows at most $K_{j-1}$ pairs
of choices, by fixing one endpoint. Consequently the expected
number of chosen pairs at distances in $F$ is
$$
               O\left(\frac{|F|m^2}{K_{j-1}B_j^2}\right).
$$
The expected fraction of original centers of block $j+1$ at
a distance in $F$ from at least one choice is at most
$$
               O\left(\frac{|F|m}{K_{j-1}B_j B_{j+1}}\right).
$$
For this estimate a distance fixes the later original center
and hence the precise earlier chosen point. All these distances
are in the test range. Both bounds are below $1/8$ by (1)
with small enough $c_0$, since $j^2 4^j/2^{16(j-1)}$ is bounded.
There is therefore a choice avoiding $F$ internally and missing
at most half the next centers through these exclusions.

Apply the path construction to that tuple and each unexcluded
next center $y$. The resulting $2^{\lfloor(m-1)/2\rfloor}\ge
K_j$ choices are within four times the maximum original center
of block $j$ of $y$. All positions have the required margins
by the block gaps and strict exponent bounds. This proves the
induction. In the late block at least half the centers now have
$K_a\ge H^8$ choices.

Keep one such center in each of $\gg H$ late bands separated by
at least six dyadic indices. Greedily choose one of the new
positions near each, avoiding all distances in $F$ to previously
chosen points. At most $2H|F|$ positions are lost per choice.
Ratios still exceed eight and distances are in range. Repeat
the directed path construction on these $\gg H$ sites.
Move all positive steps before negative steps by adjacent swaps.
The intermediate positions only increase in this sorting, and
are bounded above by four times the largest chosen site by the
absolute step sum. Permute the larger same-sign group freely,
giving a marked position for each of its subset sums.
It gives $\ge 2^{c_1H}$ marked sites for a fixed $c_1>0$, all
mutual distances in $[N^\delta,N^\lambda]$ by the subset-sum separation and the
strict margins in the exponents. Choose $\xi<c_1/2$, also
$\xi<\min(\delta,1-\beta)$. Then a single residue modulo $M$
contains more than $|F|+1$ such sites. Differences from its
first site give a failed multiple of $M$, contradicting the
preceding section and (1). This proves the claimed lag counts.

## From a displacement to arbitrary comparisons

Take $L=\lfloor c_2\log N\rfloor$ small and
$M=\operatorname{lcm}(1,\ldots,2L)\le N^\xi$. Indeed on doubling
$n$ the lcm increases by a divisor of $\binom{2n}n$, by the
prime-power floor formula, giving $\log M=O(L)$. Fix any
successful lag and any nonconstant **rational** payoff $a(v)$.
The matrix
$$
      (a(v_{i+j}))_{i\in J',\,0\le j<L},\qquad
      J'=[\lceil N^{2\delta/3}\rceil,\lfloor 3N/5\rfloor],
$$
has rank $L$. A dependence can be chosen rational. Trimming
initial and final zeros gives a recurrence of order below $L$
with invertible ends covering $J$. A one-term relation gives
zeros throughout $J$. Otherwise a recurrence state must
repeat within the observed segment since $4^L=o(N)$. Extending
the recurrence both ways gives a periodic sequence agreeing on
$J$. Its minimal polynomial divides $z^q-1$ for some period
$q$ and has degree below $L$. Each irreducible factor is cyclotomic
of order $a_0$ with $\varphi(a_0)<L$, so every prime power dividing
$a_0$ is at most $2L$. Thus the minimal polynomial divides
$z^M-1$. The indicator of any one level of this nonconstant
payoff is then $M$-periodic on $J$, contradicting success.

For a real payoff $g$ normalize its range to $[0,1]$ with both endpoints
attained on the four labels. Write $P(z)=\sum p_jz^j$ for the
difference of the laws, normalized to $\|P\|_1=1$. Then
$(1-z)^2$ divides $P$. Set $k=\deg P$ and
$f_i=\sum p_j g(v_{i+j})$. If the $f_i$ have just one weak sign,
the elementary smoothing argument of [matched moments](20261229-matched-moments.md#cancellation-against-a-positive-averaging-window)
gives
$$
                   |f_i|\ll k^2 N^{-\delta/2}
     \quad (i\in J'+[0,L]).
$$
Indeed convolve an interval indicator from $\lceil N^{\delta/2}\rceil$
to $\lfloor 2N/3\rfloor$ with two uniform laws of width
$D=\lfloor N^{\delta/2}\rfloor$. It equals one on the indicated
starts. Collect coefficients against $g$ and difference the
interval once and one uniform law once. Their absolute sums are
$2,2/D$ and $\|P/(1-z)^2\|_1\le\binom{k}{2}$.

Approximate the at most two interior values of $g$ simultaneously.
There is an integer $1\le q\le L^{12}$ and an integer payoff $a$
with $\|a-qg\|_\infty\le L^{-6}$, by partitioning the unit square
into $L^{12}$ equal smaller squares and using the first $L^{12}+1$
multiples modulo one. The endpoints go to $0,q$, so $a$ is
nonconstant. Choose $L$ rows making the integer matrix for $a$
invertible. Call this minor $B$ and let $A$ be the same square
matrix for $g$.

Let $C$ have coefficient columns $z^j P$, $0\le j<L-k$, padded
to length $L$. Then $\|AC\|\ll L k^2 N^{-\delta/2}$ in operator
norm and the smallest singular value of $C$ is at least $2^{-L}$.
Indeed for $\deg Q<L-k$ the coefficient Euclidean norm satisfies
$$
       \|P Q\|_2\ge M(P)M(Q)\ge 2^{-L}\|Q\|_2
$$
by the circle mean and coefficient bounds for Mahler measure,
written $M(\cdot)$ here. Therefore on the $(L-k)$-dimensional
column space of $C$, the operator norm of $B$ is at most
$$
        \|B-qA\|+q 2^L\|AC\|\le L^{-5}+O(L^{13} k^2 2^L N^{-\delta/2})
                         \le 2L^{-5}
$$
for sufficiently small $c_2$. On the whole space it is at most
$2L^{13}$. Using an orthonormal basis adapted to this column space,
Hadamard gives
$$
           1\le|\det B|\le(2L^{13})^k(2L^{-5})^{L-k}=o(1)
$$
when $k\le L/5$. This proves both signs for **all** real payoffs
on the same logarithmic range, by taking $c<c_2/5$.


## Balancing the four labels together

For a fixed one of these lags and a fixed pair of admissible
offset laws, form at each valid start the vector of differences
of the four label masses. These vectors sum to zero across
coordinates. The origin lies in the interior of their convex
hull relative to the whole sum-zero hyperplane. Indeed a
separating or supporting functional would be a nonconstant
payoff with only one weak sign. Consequently a single strictly
positive probability law on **all** valid starts
makes the expected mass of each label the same under both
offset laws simultaneously. Give a sufficiently
small mass to the uniform law and compensate its contribution
inside the convex hull. This law on starts may depend on the
two offset laws.

## A control with just one coincidence per lag

There is a decimal expansion with just $00,01,10$ recurring at
adjacent positions that satisfies even the stronger lag conclusion
for each of its two digits. Moreover at **every** successful lag,
the two positions are both 1 at exactly one start in the entire
expansion.

Put ones at $n_1=1$ and inductively choose $n_{k+1}$ to be the
least integer at least $n_k+k^4$ preserving distinct positive
differences of the selected positions. At most $k\binom{k}{2}$
integers are excluded, by equating a new difference to an old
one. Hence $n_k\asymp k^5$ and the gaps on $[P,2P)$ are
$O(P^{4/5})$. Fill with zeros elsewhere. In all the exponent
ranges above and for $h\le H$, the first half of each subblock
contains at least two ones for large $N$. A period at most half
the subblock length would repeat the same positive difference
twice. The complementary indicator has exactly the same periods.
Thus both indicators have all the productive subblocks needed
in the displacement proof, even for the larger choice of $h$.
The conclusion follows from that point onward without any
arithmetic input. Distinct differences give the claimed uniqueness
because success requires a coincidence of ones.

In particular these comparison inequalities, even together with
many successful lags, cannot force a second coincidence at the
same lag.
