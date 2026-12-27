# A fixed family of two choices per summand for shifts of π

**Label** — `proof sketch`. Fix an integer base $b\ge2$ and an integer
minimum spacing $G\ge1$. Assume the repeated-coefficient estimate from
[Darling, Theorem B](https://hexagonmath.org/2612.03455v1).
There is a constant $c_{b,G}>0$ such that at every sufficiently large
$N$, for all $k\ge1$ with $b^k\le c_{b,G} N$, **every** open
base-$b$ cylinder $(a/b^k,(a+1)/b^k)$ contains
$$
 \left\{(b^{n_1}+\cdots+b^{n_q})\pi\right\},\qquad q=(b-1)k,
 \qquad N\le n_1<\cdots<n_q<2N,\qquad n_{j+1}-n_j\ge G .
$$
Thus the sharp count of $9k$ summands in decimal suffices up to word
length $\log_{10}N-O_G(1)$ in a single window. For each $N,k$ fix **one family of $q$
pairs of candidate starts before seeing the target**. Every selection
of one start per pair respects the spacing. The $2^q$ selections
collectively hit every open cylinder. In base two this is a bijection.
The starts can be taken from $O_{b,G}(1)$ intervals of length $O_b(k)$.
A separate argument below gives growing spacings in a wider window.

We use the backward paths and grid calculation from the [irrational-input
theorem](20261227-positive-shifts.md). Missing a target severely restricts the
preceding digits at two depths. We first allow the
family of pairs to depend on the target, then remove this dependence.
We use only irrationality up to the
final exclusion of a long periodic block. Throughout, $x_i=\{b^ix\}$,
$q=(b-1)k$ and targets are open base-$b$ cylinders.

### A gap estimate for independent pairs

The linked grid construction allows a different backward pair at
each of the $q$ slots. For slot $a$ take a point $z_a$ and two
backward paths through it with distinct first preimages. We require
only that the sequences of orders $o_j$ of their differences agree
through level $q$ for all slots. We call this sequence the order
profile. Retain the same levels $1,\ldots,J$ and remainder $R$.
Write $s$ for the last occupied level, $h_j$ for the number of slots
at level $j$, and $j_a$ for the level of slot $a$. Thus $k\le s\le q$.

The maximum gap of the set of sums is still at most
$(g-R)/(g o_J)$, taking $g=b$ if $R=0$. Indeed the subgroup of order
$o_j$ is unique on the circle. At level $j$ each new binary choice
adds a translate by a generator in the quotient of order $g_j$.
A nonempty proper subset of a finite cyclic group grows by at least
one when united with a translate by a generator. Thus each full
level fills its grid up to translation and a partial level covers at
least $R+1$ cosets.

Put $d=b^{-k}$ and $\gamma=b^{-k-2}$. At least one of the following bounds applies.

* The maximum gap is at most $d-\gamma$.
* The numbers of slots have one of the forms
  $$
  (b-1,\ldots,b-1)\quad\text{or}\quad
  (h-1,\underbrace{b-1,\ldots,b-1}_{k-1},b-h),
  $$
  with $1<h<b$ dividing $b$. The first list has length $k$.
  In these cases $s\le k+1$ and
  $P=\sum_{j=1}^s h_j b^{s-j}$ equals $b^k-1$ or $h(b^k-1)$,
  respectively.

Indeed, if at least two of the full levels have $g_j<b$, the first
concentration step in the product proof above decreases the product
by at least a fraction $1/b^2$, since the affected pair of integer
factors has product at most $b^2$ and loses at least one unit.
The gap bound improves by the same fraction. Otherwise any single
smaller jump must be first, since $o_j\mid o_{j+1}$ implies
$g_j\mid g_{j+1}$. The budget $q=(b-1)k$ gives exactly the two lists.

### Approximating a pair of backward paths

Suppose all permitted sums miss a fixed target $(\alpha,\alpha+d)$.
Call $(i,i')$ a conflict of depth $D$ if the digits at starts $i,i'$
differ but the next $D$ digits agree. Here the digit at start $i$
is $\lfloor b x_i\rfloor$. Use only starts with at least $q$
positions available before them and $k+2$ after them in the permitted
interval. Put $\varepsilon=b^{-D}$. The points $x_{i+1},x_{i'+1}$
differ by at most $\varepsilon$. Set $z_a=x_{i+1}$ and adjust the
two paths to have this same image by taking at level $j$
$$
 x_{i+1-j},\qquad
 x_{i'+1-j}-(x_{i'+1}-z_a)/b^j\pmod1 .
$$
Their first preimages are distinct by the differing digits. The
corresponding actual sums differ from the adjusted sums by at most
$\varepsilon \sum h_j b^{-j}\le\varepsilon$. Throughout, slots are
assigned so that every binary choice uses permitted starts.

Suppose $2\varepsilon<\gamma$. The adjusted sums miss
$(\alpha+\varepsilon,\alpha+d-\varepsilon)$. Thus the second
alternative applies and there is a sum within $\varepsilon$
of $\alpha$, since the maximum gap is at most $d$. Applying $T^s$
and using $s\ge k$ gives
$$
 \left\|\sum_{a=1}^q b^{s-j_a}z_a\right\|\le b^s\varepsilon .
 \tag{1}
$$

We will obtain a rational point $z$ with $T^{k+1}z=Tz$ close to
both images of one or more conflicts. Here is why that suffices.
Suppose the errors in those two images relative to $z$ are bounded
in modulus by $\eta$, where
$$
 b^{k+1}\eta<\gamma .
 \tag{2}
$$
Replace each image by $z$, adjusting preceding points by the
corresponding signed error divided by $b$ at each step. The two
exact first preimages remain distinct. Indeed both images are within
$\varepsilon$ of each other as real numbers and $2\eta+\varepsilon<1$,
so both adjustments use the same lift of $z$. All errors are nonzero by
irrationality. Each conflict supplies a new pair as follows.

* If $T^kz=z$, choose an index $i$ from the conflict whose exact
  first preimage $u$ differs from $T^{k-1}z$. The starts $i,i+k$
  then approximate distinct preimages $u,T^{k-1}z$ of $z$.
* If $T^kz\ne z$, choose either index $i$. The starts $i+1,i+k+1$
  approximate distinct preimages $z,T^kz$ of $Tz$.

The common exact image $z_*$ is the same in all these pairs and
$T^kz_*=z_*$. The two errors within each pair are of the **same**
sign, since the second is $b^k$ times the first in local coordinates.
The errors in their images have modulus at most $b^{k+1}\eta$.
Continuing the two paths backwards along the actual digits and
subtracting the image errors divided by $b^j$ gives exact paths.

If $q$ slots can be assigned these new pairs with one sign and one
order profile, the actual sums must hit the target. In fact each
actual sum differs from its adjusted sum strictly in that direction
by less than $\gamma$ by (2). In the small-gap case, take the first
adjusted sum at or after the lower endpoint for positive errors, or
the last at or before the upper endpoint for negative errors.
In the other case the adjusted sums $y$ satisfy
$b^s y=Pz_*=0\bmod1$ because $b^k-1$ divides $P$. They lie on the
$b^{-s}$ grid, as do the target endpoints. The same choice of sum
leaves room at least $b^{-s}\ge b^{-k-1}$ in the desired direction,
using the maximum gap $d$. In both cases the actual hit is strict.

### Two depths and a count of words

Take $D_0=k+5$ and $D_1=2k+8$. At either depth $D$ write
$\varepsilon=b^{-D}$. In (1) suppose the same slot can be filled
by either of two candidate pairs, all the other slots left unchanged.
Suppose this is possible at every occupied level $j=1,\ldots,s$.
The order profiles and levels are fixed. The difference $\Delta$
between the two candidate images then satisfies
$$
 \|b^t\Delta\|\le2b^s\varepsilon \qquad(0\le t<s).
$$
Since $s\le k+1$, the common bound is less than $1/(b+1)$.
Successive signed nearest-integer errors therefore multiply by $b$,
as their discrepancy is integral of modulus less than one. Hence
$$
 \|\Delta\|\le2b\varepsilon . \tag{3}
$$
This compares candidate images even at the shallower depth $D_0$.

Let $I$ be an interval of starts. A branching word of length $D$
is a block occurring immediately after two starts in $I$ with
different digits at those starts. If, within one profile, all
depth-$D_0$ conflicts have candidate images satisfying (3), they
give at most $4b+4$ branching words. Indeed all these images fall
in a circle arc of length $4b\varepsilon$ about one of them, and
each word is determined by the level-$D_0$ cell containing its image.

Suppose that on $I$ there are at most $B$ such branching words at
depth $D_0$ in total, and no conflict at depth $D_1$. Write $p_t$
for the number of different length-$t$ words starting at $i+1$
for $i\in I$. When $D_0\le t<D_1$, every branching length-$t$
word begins with a branching word of length $D_0$. There are at most
$B b^{t-D_0}$ such words. Extending to the left gives
$$
 p_{t+1}\le p_t+1+(b-1)B b^{t-D_0}.
$$
The extra one allows for shifting the interval of starts by one
after the left extension. Consequently
$$
 p_{D_1}\le b^{D_0}+(D_1-D_0)+B(b^{D_1-D_0}-1)
           \ll_{b,B} b^k . \tag{4}
$$
In the absence of deep conflicts each length-$D_1$ word following
a start in $I$ determines the preceding digit and hence the preceding
length-$D_1$ word. Reading backwards is iteration of a partial
function on at most $p_{D_1}$ states, using only transitions
between successive starts in $I$. If $|I|\ge4p_{D_1}$, the
digits at starts in $I$ are periodic after discarding at most
$p_{D_1}$ starts from the right, with period at most $p_{D_1}$.
Indeed the iteration enters a cycle after at most that many steps.

### Assigning separated starts

For each profile distinguish two cases according to its first jump
and its later jumps. Say the profile is of type I if every jump
after the first is $b$. There are at most $b-1$ such profiles.
Type II means the second jump is smaller than $b$, so the first
two jumps are proper divisors of $b$. This requires $b\ge4$.
When $q=1$ all profiles are of type I.

Put $M=24(b-1)G$ and $C=(b-1)M$. Divide $[N,2N)$ into
$(4b+1)C$ consecutive intervals with lengths differing by at most
one. Only use conflicts with both starts in the same interval and
with $q+G$ available positions before each start and $k+2+G$ after
it within the interval. These margins ensure that all options stay
at least $G$ places inside their own interval.

Each interval used in an assignment has one chosen pair. For the
original paths its options at level $j$ are $i+1-j,i'+1-j$.
For a new pair constructed using (2) the starts are $v+1-j,v+k+1-j$
with $v$ fixed for that pair. Each slot has a list of $M$ candidate
intervals. Its level can depend on the assigned interval. Assume
that within each interval at most $b-1$ candidate slots use each
level. This is automatic for the earlier common-profile construction,
taking the same $M$ intervals for every slot.

We can assign all slots so that every binary choice respects the
required spacing. For any one slot and any one candidate interval
there are at most $6G(b-1)$ other slots incompatible with using
that same interval. Indeed the difference of levels must be within
distance less than $G$ of $0$ or plus or minus the gap between the
two paths, giving at most $3(2G-1)$ possible levels.

For a subset $S$ of the slots let $F(S)$ count legal assignments
from the given lists. By induction
$F(S)\ge (M/2)F(S\setminus\{i\})$ for each $i\in S$, starting with
$F(\varnothing)=1$. There are $M F(S\setminus\{i\})$ extensions
before checking $i$. For each of its $M$ possible intervals and
each incompatible slot $j$, the number lost is at most
$F(S\setminus\{i,j\})\le(2/M)F(S\setminus\{i\})$ by induction,
since the assignment of $j$ is fixed in a collision.
The loss is at most $12G(b-1) F(S\setminus\{i\})$, as needed.

### Combining different profiles of type II

Suppose $C$ intervals each supply one pair of type II, either all
original pairs at a common depth $D_0$ or $D_1$, or all new pairs
from (2) at depth $D_1$ with $\eta=6b\,b^{-D_1}$. These profiles need
not agree. We show that this already contradicts the miss.

We form a grid up to translation, starting at order $m=1$. Suppose
that $t-1$ full steps have used at least one slot each and reached
$m\mid b^{t-1}$. If any budget remains, $t\le q$. For each of
the $C$ intervals use its own profile, taking the least $j$ with
$o_j\nmid m$. This exists with $j\le t$ because $b^{t-1}d_t=d_1\ne0$.
The order added modulo the grid is
$$
 g=\frac{o_j}{\gcd(m,o_j)}.
$$
Since $o_{j-1}\mid m$, this is a divisor of $g_j$, with $2\le g\le b$.
At least $M$ intervals have the same $g$. Take them as the candidate
list for $g-1$ slots, or all remaining slots if fewer. In each
candidate interval the level for these slots is its own $j$.
The differences generate the quotient of order $g$ over the current
grid. Thus a full step fills a grid of order $mg\mid b^t$ and a
partial final step with $R$ slots fills at least $R+1$ cosets in
that enlarged grid. Set $m\leftarrow mg$ even after a partial
step for purposes of counting levels. Each participating interval
has its chosen $o_j$ dividing the new $m$, so its next chosen level
is strictly larger. This verifies the per-interval multiplicity
assumption for the assignment argument.

In the first two steps $j\le2$ and $g\le b/2$, so both are full:
their costs total at most $b-2<q$. The same product concentration
argument as before gives maximum gap at most $d-\gamma$, since
the first two factors are strictly smaller than $b$. That argument
uses only the costs $g-1$ and the indices of successive grids.

We must also check the error when physical levels differ among
intervals. Whenever level $j$ is used in a step, $\gcd(m,b^j)$
at least doubles in that step. Indeed a divisor $o_j$ of $b^j$
that did not divide the old $m$ divides the new one. Thus at most
$j\log_2 b$ steps can use level $j$, and the total weight is
$$
 \sum_a b^{-j_a}
 \le(b-1)(\log_2 b)\sum_{j\ge1}j b^{-j}
 =\frac{b\log_2 b}{b-1}\le b.
$$
The sum error is at most $b\,b^{-D_0}$ for original pairs or
$b\cdot b^{k+1}\cdot 6b\,b^{-D_1}$ for new pairs. Both are less
than $\gamma/2$ since $b\ge4$. Hence an adjusted sum belongs to
the target trimmed at both ends by the error bound, forcing a
strict actual hit. This proves the claimed contradiction.

### Finding a long interval with few words

**Deep conflicts.** Suppose $(4b-2)C$ intervals each supply one
conflict of depth $D_1$. Fewer than $C$ of the chosen pairs can have
type II, by the previous argument. Some profile of type I therefore
occurs in at least
$$
 (4b-3)C/(b-1)=M+4C
$$
intervals. Its common grid has one of the two slot lists in the
dichotomy, with $s\le k+1$ and $P$ dividing $b(b^k-1)$.

Reserve $M$ of these intervals for an assignment of all slots.
Keep $4C$ others as candidates. Replace just one slot by any
candidate. The other slots remain fixed even if the replaced slot
previously shared its interval with slots at other levels.
Thus (3) holds between every pair of candidates.

Fix a candidate image $z'$ and reassign all slots from $M$ of
the candidate intervals. Applying (1) gives
$$
 \|Pz'\|\le b^s\varepsilon+2bP\varepsilon .
$$
Since $P\ge b^{s-1}$, choose $z$ with $Pz=0\bmod1$ within
$3b\varepsilon$ of $z'$. The divisibility of $b(b^k-1)$ by $P$
ensures $T^{k+1}z=Tz$. Both images of every candidate conflict
are within $\eta=6b\varepsilon$ of $z$, satisfying (2) at $D_1$.
Form one new pair per candidate. At least $2C$ have one common
sign. Fewer than $C$ of these can have type II. Thus $M$ of them
share the same profile of type I. Their assignment gives the
same-sign contradiction following (2). Consequently fewer than
$(4b-2)C$ intervals contain a deep conflict.

**Shallow conflicts.** Discard those intervals. At depth $D_0$
discard any interval that supplies a profile of type II. There are
fewer than $C$ of these. For each profile of type I reserve $M$
remaining intervals supporting it, or all such intervals if there
are fewer. The reservations may overlap. At least one of the
original $(4b+1)C$ intervals remains unreserved since fewer than
$(4b-2)C+C+C$ have been discarded or reserved. Take its interior
after the end margins as $I$.

Any profile occurring among the shallow conflicts in $I$ has $M$
reference intervals outside it. Assign all slots from these references
using one such conflict per reference interval. At any one level we
can replace a single slot by **any** conflict of this profile in $I$.
This preserves spacing from the other slots. By (3), all candidate
images from this profile in $I$ lie within $2b\varepsilon$ of one
another. Thus the bound $B=(b-1)(4b+4)$ applies in (4).

### Excluding the periodic block for π

We obtained an interval $I$ of at least $cN$ consecutive starts
in $[N,2N)$ with (4) and no deep conflicts.
Here $c>0$ is fixed once the base and spacing have been chosen.
Indeed all end margins are $O_{b,G}(k+1)=O_{b,G}(\log N)$.
Choose the constant in $b^k\le c_{b,G} N$ small enough that
$p_{D_1}\le |I|/4$. We get a periodic block of length at least $3|I|/4$
with period $p\le |I|/4$. If it starts at $v$, then
$$
 \|(b^{v+p}-b^v)x\|\le b^{-|I|/2}.
$$
For $x=\pi$ this contradicts the real-phase separation estimate
from Darling's Theorem B with two coefficients $1,-1$, since both
offsets are at most $2N$ and the exponent $|I|/2$ is at least $cN/2$.
This is the only arithmetic input beyond irrationality.

### Two choices per summand, fixed before the target

The fixed-spacing result gives a single family of $q=(b-1)k$ pairs
of starts in $[N,2N)$ with the following properties.

* The $2q$ candidate starts are distinct. Starts in different pairs
  have distance at least $G$. Within a pair only distinctness is
  required.
* Select one start from each pair and sort the selected starts.
  All $2^q$ selections respect the spacing. Their sums modulo one
  collectively hit every open cylinder of length $b^{-k}$.
  For $b=2$ there is exactly one selection per cylinder, by counting.

Indeed suppose every legal assignment of pairs misses some cylinder.
The missed cylinder can depend on the assignment. Equation (1)
applies to each assignment used for its derivation, with the same
right side, because $b^s\alpha$ is integral for **every** lower
endpoint. In particular (3) still follows by comparing substitutions
even if they miss different cylinders. The small-gap argument for
type II and the same-sign argument after (2) each give an assignment
that works for every cylinder. The rest of the proof, including
the periodic block contradiction, is unchanged.

For the original pairs the two starts differ by $|i-i'|>0$, since
the conflicting digits differ. For the new pairs the difference
is $k\ge1$. Passing to any physical level shifts both starts in a
pair equally. The assignment rule excludes every collision across
pairs, including between options that one particular selection does
not use. For fixed $b,G$ each assignment uses only $O_{b,G}(1)$
conflicts, since the pool sizes are bounded and a substitution
introduces just one additional conflict. Their starts and all the
shifts used from each lie in $O_{b,G}(1)$ intervals of length $O_b(k)$.

Without an upper bound on the starts, the same two choices per
summand suffice for **every irrational $x$** at any cutoff. Here
the targets are still the base-$b$ cylinders. Put $d_n=\lfloor b x_n\rfloor$.
Take an integer $H$
at least the explicit bound in (4) for $B=(b-1)(4b+4)$, and put
$P=\operatorname{lcm}(1,\ldots,H)$. There are arbitrarily late
$n$ with $d_n\ne d_{n+P}$, by irrationality. Choose $(4b+1)C$
disjoint intervals beyond the cutoff, each with the specified
end margins and with interior $[n,n+P+4H+1)$ for such an $n$.
The selection argument would otherwise give one interior periodic
after discarding at most $H$ starts on the right, with period at
most $H$. This period divides $P$, contradicting the chosen digits.

## Growing spacing between the summands

**Label** — `proof sketch`, conditional on Anderson's Theorem 4 as used
in the [common-multiplier argument](20261227-common-multiplier.md).
We use the preceding finite argument through (4) and the selection
of an interval with no deep conflicts. The final periodic block will
be excluded by the packed intervals of that argument for $\pi$.

For each fixed base $b\ge2$ there is $L_b>0$ with the following
property. Put
$$
 Y=(\log N\log\log N)^{2/3},\qquad R=N\exp(-L_bY).
$$
For every sufficiently large integer $N$, simultaneously for every
integer $k\ge1$ with $b^k\le R$, every open base-$b$ cylinder of
length $b^{-k}$ contains
$$
 \left\{(b^{n_1}+\cdots+b^{n_q})\pi\right\},\qquad q=(b-1)k,
 \quad \lceil\sqrt{NR}\rceil\le n_1<\cdots<n_q<N,
 \quad n_{j+1}-n_j\ge\lfloor R\rfloor .
$$
Thus the minimum spacing can grow as $N^{1-o(1)}$ while the word
length reaches $\log_b N-O_b(Y)$. One can fix $q$ pairs of starts
before choosing the target. Every selection of one start per pair
respects the spacing after sorting, and these selections collectively
hit every cylinder. The spacing requirement applies across pairs.

### A uniform tradeoff

More precisely, there are absolute constants $A,c>0$ and $X_0$.
For integers $b,N\ge2$, real $X_0\le X\le N$ and integers $k,G\ge1$,
put
$$
 \begin{aligned}
 A_b&=b^5+(b-1)(4b+4)b^3+4,\qquad
 Z=\frac{N}{\sqrt X}\exp(-A\sqrt{\log X}),\\
 M&=\min\{24(b-1)G,q\},\qquad C=(b-1)M,\qquad q=(b-1)k.
 \end{aligned}
$$
The same conclusion holds with starts in
$[\lceil N/\sqrt X\rceil,N)$ and minimum spacing $G$ whenever
$$
 (4b+1)C\le c\frac{(\log X)^{3/2}}{\log\log X},
 \qquad \max\{A_b b^k,G\}\le Z . \tag{5}
$$
All logarithms without subscripts are natural.

**Assignments.** The smaller value of $M$ is valid throughout the
finite argument. When $M=q$, assign slots injectively from their
individual lists. Even the last slot has an unused interval, and
the end margins ensure spacing between intervals. The lists in
the mixed-profile construction are determined before assignment.
Their grid orders depend only on the chosen quotient indices, so
choosing distinct representatives preserves that construction.
When $M=24(b-1)G$, use the previous assignment count. The profile
counts, single-slot replacements and reservations use only these
assignment properties and $C=(b-1)M$.

**Intervals.** Use the [unmarked bands](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier)
obtained from Anderson's Theorem 4 with $x=\pi$ and $\gamma=2i$.
There are at least $c(\log X)^{3/2}/\log\log X$ disjoint intervals
of $24U$ starts in $[\lceil N/\sqrt X\rceil,N)$, with $U$ possibly
different on different intervals. No block of length $8U$ beginning
in such an interval has period at most $K$, and
$$
 U\ge20K,\qquad K\ge Z .
$$
Indeed the common cutoff is $K=\lfloor P_*/(2J U_h)\rfloor$ with
$P_*\ge N/\sqrt X$, $J\asymp\log X$ and $\log U_h=O(\sqrt J)$.
Choose $A$ large enough to absorb $2J U_h$ and the floor, since
$N/\sqrt X\ge\sqrt X$. For the period exclusion, a period $p\le K$
at start $v$ gives
$\|(b^p-1)b^v\pi\|\le b^{-(8U-p)}\le b^{-6U}$
with $1\le b^p-1\le b^K$, contrary to the unmarked-band condition.

Take $(4b+1)C$ of these intervals instead of equal pieces of a
single window. The assignment and counting proofs require only
disjoint intervals, each with the specified end margins. Removing
$q+G$ initial and $k+2+G$ final starts costs
$bk+2+2G\le3Z\le3K$ by (5), leaving at least $20U$ starts.
If no assignment of $q$ pairs covers all targets, the preceding
selection yields one such interior $I$ with no deep conflict and
$B=(b-1)(4b+4)$ as a bound for the number of shallow branching
words. Indeed (1) holds whenever an assignment misses even one
cylinder, since multiplication by $b^s$ kills every lower endpoint.
Different assignments can therefore miss different cylinders without
affecting any of the comparisons. By (4),
$$
 p_{D_1}\le b^{k+5}+k+3+B(b^{k+3}-1)
           \le A_b b^k\le K .
$$
Discarding at most $K$ starts from the right now gives a block
of length at least $8U$ and period at most $K$, a contradiction.
This proves (5) without using Darling's separation theorem.

**Specialization.** For fixed $b$ take $X=\exp(L_bY)$, which is
at most $N$ for all large $N$. The left side of the first condition
in (5) is at most $(4b+1)(b-1)^2\log_b N$ for $b^k\le R=N/X$.
Since $(\log X)^{3/2}/\log\log X\sim(3/2)L_b^{3/2}\log N$, a
sufficiently large fixed $L_b$ gives the condition. Also
$Z/R=\sqrt X\exp(-A\sqrt{\log X})\to\infty$, which gives the second
condition with $G=\lfloor R\rfloor$. This proves the claimed range.
As with fixed spacing, the conclusion concerns sums of shifts and
leaves the occurrence of a prescribed word in $\pi$ itself open.

## A missing target forces many distinct shorter words

**Label** — `proof sketch`. The fixed-spacing argument applies to any
irrational decimal $x$ satisfying the two-shift separation estimate
used to exclude the periodic block. Fix $G$. For $r\ge0$ let $A_N(r)$
count the distinct length-$r$ words in $x$ with starts in $[N,3N)$,
including $A_N(0)=1$. If **one** length-$k$ target is missed by the
spaced $9k$-term sums on $[N,2N)$, then for all large $N$ and
$1\le k\le c_G N$ with $c_G$ sufficiently small,
$$
 N\ll_G A_N(k+5)+\sum_{r=0}^{k+2} A_N(r). \tag{6}
$$

Indeed the end margins of size $O_G(k+1)$ still leave $|I|\gg_G N$.
Exclusion of a periodic block requires $p_{D_1}>|I|/4$. In the
count leading to (4), start with $p_{D_0}\le A_N(k+5)$ and replace
$10^{t-D_0}$ by $A_N(t-D_0)$, since each suffix of a branching
word occurs at a start in $[N,3N)$. Summing the recurrence gives
(6), including the additive one per level since $A_N(r)\ge1$.

Thus a bound $A_N(r)\le C\lambda^r$ for some $\lambda>1$ yields
all targets through $k\le\log_\lambda N-O_{G,C,\lambda}(1)$.
For a decimal with at most three recurrent pairs the eventual
two-digit language forbidding one double gives $A_N(r)\le F_{r+2}$
and hence $\lambda=\varphi=(1+\sqrt5)/2$. More generally a missing
or transient word of fixed length $m$ gives
$A_N(r)\le10^r(1-10^{-m})^{\lfloor r/m\rfloor}$ by testing
disjoint positions. This gives
$\lambda=10(1-10^{-m})^{1/m}<10$. Consequently even one missed
target at $k=(1+o(1))\log_{10}N$ along infinitely many windows
would force **every** fixed word to recur in $x$.

For a local polynomial bound $A_N(r)\le C(r+1)^a$ with $a\ge0$
through $r=k+5$, (6) instead permits all targets for
$k\le c_{G,C,a}N^{1/(a+1)}$ with a sufficiently small constant.
For instance, on the [random square-position control](20261227-shifted-blocks.md#a-single-control-missing-a-target-for-every-bounded-signed-sum) $A_N(r)\le r+1$
for $r\le\sqrt N$, since no such word contains two ones. Thus the
control that makes the summand count sharp allows at least a constant
times $\sqrt N$ digits of precision in this finite-window question.

## Finite decimal certificate

**Label** — `experiment`. Run `python workflows/experiments/pi_shift_choices.py`
from the repository root with assertions enabled. Use $N=2,000,000$,
$k=5$, $G=1$ in the tracked decimal prefix. Nine pairs of anchors
$(i,i')$ suffice. For every pair the digits at zero-based positions
$i-1,i'-1$ differ by a unit modulo ten, and all 18 anchors are
separated by at least five positions. All of them satisfy
$$
     88262 < (10^5-1)x_i < 88263 .
$$
The script verifies the strict bounds using 14 digits at each anchor.
For each anchor pair use five pairs of starts $(i-j,i'-j)$,
$1\le j\le5$. There are 90 distinct options. For any choice of one
per pair, multiply the sum by $10^5$. An option at level $j$ contributes
$$
     10^{5-j}\big(V_{i,j}+x_i\big),
$$
where $V_{i,j}$ is the integer spelled by the $j$ digits immediately
before $i$. There are nine terms per level. The tail coefficients
$10^{5-j}$ therefore sum to $10^5-1$, so the total tail has integer
part 88262 for **every** selection. The remaining residues modulo
$10^5$ fill the grid successively from coarse to fine by the unit
differences. Direct enumeration gives 10, 100, 1,000, 10,000 and
100,000 distinct residues after the five levels. The experiment
certifies this particular instance independently of the asymptotic
inputs. The bound on the number of summands still grows with the
length of the word.
