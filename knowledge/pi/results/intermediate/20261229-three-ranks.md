# Three ranks of the middle tail at proportional steps

**Label** — proof sketch. Put $x_i=\{b^i\pi\}$ for a fixed integer
base $b\ge2$ and let $I$ be any $N$ consecutive nonnegative indices
starting at most $CN$, with $C$ fixed. For sufficiently large $N$,
each of the three ranks of $x_{i+d}$ among
$$
                     x_i,\quad x_{i+d},\quad x_{i+2d}
$$
occurs with all three indices in $I$ and $d\ge c_b N$. Thus
there is a peak, a valley and a strictly monotone triple. We can
take $c_b=1/(1000\cdot2^b)$ throughout. **No restriction on the
recurrent pairs of $\pi$ is needed.** The direction within each
of these three types remains free. The earlier
[six orders](20261229-six-orders.md) gives all orientations and
a constant separation in the three-pair alternative.

For the monotone type there are even $\gg_b N/\log N$ triples
with disjoint sets of three indices. This monotone statement
works for **every irrational**. Separately for peaks and valleys
there are $\gg_b N/L$ disjoint triples with distinct steps, where
$L$ is the longest constant digit run in $I$. For the other two types we only need the
absence of proportional constant runs, here supplied by
[two-shift separation](20261227-shifted-blocks.md#separation).
The same estimate gives all pairwise distances in the triples
at least $b^{-o(N)}$ uniformly for $\pi$. Indeed use the estimate
on two shifts with length $N$ and unit coefficients, then restore
the truncated tails. Consequently in the $\pi$ case one can
read the same ranks on blocks of $o(N)$ digits, using a long
enough common length that depends on $N$. With a constant-factor
loss in the step, one can reserve room for those digits inside
the original window by first working on its first half.

## A sign rule when there is no monotone triple

For distinct real values indexed by integers write
$s_i(d)=\operatorname{sign}(x_{i+d}-x_i)$ with $d>0$.
On a triple of step $d$ which is not strictly monotone we have
$s_{i+d}(d)=-s_i(d)$. Here is a consequence on a finite sample
$i,i+d,\ldots,i+2kd$ for $k$ odd. If no three-term progression
within the sample is monotone, then
$$
                            s_i(kd)=s_i(d).                       \tag{1}
$$
Indeed work in units of $d$ with $i=0$ and induct on $k$.
Suppose $k\ge3$, $s_0(1)=+$ and $s_0(k)=-$, reversing all
comparisons if necessary. The middle point $k$ is then a valley
between $0,2k$. By induction on $2,k,2k-2$ at step $k-2$,
and $s_2(1)=+$, it is a peak between $2,2k-2$. This gives
$s_0(2)=-$ and $s_{2k-2}(2)=+$ although these signs are
$k-1$ steps of size two apart. This contradicts alternation.

## Moving a comparison a short distance using only long steps

Let $D\ge2$ and take $d=3^J$ the smallest power of three
at least $D$. For any positive $q$ and integer $0\le L\le d$,
the relation
$$
             s_{i+qL}(qd)=(-1)^L s_i(qd)                         \tag{2}
$$
holds unless at least one of $O(\log D)$ specified triples is
monotone. The triples depend only on $i,q,L,D$ and translate
with $i$. They lie within $50qD$ of $i$, and their steps are
all at least $D$.

To see this, for $0\le j\le J$ let $t_j$ be the smallest number
$3^j5^a$ with $a\ge0$ integral and $t_j\ge D$. Thus $t_J=d$
and $t_j<5D$. Descend from $t_J$ to $t_0$ by dividing by three
whenever the result is at least $D$. If it would be smaller,
first multiply by five and then divide by three. This visits
exactly the desired $t_j$ in order, with some additional
intermediate entries less than $15D$. At a fixed index one can
switch between consecutive distances $q t,q t'$ on this path
by (1) with $k=3$ or $5$. It suffices to test all progressions
in the corresponding sample of at most eleven points.

Write $L=\sum_{j=0}^J c_j t_j$ with bounded integer coefficients.
Start with remainder $L$ and work up from $j=0$. At stage $j<J$
the remainder is divisible by $3^j$. Choose $c_j$ of magnitude
at most two, with the sign of the remainder or zero, so that
the new remainder is divisible by $3^{j+1}$. This is possible
because $t_j/3^j$ is a unit modulo three. The remainder stays
within $10D$ as $2t_j<10D$. Divide the last remainder by $d$
to get $|c_J|\le10$.

Now follow the path down with no change of index, then back up.
At each $t_j$ on the way back move the comparison by $c_j$
steps of $q t_j$, using alternation for each move, backwards
when negative. The moving index stays within $13qD$ of its
initial value by the remainder bound. The tests for each change
of scale or position need at most $30qD$ additional space.
All $t_j$ are odd, so the total sign is $(-1)^L$. This proves
(2) and the stated size bound.

## Why the first digit cannot realize all the reversals

Take $B=2^b$. Look at the two lists of suffixes starting at
$$
          i+jd,\qquad i+jd+1,\qquad 0\le j<B ,
$$
one list for each shift. We specify $O_b(\log D)$ tests, all
of step at least $D$ and within $100BD$ of $i$. Suppose none
is monotone.

In each list, test all progressions on the longer sample
$0\le j\le 2B$ with the same origin and spacing $d$.
For $q=2^k$, $0\le k<b$, the two children of a residue
$r\bmod q$, $0\le r<q$, are its classes $r,r+q$ modulo $2q$.
Within each list **every member of one child precedes every
member of the other in increasing value**. Indeed any cross
comparison has index distance an odd multiple of $q$ in sample
units. Use (1) at its smaller index and then alternation at
step $q$. Thus in the first list the ordering of these children
is determined by $s_{i+rd}(qd)$, and in the second by
$s_{i+rd+1}(qd)$. Starting with the root $q=1$ the successive
splits give contiguous groups in sorted order.

At each level some node must reverse its two children between
the lists. Apply (2) with $L=1$ at $i$ to see that for some
$0\le u<q$ the signs $s_{i+u}(qd)$ and $s_{i+u+1}(qd)$ differ.
Choose $0\le r<q$ with $rd\equiv u\bmod q$, possible since
$d$ is odd. Apply (2) from both of these positions with
$L=(rd-u)/q$ to see the same difference at $i+rd,i+rd+1$.
To make the tests independent of all outcomes, include them
for **every** $u$ at this level. The total is still
$O_b(\log D)$ within the stated radius.

In the sorted first list the leading digits are nondecreasing.
At a reversing node the boundary between the children must be
a strict increase of digit. Equal leading digits would preserve
the comparison of these two adjacent entries on shifting both
starts by one. Different nodes give different boundaries,
since any consecutive entries separate for the first time at
a unique split. There are at least $b$ required increases and
only $b$ available digits. This is impossible.

Finally set $D=\lceil N/(1000B)\rceil$. For all sufficiently
large $N$ we can use each of the central $\gg N$ origins $i$.
The tests above are translates of a single collection. Each
index occurs in at most $O_b(\log N)$ tests over **all**
translations, counting multiplicity, since each specified
position in the collection fixes the translating origin.
Choosing one successful triple per origin and greedily deleting
those meeting a chosen triple gives the disjoint count.

## Peaks and valleys

Write $w_j=\lfloor b x_j\rfloor$ and $R=\lfloor N/(4b)\rfloor$.
By two-shift separation there is no constant digit run of length
$R/64$ in $I$ for large $N$. Indeed two neighboring tails would
then agree to at least $R/64-1$ places. Assume there is no strict
peak with step at least $D$ as chosen above.

Trim $R$ sites from **each** end of $I$, repeating $b$ times.
The $b+1$ maximum digits of the resulting nested intervals,
including $I$, form a nonincreasing list, so two consecutive
ones agree, say at $A$. Take $i$ attaining $A$ in the smaller
of those two intervals. All digits within $R$ of $i$ are at
most $A$. Set $M=\lfloor R/2\rfloor$ and let $[z,z+H)$ be
a longest run of $A$ within $[i-M,i+M]$.

First $H\ge2$. Otherwise, for each $D\le d\le M$ at least one
of the digits at $i\pm d$ equals $A$, since a smaller digit on
both sides gives a peak. Both cannot equal $A$, since moving
$d$ by one in a direction staying in the range then gives two
smaller digits. Hence the side bearing $A$ must alternate with
$d$. Take a site on the right bearing $A$ at distance within two
of $M/2$. Moving from it in both directions by the smallest odd
step at least $D$ stays within the right-hand range $[i+D,i+M]$
and gives two smaller digits. This too gives a peak.

Now $2\le H<R/64$. Choose $p$ with $R/8\le |p-z|\le R/6$
on the side away from $i$ (to the right if $z\ge i$, to the left
otherwise) and $w_p<A$. Such a site exists by the constant-run
bound. For each $q=z+t$, $0\le t<H$, reflect $p$ in $q$.
The step $|p-q|$ exceeds $D$. Since $x_p<x_q$ and there is no
peak, $x_{2q-p}>x_q$. Thus at $2q-p$ there are at least $H-t$
consecutive digits $A$, by lexicographic comparison with $x_q$.
The reflected segments lie in the central interval. Indeed they
range from $2z-p$ to $2z-p+2H-2$, a displacement toward $i$
of size between $R/8$ and $R/6$ from $z$, with an added length
less than $R/32$.

These runs starting two apart overlap or touch, since every
one except the last has length at least two. Together they
give $2H-1>H$ consecutive copies of $A$ inside the central
interval. This contradicts maximality. Complementing the
digits replaces $x_j$ by $1-x_j$ and proves the valley case.

## Sharp size of a fixed test family

The logarithm in the **number of preselected tests** for the
monotone result is necessary when testing all irrationals.
This does not assert optimality for the number of disjoint triples.

Indeed take $m\ge1$ prescribed progressions of step at least $D$
on a total of $n\le3m$ distinct nonnegative indices $v$. If
$D>n8^n$, some irrational with digits only 0 and 1 avoids a
monotone triple on every one of them. First choose $1\le K\le4^n$
with $|Kv/D-r_v|<1/4$ for suitable integers $r_v$ simultaneously.
This follows by placing the fractional-part vectors for
$0,\ldots,4^n$ in $4^n$ half-open boxes of side $1/4$ and taking
a difference. The projected integers on each triple form a
progression since the second difference has absolute value less
than one. Its step is positive. Translate all projected integers
to be nonnegative and sort by lowest differing bit first. On any
such progression the endpoints agree in the lowest bit where
the middle differs, namely the lowest set bit of the step.
The middle is therefore an extremum.

Here is a realization by tails even when some starts are very
close. Initially put each $v$ in a separate cluster and let
$B=n$. Merge neighboring clusters whenever the distance from
the last vertex of one to the first of the next is at most $B$,
adding that distance to $B$. At termination
$$
 B=\sum_{\text{clusters }C}(1+\operatorname{diam}C)
 \le n2^{n-1}<D/(2K).
$$
All vertices in one cluster have the same $r_v$ by the rounding
bound. Assign clusters consecutive disjoint intervals of first-one
delays partitioning $0,\ldots,B-1$, in **reverse** projected bit
order with arbitrary tie breaking. Give $C$ an interval of
length $1+\operatorname{diam}C$. Place a single 1 at the last
vertex of each cluster plus its smallest assigned delay, using
zero-based positions. Other digits through the last such 1 are
zero. Since gaps between clusters exceed $B$, the delay to the
first 1 from each vertex is in the assigned interval. Append any
non-eventually-periodic binary continuation. Longer delay gives
a smaller tail, as required. Thus a universal family has
$m=\Omega(\log D)$, matching the order above for fixed base.

## Disjoint extrema with different steps

Let $L$ be the longest constant run in $I$. If $L=o(N)$ we can
find $\gg_b N/L$ disjoint peaks with pairwise distinct steps,
and the same separately for valleys. To prove this, forbid any
$K\le\min(D/10,R/(1000L))$ sites and as many steps.
Take the same nested maxima and longest central $A$-run, using
only allowed sites and requiring the run to be contiguous.
Assume there is no peak using only allowed sites and an allowed
step of size at least $D$.

We justify $H\ge2$ in the presence of these deletions. For
each allowed $d\ge D$, the number $E_d$ of disagreements
$w_j\ne w_{j+d}$ in $I$, counting even those at forbidden sites,
is at most
$$
                     2(b-1)(d+K)+2K .
$$
Indeed, split the $d$ residue classes at forbidden sites.
On each of at most $d+K$ remaining pieces the tails first
decrease then increase, since a positive comparison cannot
be followed by a negative one. On each monotone part there
are at most $b-1$ digit changes. The deleted sites affect
at most $2K$ comparisons.

Choose consecutive allowed $d,d+1$ in $[D,2D]$, which exist
since $K\le D/10$. The number of neighboring digit changes
in $[i-M,i+M]$ is at most $E_d+E_{d+1}$, by comparing both
neighbors with the common site $j+d+1$ from the earlier
neighbor $j$. All these sites lie inside $I$. Yet at least
$M-D-3K$ allowed sites in that central interval carry $A$,
using symmetry around $i$ at radii from $D$ to $M$ after
omitting forbidden steps and radii with a forbidden endpoint.
If all allowed runs of $A$ had length one, these sites would
number at most $1+K+E_d+E_{d+1}$. This is too small since
$E_d+E_{d+1}\le9bD$ and $10bD<R/4$ for large $N$.

In choosing $p$ in the reflection argument, forbid $p$ itself
if deleted, if $[2z-p,2z-p+2H-2]$ contains a deleted site, or
if a step $|p-q|$ is forbidden for some $q\in[z,z+H)$. On
the chosen side these exclusions are contained in at most $3K$
integer intervals of combined size at most $3KH\le 3KL$. If all
remaining sites carried $A$, their combined size would be at
most $(3K+1)L$. The two bounds sum to less than $R/24-O(1)$
for large $N$, a contradiction. Thus a suitable $p$ exists,
and the reflected run again proves the claim. Greedily deleting
each triple and its step gives the stated bound.

The ranks themselves use just the
[one-term estimate from the integer Subspace Theorem](20261229-change-alternative.md#independent-bound-from-the-integer-subspace-theorem)
for the run hypothesis. A run of length $\eta N$ at $s=O(N)$
would give $\|(b-1)b^s\pi\|\le (b-1)b^{-\eta N}$, impossible
for unbounded $s$ by that argument, and for bounded $s$ by
irrationality. The stronger two-shift estimate gives the stated
block lengths.

## Scope

The monotone argument needs only irrationality and the order
preservation of the shift on each first-digit interval.
Even the three ranks together cannot force a fourth recurrent
pair. In decimal, for example, put ones at square positions and
zeros elsewhere. This irrational has no proportional constant
runs in these windows and realizes only $00,01,10$ eventually.
The argument leaves prescribed words and individual orientations
open.
