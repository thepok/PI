# Four digits and six pairs on geometric progressions of multipliers

**Label** — proof sketch with an exact finite check. Put $s=\log_{10}7<0.846$. For each integer
$g\ge2$ other than a power of ten, every irrational $x$, integers
$a\ge0,r\ge1$ and $H\ge1$, consider
$$
                    g^{a+rh}x,\qquad 0\le h<H.
$$
Outside $O_g(H^s)$ indices, **every rational translate** has at least
four recurrent decimal digits and at least six recurrent adjacent
pairs. The constant is uniform in $x,a,r$. It is absolute for
$v_2(g)=v_5(g)$.

Here is a finite statement about $\pi$. Fix $0<\beta<1$. Use the
same set of indices $0\le h<H$, now for the streams
$$
                 m g^{rh}\pi+b_h,
$$
where $m,P$ are positive integers and $10^i b_h\bmod1$ has common
period $P$ throughout $I=[\lceil N^{(1+\beta)/2}\rceil,N)$.
Allow the translations to vary independently. Assume
$$
       m\le10^{N^\beta},\qquad P (g^{r(H-1)})^{2\alpha}\le N^\beta .
                                                               \tag{1}
$$
For all sufficiently large $N$, except for $O_g(H^s)$ indices,
each indicated outcome holds on $I$ with at least $c_\beta\log N$
occurrences of each selected symbol or pair.

| Choice of $\alpha$ | Outcome |
|---|---|
| $\log_{10}3$ | Four distinct digits and six distinct adjacent pairs |
| $\log_{10}2$ | Six distinct adjacent pairs |

Under [Anderson's Theorem 4 as used for common multipliers](20261227-common-multiplier.md#external-input-and-scope)
the multiplicity can be increased to
$c_\beta(\log N)^{3/2}/\log\log N$. The unconditioned version only
uses the [published irrationality bound for $\pi$](https://arxiv.org/abs/1912.06345).
Positions are zero-based fractional digit starts.

This extends the scope of [geometric multipliers](20261228-geometric-multipliers.md)
at a weaker power saving. The [short-word window result](20261228-word-windows.md)
covers more words for untranslated streams, with a different exceptional
bound. The trailing-digit method is related to
[Dumitru, Section 2.2, Lemma 2.1, v1](https://hexagonmath.org/pdf/2612.03272v1#page=3).
That paper's Theorem 1.2 counts zero-free integers $q2^n$. It does
not apply directly to the signed differences used here.

## Two small languages of block differences

Call an integer admissible if it has one of the following signed
decimal representations, reading differences of digits column by
column. Use one fixed language at a time.

1. Two words over a set of at most three digits. After subtracting
   the minimum and dividing by the common gcd of the gaps, embed the
   alphabet into $A=\{0,u,v\}$ with $1\le u<v\le9$ and $(u,v)=1$.
   The normalized signed digits belong to $D=A-A$. A two-letter
   alphabet normalizes to $\{0,1\}$. The one-letter case gives only
   zero.
2. Two words tracing walks in a fixed strongly connected directed
   graph on four distinct decimal digits with five edges, or a
   simple cycle of length at most five. Here take the actual digits
   without normalization.

Removing any trailing power of ten dividing an admissible nonzero
integer preserves admissibility. Each signed digit has absolute value
at most nine, so the last digit must itself be zero at each division.
Negation is also allowed.

In the first language, a length-$k$ suffix has at most $7^k$ choices.
If its value is prescribed modulo $2^k$, there are $O(14^{k/2})$.
Indeed among $u,v,v-u$ exactly one is even. For an even target
modulo four at most three units digits are available and then at
most four tens digits. For an odd target there are at most two
choices for each odd residue of the units digit modulo four, by
symmetry. The two residues require opposite parities for the tens
digit, giving at most $2|D|\le14$ choices.

For a prescribed residue modulo $5^k$ there are $O(317^{k/10})$ choices.
For clarity, the complete ten-column bounds are the following
maxima over residues for each $u$ and successive $v=u+1,\ldots,9$.
A dash skips a non-coprime pair.

| $u$ | Maxima |
|---|---|
|1|1, 90, 106, 260, 233, 139, 132, 144|
|2|90, –, 274, –, 251, –, 90|
|3|106, 274, –, 186, 244, –|
|4|260, –, 186, –, 317|
|5|233, 251, 244, 317|
|6|139, –, –|
|7|132, 90|
|8|144|

Here is a reproducible integer enumeration. At length $i$ index
each word of signed value $w$ by $2^{-i}w\bmod5^i$. Appending $d$
as a new least significant digit sends the old index $t$ to
$5t+2^{-i}d\bmod5^i$. Write $2^{-i}d\bmod5^i=5a+b$. This shifts
the old count vector cyclically by $a$ into the positions $5t+b$.
All entries are at most $7^{10}<2^{32}$.

Run `python workflows/experiments/pi_ten_columns.py` with NumPy and assertions enabled to reproduce the table.

For general $k$ choose two or ten low digits at a time respectively,
subtract and divide by the corresponding power of ten, losing
that many factors of the specified prime. The complementary factor
is invertible. A final incomplete block costs an absolute constant.

For the second language simple cycles have bounded word counts.
Otherwise use $\lambda=18/13$. There are $O(\lambda^k)$
walk words of length $k$. Indeed just one vertex has two exits. From
that vertex there are two first-return loops, deterministic after
the initial step, covering every vertex by strong connectivity.
Their lengths $a_1,a_2$ have sum at least five since together they
cover the other three vertices. Thus
$$
         \lambda^{-a_1}+\lambda^{-a_2}
         \le\lambda^{-1}+\lambda^{-4}<1.
$$
The recurrence for concatenations of complete loops gives the bound
by induction, with bounded initial and terminal fragments. Hence
without prescribing residues, or modulo $2^k$, the number of
difference strings of length $k$ is $O(\lambda^{2k})$.

For a prescribed residue modulo $5^k$, if both return lengths
are at least two we may use $\lambda=4/3$ instead, because
$(3/4)^2+(3/4)^3<1$. This gives $O((16/9)^k)$ difference strings.
The remaining graph is a four-cycle $z_0,z_1,z_2,z_3,z_0$ with
a loop at $z_0$. Fix the first of the two words. The second now
has prescribed value modulo $5^k$. Reading it from the right,
remove through the first visit to $z_0$ (at most four positions),
then read complete chunks $z_0$ or $z_3,z_2,z_1,z_0$ and at most
one truncated chunk. If there is no visit the word has length
at most three. For fixed removed and truncated fragments, the core
of length $m$ has prescribed value modulo $5^m$, by subtracting
the fragments and dividing out the lower decimal shift.
Its value equals
$$
 z_0(10^m-1)/9 +
 \big[(z_3-z_0)+10(z_2-z_0)+100(z_1-z_0)\big]
              \sum_{j\in S}10^j ,
$$
where $S$ marks the starts of the long chunks measured from the
right. The bracket is nonzero modulo ten and has magnitude below
1000, hence its 5-adic valuation is at most four. The residue
determines all but the top four binary markers by successive
reduction modulo five and division by ten. Thus the second word
has boundedly many choices and $O((18/13)^k)$ suffices for the pair.

Combining, either language gives $O(7^k)$ unrestricted choices
and $O((10/p)^{sk})$ for a prescribed residue modulo $p^k$,
$p=2,5$. Indeed $\sqrt{14}<5^s$ and
$\max(317^{1/10},16/9)<2^s$. These bounds apply to subblocks and
to shorter strings left-padded by zeros, by summing the geometric
estimates over lengths. For a prescribed residue on a padded block
reduce it modulo the prime power for the actual length.

## Uniform count for one common factor

For a fixed positive rational $c$, count $h\in[0,H)$ for which
$y_h=cg^{rh}$ is an admissible positive integer. The count is
$O_g(H^s)$ uniformly in $c,r$. Absorb $g^a$ into $c$ when needed.

First suppose $v_2(g)=v_5(g)=w$. Strip from each successful $y_h$
its full trailing power of ten.
Its exponent is $\min(v_2(c),v_5(c))+wrh$. The resulting integers
have a new common factor and base $g/10^w$ coprime to ten,
with the same signed restrictions.

Separate $h$ modulo four and start each nonempty class at its first
success. The terms then have the form $zG^j$, $G=(g/10^w)^{4r}$,
$z$ a positive integer and $0\le j<H$. Put
$$
   a_p=v_p(z)+v_p(G-1)\quad(p=2,5),\qquad
   Q_k=2^{(k-a_2)_+}5^{(k-a_5)_+}.
$$
Lifting the exponent gives equality of two residues modulo $10^k$
exactly for indices congruent modulo $Q_k$. Take the largest $k$
with $Q_k\le H$. Then $H<10Q_k$ and each residue accounts for at
most ten indices.

The first $l=\min(k,a_2,a_5)$ digits from the right have known
residue modulo $10^l$. Their signed value therefore has at most
two possibilities, since its magnitude is below $10^l$. In the
next $b=\min(k,\max(a_2,a_5))-l$ positions, the residue modulo
$p^b$ is fixed once that lower value is known, where $p$ has the
larger $a_p$. The final $f=k-l-b$ positions are unrestricted.
The preceding estimates bound the number of possible residues
modulo $10^k$ by
$$
               O((10/p)^{bs}10^{fs})=O(Q_k^s),
$$
by the two language bounds. Ties have $b=0$.
This proves the assertion with an absolute constant in this case.

Now let $v_2(g)\ne v_5(g)$. On each side of the crossing of the
two valuations of $y_h$, let $p$ be the prime with smaller valuation,
$q=10/p$, $g_*=g/10^{v_p(g)}$ (possibly rational), and
$$
     k=v_p(g_*^4-1)+v_p(r)+\lceil\log_p H\rceil .
$$
Discard indices with valuation difference below $k$ in magnitude,
including ties. Their number is $O_g(1+\log H)$ since the difference
is affine in $h$ with absolute slope at least $r$ and
$v_p(r)=O(\log(2r))$. Strip all trailing tens at the remaining
successful indices. The stripped numbers are units at $p$,
are zero modulo $q^k$, and have successive ratios
$g_*^{r(h'-h)}$ between indices $h,h'$. Within a class modulo
four their residues modulo $p^k$ are all distinct, by lifting the
exponent applied to the rational $p$-unit $g_*^4$. Thus the
prescribed-$q^k$ bound on the low $k$ signed digits applies.

To keep uniformity in $r$, put $b=v_p(g_*^4-1)+v_p(r)$.
Within the class modulo four the low $b$ digits are fixed modulo
both $p^b$ and $q^b$, hence have at most two signed values. On the
remaining $k-b$ digits the residue modulo $q^{k-b}$ is prescribed
after choosing that lower value. The count is therefore
$O(p^{s(k-b)})=O(H^s)$. This proves the claimed bound.

## From a common block to the streams

For the infinite statement, restrict first to indices with at most
three recurrent digits after some chosen rational translation, or
with at most five recurrent pairs. Take a common tail beyond all
transient symbols and edges in this finite family. Each recurrent
graph is strongly connected. With at most five edges it has at most
three vertices or is of the second type above, since a simple cycle
would contradict irrationality. Group by the alphabet or graph.

In each group let $h_0$ be its least index, $t_i$ its fractional tail
at position $i$, and $t_{h,i}$ the other tails. The differences
$t_{h,i}-g^{r(h-h_0)}t_i$ range over finite sets by boundedness
and their rational residues. For some length $L$ two different
length-$L$ words of the first row have identical vectors of these
differences at both endpoints. Indeed its factor complexity is
unbounded by irrationality. Subtract the block integers at these
two starts. In each row the difference equals the same nonzero
integer times $g^{r(h-h_0)}$. Taking absolute values and dividing
by the common gap gcd in the first language produces the required
common factor $c$. The preceding count finishes this case.

For the finite statement take $B_0\gg_\beta\log N$ disjoint packets
$[A,16^6 A)$ in $I$, splitting each into six subintervals
$[D,16D)$. Treat the two outcomes separately. For the digit bound
with $\alpha=\log_{10}3$, a row with at most three digits in the
packet is assigned to the first subinterval. For the pair bound,
a row with at most five pairs is assigned a subinterval whose walk
stays inside one strongly connected component, even if it uses
at most three digits. Such a choice exists since at most five edges
can cross components. In that component there are at most three
vertices, or four with five edges, or a simple cycle.
Group by subinterval and language including
the actual labels. There are boundedly many groups.

Fix one group and set $M=g^{r(H-1)}$, $L=8D$. At the starts
$i=D+kP$, $0\le k\le C_0M^{2\alpha}$, consider the two tails
$t_i,t_{i+L}$ of its least row. The total displacement is
$O(N^\beta)=o(D)$. At either endpoint the other tails are given by
$$
                 \{g^{r(h-h_0)}t+\delta_h\},
$$
where the offsets are fixed at that endpoint by periodicity.
Partition the possible $t$ by all the discontinuities of these
maps, assigning boundary points to the right. Only $O(M^\alpha)$
cells of the partition meet possible tails, as follows.

For a single multiplier $m'=g^{r(h-h_0)}$, its discontinuities
are $1/m'$ apart. The possible tails lie in $O((m')^\alpha)$
decimal cylinders of length $10^{-\lceil\log_{10}m'\rceil}$, each
meeting at most two discontinuities. To count the joint partition,
one must also account for cuts **between** cylinders. At the finer
scale $\lceil\log_{10}M\rceil$ the number of occupied cylinders is
$O(M^\alpha)$. For each multiplier only the discontinuities inside
these finer cylinders add cuts, and those are covered by the coarser
cylinders just counted. Sum the geometric series over $h$.
The word bound used here is $O(3^k)$ for three digits and $O(2^k)$
for a component with at most five edges. For the latter, if there
are three vertices and a vertex has three exits, the other two
are deterministic. The three return lengths are at least $1,2,2$,
so the bound follows by the same return-loop recurrence. If every
vertex has at most two exits it is immediate. The four-vertex
case and cycles were covered above.

For large absolute $C_0$ two starts $i<i'$ share a partition cell
at both endpoints. Thus the tail differences are exactly proportional
in all the rows, with no wrap. Subtracting the two length-$L$ block
integers again gives the common signed difference, unless the first
row's blocks agree. Agreement would imply
$$
  \|m g^{rh_0}(10^{i'-i}-1)10^i\pi\|\le10^{-L}.
$$
The integer multiplier is $10^{D+o(D)}$ by (1), contradicting the
published bound $\|q\pi\|>q^{-6.104}$ for sufficiently large $q$.
Hence in each packet only $O_g(H^s)$ rows can have at most three
digits or at most five pairs in the respective regimes.

For Anderson's version take disjoint packets of length $60U$ in
[unmarked bands](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier),
with $X=N^{1-\beta}$, $K/N^\beta\to\infty$ and $K\le U/20$.
There are $\gg_\beta(\log N)^{3/2}/\log\log N$ such packets.
Use six equal subintervals of length $10U$ and $L=8U$.
The displacement and the cylinder lengths in digits are $o(K)$.
Agreement would violate the unmarked bound
$\|c10^i\pi\|>10^{-6U}$ for $1\le c\le10^K$.

Finally a row whose fourth digit count or sixth pair count, in
decreasing order, is below $B_0/200$ loses at most $95B_0/200$
packets to occurrences outside its top three digits or top five
pairs, respectively. Sum the packet bounds for each outcome to
obtain the multiplicities. This does not identify a fourth pair
in $\pi$ itself. The row with multiplier one can remain exceptional.
