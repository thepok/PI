# Strict digit comparisons in π at all sublinear lag ranges

**Label** — `proof sketch`, conditional on the arithmetic input below.
Let $d_n$ denote the fractional base-$b$ digits of $\pi$, starting
at $d_0$, for any integer $b\ge2$. A strict increase at lag $r$ means
$d_n<d_{n+r}$ and a strict decrease means $d_n>d_{n+r}$. Count each
comparison by its start $n$, allowing overlapping comparisons.

## Result

Define
$$
 G(X)=\frac{(\log X)^{3/2}}{\log\log X},\qquad
 F(X)=\frac{(\log X)^{5/4}}{(\log\log X)^{3/4}}.
$$

Let $N\ge2$ and $1\le R<N$ be integers. Set $X=N/R$ and
$I=[\lceil\sqrt{NR}\rceil,N)$. For all sufficiently large $X$ the
following hold with absolute constants, uniformly in the base $b$.

1. On $\gg G(X)$ disjoint blocks of digits in $I$, one common strict
   direction has an internal witness in every block for **every** lag
   $1\le r\le R$. The direction may depend on $b,N,R$ and the starts
   may depend on the block and the lag.
2. For every integer $1\le Q\le R$, all but $O(bQ/G(X))$ lags
   $1\le r\le Q$ have **both** $\gg G(X)/b$ strict increases and
   $\gg G(X)/b$ strict decreases, with both indices in $I$.
   At the threshold used below, either there are at most $20Qh/\sqrt X=o(Q/G(X))$
   exceptions as $X\to\infty$ or they all share a divisor
   $\gg G(X)/b$.

In particular, for fixed $b$ and arbitrary $R=o(N)$ the proportion
of exceptions tends to zero and the lower bounds tend to infinity.
For $R=\lfloor N/\log N\rfloor$ the rate is $G(\log N)$.
Taking $R=\lceil N^\beta\rceil$ for fixed $0<\beta<1$ gives
$\gg_{b,\beta}G(N)$ comparisons in each direction inside
$[\lceil N^{(1+\beta)/2}\rceil,N)$ for all but
$O_{b,\beta}(Q/G(N))$ lags through any $Q\le N^\beta$.
Telescoping signed differences to recover both directions from
a mismatch count can cost $(b-1)r$ at interval boundaries. This
exceeds the scale of the lower bound for large lags.

## Arithmetic input

Use [Anderson, Theorem 4, v1.0, 23 December 2026](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits.pdf#page=5)
as in the [common-multiplier argument](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier).

At this $X$ there are $J\asymp\log X$ disjoint unmarked dyadic bands
$[P,2P)$ in $I$, with a common dyadic $h$ and integer $U=P/h$.
Their parameters satisfy
$$
 T=Jh\asymp G(X),\qquad h\asymp\sqrt{\log X}/\log\log X,\qquad
 U_*=\min P/h\ge R\sqrt X/h .
$$
On an unmarked band
$\|c b^i\pi\|>b^{-6U}$ for each $P\le i<2P$ and integer
$1\le c\le b^K$, with $K\ge8N/X=8R$. Here the norm denotes distance
to the nearest integer. Consequently **no block of $8U$ digits
in the band has period $1\le g\le R$**. Repeating the first $g$
digits from such a block's start $i$ would give
$\|(b^g-1)b^i\pi\|\le b^{g-8U}\le b^{-6U}$, since $R\le U_*$.
This period exclusion is the only arithmetic property used below.

Both conclusions also hold with $F(X)$ replacing $G(X)$ using
[Darling, Proposition 3 and (8)](https://hexagonmath.org/pdf/2612.03143v1#page=6)
as in the [earlier period exclusion](20261227-pi-growing-rank.md#arithmetic-input-and-period-exclusion).
Choose $h$ dyadic of order $c_0F(X)/\log X$ with $c_0$ sufficiently
small. The bound $O(h^4(\log h)^3)$ leaves at least half the dyadic
bands in $I$ unmarked, and the exclusion there holds through $U$.
Again $R\le U_*$, and now $T\asymp F(X)$.

## One common direction for every lag

Partition each unmarked band into $\lfloor h/8\rfloor$ disjoint
blocks of $8U$ digits, discarding any remainder. Suppose a block
has no strict increase at lag $r$ and no strict decrease at lag $s$,
with $1\le r,s\le R$. On any $r+s$ consecutive positions in the block
take the permutation adding $r$ modulo $r+s$ relative to the first
position. An ordinary step forward by $r$ cannot increase the digit.
A wrapping step goes back by $s$ and cannot increase it either.

Thus each cycle has constant digit. The cycles are the residue classes
modulo $g=\gcd(r,s)$. Since $r+s\le2R<8U$, any two positions at
distance $g$ in the block belong together to some such subinterval.
This gives period $g$ on the whole block, a contradiction. Hence each
block has a common direction for all lags. At least
$J\lfloor h/8\rfloor/2$ of the blocks share a direction, proving
the first assertion.

## Both directions for almost every lag

We first show that, given many lags, a distant strict increase within
one residue class forces many strict increases at those lags. This
allows all lags with too few strict increases to be treated together.

### Sumset growth

Let $S$ contain zero and generate a finite abelian group $H$.
If $Z$ is nonempty and $Z+S\ne H$, then
$$
 |Z+S|\ge |Z|+|S|/2 .
$$
If $S=H$ the statement is vacuous. Otherwise minimize $f(Z)=|Z+S|-|Z|$ over such $Z$, and choose a smallest
minimizer $B$ containing zero by translation. Put $\kappa=f(B)$.
The set $Y=-(H\setminus(B+S))$ satisfies $Y+S\subseteq H\setminus(-B)$,
hence $f(Y)\le\kappa$ and $|Y|\ge|B|$. Thus $|H|\ge2|B|+\kappa$.
For $x\in B$ take $Z=B\cap(B+x)$ and $W=B\cup(B+x)$. The intersection
contains $x$, and inclusion-exclusion gives $f(Z)+f(W)\le2\kappa$.
Hence $f(W)\le\kappa$, ruling out $W+S=H$ since $|W|\le2|B|-1$.
It follows that $f(Z)=\kappa$ and $Z=B$ by minimality. Thus $B$ is a
proper subgroup. Since $S$ generates $H$, $B+S$ contains at least two
cosets of $B$. Therefore $\kappa\ge|B+S|/2\ge|S|/2$.

### A distant increase costs many increasing edges

Let $A$ be a nonempty finite set of positive lags, and put
$$
 a=|A|,\qquad M=\max A,\qquad g=\gcd A,\qquad
 D=\lceil4M/a\rceil,\qquad L=2DM .
$$
For each $s\in A$ mark the edge from $n$ to $n+s$ if $d_n<d_{n+s}$.
Suppose $i<j$ are in the same residue class modulo $g$,
$j-i\ge L$ and $d_i<d_j$. Then **at least $a/4$ marked edges**
have both endpoints in this class in $[i,j]$.

Suppose fewer do. Work modulo $M$, where the image $S$ of $A$ has
size $a$, contains zero and generates the subgroup $H$ of multiples
of $g$. Consider residues reached from $i$ by at most $k$ unmarked
forward steps from $A$, for $0\le k\le D$. These residues belong to
$i+H$. To pass to the next step from $k<D$, choose one actual reached
position per residue. Each is at most $i+kM$, so every proposed step
stays within $[i,j]$. Adding $S$ to the reached set gives possible
residues, of which fewer than $a/4$ can be lost to marked edges.
Apply sumset growth after translating by $-i$. Until the reached set
has size greater than $|H|-a/4$, each step either reaches that size
or adds at least $a/4$ residues. The sets are nested, so $D$ steps
suffice since $Da/4\ge M$.

Working backwards from $j$ with $-S$ and traversing unmarked edges
in reverse gives the same bound in the same coset. Exclude also the
residues of starts of marked edges of length $M$ in this class in
$[i,j]$. In total fewer than $3a/4$ residues are excluded from a
coset of size at least $a$. Choose a remaining residue. Its forward
representative is at most $i+DM\le j-DM$, and its backward
representative is at least $j-DM$. They can be joined by unmarked
forward steps of length $M$. The resulting path from $i$ to $j$
never increases the digit, a contradiction.

### Counting the exceptional lags

Fix $Q\le R$, put $\tau=T/(800b)$ and take $A$ to be the lags
through $Q$ with fewer than $\tau$ comparisons in at least one
direction in $I$. One common direction has at least
$J\lfloor h/8\rfloor/2>\tau$ witnesses at every lag. Thus all
failures concern the other direction. Reflecting the digits by
$d\mapsto b-1-d$ preserves the period exclusion, so assume that
the failures are strict increases. Fewer than $a\tau$ marked
edges have both endpoints in $I$ if $a=|A|>0$.

If $a<20Q^2/U_*$ then $a\ll Qh/\sqrt X=o(Q/T)$, as desired.
Otherwise the parameters from the preceding argument satisfy
$$
 L=2DM\le10M^2/a\le10Q^2/a\le U_*/2 .
$$
We claim $g>T/(200b)$. Suppose to the contrary $g\le T/(200b)$.

In each residue class modulo $g$ in $I$, find the earliest right
endpoint $j$ of a strict increase from some $i$ in the same class at
distance at least $L$. Delete $j$ and repeat on the part strictly to
its right. Each deletion accounts for at least $a/4$ marked edges by
the preceding argument. These charges are disjoint within each class
by construction, and across classes because $g$ divides every lag.
Thus the number $e$ of deletions is at most $4\tau\le T/(200b)$.
There are at most $g+e$ remaining pieces across the classes, and in
each piece $d_j\le d_i$ whenever $j-i\ge L$.

For each piece and each threshold $1\le q<b$, take the first index
$i$ in the piece with $d_i<q$, if any, and remove the ordinary
integer interval $[i,i+L)$. On the piece the indicator of $d_n\ge q$
is one before $i$ and zero from $i+L$ onward. Including the $e$
singletons gives at most $(b-1)(g+e)+e\le T/100$ removed intervals
of length at most $L$. Each meets at most two bands since
$L<hU_*$. Some band therefore meets at most $h/50$ of them. At
least $P/2$ positions remain there in at most $1+h/50$ intervals.
For large $h$ one interval has length at least $8U$. It meets at
most one piece per class and crosses no threshold transition, so
has period $g\le R$. This contradicts the arithmetic exclusion.

Hence in this case every exception is a multiple of the same
$g>T/(200b)$, giving $a\le Q/g<200bQ/T$. Together the two cases
prove the second assertion.

## An irrational control attaining the exceptional order

The order $Q/G(X)$ for a fixed base is sharp for deductions from
the simultaneous unmarked-band inequalities. We give one decimal with
only the pairs 11, 12 and 21. It passes every multiplier test on every
band of the [common-multiplier construction](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier)
in base ten for all sufficiently large $X\le N$. Along polynomial
lag ranges it attains the stated order of exceptions on infinitely
many scales. Sharpness for $\pi$ remains open.

Partition all sufficiently large dyadic exponents $j$ into groups
$A\le j<4A$ with $A$ running through consecutive powers of four.
Each group occupies the digit positions $[2^A,2^{4A})$. Divide its
band $[P,2P)$, $P=2^j$, into $h'_j$ consecutive tiles of length
$V_j=P/h'_j$, where $h'_j$ is the smallest power of two at least
$C\sqrt j/\log j$. Choose $C$ sufficiently large. On the bands used
at $N,X$, we have $j\ge (\log_2 X)/2$, hence $h'_j\ge4h$ and
$V_j\le U/4$ for large $X$. Also $V_{j+1}\le2V_j$.

Within each group put $g=2\sum_{A\le j<4A}h'_j\asymp A^{3/2}/\log A$.
Assign the tiles bijectively to the even residues modulo $g$.
Each tile will have a marker $n_a$ in its middle half in its assigned
residue $a$. Give odd positions digit 1. In even residue $a$ use
digit 2 up to and including $n_a$, then digit 1 for the rest of the
group. Start the next group with its own rule. Use 1 for the finite
initial prefix. This defines a decimal $x\in(0,1)$ with recurrent 2
and unbounded runs of 1 after the last marker in each group. It is
irrational and has exactly the three stated pairs.

Choose the markers from left to right. Each marker governs its residue
throughout its group. Yet at a tile $[t,t+V)$ all digits before $t$
are fixed. Indeed every unchosen marker lies at or after $t$, so the
earlier occurrences of its residue within its group already have digit 2.
Once the current marker is chosen, the digits through the end of its
tile are fixed for the same reason.
For each power of two $W$ with $V\le W\le t/4$, forbid a marker
choice if the digits through this tile admit any completion with digits
1 and 2 such that
$$
 \left|\{10^{t-W}x\}-p/q\right|\le 10^{-3W}
 \quad\text{for some }p\in\mathbb Z,\quad 1\le q\le10^{W/20}.
$$
For this $W$ at most one rational value can qualify. All completions
share the first $W$ digits at start $t-W$, and the spacing of distinct
rationals in the test is at least $10^{-W/10}$. Two distinct marker
choices force different digits somewhere within the first
$W+V\le2W$ positions at that start. Even with arbitrary completions
in 1 and 2 the values differ by at least $(8/9)10^{-2W}$, by summing
the geometric tail after their first difference. Thus at most one
choice is forbidden per $W$. The $O(\log t)$ tests exclude fewer than
the $\gg V/g$ candidates for all large groups. Take the first allowed
marker. One may also allow the whole closed interval between all-1
and all-2 tails after the tile in this test, so it only requires finite
rational comparisons.

For any tested start $i\in[P,2P)$ with $U=P/h$, choose the first tile
start $t\ge i+U$. Since $h\ge8$ and tiles in this band and the next
have length at most $U/2$, we have $t\le i+2U$. For the tile at $t$
we have $V\le U\le t/4$, and $U$ is dyadic. Write $d=t-U-i\in[0,U]$.
If $\|c10^i x\|\le10^{-6U}$ for some $1\le c\le10^{U/20}$, then
$\|c10^{t-U} x\|\le10^d10^{-6U}\le10^{-5U}$, contradicting the
marker test at $W=U$ with denominator $c$. This includes every
multiplier $c\le10^K$ in the arithmetic input.

Finally take $N=2^{4A}$ and $R=\lfloor N^\beta\rfloor$ for any fixed
$0<\beta<1$. The whole comparison interval $I$ lies in one group.
There is no strict increase at any positive multiple of $g$ there.
Thus at least $\lfloor Q/g\rfloor$ lags through $Q\le R$ fail, with
$g\asymp_\beta G(N/R)$. This gives the claimed order whenever
$Q/G(N/R)$ tends to infinity on this subsequence.

## Finite calibration

**Label** — `experiment`. Run the following from the repository root
with Python 3.10+ and NumPy.

```text
python workflows/experiments/pi_orientation_audit.py
python workflows/experiments/pi_oriented_paths.py
```

For $N=t^4$, take $R=t^2$ and $I=[t^3,t^4)$. Minimize each count
separately over all $1\le r\le R$ with both endpoints in $I$. The
control concatenates 11 and 12 according to the parity of the stored
digits and has at most three pairs.

| $N$ | $R$ | π minimum rises | π minimum falls | Control minimum rises | Control minimum falls |
|---:|---:|---:|---:|---:|---:|
| 10,000 | 100 | 3,963 | 3,948 | 1,084 | 1,086 |
| 160,000 | 400 | 67,960 | 67,905 | 18,774 | 18,772 |
| 1,048,576 | 1,024 | 455,877 | 455,811 | 126,416 | 126,426 |
| 4,477,456 | 2,116 | 1,968,467 | 1,968,653 | 545,920 | 545,923 |

The cyclic implication was checked exhaustively in 630 applicable
cases on binary words of length 13 and ternary words of length 9.
The path check uses unit-capacity flow on the directed graph of
allowed jumps for all 4,095 nonempty subsets of $[1,12]$. At each
of $L,L+g,L+gM$ it finds at least $\lceil a/4\rceil$ edge-disjoint
paths from zero, a total of 12,285 checks. These finite computations
do not establish the asymptotic statements. Even both comparison
directions leave the actual digits unspecified.
