# The sharp universal signed comparison for an adjacent pair

**Label** — `proof sketch`. Write $x_i=\{10^i x\}$. For irrational
$x$ put
$$
 P(x)=\lim_{N\to\infty}
 \sup_{\substack{i\ge N,\ j\ge i+N\\|x_i-x_{i+1}|>1/12}}
 \frac12\left(1-\frac{|x_i+x_{i+1}-2x_j|}{|x_i-x_{i+1}|}\right).
$$
This is the relative depth of the third point in the adjacent interval,
negative outside it. Then
$$
 \inf_{x\text{ irrational}}P(x)=101/4591,\qquad
 \inf_{x\text{ irrational with exactly two recurrent digits}}P(x)=10/109.
$$
In particular for $x=\pi$ the ordinary signed comparison
$$
 |x_i+x_{i+1}-2x_j|<(4389/4591+\epsilon)|x_i-x_{i+1}|
$$
holds for arbitrarily late and separated starts with the displayed
width restriction, for every $\epsilon>0$. If $P(\pi)<10/109$,
three digits already recur. In the other direction $P(\pi)>10/99$
would force four recurrent pairs by the [ordered comparison](20261227-tail-midpoint.md), and
$P(\pi)>1/9$ would force three recurrent digits. Neither of the
latter estimates is proved here.

There is also a directional threshold. With just three recurrent
pairs and the higher digit isolated, **every sufficiently late upward
edge** has depth at most $1/90$ against every later tail. Normalize
the two digits to 0 and 1 and strip any common prefix of the endpoints.
An interior test point shares that prefix. The remaining endpoints
are $v/10,v$ with $1/10\le v\le10/99$. The interior point is either
at most $1/99$ or at least $1/10$, giving the bound by division by
$.9v$. Reflection handles a lower isolated digit. Thus depth above
$1/90$ arbitrarily late in both directions would force four pairs.
The universal result supplies at least one direction without specifying
which one.

## Conventions

Let $K$ be the compact set of real limit values of the tails, keeping
0 and 1 separate. An edge $u\to v$ is a limit of consecutive tails.
It has a digit $a\in\{0,\ldots,9\}$ with $v=10u-a$. One can
equivalently take a two-sided limiting digit string, retaining also
its past and future, by a diagonal subsequence. A third value in $K$
can be approximated independently at arbitrarily late starts. Thus
an edge of width strictly above $1/12$ and any value in $K$ give
a lower bound on $P$. For upper bounds every witnessing sequence has
a limiting edge of width at least $1/12$ and a third value in $K$.
Reflection $x\mapsto-x$ preserves $P$.

Partitions into finitely many compact pieces at positive distances
give recurrent label graphs. Indeed, take small disjoint neighborhoods
of the pieces. Eventually every tail lies in them, and every finite
label pattern occurring arbitrarily late is realized in a limit.
Thus these patterns give a strongly connected graph under overlap,
since after a cutoff only recurrent patterns remain. We use this
also to pass from restrictions on limit edges to eventual digit codes.

A non-eventually-periodic sequence on two symbols has a common
infinite future following either symbol in the limiting language.
Otherwise some fixed finite future length determines the preceding
symbol by compactness, making the recurrent word graph a cycle.

## The two-digit bound

Normalize the two digits increasingly to 0 and 1, reflecting first
so 00 recurs. Depth is unchanged and actual edge widths are at least
the normalized widths. Write $m=\min K$, $M=\max K$ after this
normalization. There is an edge $(1+m)/10\to m$. For $m>0$ the
predecessor cannot have digit 0, and for $m=0$ take the beginnings
of long zero runs. Likewise $M/10\in K$. Since $m\le M/100\le1/900$
and $M\ge1/10$, this gives width at least $.099$ and depth
$$
 \frac{M-10m}{1-9m}.
$$
If 11 recurs, $M\ge.11$, and if 000 recurs, $m\le1/9000$.
Either gives depth at least $10/109$. Otherwise the numbers of zeros
between ones are eventually 1 or 2. A common future of both gaps,
starting at the next 1 with tail value $R$, gives
$m\le R/100$ and $M\ge.1+R/100$. Also $M\le10/99$. Thus the depth
is at least $(.1-9m)/(1-9m)\ge10/109$.

For equality take alternating 01 with one extra zero inserted after
the $k^2$-th copy of 01 for $k\ge2$. Each limit sees at most one
double zero. Here $M=10/99$, $m=M/100$. Apart from $m$, the tails lie
in $H=[(1+m)/10,M]$ or $H/10$. The edge arriving at $m$ gives at
most the computed depth. The edge from $m$ is too short. All other
edges join $H$ and $H/10$, each of diameter below $.001$, with $m$
outside the edge. This proves sharpness.

## The largest crossing

Suppose $P<1/45$ and put $t=1/45$. No limit edge wider than $1/12$
contains a point of $K$ at depth at least $t$. Choose a widest edge
$u\to v$ of width $G$, reflecting to make $u<v$. A recurrent digit
change gives $G\ge1/11$, by subtracting consecutive edge equations.
The low and high pieces
$$
 L=K\cap[0,u+tG],\qquad H=K\cap[v-tG,1]
$$
cover $K$ and are at distance at least $(1-2t)G>1/12$. Both crossing
directions occur. The low endpoints of all crossings have diameter
less than $tG$, and likewise the high endpoints. Indeed the crossing
from the more extreme endpoint contains the other endpoint, at
distance at least $(1-2t)G$ from the opposite end.

All upward crossings have one digit $a$ and downward ones one digit
$b$, since changing between two edges of the same direction changes
the digit by less than $11tG<1$. Put $k=b-a$. Comparison of
$u\to v$ with a reverse crossing gives
$$
 |k-11G|<11tG,\qquad u=(a+G)/9,\quad v=(a+10G)/9.             \tag{1}
$$
There is a crossing followed by a stay on the arrival side. Otherwise
the eventual code alternates. Compare that stay with an exit from
the same side. Their sources differ by less than $tG$, their targets
by at least $(1-2t)G>10tG$, so their digits differ. The target
distance is at most $(2+t)G$, by going through the stay source and
the exit source. Hence $1<(2+11t)G$ and (1) gives $5\le k\le9$.

If the stay is low, its target is below $v$. The digit must be
$a+1$, so $v>1-10tG$. This forces $b=9$. Indeed $b\le8$ would give
$1+k<12G$, impossible by (1) for $k\le8$. If the stay is high,
comparison with a downward crossing similarly gives a digit $b-1$
and a downward landing below $10tG$. Thus $u<11tG$, so
$a<(99t-1)G$ and $a=0$ by (1) when $k\le8$, also clear for $k=9$.

## The case $k=9$

Here $a=0,b=9$. We have $.800<G<.820$. The lower bound follows
from (1). For the upper bound either $v\le.9$, or its next digit
is 9 and it crosses down, since (1) gives $v<.931$. In the latter
case $|11G-9|<tG$ by comparing its landing with $u$.

Every low endpoint of a crossing is below $.110$, by comparison
with $u=G/9$. Every high endpoint is above $.890$, by comparison
with a downward source $w\ge1-G/9$. A low stay after arrival starts
at $r\ge.1$ with digit 1, and its target $s=10r-1$ is below $.1$.
It must then exit. Otherwise $10s<.130$ gives $s<.013$.
Here $L\subset[0,.130]$ and $H\subset[.870,1]$ from the original
cut, a bound valid also after reflection. The edge $r\to s$ has
width above $.087$ and contains $u$ at depth greater than $t$,
impossible. The same proof applies to high stays with $1-w$ as
low crossing source after reflection. In either orientation that
source lies between $.087$ and $.092$ because its image is above
$.890$ and its crossing width is at most $G$.

Both kinds of stay cannot occur. A high stay would have an entering
low source at most $.09$. A low stay ends at an exiting source
$s\ge.087$, so begins at $r\ge.1087$. These low crossing endpoints
would differ by more than $tG$.

Reflect to have only low stays. The digit sequence is eventually a
concatenation of 09 and 091. Let $m,M$ be the extreme values at the
beginnings of these blocks. The least value is at least $1/11$ by
comparison with repeated 09. A common future of both blocks with
value $R$ gives $m\le.09+.01R$, $M\ge.091+.001R$. The edge
$m\to10m$ contains the low landing $100M-9$, at depth at least
$1/45$, since
$$
 100M-9\ge.1+.1R\ge1.2(.09+.01R)\ge1.2m.
$$
Indeed the landing is below $.110$ and $10m$ exceeds $.890$.
This contradicts the hypothesis.

## The second large interval

For $k\le8$ reflect if needed to have low stays and no high stays.
We now have $a=9-k,b=9$. Redefine $u\to v$ to be a widest **upward**
crossing, of width $g$. Every upward crossing of width $g'$ is
followed immediately by a downward crossing with width $k-10g'$.
Its landing differs from its original source by $11g'-k$, so
$$
 |11g'-k|<tG,\qquad G\le k/(11-10t),\qquad
 u=(9-k+g)/9,\quad v=(9-k+10g)/9.
$$
For the bound on $G$, every downward crossing also has such a
preceding upward crossing.

Choose a low arrival $r$ followed by a stay to $s$. Its digit is
$a+1$. With $h=r-u$ we have
$$
 0<h<tG,\qquad s=v-1+10h,\qquad r-s=1-g-9h.
$$
In particular $u-s=1-g-10h>.10$ for $5\le k\le8$ by
$g<(k+tG)/11$ and the bound on $G$. Applying the depth restriction to $u$ on the edge $r\to s$
gives $h<t(1-g-9h)$ or $h<(1-g)/54$. Consequently
$$
 0\le s<(10g-k)/9+10(1-g)/54.
$$
Substituting $g<(k+tG)/11$ excludes $k=7,8$, gives $s<.026$ for
$k=6$ and $s<.053$ for $k=5$.

The interval $[s,r]$ splits $L$ into an outer piece
$O\subset[0,s+tG]$ and a middle piece $C\subset[r-tG,u+tG]$.
Here the upper endpoint of $C$ follows by comparison with the
original widest crossing if upward, or with a low landing if downward.
In the latter case that landing is $(9-10G)/9$, at most $u$
because $k-10g\le G$ and $g\le G$.
All of $O$ has digit 0. If $10s$ belongs to $O$ then
$s\le tG/9$, making $O$ forward invariant, contrary to strong
connectivity. Thus $10s\ge r-tG$. This rules out $k=6$ since
$r\ge.4$.

We have $k=5$, $G<.464$, $O\subset[0,.064]$,
$C\subset[.489,.507]$, and $H\subset[.93,1]$. Each point in $C$
has digit 4 and goes to $H$, or digit 5 and goes to $O$. Points
of $H$ have digit 9 and go to $C$. After a move from $C$ to $O$
the next point must belong to $C$. Indeed if $r'\to s'\to10s'$
has $r'\in C$ and $s',10s'\in O$, then $s'\le.0064$, whereas
$s> .048$ from $10s\ge r-tG$. The edge $r'\to s'$ contains $s$
at forbidden depth. Strong connectivity now excludes all successive
visits to $O$. Thus the eventual code consists of blocks 49 and 50.

## The sharp constant

Let $m,M$ be the smallest and largest block-start values and
$W=M-m$. The common future of 49 and 50 gives $W\ge.01$. The two
edges from $m,M$ give
$$
 P\ge\frac{W}{\min(9m-4,5-9M)}.                           \tag{2}
$$
Indeed use the other extreme as third point. If both blocks can
repeat recurrently then $m\le.494951$, $M\ge.505049$, which is
more than enough in (2). Otherwise reflect so 49 repeats and 50
cannot repeat. Some block must repeat since the code is aperiodic.
The largest possible continuation after 49,49 is alternating 50,49,
so $m\le.4949504950\ldots=4999/10100$. Hence
$9m-4\le4591/10100$, proving the lower bound.

To attain it, start with alternating 49,50 and insert an extra 49
after the first block of the $k^2$-th copy, $k\ge2$. Each limit
has at most one double 49. Now $m=4999/10100$, $M=.5049504950\ldots$
and $W=.01$. The high endpoints have form $.9+.1r$ and the low ones
$.1r$, $m\le r\le M$, so each outside piece has diameter $.001$.
Edges leaving a block start give at most the right side of (2).
For edges entering a block start $r$ from below, $r$ starts with 49
and differs from $m$ by at most $.0001$. For those entering from
above, $r\ge.49504950\ldots=50/101$, since 49,49 must be followed
by alternating 50,49. Thus the possible depth from another block
start is at most $(M-r)/(.9(1-r))\le10/459$. Points in the same
outside piece contribute still less. This proves equality.


## Exactly three recurrent digits

Here the sharp lower bound is $1/45$, since the only case surviving
below it requires both blocks 49 and 50 and hence four digits.
For equality concatenate blocks 09, inserting an extra 1 after the
$k^2$-th block for $k\ge2$. Each limit sees at most one insertion.
At block starts $u\in[1/11,.0911]$, with the edge $u\to10u$.
The only other low value is $r=(1+1/11)/10=6/55$. The possible
depth on an upward crossing is at most $(r-1/11)/(9/11)=1/45$,
since the high values lie in an interval of length below $.002$.
On a downward crossing landing at a block start $u$, the depth
from another low value is at most $(r-u)/(.9(1-u))\le1/45$.
For a landing at $r$ the only interior values are high. Their
spread gives a smaller bound in either case. The edge from $r$
itself is too short.

## Actual π in every relative interval

**Label** — `proof sketch`, using Darling as in the
[shifted-block separation](20261227-shifted-blocks.md#separation).
For every $\eta,\epsilon>0$ there is $c>0$ such that for every
sufficiently large $N$ one can take both starts in $[N,(1+\eta)N]$,
with $j-i\ge cN$, $|x_i-x_{i+1}|>2/25$ and depth greater than
$101/4591-\epsilon$. If $\pi$ has only two recurrent digits the
same holds with $10/109$.

Suppose otherwise. For each increasing integer $l$, take an
arbitrarily large counterexample with
$c=\eta 3^{-10^l-3}$. No word of period at most $10^l$ occupies
any interval of $cN$ positions in the window, for sufficiently
large $N$ depending on $l$. A period $p$ would make
$\|(10^p-1)10^s\pi\|\le10^{-cN+p+2}$ for some start $s$ there,
contrary to the cited separation at fixed $p,c,\eta$.

Label each position by its length-$l$ word, allowing digits past
the window. Repeatedly split the start interval into thirds. If
either outer third misses a label, keep that third. Each such step
reduces the number of labels. Within $10^l$ steps we therefore have
an interval with all its labels present in both outer thirds.
Even allowing integer rounding, these thirds are separated by at
least $cN$ and the interval has length above $cN$.

Along a diagonal subsequence the sets of words at every fixed length
$k$ in these final intervals stabilize to sets $F_k$. They are
consistent under taking prefixes and suffixes. The graph on $F_k$
with transitions $F_{k+1}$ is strongly connected. Every word can
be visited in the first third before any other in the last, and
any terminal word crossing the interval boundary is also available
in its interior. The graph cannot be a directed cycle, by the
period bound. These statements use $l>k$.

Realize the sets as the recurrent language of an irrational decimal.
At stage $k$ walk the corresponding graph to visit every vertex, then
append an allowed next digit to start the next stage at a vertex
of $F_{k+1}$. Every later walk preserves the shorter languages,
and every allowed word recurs. Eventual periodicity would give a
cycle at a sufficiently long word length. In the two-digit case
only the two given digits occur.

Apply the appropriate sharp bound to this decimal with error
$\epsilon/2$. Choose a fixed precision $k$ large enough that
changing all three tails by at most $10^{1-k}$ loses less than
$\epsilon/2$ in depth at width above $1/12$, keeping width above
$2/25$. Take a sufficiently late witness so its two length-$k$
words belong to $F_k$. For $l$ large along the subsequence,
place those words in the first and last thirds respectively.
They give the desired actual comparison, a contradiction.
