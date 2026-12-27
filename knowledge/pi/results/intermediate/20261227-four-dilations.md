# Four-shift hits for dilations and arithmetic progressions

**Label** — `proof sketch`, using the band inequalities from
[Anderson's input](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier)
and the integer tests in the [four-shift argument](20261227-four-shifts.md#restricting-the-recurrent-words)
and the [comparison with 13](20261213-ridout-word-frequency.md#a-sharp-fixed-comparison-for-four-pairs-π-and-13π).

Let $Tz=10z\bmod1$, $N$ be an integer and $X_0\le X\le N$,
with $X_0$ sufficiently large. Write
$$
 I=[\lceil N/\sqrt X\rceil,N),\qquad
 G=\frac{(\log X)^{3/2}}{\log\log X},\qquad
 \alpha=\log_{10}\frac{1+\sqrt5}2 .
$$
Say that $x$ passes if some **one open six-digit cell** disjoint
from the four-shift set $V_4$ receives at least $cG^4$ sums
$\sum_{i=1}^4 T^{n_i}x$ modulo one with increasing starts in $I$
spaced at least $N/X$ apart, and at least $cG$ successful tuples
in that cell can be selected with this spacing across tuples too.
The cell may depend on $x,N,X$.

There is an absolute $c>0$ for which the following hold simultaneously.

1. For every integer $1\le d\le10^{N/X}$ **at least one of
   $d\pi,13d\pi$ passes**. In particular this strengthens the
   qualitative comparison at $d=1$ to many separated hits on every
   large scale.
2. For every $\beta\in\mathbb R$ and positive integers $D,M$ with
   $DM\le10^{N/X}$,
   $$
     \#\{0\le j<M:\ \beta+jD\pi\text{ fails}\}
                       \ll M^\alpha.                       \tag{1}
   $$
   In particular the exceptional multipliers have this bound
   inside **every** arithmetic progression of $M$ integers of
   positive step $D$ in this range, regardless of its starting
   point. The exponent is sharp under the band inequalities.

For example, set $X=N^\epsilon$ with $0<\epsilon<1$ fixed.
The multiplier ranges reach $10^{N^{1-\epsilon}}$ and the starts
have spacing at least $N^{1-\epsilon}$, with hit counts still
$\gg_\epsilon G(N)^4$ where $G(N)=(\log N)^{3/2}/\log\log N$.

The first assertion does not determine the successful branch,
and the second does not select multiplier one. No fourth pair is
deduced for $\pi$. The comparison multiplier 13 is sharp by the
[smaller-multiplier controls](20261213-ridout-word-frequency.md#a-sharp-fixed-comparison-for-four-pairs-π-and-13π),
which have three-pair tails on both branches. This last sharpness
statement concerns general irrational inputs.

## Many hits or few types of long blocks

Use the unmarked decimal bands of the common multiplier argument.
They have parameters $K\ge8N/X$, $K\to\infty$ uniformly as
$X\to\infty$, and a length parameter $U$ per band with
$U\ge20K$. Throughout that band
$$
     \|a10^n\pi\|>10^{-6U}
           \qquad(1\le a\le10^K,\ a\in\mathbb Z).          \tag{2}
$$
The divergence of $K$ follows from the lower bound on $P_*$ and
$\log U_h=O(\sqrt{\log X})$ there.

Put $P=10^6$ and $R=1000P$. Group $R$ consecutive basic intervals
of $24U$ starts into one block, discarding a remainder at each band
end. The number of basic intervals per unmarked band tends to infinity
uniformly. Keep alternate blocks in order, giving $H\asymp G$ blocks
separated by at least $N/X$. The same blocks serve throughout.

For any irrational $x$, let $W$ be the six-digit words occurring at
starts in at least $H/(8P)$ different blocks. At least $7H/8$ blocks
have **all** their starts in $W$, by discarding blocks containing
any other word. Use the predicate $C$ of the four-shift argument.
If $a,b,c',d\in W$ violate $C(a+b+c'+d)$, select four different
blocks supporting these words, allowing repeated words. There are
$\gg H^4$ different unordered sets of four blocks available. Take
one tuple per set. Every actual sum lies in an unmarked open cell,
since it is irrational. Pigeonhole one cell, then greedily choose
sets of blocks with no common block. Each choice costs $O(H^3)$
sets, giving the required $\gg H$ tuples with joint spacing.
This fixes an absolute passing constant $c$.

Thus if $x$ fails, the four-word condition holds throughout $W$.
Join its words by overlap in five digits. Within each of the retained
blocks the walk splits into at most $P$ consecutive pieces within
strongly connected components. Each piece, read by the leading
digit of each word, has one of the following forms.

* A segment of period at most $P$, including singleton pieces.
* Two digits with one isolated.
* Digits 4 and 5, with at most one double per six consecutive
  digits.

Indeed a component without internal branching is a cycle or a
singleton. In a branching component the two-digit prefixes form
a strongly connected digit graph. With at most three edges the graph
has only two digits and one loop, since a deterministic digit
graph precludes branching of the six-digit words. With at least
four edges apply the finite elimination in the four-shift argument
to this component alone. Its internal branching, connectivity and
four-word condition are exactly what that elimination requires.
The twelve surviving words give the last form. This step does not
use recurrence of an individual word on the whole orbit.

## The comparison on every scale

Suppose both $d\pi$ and $13d\pi$ fail. There is a common retained
block. Split at the component boundaries for both streams into
at most $2P$ simultaneous pieces. If either stream is periodic
on such a piece, keep it. Otherwise each uses at most two digits.

When the first stream has an isolated digit, apply the
4,050 carry graphs in the comparison with 13. An input digit $u$,
output digit $v$, and adjacent carries $L,C\in\{0,\ldots,12\}$
obey $13u+C=10L+v$. There are at most 26 vertices per graph, with
no internal branching in any strongly connected component.
Thus the piece splits into at most 26 periodic input segments of
period at most 26. Alphabets of size one can be treated as periodic.

For the other possible first stream, all input digits are 4 and 5.
Discard up to its last two positions temporarily. The current and next
carries lie in $\{5,6,7\}$, by taking the integer part of 13 times
a decimal starting in 4 or 5. At input 4 the current carry is 5
and the output lies in $\{7,8,9\}$. At input 5 the current carry is
7 and the output lies in $\{0,1,2\}$. If both inputs occur, the
two-letter output condition fixes the output given the input.
This determines the next carry and therefore the next input within
the trimmed piece. Such a two-state path is periodic after at most
two initial positions. Including the two discarded positions as
singletons, the bound of 26 pieces still suffices.

There are at most $52P$ resulting segments. One has at least $8U$
starts, with period $p\le P$ in one of the streams. At the first
start $n$ such a segment gives
$$
 \|(10^p-1)d'10^n\pi\|\le10^{p-8U},\qquad d'\in\{d,13d\},
$$
contradicting (2), since $K\ge8N/X$, $K\to\infty$ and $U\ge20K$.

## Sampling every arithmetic progression

Let $L=\max(1,\lceil\log_{10} M\rceil)\le K$. In each basic
interval choose a start $n$ among its first $8U$ starts with
$$
      \|aD10^n\pi\|\ge1/(11M)\qquad(1\le a\le M).            \tag{3}
$$
Otherwise the [rotation run estimate](20261227-rotation-spacing.md#one-common-start)
would give $\|aD10^i\pi\|<10^{1-8U}/11$ at the first start $i$
for some $1\le a\le M$, contradicting (2) since $DM\le10^{N/X}$.

At each chosen start, the $M$ shifted points from (1) are pairwise
separated by $1/(11M)$. Thus each length-$L$ decimal cell contains
at most twelve. Let $\varphi=(1+\sqrt5)/2$. The set of length-$L$
words wholly within any one of the three types above, allowing
every choice of digits, has cardinality $O(\varphi^L)$. The
periodic type costs at most $\sum_{p\le P}10^p$, an absolute
constant. The second uses a binary word avoiding 11. The third is
determined by the first digit and the binary sequence of equalities
between neighboring digits, again avoiding 11. The elementary
Fibonacci bound suffices, absorbing lengths below six in the constant.

Discard at most one rational member of (1). For each remaining
failure at least $7H/8$ blocks split as proved above. In each
such block at most $P$ of the $R$ samples can have their length-$L$
word cross a piece boundary, since these words lie in separate
basic intervals. Each failure therefore contributes at least
$(7H/8)(R-P)$ sample incidences of the three types. But at each
of the $HR$ samples there are only $O(\varphi^L)$ such incidences
by (3). Double counting proves (1).

## Sharpness under the input

Take the [sparse decimal with distinct differences](20261227-distinct-differences.md),
which satisfies (2) and the repeated-coefficient separation estimates
in that note. Its markers have gaps tending to infinity. For
$M=10^L$ and $0<m<M$ whose padded $L$-digit spelling uses 0 and
1 without 11, the multiple eventually consists of separated
copies of that spelling with zeros between them. Consequently
every sufficiently late four-term sum lies in $V_4$. There are
$\gg\varphi^L$ such multipliers.

For each $L$ take $X=\sqrt N$ with $\sqrt N\ge L$ and $N^{3/4}$
beyond the finitely many cutoffs. The progression $D=1,\beta=0$ then
gives $\gg M^\alpha$ failures for this same control. This shows
the limit of the arithmetic input used here, without asserting a
lower bound on the exceptions for $\pi$.
