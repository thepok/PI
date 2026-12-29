# Two separated switches of one odd length force large exact steps

**Label** — proof sketch. Use the three labels $A=00$, $B=01$,
$C=10$ of [ordered pairs](20261229-ordered-pairs.md) on any window
$[D,N)$ containing only these three adjacent pairs in the digits of $\pi$ in a fixed integer base (zero-based,
after relabeling). Call a $1$ a marker and an odd gap between successive
markers a switch. Assume all switches in this window have a common
length $g$, allowed to depend on the window. There is **no restriction
on even lengths**.

Fix $C_*>0$. For a sufficiently large constant $B=B(C_*)$, let
$a,a+R$ be switch starts with their endpoints and one digit of margin
inside the window. Suppose
$$
      a\le C_*R,\qquad R\ge100D,\qquad N\ge BR^2 .
$$
For all sufficiently large $R$, both $BAC$ and $CAB$ occur exactly
in the window at steps at least $\lfloor R/100\rfloor\ge D$, with
the same two outer markers and the same middle start. Here $D\ge1$
is an integer.

For example, take $D=\lceil N^\theta\rceil$ with $0<\theta<1/2$.
In the three-pair case, still assuming a common length for every
odd gap in $[D,N)$, two switches starting in
$$
              [N^{\theta+\epsilon},N^{1/2-\epsilon}]
$$
and separated by at least a fixed positive fraction of the later
start give **all six orders** at steps at least $D$, by ordered pairs.
Equivalently if the middle conclusion fails, the relative spread
of all switches in that range tends to zero. A tail with a single
recurring odd gap length and no other late odd lengths, and with a
switch in every $[X,cX]$ for fixed $c>1$, even allows $D$ of order
$N^{1/2}$. Take switch starts near scales $100D$ and $200cD$ and
choose the constant in $D$ sufficiently small. These conclusions
use the larger window beyond the two switches. They do not assert
that the witnesses are between their endpoints.

The only arithmetic input to the middle-order argument is
[two-shift separation](20261227-shifted-blocks.md#separation).
In particular no constant digit run at a start $O(L)$ has length
$L$ for arbitrarily large $L$. The new step compared with
[middle windows](20261229-middle-windows.md) is to use the binary
choices of **two** switches to merge growing vacant intervals.

## Two switches bound every nearby later gap

Keep the window fixed and put $d=\lfloor R/100\rfloor$.
Suppose no common witness exists. For markers $p<q$ with one digit
of margin and odd $q-p\ge2d+1$, the pair at $(p+q-1)/2$ cannot be
$A$, since then the steps are $(q-p\pm1)/2$. In particular $g\le2d$
by applying this to the given switch. For any switch start $p$ and
any vacant digits $y+1,\ldots,y+s-1$ sufficiently far to its right,
reflect $p,p+g$ about each vacant adjacent pair. The following
offsets from $w=2y-p$ must be vacant.
$$
          3,5,\ldots,2s-3,\qquad 3-g,5-g,\ldots,2s-3-g .       \tag{1}
$$
This uses only the margins and distance requirement above. In
particular when $s\ge g+3$ we obtain vacant digits
$y'+1,\ldots,y'+s'-1$ with
$$
                    y'=2y-p+1,\qquad s'=2s-g-2.               \tag{2}
$$

Suppose there is a second switch at $a+L$, $L\ge R$, and
$N\ge(C_*+50)L^2$. Then **every** marker gap starting in
$$
                         [a+1.5L,a+11L]                       \tag{3}
$$
has length at most $g+2$. Indeed these gaps have length below
$L/10$ by the arithmetic input, which also supplies nearby markers
on either side. If one has length $s\ge g+3$, iterate (2) taking
$p=a$ or $a+L$ independently at every step. After $j$ steps the
$2^j$ nominal starts form a progression of spacing $L$ (a singleton
for $j=0$), since the choices subtract the multiples $0,\ldots,2^j-1$
of $L$ by binary expansion. The length parameter becomes
$$
                    s_j=g+2+2^j(s-g-2).
$$
Through $k=\lceil\log_2 L\rceil$ steps these starts are at least
$a+L+2^j L/2$ and at most $a+12\cdot2^jL$, while $s_j\le2^j L/10$.
Consequently all the tests in (1) lie inside the window with the
required separation and margins, using $g\le2d\le L/50$.
At step $k$ every vacant run has at least $L$ digits. They merge
into a vacant interval of length at least $L^2$ starting below
$(C_*+30)L^2$, contradicting separation. This proves (3).

The bound concerns gap starts. Before using it at an image, take
a marker in $[a+1.5L,a+1.6L]$ by two-shift separation. From that
marker onward every subsequent gap starting within (3) obeys the
bound. The first images used below lie near $a+2L$ or farther right.

## Reflection on centers

Represent a gap $s$ beginning at $y$ by the center $y+(s-1)/2$
of its $A$ starts. Call a gap $g$ a site of type I. We first show
$g=3$ or $5$. If $g\ge5$, use $s=g$ in (1) with marker gaps bounded
as in (3) around the image. Offsets $2,\ldots,g-2$ are vacant.
The surrounding markers have offsets $k,k+t$ with
$-2\le k\le1$ and $g-1\le k+t\le g+2$, since $t\le g+1$
(the next odd length is excluded). The second list rules out
even $k$, and the first rules out odd $k+t$. Thus $t=g$ and
$k=\pm1$. In center coordinates, two type I sites $x<y$ yield
a type I site at $2y-x\pm1$.

Start with the two given centers $x_0,x_1$. Generate
$x_{j+1}=2x_j-x_{j-1}+e_j$ for $j=1,2,3$ and
$x'_4=2x_2-x_0+e'$ with all errors $\pm1$. All image neighborhoods
lie well inside (3) for $L=R$ and all input distances are
$R+O(1)$ or $2R+O(1)$. Then
$x_4-x'_4=e_1+2e_2+e_3-e'$ is odd and of magnitude at most five.
Two type I starts are at least $g$ apart, proving the claim.

For $g=3$ call a gap of four a site of type II. For $g=5$ do
not use any type II sites. Write $V$ for all the sites in use.
For a type I center $x$ and a later center $y\in V$, the rule is
$$
 \begin{array}{c|c}
  \text{type of }y &\text{possible output centers}\\ \hline
  \mathrm I & 2y-x\pm1\ (\mathrm I)
                   \ \text{or}\ 2y-x\pm3/2\ (\mathrm{II})\\
  \mathrm{II}& 2y-x\ (\mathrm I).
 \end{array}                                                    \tag{4}
$$
At least one listed outcome holds when $y-x\ge R/2$ and the
image with $R/4$ places of margin lies in the bounded-gap region.
All uses have index $O(R)$ with a fixed constant, so by separation
the surrounding markers also lie in that region for large $R$.
Indeed for $g=s=3$ offsets $0,3$ in (1) are vacant. Exactly one
of offsets $1,2$ is a marker since the maximum gap is four.
Use the gap after the first or before the second respectively.
For $g=3,s=4$ the vacant offsets $0,2,3,5$ force markers at
$1,4$, giving the exact second row. Any two centers in $V$ have
spacing at least three, and (4) gives an increasing injection on
any set of targets for fixed $x$, since the nominal separation is
at least six.

The bounded-gap region extends from $a+1.5R$ to $a+T$ for any
prescribed fixed multiple $T$ of $R$ with $T\ge 11R$ and $N\ge(C_*+50)T^2$. Indeed starting
at the second switch at $a+L$, use the first center as $x$ in
(4). The output is a new type I site or becomes one after applying
(4) once more with the same $x$. Its switch start is $a+L'$ with
$L'=2L\pm1$ or $4L\pm3$. Both image neighborhoods were inside
(3). Repeat (3) at these lengths while $L\le T$. The intervals
overlap and cover the asserted range.

## Four nearby type I sites

We show there is a set $X$ of four type I centers of bounded
diameter well beyond the first two anchors. This part takes only
a fixed multiple of $R$ in the extended region. Write
$\xi=a+(g-1)/2$. Fix $U=W(5,3)+2$ by van der Waerden's theorem
for length five and three colors. Put $J=2(2U+4096)+10$.
For $2\le j\le J$ use the box of radius $4^j$ about $\xi+jR$,
with $A_j,B_j,V_j$ the type I, type II and combined center sets
in that box. For indices zero and one use just the two anchors.
For large $R$ these boxes are disjoint. Rule (4) applies from
$A_i,V_j$ to $V_{2j-i}$ for $i<j$ whenever the output index is
at most $J$, since $2\cdot4^j+4^i+2\le4^{2j-i}$.
All boxes are occupied, by induction using index zero for an
even output index and one for an odd output index.

Suppose $|A_i|\le3$ throughout. Then $|V_j|\le6$ up to $J/2$
since $B_j$ injects into $A_{2j}$ by the second row of (4).
If some $2\le i\le2U$ has two type I centers $x,x'$, consider
successive indices $j=i+1,i+2,i+4,\ldots,i+4096$.
The counts $|V_j|$ cannot decrease. Two consecutive equalities
are impossible. Indeed at equality the two injections using
$x,x'$ coincide because they are increasing bijections onto the
same ordered set. The centers $x,x'$ differ by at least three,
so the shared outputs must all be type II by (4), with the two
errors differing by three. At the next step the two injections
use the exact second row and cannot coincide. Twelve transitions
therefore force an increase by at least six, contradicting the
bound of six. Hence $|A_i|\le1$ for $2\le i\le2U$.

Color indices $2,\ldots,U$ by the parity of the integer offset
from $\xi+jR$ of their type I center, using a third color if
only type II occurs. Find five equally spaced indices of one
color. In the third-color case apply (4) with anchor $\xi$ to
the five type II centers, giving type I centers at the doubled
indices with odd offsets. Thus in either case five indices
$i,i+r,\ldots,i+4r$ have unique type I centers of like offset
parity. Apply (4) to the first two. A type I output would have
opposite offset parity at the third index. A type II output,
reflected once more using the first center, would give opposite
offset parity at the fifth index, since its error doubles to
$\pm3$. This contradiction proves the assertion. Take any four
type I centers from one box as $X$, of diameter at most $F=2\cdot4^J$.

## Growing simultaneously at many distinct locations

Use integer box indices also beyond $J$. A center with index $j$
is written $\xi+jR+u$, where $u$ is its offset, integral for type I
and half-integral for type II. Only fixed constants enter the rest
of the construction, independent of $R,D$. Thus we can use (4) at
any required pair of distinct indices in increasing order and with
bounded offsets. We extend (3) through $a+T$ with $T$ a sufficiently
large fixed multiple of $R$, then take $B$ large enough. This
convention is justified explicitly below.

For a finite set $P$ of type I sites in one box and any finite set
$Y$ of sites in a later box, choose one output of (4) per cross
pair to form $Z$. Write $W$ for diameter and $G$ for largest gap
(zero for a singleton). Then
$$
      W_Z\ge2W_Y+W_P-3,\qquad
      G_Z\le3+\max(G_P,2G_Y-W_P).                               \tag{5}
$$
Indeed the unperturbed translates $2y-P$ have internal gaps at
most $G_P$ and gaps between consecutive spans at most $2G_Y-W_P$.
Perturbing each point by at most $3/2$ moves each entry of the
sorted list by at most $3/2$, even with crossings or ties.

We need two type I sets $P_0,P_1$ at **different** indices $i_0,i_1$
with
$$
     \min W_{P_b}\ge G_*+6,\qquad G_*=\max G_{P_b}\le F+3 .
$$
Let $i$ be the index of $X$ above. We have $W_X\ge G_X+6$ since
it has four points at mutual distances at least three. Take a
target singleton at each of indices $J+1,J+2$, and on each branch
use $X$ as source in (5) twice. These initial indices are occupied
by the same induction using anchors zero and one. If any target
used in either round is of type II, reflecting all of $X$ with
this target gives a translated reflection of $X$ entirely of
type I by (4). Use it and $X$. The same works for a type II
point among the final outputs. Otherwise use the two final sets.
Their indices $4(J+1)-3i$ and $4(J+2)-3i$ differ. By (5) both
have largest gap at most $G_X+3$ and diameter at least
$3W_X-9\ge G_X+9$, as required. In all cases the indices are
below $10(J+2)$.

Begin with a singleton at index $m=20(J+2)$, from the induction
using the two original anchors. At each of $t$ rounds use **both**
choices $P_0,P_1$ as separate sources for each current set.
Thus an index $j$ gives $2j-i_0$ and $2j-i_1$. The $2^t$ final
indices are all distinct, since they are
$$
             2^t m-(2^t-1)i_0-k(i_1-i_0),\qquad 0\le k<2^t .
$$
Along every branch (5) gives maximum gap at most $G_*+3$ and
diameter at least $6(2^t-1)$. In particular each final index has
at least $6(2^t-1)/(F+6)$ distinct centers.

All offsets at the start of this iteration, including those in
the two source sets, are bounded by a fixed $E$ depending only on
$J$ (for instance $4^{2m}$ by the box-radius induction).
If the current bound is $U$, the next is at most $2U+E+2$.
Thus every final offset is bounded by $(2E+2)2^t$. Pigeonholing
over the possible half-integer offsets, one offset occurs at a
positive proportion of the $2^t$ distinct indices, uniformly for
$t\ge1$. By Roth's theorem on the parameter $k$, take $t$ large
but fixed to get three indices in progression with that offset.
The centers themselves are then in progression with spacing
at least $R$, all of one type. If type II, use (4) with the
original anchor $\xi$ to turn the three into type I, doubling
their spacing. For the promised margins every index used is at
most $2^{t+1}m$, and the offsets are fixed in size before $R$
grows. Thus $T=2^{t+3}mR$ and $B=(C_*+50)(2^{t+3}m)^2$
suffice for all sufficiently large $R$.

Finally take the first switch start and the last start plus $g$
as outer markers. Their middle pair is the vacant pair at the
central switch start plus $(g-1)/2$. Both exact steps are at least
$R$, giving the contradiction.
