# Positions whose pairwise distances all give four digit pairs

**Label** — `proof sketch`. Write $d_n$ for the fractional digits
of $\pi$ in a fixed integer base $b\ge2$, indexed from zero. Call a
positive lag $r$ good on an interval $I$ when at least four different
ordered digit pairs $(d_n,d_{n+r})$ occur with both indices in $I$.
The bound on the fourth count below can be one.

## Prescribing neighborhoods of the positions

For any fixed $m\ge2$, let $I=[N,2N)$ and $R=\lfloor N/(8m)\rfloor$.
Choose **any** $m$ disjoint ordered subintervals $J_1<\cdots<J_m$ of
$[N,N+R)$, each of length at least $\epsilon N$ for fixed $\epsilon>0$.
For all sufficiently large $N$ there are sets $V_j\subseteq J_j$ such
that

* every difference $y-x$ with $x\in V_j$, $y\in V_l$, $j<l$ is good on $I$,
* the longest interval in $J_j$ avoiding $V_j$ is $o(N)$ uniformly.

Thus the positions in the different intervals can be chosen independently.
In particular one can keep arbitrarily many positions per interval with
all the indicated differences distinct. Greedily avoid the finitely
many choices creating a repeated positive difference among all chosen
positions. If some lag through $R$ fails to be good on $I$, all the
$V_j$ can be required to carry one common digit, and all these good
lags exhibit the same four binary pairs.

More generally, one may take $I=[A,A+W)$ inside $[0,CN]$ with
$W\ge\epsilon N$, using $R=\lfloor W/(8m)\rfloor$ and neighborhoods
in $[A,A+R)$. In particular the neighborhoods can be prescribed
anywhere in $[N,2N)$ if the witnesses for the four pairs are allowed
in $[N,(8m+1)N)$. This uses the
[two-shift separation estimate](20261227-shifted-blocks.md#separation)
from Darling's Theorem B. It gives simultaneous constraints on the
locations of the pairs beyond finding
[one lag in a proportional interval](20261227-jump-lags.md#a-non-affine-lag-in-every-fixed-proportional-interval).

### Proof

Uniformly at any $1\le s\le CN$, the two sequences $d_n,d_{n+s}$
cannot agree for $\gg N$ consecutive indices with both starts
$O_C(N)$. This is the cited estimate applied to two equal blocks.
It also excludes a constant run of proportional length.

If every lag through $R$ is good, take the whole intervals. For any
other lag through $R$, the graph with at most three ordered pairs
must have just two digits and either both crossings with one loop
or both loops with one crossing. Indeed, as in the
[three-edge menu proof](20261227-frequent-words.md#the-arithmetic-input-and-three-edge-menus),
all other graphs force period $6s$ when we trim $4s$ digits at each
end. The remaining length is at least $W-8R$, enough for the
two-shift bound to exclude agreement at lag $6s$ over $W-14R\gg N$
positions. Every digit of $I$ occurs in the two-digit alphabet.
The one-loop graphs all have the same loop, since opposite choices
at $s,t$ would imply period $s+t$.

If every nongood lag through $R$ has just one loop, let $c$ be the
other digit and take every occurrence of $c$ in the prescribed
intervals. Each selected lag has $cc$ and hence must be good.

Otherwise choose one two-loop lag $s\le R$. Name its digits $c,a$
so the allowed crossing is $ca$. Every progression of step $s$
in $I$ consists of $c$'s followed by $a$'s, allowing either part to
be empty. Put
$$
 V_j=\{n\in J_j:d_{n+(j-1)s}=c,\ d_{n+js}=a\}.
$$
The shifts fit since $(m+1)R<W$. These are exactly the disagreements
at lag $s$ on the translated intervals, so their gaps are $o(N)$.
For every choice $p_j\in V_j$, the simultaneous digits at
$p_j+hs$, $j=1,\ldots,m$, form the word $a^h c^{m-h}$ for every
$0\le h\le m$. Consequently every selected difference $r$ already
has $cc,ac,aa$. Absence of $ca$ at $r$ would give an opposite
monotone direction to $s$. In each segment of length $r+s$, rotation
by $r$ is then monotone on the digits, using steps $+r$ or $-s$.
Constancy on its cycles and sliding the segment give period
$\gcd(r,s)$ throughout $I$, impossible.

## Many positions with almost all differences distinct

Under Anderson's Theorem 4 as used in the
[common multiplier argument](20261227-common-multiplier.md), let
$1\le L<R<N$ be integers and put
$$
 X=\min(R/L,N/R),\quad T=(\log X)^{3/2}/\log\log X,\quad I=[L,N).
$$
For all sufficiently large $X$ there are $M\asymp_b T$ positions
in $I$ carrying one digit $c$ such that

1. **every** positive difference between them belongs to $[L,R]$
   and is good on $I$,
2. the number of different positive differences is at least
   $(1-O_b(\log\log X/\log X))\binom M2$,
3. either the fourth pair count is $\gg_b T$ at all these lags, or
   there is a second digit $a$ such that $aa,ac,ca$ each occur
   $\gg_b T$ times at every one of them, in addition to $cc$.

In particular the set of good lags contains all consecutive sums
of a list of $M-1$ positive gaps. For $L=\lceil N^\delta\rceil$,
$R=\lfloor N^\beta\rfloor$, $0<\delta<\beta<1$, this recovers the
[order $G(N)^2$ of the lag count](20261227-many-lags.md) with one
common set of positions. The [distinct-differences control](20261227-distinct-differences.md)
bounds the size of such a set by $O(G(N))$ in this regime, since its
fourth pair is possible only at a difference of two markers.
It also prevents a uniform requirement of two copies of every pair.

### Two scales and a common alphabet

Put $Q=\lfloor R/X^{1/4}\rfloor$. Use the common-multiplier packing
with parameter $X^{1/4}$, first at endpoint $Q$ and then at endpoint
$N$. There are $\asymp T$ disjoint intervals of $24U$ starts in
each family. In each dyadic band $[P,2P)$ there are $O(H)$ such
intervals, where $U=P/H$ and $H\asymp\sqrt{\log X}/\log\log X$.
All the early intervals lie in $[L,Q)$, with $U\gg LX^{5/8}/H$.
The late intervals have $U\gg RX^{7/8}/H$, and no internal block
of length $8U$ has period at most $8R$. Both families exclude
constant blocks of that length. All implied constants are absolute.

Let $B$ be the smaller interval count and $\tau=B/100$. Write
$e(r)$ for the total starts outside the three most frequent pairs
at lag $r$ on $I$. If every $1\le r\le Q$ has $e(r)\ge\tau/10$,
its fourth count is at least $\tau/(10(b^2-3))$. Select one position
in the central $8U$ of every early interval and pass to a common
digit on at least $B/b$ of them. The difference count is proved below.

Otherwise some $r_0\le Q$ has $e(r_0)<\tau/10$. For all $r\le R$
with $e(r)<\tau$ apply the
[common menu argument](20261227-frequent-words.md#proof-of-1)
on the late intervals. Each such menu holds internally on all but
$<\tau$ late intervals. All are on a common alphabet of two digits,
the one-loop menus share their loop and the two-loop menus share their
crossing direction. There are at most $2e(r_0)$ positions outside
that alphabet in $I$, since every such position is incident to an
off-menu edge at $r_0$. Consequently at any $r\le R$ with $e(r)\ge\tau$
each of the four binary pairs occurs at least $\tau-4e(r_0)$ times.
Indeed the other three binary pairs are one possible menu and at most
$4e(r_0)$ pairs involve an outside digit.

If every $r\le Q$ with $e(r)<\tau$ has just one loop $aa$, name
the other digit $c$. At each such lag $aa,ac,ca$ occur on every
late interval free of off-menu edges, since missing even one forces
a long period of at most $2r$. Select a $c$ from the central $8U$
of every early interval without outside digits, possible by exclusion
of constant blocks. At least $B-2e(r_0)$ intervals remain. Every
selected difference exhibits $cc$ as well.

For either selection from early intervals, all differences exceed
$L$ by the margins. They are distinct except possibly for pairs of
positions in bands with indices within $J=\lceil\log_2(8H)\rceil$
of one another. More precisely discard those pairs, costing
$O(MHJ)=O_b(M^2\log\log X/\log X)$. Each surviving pair $x<y$
has $x\le y/(4H)$. Two different later positions $y<y'$ are
separated by $\ge8U'\ge4y'/H$, so $y'-x'>y$ for a retained
pair ending at $y'$. For one fixed $y$ the differences are distinct.

### When there is a nearly monotone lag

Suppose some $s\le Q$ with $e(s)<\tau$ has both loops, and name
the allowed crossing $ac$. A residue class modulo $s$ is clean
if every consecutive step in that class throughout $I$ belongs
to the menu. In a clean class the digits are $a$ up to a single
possible change and $c$ thereafter.

Each late interval without off-menu edges at $s$ has a transition
$ac$ in its central $8U$, by period exclusion. Discard transitions
in classes that are not clean. This costs at most $2e(s)$ more:
a class containing $z\ge1$ off-menu edges has at most $z+1$ transitions,
since two successive transitions need an off-menu edge between them.
Thus there are $\gg B$ transitions from distinct clean classes. Write
$t_1<\cdots<t_M$ for their right endpoints. Consecutive endpoints
are separated by more than $10R$, and both outer margins in $I$
exceed $\max(10,4b)R$ by the late interval bounds for fixed $b$.

For **every** $i<j$ and every $1\le r\le R$ congruent to
$t_j-t_i\pmod s$, the three pairs $aa,ca,cc$ all occur at least
$\tau$ times. Indeed compare the two clean progressions across
the change times $t_i,t_j-r$ on the earlier coordinate. Before,
between and after these times there are $\gg U_*/s\gg T$ starts
in the required class, by the margins and separation, where $U_*$ is the smallest late value of $U$. Such a lag
cannot have $e(r)<\tau$. Its menu would have to contain precisely
these three pairs, with the opposite crossing direction to $s$.
Thus **all four** binary pairs occur at least $\tau-4e(r_0)$ times.

In a terminal portion of $I$ of length $R$, choose increasing
positions $p_j\equiv t_j\pmod s$, $1\le j\le M$. They all carry
$c$. Every difference then has the asserted four large counts.
To keep gaps at least $L$ and all differences distinct, use alternate
pieces of a partition into $2M$ nearly equal intervals. The gaps
exceed $L$ since $R/L\ge X$. Each piece has
$\gg R/(Ms)\gg X^{1/4}/M$ representatives of its required class.
At each selection at most $O(M^3)$ positions would repeat an earlier
difference, so they can be avoided.

This case also gives a structured distribution of good lags.
The $M-1$ residues $t_j-t_1\bmod s$, $2\le j\le M$, are distinct,
and every lag through $R$ in any of them has all four large counts.
The positions themselves satisfy a joint pattern condition.
Translating the whole list $(p_j)$ by common multiples of $s$
inside $I$ gives every word $c^h a^{M-h}$, $0\le h\le M$, at
$\gg U_*/s$ translates apiece, using the ordered change times
$t_j-p_j$.

Neither conclusion asserts a fourth recurrent pair at a prescribed lag.

## Two common loops and strict signs at every selected difference

**Label** — `proof sketch`. In the second theorem one can additionally
require two distinct loops and jumps of both strict signs at every
selected difference. The two loops have common labels at all those
differences. Thus all those lags simultaneously satisfy the convex
Gram lower bound $\gg_b\gamma^2 N T^2$ for $\gamma=\phi(1)+\phi(-1)-2\phi(0)>0$ in [the absolute-jump result](20261227-absolute-jumps.md),
including for absolute value and hence, up to a factor four, minimum
and maximum.

Only the case $e(r)\ge\tau/10$ for every $1\le r\le Q$ needs a
change. Every lag in that range already meets the fourth-count
requirement. Keep the notation of the second theorem above.

* Suppose every such lag exhibits both strict signs. If a digit $a$
  occupies more than $3/4$ of $I$, it gives a loop at every such
  lag. Select a non-$a$ digit in each central early block and pass
  to a common digit $c$. The existing difference argument applies.
  Otherwise two digits $a,c$ each occur on a fraction at least
  $1/(4b)$ of $I$. Some $u,v\in[L,N-Q)$ have $\gg_b Q$ shifts
  $0\le j\le Q$ with $d_{u+j}=a$ and $d_{v+j}=c$, by averaging
  over independent uniform $u,v$. Translation costs at most $Q$
  positions and $Q=o(|I|)$. Select $M\asymp_b T$ positions $v+j$
  with minimum gap $L$ and all differences distinct. At most
  $O(ML+M^3)$ choices are forbidden at any step, counting also
  midpoints of earlier pairs. This is $o(Q)$ since $Q/L\gg X^{3/4}$.

* Otherwise some $s\le Q$ is monotone. Negate digits if needed
  so they are nondecreasing along each class modulo $s$.
  Each central late block has a strict increase by period exclusion.
  On $\gg_b T$ blocks it crosses one common threshold $k$ from
  $<k$ to $\ge k$. Their right endpoints $t_i$, taken in increasing
  order, lie in distinct classes, with the same margins and gaps
  as above. Split the first $4bR$ positions of $I$ into
  $b$ intervals of length $4R$, and do the same at the end.
  In each class at most $b-1$ changes occur, so there is a constant
  interval in each family on that class. Keep $\asymp_b T$ classes
  sharing both choices and digits $a<k\le c$ there.

  For every $i<j$ and $1\le r\le R$ congruent to
  $t_j-t_i\bmod s$, both loops occur using those two constant
  intervals, each $\gg R/s\gg X^{1/4}$ times. Starts in class $i$
  between $t_i$ and $t_j-r$ give $\gg R/s$ strict decreases.
  Each late interval has a strict increase at $r$, since otherwise
  opposite monotonicities at $r,s$ force period $\gcd(r,s)$ there
  by rotation. Thus each strict sign supplies at least one pair
  occurring $\gg_b T$ times by pigeonhole. Place the $p_j$ in the
  first $R$ positions of the common final interval as above,
  giving distinct differences and carrying digit $c$.

In the original small-$e(r_0)$ cases the four binary pairs already
supply the certificates. In each late interval, all internal lag-$r$
pairs affinely span the plane. A vertical line forces a long constant
block. Otherwise the digit at step $r$ is an affine function of the
preceding digit on every residue class. Its second iterate is
nondecreasing, so the two parity subsequences are monotone and
stabilize within $b$ iterations (an equality propagates). This
forces period $2r$ on the central block since $U_*/R\to\infty$.
Thus period exclusion alone suffices. Apply the minor count in
[the lag count](20261227-many-lags.md#counting-minors) on the $\gg T$ late intervals with the error
bound $\gamma/(8b^2)$ of [certificate 1](20261227-absolute-jumps.md#two-certificates).
