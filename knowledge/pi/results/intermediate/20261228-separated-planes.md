# Separated planes and six frequent pairs on rational transforms

**Label** — `proof sketch`. For every irrational $x$, including $\pi$,
consider the fixed streams
$$
      z+(ux-w)/v,\qquad 1\le u,v\le H,\quad
      0\le w<v,\quad (v,10)=1,\quad \gcd(u,v,w)=1
$$
with any common real translate $z$. Among this family at most
$O(H^{3\log_{10}2})=O(H^{0.90310})$ streams have fewer than **six**
recurrent adjacent pairs. The constant is absolute. More generally
for fixed $k$ and $2\le s<10^k$, at most $O_{s,k}(H^{3d})$ have
at most $s$ recurrent length-$k$ words, where $d=(\log_{10}s)/k$.
Thus for $s<10^{k/3}$ the exceptional streams even have summable
reciprocal heights. We also obtain positive counts on common short
samples of actual $\pi$ transforms.

The underlying estimate improves the exponent $0.99453\ldots$ for
[distinct binary prefixes](20261227-finite-prefixes.md) and
$0.97359\ldots$ for [exact binary images](20261227-exact-images.md)
to $3\log_{10}2=0.90308998\ldots$. The key is that two integer planes
determined by nearby images must have **separated intercepts** at
the scale of the smaller denominator. This needs no Diophantine
assumption.

## A packing lemma

Let $U,D\ge1$, $x,t\in\mathbb R$, $d>0$ and $K$ a compact subset of
an interval of length one. Suppose the part of $K$ in any interval
of length $R$ can be covered by at most $C(1+R/r)^d$ intervals
of length $r$, and some probability on $K$ gives every radius-$r$
ball centered on $K$ mass at least $r^d/C$ for $0<r\le1$.
For any $\epsilon>0$ take $10\epsilon$-separated values
$$
 y=(ux-w)/v,\qquad |u-tv|\le U,\quad D\le v<2D,\quad
             \operatorname{dist}(y,K)\le\epsilon
$$
from integer triples. Then the count satisfies
$$
                         \#\{y\}\ll_d C^2 (UD^2)^d .            \tag{1}
$$
This includes distinct exact values by taking $\epsilon$ arbitrarily
small. It also bounds the number of occupied mesh cells of width
$\epsilon$ by the same order, using a maximal separated subset.

Put $\rho=1/(100UD^2)$. For $\epsilon\ge\rho$ the local covering
suffices. Otherwise partition into cells of width $\rho$. There are
$O_d(C(UD^2)^d)$ relevant cells. Keep one triple per value. In a
cell with at least two values all triples lie on one primitive plane
$$
 aw=\ell u+bv,\qquad
 X=\ell/a,\quad Y=-b/a+t(x-X),\quad e=ax-\ell,\quad
 y=Y+(u/v-t)e/a .
$$
Indeed, in any determinant of three triples replace $w$ by
$ux-w-vy_0$, with $y_0$ the cell endpoint, and then $u$ by $u-tv$.
Its absolute value is at most $24UD^2\rho<1$. Two distinct values
cannot have the same $u/v$ since their separation would then be
at least $1/(4D^2)$. Thus we may use the primitive normal with
$1\le a\le4UD$. It divides the two-row cross product, so the slopes
on this plane differ by at least $a/(4D^2)$ whenever distinct.
In particular
$$
         0<|e|\le4D^2\rho=1/(25U).
$$
All selected values on this plane together have range at most
$2U|e|/(Da)$ and spacing at least $\max(10\epsilon,|e|/(4D^2))$.
The local cover bounds their number by $O_d(C(UD/a)^d)$.

Compare two planes with $a\le a'$. For each of the second plane's
two witnessing triples,
$$
 |u'X+v'b/a-w'|
 \le U|X-X'|+2D|Y-Y'|
 \le 2/(25a)+2D|Y-Y'|.
$$
The first inequality uses $u'-tv'$ as coefficient of $X-X'$.
The expression inside absolute values belongs to $a^{-1}\mathbb Z$.
If $|Y-Y'|<0.46/(aD)$ both triples would belong to both planes,
forcing equality. Also $\operatorname{dist}(Y,K)\le1/(25aD)+\epsilon
\le0.08/(aD)$. Thus the intervals of radii $0.20/(aD)$ centered at
the distinct $Y$ are disjoint, and each has mass $\gg_d (aD)^{-d}/C$.
Summing the single-plane bounds proves (1).

## Recurrent words and exact rays

Take $U=H,t=0$ and sum (1) over dyadic $D\le H$. For the binary
decimal Cantor set $K$ take $d=\log_{10}2$ and equal weights on
every child. Decimal subdivision gives both required estimates.
Images with a length-$m$ binary prefix are within $10^{-m}$ of $K$.
For irrational $x$, two primitive triples with the same value coincide.
This proves both counts for arbitrary integer $w$ without requiring
$v$ coprime to ten. Both series tails above $H$ are $O(H^{3d-1})$.
At irrationality exponent two, even the primitive count at precision
$H^{-4-\eta}$ has this counting exponent for any fixed $\eta>0$.
Indeed different slopes give spacing at least
$\min_{1\le j\le H^2}\|jx\|/H^2\ge H^{-4-o(1)}$, while equal slopes
give at least $H^{-2}$.

For the opening family advance all streams by $n$ decimal places
and discard integer parts. After subtraction of $\{10^nz\}$ these
are images at input $\{10^nx\}$ with the same $u,v$ and new integer
offset $10^nw-u\lfloor10^n x\rfloor\bmod v$. This preserves
primitivity and distinguishes all streams, since $10$ is invertible
modulo $v$. Translate $K$ accordingly. For large enough $n$ each
of the finitely many exceptional streams uses only its recurrent
words. For any menu of $s$ length-$k$ words take all concatenations
with equal weights on the $s$ choices at every level. This gives
both estimates with $d=(\log_{10}s)/k$ by subdivision in base
$10^k$. Apply (1) and sum over the finitely many menus.

The recurrent digit graph is strongly connected by traversing the
tail after the last nonrecurrent edge. With five or fewer edges
either each outdegree is at most two, or there are three vertices
with outdegrees $3,1,1$. Indeed with $m$ vertices the sum is at
least $m-1$ plus the maximum outdegree, which itself is at most
$m$. In the second case give the branching vertex weight two and
the others weight one. Otherwise give all vertices weight one.
The sum of weights over successors is at most twice the vertex
weight in either case. Hence there are at most $20\cdot2^j$
continuations of length $j$ from any allowed prefix, including the
empty prefix. Transition probabilities proportional to successor
weights give probability at least $2^{-j}/2$ to each such path
from its starting vertex by telescoping. Choose the initial vertex
uniformly. Subdivision again gives $d=\log_{10}2$, proving the
six-pair assertion.

## A common short sample with six frequent pairs

Take integer $H\ge2$ and $m=\lceil4\log_{10}H\rceil+3$. At any $n$
with
$$
 \min_{1\le j\le H^2}\|j10^nx\|\ge 1/(11H^2),                 \tag{2}
$$
apart from $O(H^{0.92})$ streams, each of **six distinct pairs**
occurs at least $10^{-7}m$ times within the $m$ digits from $n$.
Indeed all fractional tails are separated by at least $1/(11H^4)$
by cross multiplication and the same-slope argument. This exceeds
$10\cdot10^{-m}$.

To check the count take $m$ sufficiently large. A failing stream
uses at most five edges except at $10^{-5}m$ places. Cut there.
Within each remaining walk cut every edge joining different strongly
connected components, at most nine additional cuts per walk.
This gives at most $j\le0.0002m$ consecutive pieces. Record the
five-edge graph, cut positions and component per piece. Each
resulting class of length-$m$ words extends to a compact decimal
set by allowing any permitted path in each specified component,
then an arbitrary infinite binary tail. A singleton without a loop
can supply only one digit. Within a piece the path probability and
continuation estimates above hold also for finite paths. Independence
between pieces thus gives the hypotheses of (1) with
$C\ll20^{j+1}$, $d=\log_{10}2$. Indeed a legal prefix of length
$l$ has probability at least $20^{-j-1}2^{-l}$, and the number
of extensions by $l$ digits is at most $20^{j+1}2^l$. Passing
between decimal cylinders and ordinary intervals costs only
absolute factors.

Apply (1) at $\epsilon=10^{-m}$. The factor over $H^{3d}$ is
$$
 \ll\sum_{1\le j\le0.0002m}\binom{m-1}{j-1}10^j20^{2j}
 \ll m\exp(0.0002m\log(4000e/0.0002)) ,
$$
by the elementary binomial bound. Since $m=4\log_{10}H+O(1)$,
this proves the claimed exponent.

For every irrational $x$, (2) holds at arbitrarily late starts by
[rotation spacing](20261227-rotation-spacing.md#one-common-start).
For $x=\pi$ use the [varying-cofactor estimate](20261228-mask-bases.md#a-short-digit-window)
with base ten and $\epsilon=1/20$ in that estimate. Outside
$O(h^2\log^2 h)$ dyadic bands $[P,2P)$, every start $i$ there
and integer $i/h\le S\le i$, $4\log_{10}H\le S$, admit a common
start $n\in[i,i+S)$ satisfying (2). Indeed a run of $S$ failures
would imply $\|a10^i\pi\|<10^{-(S-1)}/11$ for some
$1\le a\le H^2\le10^{S/2}$ by the same spacing argument,
a contradiction. The $m$-digit samples may extend past the run.
For instance $S=\lceil 2P/h\rceil$ gives $\gg h$ disjoint
samples on each such band for large $h$ and $H\le10^{P/(2h)}$,
by setting aside $S+m$ positions per sample. Apart from
$O(H^{0.92})$ streams, each passes at least half the samples by
double counting. Six fixed pairs per passing stream therefore
each occur $\gg hm$ times on the band by pigeonholing the good
six-element menus.

The exceptional set may always contain $u=v=1,w=z=0$.
Even one exact binary affine image would make the limiting
coefficient in the [diagonal test](20261227-affine-diagonal.md)
positive. None of these counting bounds proves its vanishing for
$\pi$, a fourth recurrent pair for $\pi$ itself, or V1.
