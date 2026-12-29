# Two decimal symbols and one fixed Mahler shift

**Label** — proof sketch with an exact finite check. Put
$$
 K=\sum_{j\ge0}10^{-2^j},\qquad Y=\pi+K/9 .
$$
Count starts among the first $N$ fractional positions, allowing
words to cross the right endpoint.

**One of $\pi,Y$ has at least four recurrent decimal digits.**
If either has at most three, the other has at least six. If either
has just two, the other has all ten.

Let $f_{k,r}(Z)$ be the $r$-th largest count of a length-$k$ word
on $Z$. With **no alphabet assumption** on either stream, for every
fixed $k\ge2$ the following quantities are $\omega(\log N)$.
One may exchange the roles of $\pi$ and $Y$ throughout.
$$
\begin{aligned}
 f_{1,4}(\pi)+f_{1,4}(Y),\\
 f_{1,4}(\pi)+f_{1,6}(Y),\\
 f_{1,3}(\pi)+f_{1,10}(Y),\\
 f_{1,3}(\pi)+f_{k,9k+5}(Y),\\
 f_{2,4}(\pi)+f_{k,9k+9}(Y).
\end{aligned}
$$
Under the Anderson input they are all $\gg_k G(N)$ as defined
below. In particular if some digit occurs only $O(\log N)$
times in $Y$ along a subsequence, $\pi$ has a third recurrent digit.

Suppose $\pi$ has only two recurrent decimal digits.

* Every digit occurs in $Y$ more than logarithmically often.
  For every fixed $k\ge2$ its $(9k+5)$-th largest length-$k$ count
  is $\omega(\log N)$. If only three adjacent pairs recur in $\pi$,
  replace $9k+5$ by $9k+9$.
* Under Anderson's Theorem 4 as used in
  [common multipliers](20261227-common-multiplier.md), all these
  lower bounds are $\gg_k G(N)$ with
  $G(N)=(\log N)^{3/2}/\log\log N$. Both **numbers of words are
  sharp at these frequencies**, simultaneously for all fixed $k$,
  even keeping the band inequalities and integer Subspace Theorem
  property used in the proof.
* Separately, the same numbers of distinct words occur on every
  interval $[N,1024N)$ for all sufficiently large $N$, each with
  count tending to infinity for fixed $k$. Thus at least those
  numbers of fixed words recur, even if the labels in the count
  estimates change with $N$. With digit difference $g$ in $\pi$,
  every pair $(t,t+g)$ and $(t+g,t)$, $0\le t\le9-g$,
  satisfies even the stated frequency bounds individually.

The non-Anderson estimates use the curve-period integer Subspace
Theorem as in [shift separation](20261227-shifted-blocks.md#separation).
This gives a two-way exclusion. For example, a missing recurrent
digit of $Y$ would give at least three recurrent digits of $\pi$.
No absence in $Y$ or two-symbol hypothesis for $\pi$ is proved.
The multiplier families in [linear lengths](20261229-linear-lengths.md)
and [geometric multipliers](20261228-geometric-multipliers.md)
vary the multiplier of $\pi$. Here its coefficient is one throughout,
and all claims above use just the one displayed translate.

## A uniform local form

Fix $0<\beta<1$. Set $L=\lceil N^\beta\rceil$ and use zero-based starts
in $[N^{(1+\beta)/2},N)$. In fact allow
$$
 Y_m=\pi+mK/9,\qquad 1\le m\le10^L,\quad 3\nmid m .
$$
Under the two-recurrent-digit assumption on $\pi$, for each of the
six admissible residues of $m$ modulo nine there are $B=\omega(\log N)$
disjoint sets of starts. Under Anderson take $B\gg_\beta G(N)$.
In each set, simultaneously for $2\le k\le L$, at least
$9k+5$ different $k$-words occur, with the stated improvement
to $9k+9$. All ten digits and the specified pairs occur.
All readings in each set are **identical across the entire residue
class**. The sets may be chosen independently of $k$.
In particular if $C_w$ counts starts of $w$ in that late interval,
$$
                 \sum_{|w|=k}\min(C_w,B)\ge (9k+5)B .
$$
For fixed $k$ the count statements follow by pigeonholing the
chosen lists of distinct words, or by dividing $B$ by $10^k$ for
the last required count. This avoids inferring repeated long
words from distinctness alone.

### Arithmetic and the nine phases

Use the proof of [common multiplier bands](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier)
at $X=N^{1-\beta}$, with dyadic $P=2^j$ and
$U=P/h$, $h\asymp_\beta\sqrt{\log N}/\log\log N$.
There are $\asymp_\beta\log N$ candidate bands $[P,2P)$
in the late interval. Decrease the constant in $h$ so the
$O(h^2\log^2 h)$ marked bands are fewer than $1/30$ of the total.
This leaves $\gg_\beta\log N$ good bands in every class $j\bmod9$.
On each such band
$$
 \|c10^i\pi\|>10^{-6U}
 \qquad(P\le i<2P,\quad 1\le c\le10^{20L},\ c\in\mathbb Z).
$$
Indeed the cutoff there is $N^{(1+\beta)/2-o(1)}$ in the exponent.
For the integer Subspace Theorem version take any large fixed dyadic
$h$. Now all large bands work, also if one uses the nine consecutive
whole bands in $[N,1024N)$ starting at the first power of two at
least $N$. Otherwise the integer vectors $(c10^i,p)$ with $p$
nearest to $c10^i\pi$, the two rows $X,\pi X-Y$ at infinity
and both coordinate rows at two and five give product at most
$c10^{-6U}$, a fixed power saving in height since $L=o(P)$.
A fixed rational line is impossible by convergence to $\pi$.
Finally let the arbitrary fixed $h$ increase, or diagonalize.

Thus no $8U$-digit segment inside a good band has period $q\le 15L$.
Its two overlapping equal blocks would violate the inequality with
$c=10^q-1$, since $L=o(U)$. In the middle half of each good band
pack $\gg h$ disjoint packets of $128U$ starts each. All positions
used below, including extra digits to the right, stay inside the band.

This same periodicity exclusion works for $Y$ within the packets
and their $10U$ right buffers. Indeed $10^iK/9$ equals $(j+1)/9$
modulo one up to $O(10^{i-2P})$, much smaller than $10^{-10U}$.
Use $c=9(10^q-1)$ instead. Thus either stream can play the role
of input for $m=1$. When going from $Y$ to $\pi$ use $-1$ in
place of $m$ in the phase formula below and allow a negative
error. The distance from both carry boundaries in the first
case of (1) follows from the occurrence of both bits as explained
below.

Write the late digits as $a+g x_i$ with $x_i\in\{0,1\}$.
For $i$ inside a packet, also allowing $L+2$ further places,
$$
 10^iY_m\equiv t/9+g\sum_{r\ge0}x_{i+r}10^{-1-r}
               +O(10^{L+i-2P})\pmod1,\qquad
 t\equiv a+m(j+1)\pmod9,\quad 0\le t\le8 .
$$
Indeed the first $j+1$ summands of $K$ each contribute $m/9$
modulo one. The error is positive and the implied constant absolute.
The observed digit at $i$ is **exactly**
$$
 f_t(x_i,x_{i+1})=
 \begin{cases}
 t+g x_i,&t+g\le9,\\
 t+(g-10)x_i+x_{i+1},&t+g\ge10 .
 \end{cases}                                                     \tag{1}
$$
In the first case there is no carry. Even at $t+g=9$ or $t=0$
the next $8U$ digits include both bits, leaving room for the error.
In the second case the unperturbed sum crosses one exactly when
$x_i=1$. The upper bound for $x_i=0$ is $t/9+g/90<1$ and the
lower bound for $x_i=1$ is $t/9+g/10>1$.
Apply the carry test at $i$ and $i+1$ to get (1).

Group one packet from each phase to form each of the $B$ sets.
The permutation of phases follows from $3\nmid m$.
Both binary transitions occur on each packet by nonperiodicity
on $8U$ sites. Thus both orders of the pairs $(t,t+g)$ occur when
$t+g\le9$. All ten digits are present. Indeed for $t+g\le9$ we
obtain $t,t+g$, and otherwise the two binary transitions give
$t+1,t+g-10$. Their union over $t$ is $\{0,\ldots,9\}$.

## Pairs and branching

On each packet form the graph of binary triples, with edges
$ij\to jk$ for observed $ijk$. Some strongly connected component
has more edges inside it than vertices. Otherwise its at most
four components are cycles or singletons, and the walk has a
periodic stretch of length at least $8U$ of period at most four.
For a three-pair input a common binary loop is forbidden on every
late packet, by irrationality and recurrence of both transitions.

For each phase let $P_t$ be all pair labels possible from binary
triples via (1). The accompanying integer check proves two facts.

1. Taking one strongly connected edge set with more edges than
   vertices in each phase, the minimum number of distinct pair
   labels in their union, for $g=1,\ldots,9$, is respectively
   $23,24,26,26,23,29,29,30,28$. With either one binary loop
   forbidden throughout it is $27,28,29,30,27,32,33,34,28$.
2. Any pair label belongs to at most two $P_t$. If it belongs
   to two, at most one continuation pair from its final symbol
   belongs to both.

In the minimization, labels no longer available to future phases
can be counted permanently. For each remaining set retain only
the lowest cost so far.

Run `python workflows/experiments/pi_mahler_shift.py` with assertions enabled.


For $2\le l<L$ take words of length $l$ and $l+1$ at the same
packet starts. If the total number of distinct $l$-words in the
nine packets already exceeds $9L+9$ we are done, since prefix
projection is onto. Otherwise **each** phase gains at least one
word on extending. If all $l$-words there had unique continuations,
the walk of $l$-words would become periodic after at most $9L+9$
steps with period at most $9L+9\le15L$ for large $N$. This transfers
to the bits by (1), which determines the current bit except in
the case $g=9$, $t\ge1$. There the output minus $t$ is the first
difference of the bits. Its sum over a period is zero by boundedness
over two complete repeats, so periodicity transfers again. This
contradicts the absence of an $8U$-digit periodic segment.

By fact 2 a word shared across phases is shared by just two and
has at most one extension still shared by those two. The total
number of duplicates therefore cannot increase. The union gains
at least nine words per step, proving the estimates for all lengths.

## Removing the input alphabet assumption

For these assertions use each $128U$ packet trimmed to its first
$64U$ starts and reserve the rest for reading ahead and controlling
carries. The graph and periodicity arguments still have more than
$8U$ starts on the required segments. For a finite clean packet,
complete the remaining input tail on its menu arbitrarily when
using (1). The change is at most $10^{-60U}$ after scaling to any
position used. Both bits occur in the next $8U$ places, keeping
the sum away from **both** carry boundaries by at least
$10^{-8U}/10$.

Choose the two most frequent digits of $\pi$. At most $8f_{1,3}(\pi)$
packets contain an exception. If this exceeds $B/2$ we are done.
Otherwise retain at least $B/2$ groups, each with a clean packet
from every band class $j\bmod9$. The argument above gives estimates three and four in the opening display. For the fifth choose the three most
frequent pairs. At most $97 f_{2,4}(\pi)$ packets have an exception.
On a clean one the graph of these three labels must contain a
strongly connected component with more edges than vertices, by
the same long-cycle argument (at most six incident vertices). With three
edges this forces both crossings and one loop on a common two-digit
menu. Use the stronger bound on the surviving groups as before.

## The digit tradeoff without a two-symbol assumption

Take inputs $X$ and outputs $Z$ to be $\pi,Y$ in either order,
and take the most frequent three and five digits as menus $A,B$, respectively. Supposing
the sum of the next digit counts is too small, at most
$7 f_{1,4}(X)+5 f_{1,6}(Z)$ packets have an exception in either
stream. Hence we retain a whole group with one clean packet in
each phase. Write $t=\pm(j+1)\bmod 9$ according to the order,
with $0\le t\le8$. Inside a packet
$$
 10^i Z\equiv\{10^i X\}+t/9+\eta_i\pmod1,\qquad
 \eta_{i+1}=10\eta_i,\quad |\eta_i|\ll10^{i-2P}.
$$
Take the floor $c_i$ of the right side before reduction. It is
0 or 1, since even for $t=0$ the next $8U$ digits are not all
zero. The input and output digits $x_i,z_i$ satisfy
$$
       10c_i+z_i=x_i+t+c_{i+1}.
$$
For each phase the two-state carry graph, allowing parallel edges
from the digit choices, must have a strongly connected component
with more edges than vertices. Otherwise the long packet again
gives a periodic stretch. The carry enumeration in the same script shows
there are no such menus. This proves the second bound, hence
also the first one.


## Sharp controls

Use fractional digits 0 and 1 after any prescribed finite prefix.
In band $[2^j,2^{j+1})$ let $t=(j+1)\bmod9$. For the two-digit
control choose the background bit $b_t$ so that
$$
        (t+b_t)_{t=0}^8=(1,1,3,3,5,5,7,7,8).
$$
For the three-pair control take $b_t=0$ throughout.
In each band use the [distinct differences tree](20261227-distinct-differences.md#a-tree-of-marker-choices)
with one flipped bit per tile instead of one 1. Its exclusion proof
is unchanged. Every completion still uses bits, two candidate
positions have the same separation bound $(8/9)10^{-t'-V}$
on a tile $[t',t'+V)$, and the cylinder masses and branch gaps
in [sparse subspace](20261227-sparse-subspace.md) are unchanged.
Thus one may retain the integer Subspace Theorem property there
and the actual band inequalities used here. No exponential identity
for the controls is claimed.

For $m=1$ and fixed $k$, outside $O_k(\log N)$ starts near band
ends the translated words are eventually on $\{t,t+1\}$ with at
most one exception to the background $t+b_t$. Indeed marker
separations tend to infinity. Only $t=8$ could propagate a long
carry, and there the background bit is zero with isolated ones,
so a fixed buffer suffices. For each phase every placement of one
exception and the constant word occur $\gg_k G(N)$ times, by the
tile counts in the tree. Each of the nine phases has $k$ nonconstant
words, disjoint across phases for $k\ge2$. The number of distinct
constant words is exactly five or nine respectively. This proves
sharpness for the counts growing faster than $\log N$. It leaves
room for extra **recurrent** words at phase boundaries.

The successful three-by-six and four-by-four menu tests likewise give sharpness of the
digit bounds **at these frequencies**. In each phase take two
different closed walks of equal length at one state, by using two
different first edges and repeating their return walks to a common
length. With fixed endpoints the input and output blocks determine
each other by the carry identity, and either block determines the
walk by reading from the right. Thus both blocks differ on both
streams. Use the two concatenations in opposite orders as choices.
Each is nonconstant in both streams. Tile the band with such blocks
leaving a bounded remainder at its end. On actual addition of $K/9$
the specified output digits hold away from a bounded end buffer.
Indeed the prescribed output tail there stays a fixed distance from
both zero and one by nonconstancy, while the terminal carry
uncertainty and the translation error decay geometrically in the
distance to the band end. This costs $O(\log N)$ exceptions.

Use the first concatenation as background. For the arithmetic
controls switch to the second at one aligned block in the middle
third of each large tree tile. There are still $\gg V$ candidates.
Both displayed input menus omit nine, so differing candidate
completions have separation at least $10^{-t'-V}/9$ on that tile.
The tree exclusion and Subspace Theorem argument again apply.
