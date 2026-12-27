# At most nine exceptional translates in the entire triadic group

**Label** — `proof sketch`. Let $P=\mathbf Z[1/3]/\mathbf Z$ and let $x$
be irrational. Write $E(x)$ for the $\tau\in P$ for which $x+\tau$
has at most two recurrent decimal digits. The following is an exact
restriction on the exceptional set, including for $x=\pi$.

Either $E(x)$ is empty or for one $1\le h\le9$ and one $c\in P$,
$$
             E(x)=\{c+j/9:0\le j\le9-h\}.                    \tag{1}
$$
At $c+j/9$ the recurrent digits are exactly $j,j+h$. All these
expansions have the same normalized binary stream after a finite
cutoff. In particular the subset with fewer than four recurrent
adjacent pairs is either empty or the whole of (1). Every cardinality
from one to nine occurs, even for this latter set, by taking
$x=h\sum_{j\ge1}10^{-2^j}$.

Thus one exceptional translate, with its two digit labels, determines
the status of **zero**. If the translate has reduced denominator at
least 27 then zero cannot be exceptional. If its labels are $a,a+h$,
the exact test for zero membership is
$$
                  a/9-\tau\in\{j/9:0\le j\le9-h\}\pmod1.
$$
There is a genuine blind spot. When $h=9$ and $c=0$ every nonzero
triadic translate passes even though $x$ fails. This case is
equivalent to $x/9$ having exactly two recurrent digits of gap one.
Indeed division of a 0,9 tail by nine gives a binary tail plus a
terminating decimal and a constant-digit translate $j/9$. Conversely
the constant digit in an adjacent-digit tail disappears under
multiplication by nine. The same observations preserve isolation of
one of the two digits.

## Why the gaps agree

Consider two exceptional streams after a common cutoff. Their digits
are $a+h e_i$ and $b+k f_i$ with $e_i,f_i\in\{0,1\}$, and their
fractional tails at start $i$ differ by $\Delta_i\in(-1,1)$.
The $\Delta_i$ take finitely many values because their residues
modulo one are $10^i(\tau-\sigma)$. Two different arbitrarily long
input words of the same length can be found with the same initial
and final states $\Delta$. Indeed the number of input words of a
given length is unbounded with the length, since a bounded count
would force an eventually deterministic successor and periodicity.
There are only finitely many state pairs.

Subtract the two block identities after multiplication by the
appropriate power of ten. This gives
$$
                  hU=kV
$$
for nonzero integers $U,V$ written with signed decimal digits
$-1,0,1$. The lowest occupied place is the same on both sides,
as neither $h$ nor $k$ is a multiple of ten. Dividing by that
power of ten and reducing modulo ten gives $h=k$ or $h+k=10$.
For a signed word with highest occupied place $j$, the absolute
value lies between $(8/9)10^j$ and $(10/9)10^j$. Consequently the
ratio of the larger to the smaller gap is at most $5/4$ or at
least eight. The only possible unequal pair is $1,9$.

Write $A_i,B_i$ for the fractional binary-on-decimal tails of
$e,f$. For gaps $1,9$ in that order, put
$$
        Z_i=A_i+B_i-B_{i+1}
        \equiv \Delta_i-(a-b)/9\pmod1 .
$$
The congruence uses $9B_i=f_i+B_{i+1}-B_i$. Thus $Z_i$ is triadic
modulo one, evolves by multiplication by ten, and stays in
$[-1/9,2/9]$. A triadic orbit of reduced denominator $3^s$ for
$s\ge3$ is a translated uniform grid of $3^{s-2}$ points. This
follows by cubing $10=1+9$ repeatedly to get
$v_3(10^{3^j}-1)=j+2$, so the powers fill the residues congruent
to one modulo nine. Such a grid cannot lie in an arc of length
$1/3$. Smaller triadic denominators give a fixed point. Hence
$Z_i$ is constant as a real number. Then
$e_i+f_i-f_{i+1}=10Z_i-Z_{i+1}$ is a constant integer. It is
either zero or one by averaging. In the first case $f$ is
nondecreasing, in the second nonincreasing. Either gives a
periodic tail, a contradiction.

## Why the normalized streams agree

Now $h=k$. Set $Z_i=A_i-B_i=(\Delta_i-(a-b)/9)/h$. This time
$|Z_i|\le1/9$. Its residues evolve by multiplication by ten and
after a finite cutoff their reduced denominator divides $7\cdot3^s$
for some $s$, since $h\le9$. The factor seven is impossible.
Indeed for $d=3^{\max(0,s-2)}$, the difference $Z_{i+d}-Z_i$
would have reduced denominator seven modulo one, since $10^d$
is one modulo $3^s$ and is not one modulo seven (order six).
Its circle norm is at most $2/9$, forcing residue $\pm1/7$.
At the next step its norm is $3/7$, impossible.

The triadic grid argument now makes $Z_i$ constant in
$\{-1/9,0,1/9\}$. An extreme value would make both bit streams
constant. Thus $Z_i=0$ and the binary streams agree on the tail.
It follows that $\tau-\sigma-(a-b)/9$ is both triadic and terminating
modulo one, hence zero. Starting from one exceptional translate
with digits $a,a+h$, replacing its digits by $j,j+h$ throughout
the tail is exactly a translation by $(j-a)/9$ modulo terminating
decimals. More explicitly, after shifting past the cutoff the new
tail equals the old tail plus $(j-a)/9$ and lies strictly between
zero and one. This produces every label in (1). The agreement of
the bit streams preserves the recurrent pair counts.

## A quantitative restriction on π

Use the unmarked-band consequence of Anderson's Theorem 4 in
[the common multiplier argument](20261227-common-multiplier.md). Fix $0<\beta<1$, put
$I=[\lceil N^{(1+\beta)/2}\rceil,N)$ and
$G(N)=(\log N)^{3/2}/\log\log N$. For all sufficiently large $N$,
simultaneously for all $3^A\le N^\beta$, consider the translates
$\pi+j/3^A$. Select the two most frequent digits for each on $I$,
breaking ties arbitrarily. Mark the translate if the third digit
count is below $c_\beta G(N)$ for a sufficiently small positive
constant.

All the marked translates belong to a **single** set of the form
(1), with the indicated labels matching their selected menus.
In particular there are at most nine of them, independently of
the level. The inclusion need not be equality. The set may
depend on $N$. The simultaneous statement uses nesting of the grids.

**Proof.** The cited construction with $X=N^{1-\beta}$ supplies
$\gg_\beta G(N)$ disjoint intervals of $1024U$ starts in $I$
with $U\ge160N^\beta$, allowing different $U$ on different intervals,
such that throughout each one
$$
     \|m10^i\pi\|>10^{-6U}\qquad (1\le m\le10^{8N^\beta}).
$$
Use the same unmarked bands, packing intervals of $1024U$ rather
than $24U$, which costs a constant factor since the number of
units of length $U$ per band tends to infinity. Any two marked
translates have a common interval where both selected menus hold
at every position, because their combined number of off-menu
positions is below $16c_\beta G(N)$.

Let $q$ be the reduced denominator of the difference of these
translates. If $q\ge81$, its orbit visits at least nine distinct
first digits during any $q/9$ consecutive steps, by the grid
calculation above. But two two-letter inputs give at most eight
possible first digits of their difference, from four signed
differences and the two borrow values. This is impossible.

For $q\le27$, use a graph with states $\Delta\in(-1,1)$ whose
fractional part belongs to the orbit of the difference. There
are at most $2q\le54$ states. Join states by the labelled edges
$\Delta'=10\Delta-(d-e)$ with $d,e$ in the two menus. If the menus
and difference are incompatible with (1), every cyclic strongly
connected component is a simple cycle, counting parallel edges.
Indeed branching within a component gives uncountably many paths
from a common initial state by independently choosing two distinct
first-return loops. Their two digit streams have the prescribed
difference by telescoping. Some stream pair is irrational since
only countably many rational pairs have decimal expansions and a
pair of streams fixes the path from that state. Applying the
qualitative result gives equal gaps and a difference of denominator
dividing nine with the required label alignment. This contradicts
incompatibility, since differences with denominator dividing nine
are fixed under multiplication by ten.

The common interval would therefore contain a segment of more than
$12U+54$ consecutive edges on one cycle of period $p\le54$, since
a walk cannot revisit a component. Repeated digits of the first
translate on that segment give
$$
 \|3^A(10^p-1)10^i\pi\|\le3^A10^{-12U}
$$
at the segment start $i$, violating the band estimate. Thus every
pair of marked translates has the same gap and the same value of
$\tau-a/9$ modulo one. This proves the claimed inclusion.

## What moving exceptions say about the original stream

If a translate of reduced denominator at least 27 is marked at
arbitrarily large scales, then π has at least three recurrent digits.
Otherwise zero would be marked at every sufficiently large scale,
incompatible with that translate by (1).

There is a stronger consequence if the reduced denominators $q$ of
some marked translates tend to infinity along a sequence of scales.
On that sequence, for every fixed $\ell$ and word $w$ of length $\ell$,
the proportion of starts in $I$ displaying $w$ in **π itself** has
upper limit at most $2/5^\ell$. Thus at least
$\lceil5^\ell/2\rceil$ length-$\ell$ words recur for every $\ell$.

Indeed discard the last $\ell-1$ starts and those whose translated
block encounters an off-menu position. This removes
$O(\ell(1+G(N)))=o(|I|)$ starts. When the original word is $w$,
the translated block has at most $2^\ell$ possibilities, so the
block of their difference has at most $2^{\ell+1}$ possibilities,
including the two borrow values. The difference runs through its
uniform grid of $q/9$ points in every period. Each specified
length-$\ell$ cell receives at most $(q/9)10^{-\ell}+1$ visits in
a period, and the final incomplete period costs $O(q)=o(|I|)$.
The claim follows since $q\to\infty$. No such sequence of marked
translates is asserted.

### Exceeding the alphabet product bound

At every sufficiently large scale with a marked translate of
sufficiently large reduced denominator $q$, the $(5^\ell+1)$-st
largest count of length-$\ell$ words of π on $I$ is
$\gg_{\beta,\ell}G(N)$ for each fixed $\ell$. Thus moving
exceptions of unbounded denominator would give at least **six**
recurrent digits. The thresholds can depend on $\beta,\ell$.

Otherwise let $A$ be the $5^\ell$ most common words of π and $B$
the $2^\ell$ words on the marked alphabet. Choose a common interval
of $1024U$ positions with all internal length-$\ell$ blocks in
the respective menus. The count of spoiled intervals is at most
$8c_\beta G(N)+(10^\ell-5^\ell)c_{\beta,\ell}G(N)$ when the next
word count is below $c_{\beta,\ell}G(N)$. Take both constants
sufficiently small. Use the full cutoff $10^K$ of the cited
unmarked bands. In their notation
$K=\lfloor P_*/(2JU_h)\rfloor\ge N^{(1+\beta)/2-o(1)}$, so
$N^\beta=o(K)$ and $U\ge20K$.

Read in steps of $\ell$ and put $b=10^\ell$. There are exactly $b$
choices in $A\times B$. If two distinct strings of $s$ such pairs
for some $s$ give the same integer difference of the concatenations,
then at length $ms$ the number of possible difference blocks modulo
one, including a final borrow, is at most $2(b^s-1)^m$. For a fixed
large $m$ this misses a cell among the $b^{ms}$ cells. Yet the
difference orbit at step $\ell$ runs over a translated uniform grid
of size $q/(9\gcd(q/9,\ell))$ by the valuation formula above. For
large $q$ it must visit every such cell inside the interval with
room for the blocks. There are finitely many menus for fixed $\ell$,
so the cutoff is uniform whenever such a collision exists.

Otherwise put $P=q/9$. Sample the real difference state every $P$
aligned blocks. There are at most two states since its residue is
fixed. Between any two states there is at most one path of any
given length, since its endpoints determine the integer difference
of the concatenations. Hence each cyclic component is a simple
cycle, and a walk crosses between components at most once.
A segment of more than $12U+2\ell P$ digits is periodic with
period at most $2\ell P$, since $\ell P=o(K)$. Applied to π itself,
this contradicts the band inequality with multiplier $10^p-1$ for
that period $p$. This proves the stronger bound.

The argument leaves genuine ambiguity at zero. The sparse example
$9\sum_{j\ge1}10^{-2^j}$ has just the singleton exception at zero.
An irrational whose tails are dense has no exception, since a
two-letter translate would confine the original limiting tails to
a finite union of translated two-letter Cantor sets. The nonzero
triadic translates alone cannot distinguish these two cases from
their exceptional indicators.
