# Positive shifts to within a constant of twice the logarithm

**Label** — `proof sketch`, with the same repeated-coefficient
input from Darling's Theorem B as the
[adaptive grid](20261227-adaptive-grid.md). All logarithms are
decimal unless indicated. For each fixed integer $G\ge1$ there is
a constant $C_G$ such that, for all large $N$ and all integers
$$
             1\le k\le 2\log N-C_G ,
$$
every open decimal cylinder of length $10^{-k}$ contains a sum modulo
one of exactly $9k$ values $x_i=\{10^i\pi\}$ at distinct starts in
$[N,2N)$ spaced by at least $G$. For each fixed $\eta>0$ the starts
may even be restricted to a set of at most $N^\eta$ positions fixed
before the target, allowing the additive constant to depend also on
$\eta$. No linear bound on this set is claimed here.

The changes are to obtain linearly many distinct prefixes from a
single interval, charge the loss from small children only when
branching saves shifts, and round each block with its own common
translation. In particular we need only **constant** extra precision.

## Conflicts and rounding

By the [longer-word result](20261227-longer-shifts.md) assume
$k>(7/6)\log N$. Put $B=432G$. Choose a fixed positive integer $c$
with $10^c>100(8B+9(c+1)+32)$ and put
$$
                  D=k+c,\qquad R=9(c+1).
$$
Use $16B+2$ comparable consecutive intervals trimmed by $G$ at
both ends. Set aside one interval $J$ and one for padding. The
others form two pools of $8B$ intervals each.

In the first pool test for two different starts in the middle
third with identical length-$D$ prefixes. Each success gives a
single-shift conflict of depth $D$ by moving the two starts
backwards together until the preceding digits differ. The second
pool similarly supplies a two-shift conflict in each interval,
using two separated subintervals as in the
[two-shift construction](20261227-longer-shifts.md#two-shift-conflicts-and-the-grid-orders).
Indeed each interval supplies at least $\kappa_G N^2$ pairs for
some $\kappa_G>0$. Take $C_G$ large enough that
$10^D\le10^{c-C_G}N^2<\kappa_G N^2$. Both backward searches
terminate within a sufficiently small fixed multiple of $N$ steps
by the two- or four-term separation bound, leaving room for
$4k+10$ additional steps.

Use the [median chain](20261227-adaptive-grid.md#a-chain-of-grid-orders)
on the first pool if all its tests succeed, and otherwise on the
second. In the first case every binary choice costs one shift,
in the second two. In either case we have a translated grid of
final order $10^D\le M<10^{D+1}$ once the successive quotients
are filled. The chain has at most $4k+10$ steps and at most two
runs of constant ratio $b=2,5,10$, counting a two-five cycle as
one ten. Write $H_m$ for the subgroup of order $m$ on the circle.

The same [spacing assignment](20261227-adaptive-grid.md#spacing-and-precision)
works for all requested binary slots. In each pool interval at
most nine use any one physical level $j$ and the adjustment costs
at most $10^{-D-j}$ per slot. The total error of the binary slots
is therefore at most $8B10^{-D}$ by summing geometrically.

For any separate interval with $A$ distinct length-$D$ prefixes
choose one start per prefix, then keep a largest residue class
of starts modulo $G$. Round down to the marks
$\lfloor M x_i\rfloor/M$, retaining one start per distinct mark.
At least $A/(2G)$ remain because the mesh is at most $10^{-D}$.
All these starts are already mutually spaced.

## If every first-pool interval has a repetition

By the [coverage or many words alternative](20261227-longer-shifts.md#a-choice-between-coverage-and-many-words)
applied in $J$, either the theorem already holds or we have
at least $N/(2Gk^2)$ distinct marks from $J$. The alternative
applies at depth $k+c$ since $c\ge5$ and its word-count
hypothesis needs bounds only through length $k+5$.

The full binary cost of each step is at most $9\log b$.
For $b=2,5$ or a split ten the saving is at least one.
If there are at least $R$ such steps we are done, since
$9\log M-R\le9k$. Otherwise we find $R$ ordinary tens saving
one each.

Read the chain backwards from $H_M$, at each step from $H_{mb}$
to $H_m$ following a most populated child coset among the $b$
children of the current coset. Let $d$ be the number of children
with at least $R+1$ marks, or one if there are none. Then
$n\le d n'+10(R+1)$ for parent and selected child sizes $n,n'$.
Iteration to singleton marks gives
$$
 \prod d\ge \frac{N}{2Gk^2(1+10(R+1)(4k+10))}.
$$
If fewer than $R$ ordinary tens had $d\ge3$, the product would
be at most $10^{2R}2^{D+1}$, impossible since
$2\log 2<1$ and $k\le2\log N$.
At each of $R$ such tens choose a single slot with three options,
one from each of three large children. Their classes in the
quotient are distinct, so seven generator choices fill the
quotient, at total cost eight. Reserve from the root downwards.
Each earlier slot uses at most one mark in any current child,
so no start need be repeated. The rounding error is at most $R/M$.

## If some first-pool interval has no repetition

Use the middle third of such an interval for single shifts.
There are now $\gg_G N$ distinct marks. The full binary cost
per step is at most $18\log b$.

Again read the chain backwards. With $n$ remaining marks in the
current coset, test consecutive lengths $s$ in the current run,
subject to $Q=b^s\le n/10^8$. If the first test is impossible
stop the selection, using binary choices on all remaining levels.
Count a child coset as large at this test if it has at least
$10^{-4}n/Q$ marks. Write $d$ for the number of large children.
Stop the block at the first density drop $d/Q\le3/4$, or at the
last permitted test if no drop occurs. Every child large at an
earlier test has a large descendant since the threshold divides
by $b$ at each refinement.

If only one child is nonempty, use the full binary cost and
continue with all $n$ marks. Call all other blocks active.
At an active drop the block can be filled at cost
$$
                     18\log(Q/d)-1/10.                 \tag{1}
$$
Indeed for $d\ge2$ the [block cost proof](20261227-adaptive-grid.md#filling-several-levels-at-once)
already has this slack. In the one-step table the smallest slack
for $d\ge2$ is $18\log(10/4)-7>1/10$. For several steps use
$18\log(4/3)-2>1/10$, concavity of $18\log t-2t$ on $[2,8]$
and $18\log 8-16>1/10$. If $d=1$, this is a one-step drop.
The ordinary binary supply suffices with slack except at an
unsplit ten. There take one single-shift slot with one option
in the large child and one in any other nonempty child.
Their two distinct classes plus eight binary generators cover
the quotient at cost 17.

Without a drop pay two shifts. If the size bound forbids the
next length, finish the selection after this block, since
$n<10^8 bQ=O(d)$. Otherwise a run ends. There are thus at
most two blocks without a drop.

Reserve representatives immediately. The linked proof needs at
most 16 single-shift slots in a block, with at most one option
per child per slot. Each large child contains at least $10^4$
available marks. The one exceptional small child above supplies
only one option. Follow a largest child, removing its used marks.
New size $n'$ before the phase restriction below satisfies
$$
 n'\ge(1-10^{-4})n/d-16\ge0.9998\,n/d ,
$$
since $n/d\ge10^8$. Inactive blocks have $d=1,n'=n$.
All later choices therefore avoid every earlier reservation.

### Keeping the rounding errors summable

When $j$ active blocks have been completed, keep the phases
$\{Mx_i\}$ of all remaining marks inside one dyadic interval of
depth $h_j=\lceil 2\log_2(j+1)\rceil$. Initially this is automatic.
Whenever the depth increases, bisect the current phase interval
one level at a time and keep the more populated half among the
remaining marks. Thus with $A$ active blocks the entire cost in
the size inequalities is a factor at most $2^{h_A}\le2(A+1)^2$.

In active block $j+1$, add the left endpoint of the current
phase interval divided by $M$ to every rounded mark used there.
This only translates the grid. The error in any selected slot
is at most $1/(M(j+1)^2)$, so the total error in single shifts
is at most $32/M$.

At the end of the chain at most one mark remains. A failed
first test leaves $O(1)$ marks, and at the early finish we
already have $n=O(d)$ for the last block. Multiplying the
size estimates gives
$$
 \sum\log d\ge\log N+A\log(0.9998)-2\log(A+1)-O_G(1).
$$
By (1) the total cost is therefore at most
$$
 18\log M-18\log N
 -(1/10+18\log(0.9998))A+36\log(A+1)+O_G(1)
 \le 18k-18\log N+O_G(1).
$$
Here the coefficient inside parentheses is positive. Enlarge
$C_G$ so this bound is at most $9k$.

In either case pad to exactly $9k$ using fixed spaced starts
in the reserved interval. The grid gap is at most $10^{-D}$
and the total error is at most $(8B+R+32)10^{-D}$. Every target
trimmed by that error at each end still contains a grid point,
so the actual hit is strict.

For the optional restriction on candidate starts, cap every block
length also by $\ell=\lfloor(\eta/2)\log N\rfloor$. This adds at
most $(4k+10)/\ell=O_\eta(1)$ blocks without a drop. The cost
bound increases by only $O_\eta(1)$, since each such block costs two
and forgoes at most one charge of $1/10$ in (1). Each single-shift
slot needs at most $10^\ell$ representatives. The total set of
starts has size $O_G(k10^\ell)\le N^\eta$ for large $N$, and the
earlier coverage alternatives already give a set of size $O_G(k)$.
