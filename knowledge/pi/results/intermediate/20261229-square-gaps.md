# Two recurrent decimal alphabets across the square

**Label** — proof sketch. Use the integer Subspace Theorem input of
[change alternative](20261229-change-alternative.md). The stronger
numerical rates below use Anderson's Theorem 4 as in that note.
Write $F(X)=1+D_1(\pi,X)$, $H=\lfloor\log_2 X\rfloor$,
$G=H^{3/2}/\log H$. Suppose, on unbounded scales, that
$$
                 F(X)=O(H^2/\log H).                           \tag{1}
$$
Under Anderson one can instead take $F(X)\le c H^{5/2}/\log^2 H$
for a sufficiently small constant $c>0$.

If both $\pi$ and $\pi^2$ have just two recurrent decimal digits,
at least one of the two digits of $\pi$ must be divisible by three.
Write $g$ for the positive difference of its two digits and
$\{p,p+d\}$ for those of $\pi^2$, $d>0$. Necessarily

| $g$ | 1 | 2 | 3 | 5 | 6 |
|---|---|---|---|---|---|
| $d$ | 2 | 8 | 2 | 5 | 8 |

For $g=1,2,5$ the unique input digit $a$ divisible by three
accounts for all but $O(F(X)^3)$ of the first $\lfloor X/3\rfloor$
places. One has $p=0$ if $a=0,9$, and $p\in\{1,4,7\}$ if $a=3,6$.
There is no restriction on adjacency or either letter count in the
hypothesis. In particular **an eventual alphabet $\{0,9\}$ and just
two recurrent digits in the square force
$F(X)=\omega(H^2/\log H)$**. Under Anderson they force
$F(X)\gg H^{5/2}/\log^2 H$.

## Completing the square to a cube modulo three

Here is a separate elementary bound. Put $B(N)=\#\{i\le N:3\nmid d_i\}$
for the fractional digits of $x=\pi$ numbered from one, and let
$V(X)$ be the ninth largest of the ten digit counts through $X$
in $x^2$. Then
$$
         B(\lfloor X/3\rfloor)\ll F(X)\big(V(X)+F(X)^2\big). \tag{2}
$$
In particular, if all recurrent digits of $\pi$ are units modulo three
and fewer than nine digits recur in the square, then
$F(X)\gg X^{1/3}$ on every large prefix.

Use the series $P$ of [power grid](20261229-power-grid.md),
with coefficients $9\lfloor x\rfloor+d_1$ at zero and
$d_{i+1}-d_i$ at $i\ge1$. Write
$Z_n=[z^n]\left(P^2/(1-10z)\right)$. By Frobenius
$$
 [z^n]\left(P\sum_{j\ge0} Z_jz^j\right)
 \equiv [z^n]\frac{P(z^3)}{1-z}
 \equiv d_{\lfloor n/3\rfloor+1}\pmod3 .
$$
Thus $3B(\lfloor X/3\rfloor)$ is at most $F(X)$ times
the number $A$ of $0\le n<X$ with $3\nmid Z_n$.

Between successive nonzero coefficients of $P^2$, the fractions
$Z_n/81$ modulo one with $3\nmid Z_n$ follow one of six nine-cycles.
Each cycle visits nine distinct digit cells. These are the rotations
of $012345679$, $049382716$, $086419753$ and their digitwise
complements. Some cycle accounts for at least $A/6$ starts.
Discard incomplete cycles and starts where
$|81\cdot10^n x^2-Z_n|\ge1/10$. The total loss is $O(F(X)^2)$
by the coefficient and tail bound (3) of the power grid proof with
exponent two. For this estimate through $X-1$ only changes at
positions below $X$ enter $F$, and at most $v+1$ new ones enter
through $X+v$. Every retained start follows its grid digit, as the
distance to the nearest digit boundary is at least $1/810$.
Consequently $V(X)\ge A/54-O(F(X)^2)$, proving (2).
For the rest assume the two recurrent alphabets in the statement.
Then $V(X)=O(1)$ and (2) proves the assertions concerning $B$.

## Sites and isolated sums

We specify the part of [change alternative](20261229-change-alternative.md)
used below. Work with $p=1$ there, $y=\pi$, on the good bands
$[N,2N)$ with $N=2^j$ and $\lceil 3H/4\rceil\le j\le H-4$.
Use any sufficiently large fixed dyadic $h$ under (1), or dyadic
$h\asymp\kappa\sqrt H/\log H$ under Anderson. There are $\gg H$
bands, and every interval of $3U$ positions there, $U=N/h$,
contains a change. Use tiles of length $16U$, selecting one change
in the first $8U$ per tile with preceding gap $>N/H^4$.
As in that proof the first and last $3U$ of this half supply two
changes at distance at least $2U$, and $2U/F(X)>N/H^4$.
The next change after the selected one can always be found inside
the same tile. There are $\asymp hH$ tiles.

Take any positive fixed fraction of the tiles. From each choose a
change with preceding gap $>N/(C H^4)$ for any fixed $C\ge1$.
For $\gg h^2H^2$ pairs of these tiles the chosen sites
$m,n$ from scales $J,N$, $J\le N/H^6$, satisfy both exclusions (2)
of that proof with
$$
            s=m+n,\qquad W=\lfloor J/(2C H^4)\rfloor .
$$
That is, no change lies in $[n+J/H^5,n+4J]$ and no two changes
below $n$ sum into $[s-W,s+W]$. The same count holds for a fixed
finite list of choices made simultaneously, including choices
depending on whether a site is the smaller or larger one.
Indeed nearby scales cost $O(h^2H\log H)$. For each choice the
two exclusions cost $O_C(hF(X)\log H)$ by the covering count,
replacing $H^4$ in the gap and covering widths by $C H^4$.
The ratios change only by fixed factors and $J/H^5=o(W)$.
A union bound works by taking $h$ sufficiently large in (1),
or $c$ small under Anderson. We can also use the union of a
bounded number of choices per tile in those counts. Distinct sums
for each choice are separated by a growing power of $X$.

For $u_i=d_{i+1}-d_i$ put $U_i=\sum_{r\ge0}u_{i+r}10^{-r}$.
The isolated sum formula gives, at $l=s+2-16$,
$$
 10^l\pi^2\equiv v/81 +2g^2\,10^{-16} W_m W_n
                      +O(10^{-W/2})\pmod1,                  \tag{3}
$$
for $0\le v<81$ an integer, when the two changes have the same
direction. Indeed multiply the signed formula (4) of that proof
up to shift $l$ and divide by 81. Here
$$
 W_i=1+\sum_{j\ge1}\mathbf1_{d_{i+1+j}=d_{i+1}}10^{-j},
 \qquad U_i=\pm (9g/10)W_i
$$
by telescoping. Choose the most frequent of the 64 colors given by
direction and the first five bits of $W_i$. Apply the count to that
fraction of tiles with the original selected sites.

## The finite test

The correction in (3) is positive and at most $201\cdot10^{-16}$
eventually. If $9\nmid v$, already the first nine digits of $v/81$
use at least three symbols, and the distance to the next boundary
at this precision is at least $10^{-9}/81$. Thus $v=9p$,
$0\le p\le8$, with $p$ present in the square. For either tail use
$Z=10^5$ and $W_i\in[t/Z,(9t+1)/(9Z)]$ with the common prefix $t$.
Drop twelve digits from (3) and read the following nine.
The possible integers, padded with leading zeros, are bounded by
the floors of
$$
 \frac{9p\cdot10^4 Z^2+2g^2(9t)^2-1}{81Z}
 \quad\text{and}\quad
 \frac{9p\cdot10^4 Z^2+2g^2(9t+1)^2}{81Z}.
$$
The minus one permits an arbitrarily small negative error at an
integer endpoint. At the upper bound the next strictly larger
integer is at distance at least $1/(81Z)$. There is no wrap.
Run `python workflows/experiments/pi_square_gaps.py` with assertions enabled.


The sets are empty for $4,7,8$. For $1,2,5$ they consist of
$(d,100000,2)$ with $d=2,8,5$ respectively. For $3,6,9$ they
consist of $(d,111111,2)$ with $d=2,8,2$ respectively.
In particular $p$ is the smaller digit of the square.

For $g=1,2,5$ we can identify its possible values. Beyond a fixed
cut $L$ ending in $a$ write $\pi=u\pm g\sum_{i\in A}10^{-i}$
with $u=10^{-L}(\lfloor10^L\pi\rfloor+a/9)$ and $A$ the positions
after $L$ of the other letter. Look at the same shift $l$ in (3).
All runs of the other letter through $X/3$ have length
$O(F(X)^3)=o(W)$ by (2). The gaps before $n,m$ therefore consist
of $a$ and each chosen change starts a run of the other letter.
There are no members of $A$ in $[s-W,s+W]$ by the large
change-free interval and (2). Every pair of members summing into
$[l+1,s+W/2]$ belongs to runs whose starting changes sum into
$[s-W,s+W]$, hence after reordering those changes are at least
$n,m$ respectively by the two exclusions. Conversely the two
orders of all members $n+1+q,m+1+r$ in range are present with
$q,r\ge0$. This recovers exactly the term in $W_mW_n$ up to
$o(1)$ by geometric decay. Earlier quadratic terms are integral.
The phase from $u^2$ and the earlier linear terms is zero for
$a=0,9$, and for $a=3,6$ it is $p/9$ with $p\in\{1,4,7\}$,
since $u$ then has denominator $3\cdot10^L$ before reduction
with numerator prime to three. Later linear terms are negligible.
This identifies the phase in (3), proving the further restrictions.

## The endpoint alphabet is impossible

There is a direct strengthening for $\{0,9\}$. Under (1) even
$O(H)$ interior digits through $X$ suffice for the following
alternative. At these scales either some word $01c$, $6\le c\le9$,
occurs $\omega(H^2)$ times in $\pi^2$, or both $0200$ and one
of $97,98$ do. Precisely, the maximum of the first four counts
and the minimum of the $0200$ count and the larger of the last
two counts, taking the larger alternative, is $\omega(H^2)$.
Under Anderson allow at most $c_0G$ interior digits for sufficiently
small fixed $c_0$, and replace $\omega(H^2)$ by $\gg G^2$.
Each outcome forces a third digit in the square with that count.
There is no hypothesis on its alphabet in this argument.

Put $b_i=\mathbf1_{d_i=9}$ and write
$$
 \pi=\lfloor\pi\rfloor+b_1+\sum_{i\ge1}e_i10^{-i},\qquad
 e_i=d_i-10b_i+b_{i+1}.
$$
The support of $e_i$ through $X-1$ has size at most $F(X)$
plus the interior digit count. Omit tiles with an interior digit
in the tile or its one-place extension on either side, leaving
$\gg hH$ tiles by the same choices of $h,c_0$. On those tiles
the support consists precisely of changes. Repeat the preceding
selection and exclusions with this enlarged count and the actual
support of $e_i$. At a chosen site $i$ let
$$
 E_i=\sum_{r\ge0}e_{i+r}10^{-r}
       =d_i-10b_i+\{10^i\pi\}.
$$
An upward change has $0.9\le E_i\le1$, a downward one has
$-1\le E_i\le-0.9$. With $s,W$ as above the same signed
convolution, now with no denominator, gives
$$
           10^{s-2}\pi^2\equiv 0.02 E_m E_n
                    + O(10^{-W/2})\pmod1.                  \tag{4}
$$
For equal signs the first four digits give an integer from
$0161$ to $0200$, and for opposite signs the first two are $97$
or $98$.

Separate tiles by whether the next change after the selected site
is less than $N/(100H^4)$ places away. If at least half the tiles
have this short gap, choose a common direction on at least half
of those and use the original sites with $C=1$. At the smaller
site $m$ the next change at distance $r<J/(100H^4)$ gives
$1-|E_m|\ge0.9\cdot10^{-r}$. Thus the positive value in (4)
is strictly below $0.02$ even with its error. Every pair yields
$01c$ as claimed.

Otherwise on at least half the tiles both directions are available
with preceding gap $>N/(200H^4)$, by using the next change too.
Use $C=200$ and impose the exclusions together for upward-upward
and upward-downward choices. The negative products give $97$ or
$98$. The positive products either supply $\gg h^2H^2$ occurrences
of one $01c$, or that many of $0200$. Within each choice the sums
are separated. This proves the alternatives, sending the fixed $h$
to infinity after the lower limit in (1). It excludes the last
case $g=9$ of the finite test.

These are restrictions across two degrees. They leave the third
recurrent digit of $\pi$ itself undecided.
