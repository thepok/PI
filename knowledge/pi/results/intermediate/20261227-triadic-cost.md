# Three-digit menus for triadic translates

**Label** — `proof sketch`, conditional on the integer checks in
[the C++ check](../../../../workflows/experiments/pi_triadic_cost.cpp).
Count triadic translations in $\mathbf Z[1/3]/\mathbf Z$, so that
integer differences are ignored. Let $E(z;I)$ be the count outside the three most
common digits of $z$ on a consecutive interval $I$ of $N$ fractional
positions. The difference of two streams is especially restrictive
when the two alphabets have product nine.

## A linear bound

For any real $x$ and any reduced triadic fraction $\tau=r/q$ with
$729\le q\le N/10$,
$$
           E(x;I)+E(x+\tau;I)\ \ge\ N/31.                 \tag{1}
$$
This also holds for $q=243$ except when $r\equiv\pm2\pmod9$.
Consequently among **all** the triadic translates of denominator at
most $N/10$, at most 81 have $E<N/62$ on $I$.

In particular, at each such scale, either the fourth most common
digit in π occurs at least $N/434$ times or the same lower bound
holds simultaneously for **every** translate in (1). For a single
fixed such translate with at most three recurrent digits, the fourth
most frequent digit in π would occur at least $N/217$ times on every
sufficiently late interval of length at least $10q$. The existence
of a translate with that property is not asserted.

## The difference automaton

Denote the two streams by $z,z'$, choosing the sign so
$z-z'=\tau\bmod1$. Put $\delta_i=\{10^i\tau\}$ and
$d_i=\lfloor10\delta_i\rfloor$. For some $e_i\in\{0,1\}$ the
difference of the fractional tails is $\delta_i-e_i$. Thus the
digit difference at position $i$ is exactly
$$
                 d_i-10e_i+e_{i+1}.
$$
For menus $A,B$ of size three put $D=A-B$. Give the step
$e_i\to e_{i+1}$ cost zero if this difference is in $D$, one
otherwise. The cost on the actual path is bounded above by the sum
of the two off-menu counts. There are 3,599 distinct difference
sets from the $120^2$ ordered menus.

For $q=3^s$, $s\ge3$, the $\delta_i$ run around a translated
uniform grid of $P=q/9$ points. This follows from
$v_3(10^{3^j}-1)=j+2$ as in the [two-digit analysis](20261227-triadic-translates.md). It suffices
to test the three numerators $1,2,4$. Negation swaps the two streams
and each cyclic shift of a numerator orbit is just a phase change.

For fixed $D$ combine the two-by-two cost matrices for one period by
minimizing over the intermediate states, obtaining $C$. The minimum
mean cost per period is
$$
             \min(C_{00},C_{11},(C_{01}+C_{10})/2).
$$
Indeed all closed walks in the two-state period graph are unions of
these cycles. This mean is independent of the starting phase, since
closed walks of one or two periods can be rotated. Out of any number
of period steps at most one step remains after removing cycles.
Here are the minimum means over the menus, divided by $P$.

| $q$ | 1 | 2 | 4 |
|---:|---:|---:|---:|
| 243 | 2/54 | 0 | 2/54 |
| 729 | 12/162 | 14/162 | 12/162 |
| 2187 | 32/486 | 36/486 | 36/486 |
| 6561 | 118/1458 | 120/1458 | 116/1458 |
| 19683 | 354/4374 | 366/4374 | 356/4374 |

Outside the stated exception these are at least $1/30$. The
incomplete period and the possible remaining step cost less than
two periods of the lower estimate. Hence the total is at least
$(N-2P)/30>N/31$ when $N\ge10q$.

For $q\ge59049$ take all 1000 three-digit words $w$ in the rational
difference. For each, let $f_D(w)$ be the minimum cost of three
steps with free end states. The integer check gives
$\min_D\sum_w f_D(w)=120$. Every three-digit word occurs at least
$\lfloor P/1000\rfloor$ times per period on the uniform grid.
Sum the bound over sliding triples starting at the first $N-2$
positions and divide by three. The resulting cost lower bound is
$$
 \frac{120}{3}\left\lfloor\frac{N-2}{P}\right\rfloor
              \left\lfloor\frac P{1000}\right\rfloor
 \ge .04(N-2-P)(1-1000/P)>N/31
$$
since $P\ge6561$ and $N\ge90P$.

For the count of marked translates, any two have difference of
denominator dividing 243 by (1). After subtracting one of them
write them as $j/243$. The distinct residues of $j$ modulo nine
have differences only in $\{2,3,6,7\}$. There can be at most three
such residues. In a single class modulo three this is immediate.
If two classes occur, any pair crossing them is forced to have a
specific difference $2$ or $-2$ depending on the order of the
classes. Each then contributes at most one residue. Hence at most
$3\cdot27=81$ translates are marked.

## A single coset for irrational tails and for rare finite defects of π

If $x$ is irrational, all the triadic translates with at most three
recurrent digits lie in a **single coset of the subgroup of order
81**, even with no denominator cutoff. The order 81 of the containing subgroup is sharp. This does not
establish that all 81 members of one coset can be exceptional.

Only $q=243$ remains. For this test use each ordered menu separately,
retaining multiplicities of digit pairs giving the same difference.
For each numerator form a two-state graph of complete zero-cost
periods, counting paths up to multiplicity two. For $q=243$ the
integer check finds no branching strongly connected component for
any menu. Every infinite path therefore follows a cycle on a tail,
forcing periodic digits, contrary to irrationality. At $q=81$ the
numbers of ordered menus admitting such branching are 54, 84 and 104
for $r=1,2,4$ respectively. A branching component yields uncountably
many paths by concatenating two different first-return loops.
The telescoping identity gives the prescribed difference modulo
one, and a pair of digit streams fixes the path for a fixed initial
state. Thus some pair is irrational, showing sharpness in order.

For π take $I=[\lceil N^{(1+\beta)/2}\rceil,N)$ as in the
[two-digit analysis](20261227-triadic-translates.md#a-quantitative-restriction-on-π) and $0<\beta<1$. Conditional on the
unmarked-band input there, all translates of denominator $\le N^\beta$
with $E<c_\beta G(N)$ on $I$ lie in a single such coset for large
$N$, where $G(N)=(\log N)^{3/2}/\log\log N$. Indeed for two such
translates (1) excludes denominators at least 729. For difference
denominator 243 use a common interval of $1024U$ clean starts from
the proof in that note, choosing $c_\beta$ sufficiently small.
The two-state period graph just tested forces a segment of length
more than $12U+54$ periodic with period $p\le54$ because there can
be at most one component change. Phase alignment costs at most
26 digits at either end. Clearing the first translate's denominator
$Q\le N^\beta$ gives
$\|Q(10^p-1)10^i\pi\|\le Q10^{-12U}$ at the segment start $i$,
contrary to the cited bound. The coset may change with scale.
Thus even at difference denominator 243, a sequence of such rare
defects would give four recurrent digits of the original π.

The check uses C++17 and can be run with
`g++ -std=c++17 -O3 workflows/experiments/pi_triadic_cost.cpp -o check-cost` followed by
the resulting executable. It uses no digits of π.
