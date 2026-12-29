# Fixed phases and the remaining seven-digit squares

**Label** — proof sketch with exact finite checks. Assume only three
decimal pairs recur in $\pi$, and the positions $A$ of the isolated
digit have distinct positive differences on a tail. Discard the prefix
and put $J(X)=|A\cap[1,X]|$. Let $h$ be the signed difference of the
isolated digit from the loop digit. The [seven-digit bound](20261229-marker-alphabets.md)
for $\pi^2$ improves as follows.

* For loop 0 or 9 and $|h|\in\{1,2,5\}$, **all ten** digits recur.
* In all other cases **at least eight** digits recur, with the possible
  exceptions below. The strings in the last column are the only
  possible sets of **three** missing digits, with order disregarded.

| Absolute jump | Phase numerator $p$ | Possible missing triples |
|---|---|---|
| 3 | 0 | 259, 269, 369 |
| 3 | 1 | 036, 037, 047 |
| 3 | 4 | 037, 158 |
| 3 | 7 | 036, 148 |
| 8 | 0 | 369 |

Here $p=0$ for loop 0 or 9. For loop 3 or 6 and jump divisible
by three, write the background $u=v/(3\cdot10^L)$ as in the
[phase calculation](20261229-marker-alphabets.md#fewer-phases).
Then $p=v^2\bmod 9$. The other cases for loop 3 or 6 are covered by
[three phases](20261229-three-phases.md), and the other six loops
already give nine digits by [square patterns](20261229-square-patterns.md)
and the [sparse subsequence](20261229-sidon-square.md).

Even in the table, seven recurrent digits in the square require
$$
      J(X)=O\big(X^{\log_2((1+\sqrt{1+4/m})/2)}\big),\qquad
      m=\begin{cases}1230 & |h|=3,\\76 & |h|=8.\end{cases}
$$
In particular $J(X)=O(X^{0.019})$ in **every** seven-digit case.
Each requires infinitely many instances of at least $m$ different
specified shifts of marker doubling, as detailed below. None of the
hypotheses on the tail of $\pi$ is known.

## Tests at one marker

Suppose the square eventually avoids a set $F$. For a late marker
$n$ let $s_i$ count ordered representations of $n+i$ by summands
in $A$ strictly below $n$. In any fixed offset range we have
$s_i\in\{0,2\}$ with at most one diagonal $s_i=1$ since marker gaps
diverge. Put $D=2h^2$. Read any fixed block of fractional digits
$d_i$ of $2h\pi+p/9$ from right to left. At carry $x$ choose $s_i$
and calculate
$$
      10x'+y_i=d_i+x+h^2s_i,\quad 0\le y_i<10,\quad y_i\notin F.
$$
Allow every initial carry $0\le x\le\lceil D/9\rceil$. By
[compactness at fixed offsets](20261229-marker-alphabets.md#fewer-phases)
the actual counts must eventually pass every fixed test of this form.
Here $x$ is the negative of the tail floor used there.

Give each earlier marker one slot per offset $i$. Each unit of $s_i$
spends a distinct slot, including just one for a diagonal. Indeed a
summand $b$ determines $n$ and its partner $a$ from $n-a=b-i>0$.
This also works with any nonnegative integer weights $w_i$ on finitely
many offsets. The total weighted cost through $X$ is at most
$J(X)\sum_i w_i$. Even a lower bound of **equality** per late marker
is impossible for nonzero weights. Only boundedly many units through
$X$ could be unused. Every marker in $(X,1.9X]$ needs at least one of
these units, by taking a smaller summand of a positively weighted
event. Their number tends to infinity by
[proportional intervals](20261229-reciprocal-markers.md#on-which-scales-must-the-reciprocal-contribute)
applied on arbitrarily many fixed subdivisions.

The checker uses the first 8400 certified reference digits. In the
strict test find five disjoint blocks of 100 places, each forcing,
in the absence of a diagonal, a single occupied offset or at least
two of three specified offsets occupied. Each gains at least one unit
over its number of specified offsets. The one exceptional block can
lose at most three units, giving a contradiction. To find the triples,
intersect occupied-position masks over suffix paths at each carry and
check extendibility by the prefix. For each vacancy at $i$, record
later positions $j$ always occupied given this vacancy. Three indices
all of whose pairs are recorded suffice. An impossible vacancy forces
a singleton.

For $|h|=3$ six further triples per sign and phase use the equality
test. Allow one diagonal throughout, retaining its use in the suffix
and the minimum needed in the prefix. Seek an offset with $s_i\ge1$
on every path, or indices $i<j$ where $s_i<2$ forces $s_j=2$.
For $|h|=7$ and $F=\{1,4,7\}$ the checker minimizes weighted cost on
five disjoint blocks with zero or one diagonal each. The weights and
positions are given in `check_seven`. For the positive sign the
supply per marker is 120 and demand at least $134-12=122$.
For the negative sign the figures are 584 and $648-60=588$.
Here the loss is the largest possible saving from one diagonal.

It remains to consider only the ten translations modulo ten of
$\{0,3,6\}$ for $|h|=3,7,8,9$. The background digit $p$ recurs.
Indeed on a subsequence $J(X)=o(\sqrt X)$, fixed neighborhoods
of all marker sums and linear terms have size $o(X)$. For $p>0$
the remaining fractional parts are uniformly close to $p/9$ at
sufficient distance from these sites. For $p=0$ use the positive
square-pattern assertion with terminating background.

## A Fourier constraint on sums of distinct markers

Let $z_s$ indicate sums of two distinct markers. For $0<r<1$ put
$$
 P(Z)=\sum_{a\in A} r^a Z^a,\quad J=\sum_{a\in A}r^{2a},\quad
 U=\sum_s r^{2s}z_s,\quad U_l=\sum_s r^{2s}z_s z_{s+l}.
$$
As $r\uparrow1$, counting unordered pairs gives $U=J^2/2+O(J)$.
For fixed $l>0$,
$$
 U_l\le (1/2+o(1))U.
$$
If equality holds to leading order for $l=1$, it does for **every**
fixed $l$. To see this take the Fourier coefficients $C_l$ of $|P|^4$
on the unit circle. The coefficients of $P^2$ are
$r^s(2z_s+\mathbf1_{s\in 2A})$, where $2A$ denotes doubled markers.
Thus $C_l=4r^lU_l+O_l(J)$ and $C_0=2J^2+O(J)$. The coefficients
$c$ of $|P|^2-J$ are bounded by one by distinct differences, with
squared norm $C_0-J^2=J^2+O(J)$. For $l>0$ we have $C_l$ equal to
the inner product of $c$ with its translate by $l$, plus $2Jc_l$.
Apply Cauchy. At equality the first translate differs from $c$ in
norm by $o(J)$, hence so does every fixed translate by telescoping.

## Reading the square away from linear terms

Write $\pi=u+h\sum_{a\in A}10^{-a}$ with $u$ as above or terminating.
In these fixed-phase cases $C=2hu10^L$ is an integer for large enough
$L$. After a finite prefix $u^2$ has the constant digit $p$. The
uncarried coefficients at late positions are
$$
 R_s=p+Dz_s+h^2\mathbf1_{s\in 2A}+C\mathbf1_{s-L\in A}.
$$
The carry $e_s=\lfloor\sum_{j>s} R_j10^{s-j}\rfloor$ is uniformly
bounded. Remove a finite prefix and sufficiently large fixed-radius
neighborhoods of $2A$ and $A+L$, losing weight $O(J)=o(U)$.
Elsewhere $R_s=p+Dz_s$ and $-\mathbf1_{p=0}\le e_s\le\lceil D/9\rceil$
by the geometric tail bound. Among the remaining graph tests $p>0$ implies $D=18$.
If the digits in $F$ have total weight $o(U)$ along some sequence,
discard these positions too. Thus away from weight $o(U)$ the
remaining runs read backwards follow the graph
$$
 e\longrightarrow\lfloor(e+p+Dz)/10\rfloor,\quad
 z\in\{0,1\},\quad (e+p+Dz)\bmod10\notin F.
$$
Drop edges outside directed cycles. This loses $o(U)$ weight because
there are boundedly many transitions between strongly connected
components per run. Charge them to the removed position immediately
before the run in increasing index order. Its weight is at least as
large. Fixed-size neighborhoods of discarded sites cost $o(U)$ too.

The checker computes transitive closure and verifies one of the
following impossible conditions for every graph exclusion.

1. In every component having a label 1, two successive zeros are
   forbidden. Then $U_j+U_{j+1}\ge U-o(U)$ for $j=1,2$ since each
   occupied position has at least one of these two followers.
   Thus both sums are equalities to leading order, and the weight
   of occupied positions with **both** followers is $o(U)$.
   Yet every adjacent occupied pair has an occupied predecessor
   one or two steps before it up to these negligible exceptions.
   Hence $U_1=o(U)$, a contradiction.
2. Every occupied position has an occupied neighbor. Then
   $2U_1\ge U-o(U)$, so equality holds to leading order and the weight
   of positions with both neighbors occupied and themselves occupied
   is $o(U)$. Outside a negligible set, ones occur in runs of exactly
   two. By the Fourier constraint $U_2=(1/2+o(1))U$. A pair at
   distance two must join the end of one doublet to the start of
   another. It yields two pairs at distance three, one between the
   starts and one between the ends. These are distinct over all
   such joins. Fixed shifts change weights by a ratio tending to
   one. This forces $U_3\ge 2U_2-o(U)$, a contradiction.

Thus in each graph exclusion the total weight of digits in $F$ is
$\gg J^2$. For example, with $p=0$ the digits 8 and 9 must each recur
when $D=98$, the digits 1 and 8 when $D=128$, and 1 and 2 when
$D=162$. These graph tests do not need the initial digits of $\pi$.

## The price of seven digits

For $|h|=3$ in the table choose disjoint consecutive offset pairs
$k,k+1$ with $d_k\in F$ and $2\le d_{k+1}\le7$. There are at least
1230 in each signed test. At a late marker $s_k+s_{k+1}\ge2$
except possibly for a single diagonal in this pair. Indeed with
both counts zero the carry into $k$ is zero and $d_k$ is forbidden.

For $|h|=8$ take each occurrence of 31 in the reference digits,
starting at $k$, and use the offsets $k,k+2$. Then $s_k+s_{k+2}\ge2$
unless $s_k=1,s_{k+2}=0$. The checker enumerates all ten values of
$d_{k+2}$, all three counts subject to the diagonal restriction and
all terminal carries from 0 to 15. There are 82 starting offsets
for $h=8$ and 76 for $h=-8$. The exceptional diagonal must be at
the **first** offset, so overlapping tests cause no duplication
of exceptional offsets.

For either test let $T$ be the possible diagonal offsets producing
a deficit, respectively $\{k,k+1\}$ or $\{k\}$. Define
$$
     D_T(X)=\#\{a\in A: 2a-t\in A,\ 2a-t\le X
                          \text{ for some }t\in T\}.
$$
At most $D_T(X)+O(1)$ of the slots at the two tested offsets
through $X$ are unused. At each late marker at least one unit is
spent even in the exceptional case. Every marker in $(X,2X-8400]$
therefore uses at least one such earlier slot. This gives
$$
     J(2X)-J(X)\le D_T(X)+O(1).
$$
The left side tends to infinity, so for each test at least one of
its possible shifts occurs infinitely often. The sets $T$ are
disjoint and the corresponding parents are disjoint up to finitely
many exceptions, since two children of one parent have bounded gap.
Thus $m(J(2X)-J(X))\le J(X/2)+O(1)$. Absorb the bounded error by adding a fixed
positive constant to $J$. On dyadic scales the resulting sequence
is bounded above by the recurrence $v_{l+1}=v_l+v_{l-1}/m$ with
large enough initial values. Its positive characteristic root gives
the stated exponent.

## Why longer tests alone cannot finish the table

Allow any finite reference string and nonnegative weights of positive
sum on its offsets. In the remaining cases some allowed path with at
most one diagonal has cost **strictly below** the supply. Thus the
weighted argument alone cannot settle them.

For $D=18$ every remaining $F$ has circular spacing at least three.
Use two paths with distinct terminal carries in $\{0,1,2\}$.
Read backwards to the earliest positive weight. At each later index
assign the counts 0 and 2, one to each path, avoiding $F$. This is
possible because in the two-by-two array at most one entry per row
or column is forbidden. The output digits differ by one or two
modulo ten in each column and by two in each row. The next carries
are still distinct. For both to be one would require $d+x\ge10$
and $d+x'\le1$ simultaneously. At the earliest positive weight
assign counts 0 and 1 by the same argument. Continue freely with
0 or 2. The average cost is strictly below supply.

For $D=128$ and $F=\{3,6,9\}$ the checker supplies seven multisets
of four carries. From each multiset and for every reference digit,
one can assign exactly two counts 0 and two counts 2, avoiding $F$
and landing in the list again. At the earliest positive weight
allow all three counts. The minimum total over the four paths is
at most three. Continue greedily as before since digits differing
by two cannot both be forbidden. This proves the same strict
saving on average. These paths make no claim to come from a single
marker set. The growth estimate uses that extra constraint.

## A comparison realizing all the requested shifts for jump eight

For $|h|=8$, omission of 369 has another necessary consequence.
For each sufficiently late marker $a$, either there is a marker
within a fixed distance of $2a$, or for a common sign $\epsilon$
both $2a+\epsilon$ and $2a+2\epsilon$ are off-diagonal sums.
Indeed away from linear terms and other diagonals read nine digits
centered at $2a$. At the center the coefficient is 64 and elsewhere
it is 0 or 128. Starting with any carry from $-1$ through 15, every
path avoiding the three digits obeys the second alternative. The
checker includes transient edges here. Gap divergence excludes a
second nearby diagonal.

These restrictions and the specified shifted doublings alone still
permit exactly seven digits. Fix **any** nonempty finite set $K$ of
shifts with $\min K\ge6$. This includes the actual 82 and 76 shifts
above, whose minima are 51 and 175. Write $M=\max K$, $Q=10(M+10)$.
Use positive odd seeds $b$, each assigned a color $k_b\in K$, and put
$$
 A=\{k_b+Q2^i b:i\ge0\},\qquad
 x=u+8\sum_{a\in A}10^{-a},\qquad
 16u=50.2574+\sum_{j=5}^{M}10^{-j}.
$$
Then $x$ begins with $3.141$, and every marker has a child $2a-k_b$.
We arrange that $S=\{2^i b\}$ has distinct positive differences and no
sum of two members is a seed. Thus the same distinct-difference property
holds for $A$, since rounding a difference divided by $Q$ recovers
the original difference. An off-diagonal sum in $S$ cannot equal a
doubled element either, by uniqueness of unordered sums.

In the square, different underlying indices in $S$ or $S+S$ have
disjoint digit blocks by the choice of $Q$. At a seed marker the
coefficient is $16u$, and at a nonroot marker it is
$16u+64\cdot10^{-k_b}$, replacing the two fractional digits 11 in
places $k_b-1,k_b$ by 75. At off-diagonal sums it is 128.
The term $u^2$ terminates and all three types recur. Hence the
recurrent digits are exactly $0,1,2,4,5,7,8$.

For each sufficiently large $j$, split $[2^j,2^{j+1})$ into $j$
equal intervals. Choose one odd seed in the middle third of each,
cycling through colors in the band. Add seeds successively, avoiding
all nontrivial equalities of unordered sums and all sums equal to
an odd seed. For a putative violation cancel common terms and subtract
the least exponent of two from all exponents. A sum equaling a seed
already has least exponent zero. No proper nonempty subsum can vanish,
as its complement would be a single term or a canceled pair.
If successive exponents are separated by more than
$\log_2(4\cdot2^{j+1})$, divisibility forces such a vanishing lower
subsum. Thus all exponents are $O(j)$. A relation involving the new
seed excludes at most one possible value. A zero coefficient would
force the old terms to vanish separately, or involve only the new
seed, for which binary uniqueness of two-power sums and oddness
exclude any violation. With $O(j^2)$ old seeds only polynomially
many choices are forbidden in an exponentially long interval.

Writing $L=\log_2(X/Q)$, summing over bands gives
$J(X)=L^3/6+O_K(L^2)$ and $D_{\{k\}}(X)=J(X)/|K|+O_K(L^2)$
for every $k\in K$. Indeed a seed in band $j$ contributes
$L-j+O(1)$ markers and all but its root are children. Every
sufficiently large proportional interval contains seeds after scaling.
The shifts here are prescribed numerically. They need not arise from
the same initial reference digits in $16x$ as in $16\pi$.

## Reproduction

Run `python workflows/experiments/pi_fixed_phases.py` from the
repository root with assertions enabled. It reuses the certified
Machin enclosure in `pi_sidon_square.py`. The finite inputs check
the stated carry implications. The infinite conclusions use the
separate compactness, slot counting and Fourier arguments above.
