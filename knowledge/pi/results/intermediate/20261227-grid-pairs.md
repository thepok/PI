# A pair-count condition for going beyond twice the logarithm

**Label** — `proof sketch`, using the arithmetic assumption of the
[adaptive grid](20261227-adaptive-grid.md), now for up to six signed
powers. Logs are decimal. Fix $G\ge1$ and $4/3<\alpha\le2$. Fix
$1<C<3\alpha/2$. Suppose $k\asymp\log N$, $k\le C\log N$, and put
$D=k+\lceil\log(1000k)\rceil$. Suppose two sets of starts in
$[N,3N/2)$, with spacing at least $G$ across their union and disjoint
from each other, give $\gg N^\alpha$ distinct length-$D$ prefixes
of $\{x_i+x_j\}$, one start from each set, $x_i=\{10^i\pi\}$.
Then for large $N$ all length-$k$ open decimal cylinders are hit
by sums of $9k$ mutually $G$-spaced shifts in $[N,2N)$ chosen from
a common set of $O_{C,\alpha,G}(k)$ possible starts.

The pair-count premise is extra and has not been proved for $\pi$.
The same argument permits loss of a fixed power of $k$ in the count
by reducing $\alpha$ slightly. In particular a failure just above
twice the logarithm requires very few pair sums even when the
individual shifts have many distinct prefixes.

## Supplies and costs

Use the second half of the window, with spacing margins, for triples
and padding. In each triple interval take three separated subintervals
with start ranges in the middle thirds. There are $\gg_G N^3$ triples,
so $10^D=o(N^3)$ gives two different triples with equal first $D$
sum digits. As in the adaptive grid, shift both triples backwards
until the preceding digits differ. The separation estimate for six
signed powers precludes a common prefix of linear length, and the
power sum is nonzero by disjointness of the three subintervals and
uniqueness of decimal expansions. Thus the same two-run chain to
$10^D\le M<10^{D+1}$ exists, with binary choices at cost three.
Use $8B$ intervals with $B=600G$. In each candidate interval there
are at most seven relevant offsets (zero and the two signs of the
three start differences), so the incompatibility degree is below
$9\cdot7\cdot2G< B/4$.

For a block of $s$ consecutive levels in a run of ratio
$b\in\{2,5,10\}$ put $Q=b^s$. Allow copies of a set of $d$ options
in the cyclic quotient of order $Q$ at cost two per copy. Write
$\delta=d/Q$. For $\delta>7/10$, pay four using two copies.
Otherwise assume for $s\ge2$ that the projection modulo $Q/b$
has density above $7/10$. The cost is then at most
$$
                       27\log(1/\delta). \tag{1}
$$
At most 15 copies of the option set are needed in all cases.

For $s=1$ the following costs suffice, with entries indexed by
$d=1,\ldots,\lfloor 7b/10\rfloor$.

* $b=2$ — $3$.
* $b=5$ — $12,8,4$.
* $b=10$ — $27,18,10,8,6,4,4$.

The first entry in each row uses the binary supply. In order ten
for $d=2$, a generator difference uses nine copies, a difference of
order two uses one copy and four binary choices, and one of order
five uses four copies and one binary choice. For $d=3,4$ a parity
class uses two copies and a binary choice. Otherwise translate the
set to contain zero. It generates, so the elementary growth bound
in the adaptive grid gives growth at least $\lceil d/2\rceil$
until filling, hence at most five or four copies respectively.
For $d=5$ three copies suffice unless the set is a coset of the
order-five subgroup, since otherwise two copies already have more
than five sums. For this coset one copy and a binary choice suffice.
These quotient constructions allow split ten steps as before.

## Several levels

For $s\ge2$, the option set generates after translation since its
projection modulo $Q/b$ has density above $7/10$. Also
$\delta>7/(10b)$. For $\delta>1/2$ use two copies. Otherwise the
elementary growth bound supplies a proper subgroup of order $j$
such that, writing $e$ for the number of projected classes modulo
that subgroup, the growth per copy until filling is at least
$$
 \kappa=(e-1)j,\qquad e\ge2,\qquad
 e>\frac7{10}\gcd(Q/j,Q/b)
 =\frac7{10}\frac Qj\frac{\gcd(j,b)}b .
$$
If $b\mid j$, this gives $\kappa\ge .35Q$ and at most four copies
suffice, costing $8<27\log 2$. If $j>1$ and $b\nmid j$, then
$b=10$ and $j$ is a power of two or five. For powers of two,
$Q/j\ge25$ so $e>.14(Q/j)\ge3.5$. For powers of five,
$Q/j\ge4$ and $e>.35(Q/j)$, which gives $\kappa\ge .175Q$.
In the latter case if $e<4$ we have $Q/j=4$ or $8$ (a power of
two since $Q/j<9$), so $\kappa\ge Q/4$: for $Q/j=8$ one has
$e\ge3$. Then at most five copies suffice, and if $\delta>1/3$
at most four suffice. These cost at most $27\log(1/\delta)$.
Otherwise $e\ge4$ and
$$
                   \kappa\ge\max(.105Q,3d/4).
$$
For $j=1$ one has $\kappa=d-1$, also at least $3d/4$ for $d\ge4$.
The only $j=1,d<4$ cases have $b=2$, $\delta>.35$, for which
the bound $\kappa\ge d/2$ gives cost below $4/\delta\le27\log(1/\delta)$
by concavity in $1/\delta$ on $[2,1/.35]$.

Thus in the remaining cases, if $\delta\ge .12$, the cost is bounded by
$$
 2(1+\lceil(Q-d)/\kappa\rceil)
 \le 4/3+8/(3\delta) \le 27\log(1/\delta).
$$
The last comparison follows by concavity in $1/\delta$ on $[2,1/.12]$.
For $\delta<.12$ necessarily $b=10$. If $j>1$ the lower bound
$.105Q$ gives at most ten copies. For $j=1$ the number of copies
is at most $\lceil(Q-1)/(d-1)\rceil$. For $Q\ge1000$ this gives
the following bounds by $d>.07Q$ and integrality.

| Range | Copies at most |
|---|---:|
| $.07<\delta\le.075$ | 15 |
| $.075<\delta\le.09$ | 14 |
| $.09<\delta\le.10$ | 12 |
| $.10<\delta<.12$ | 11 |

Each cost fits (1). For $Q=100$ the possibilities $d=9,10,11$
require at most $13,11,10$ copies respectively. For $d=8$ the eight
options are distinct modulo ten. Add one binary choice whose difference
has order ten in the subgroup of order ten, then twelve further
copies. This gives at least $16+12\cdot7=100$ sums until filling,
at cost $29<27\log(100/8)$. If the bottom ten step is split, use
its first binary choice instead, since any nonzero difference in
that subgroup works.

## Choosing disjoint options

Round each actual pair sum down to the $1/M$ mesh, retaining one
representative edge per mark. There are $\gg N^\alpha$ marks.
Follow the adaptive grid backwards, with density threshold $7/10$,
fixed length cap $\ell$, and all the same tests for a large child
($n/(kQ)$ marks out of $n$) and permissible length
($Q\le n/(1000 k^2)$). Use at most $4k+10$ blocks. Put
$T=\lceil 10^4 k\,10^\ell\rceil$.

If every large child admits a matching of $T$ edges, reserve
representatives for each required option in each slot by taking
an edge avoiding all previously used vertices. The total number of
reserved endpoints is below $T/2$ for large $k$, so this is possible.
Continue into a largest child, whose size is at least $(1-1/k)n/d$.

If some large child fails this matching test, endpoints of a maximal
matching cover its edges. A single star contains at least
$n/(2TkQ)$ distinct marks. Skip the entire current block by paying
the original binary costs. Since $\ell$ is fixed, this loses at most
$O_\ell(\log k)$ in the logarithm of the retained count, even after
discarding all previously used leaves when $n/(2TkQ)\ge2T$.
Otherwise $n=O_\ell(k^3)$ and one can stop and use the binary supply
for every remaining level. In the first case retain only the unused
leaves of the star and continue permanently with single-shift options.
All the marks of that star share one translation from their center.
Formally assign its leaf the original rounded pair mark minus the
actual center value. This changes neither the mesh error nor any
child differences. No center is used as a physical start in this
part of the argument. Reserve distinct leaves as in the adaptive
grid, since any earlier single slot uses at most one mark inside
any subsequent child and each large child contains at least $1000k$
marks.

The same size bookkeeping therefore gives
$\sum\log d\ge\alpha\log N-O_{\ell,G}(\log k)$ over the used
blocks. The two runs and the cap require at most
$O(1)+(4k+10)/\ell$ blocks without a density drop, each with
extra cost at most four. The total physical cost is at most
$$
 27(k-\alpha\log N)+16k/\ell+O_{\ell,G}(\log k).
$$
Choose $\ell$ sufficiently large in terms of $3\alpha/2-C$.
The cost is then below $9k$. Padding, strict hits and the bound
on the number of possible starts follow as in the adaptive grid.

## A bound without the extra pair-count assumption

Still assuming the stated arithmetic input, now for up to eight
signed powers, fix $2<C<4$ and $\rho>18(1-1/C)$. For all sufficiently
large $N$ and $1\le k\le C\log N$, one can reach all the cylinders
with exactly $\lceil\rho k\rceil$ spaced shifts from a common set
of $O_{\rho,C,G}(k)$ starts. First handle $k\le\log N$. For $k\ge9/(\rho-9)$ use the
[longer-word result](20261227-longer-shifts.md) at $k+1$
and pad outside the $G$-neighborhood of its $O_G(k)$ options.
After undoing this fixed translation every target contains a full
open cylinder of the finer mesh.

For the bounded smaller $k$, put $q=9k+1\le\lceil\rho k\rceil$.
Obtain $q$ single-shift conflicts of depth $k+3$ in separate
intervals with identical order profiles through level $q$, using
pigeonholing, two-term separation and sufficiently many intervals
depending only on $k,G$. Apply the
[partial-level argument](20261227-shift-choices.md#a-gap-estimate-for-independent-pairs).
The adjusted maximum gap is at most $.9\cdot10^{-k}$. Indeed for
$R$ slots left after the full levels, the product of the full
level ratios is minimized at fixed cost by concentrating costs in nines
and one remainder. This follows by moving a unit from the smaller
to the larger of two costs between one and eight. For $R=0,1$
the full order is at least $2\cdot10^k,10^k$ respectively. For
$2\le R\le8$ it is at least $(11-R)10^{k-1}$. Multiply the reciprocal
by at most $(10-R)/10$ for the partial level. The total adjustment
is at most $10^{-k-3}$, so arbitrary padding by fixed spaced shifts
still gives strict coverage. Henceforth $k\asymp\log N$.

Use separate pools of $8B$ intervals for $r$-tuples,
$1\le r\le4$, taking $B=1000G$, with gaps and margins as before
and a separate padding interval. Test in each interval for a repeated
length-$D$ sum prefix among tuples formed from $r$ separated
subintervals, with all eligible starts restricted to a common residue
modulo $G$. Choose the first $r$ for which every test succeeds.
This happens by $r=4$ since $10^D=o(N^4)$. Each candidate excludes
at most $9(2r+1)(2G-1)<B/4$ others.

If $r=1$, the binary chain costs at most $9\log M$.
Otherwise a failed test at $r-1$ gives $\gg_G N^{r-1}$ distinct
prefixes. Use those marks and the successful $r$-tuple chain.
To leading order, with an additional $O(k/\ell+\log k)$ for the
cap and size tests, the costs for $r=2,3,4$ respectively are
$$
 18(k-\log N),\qquad 27(k-2\log N),\qquad 54(k-3\log N).
$$
Here the first case is the adaptive grid, the second is (1), and
the third is the adaptive grid with all costs multiplied by three.
Indeed a mark then costs at most three shifts and a binary choice
costs four, within the allowances three and six.

For marks represented by triples in this last case, seek a matching
of $T$ disjoint tuples in each large child. If a matching fails,
the endpoints of a maximal matching cover the tuples, so some
vertex occurs in at least $n/(3TkQ)$ of them. Keep those tuples
only, fix and remove this vertex, and pay the binary cost on the
skipped block. Otherwise reserve the options and follow a largest
child as above. Apply the same rule with any smaller tuple size.

At the start of **every** block ensure all tuples avoid previous
reservations. If deleting all tuples meeting used vertices costs
more than a fraction $1/k$ of the marks, some used vertex lies in
at least a $1/(kT)$ fraction. Keep this star, remove the fixed vertex
from its tuples, and repeat the test. When deletion costs at most
$1/k$ just perform it. Each decrease of tuple size
costs $O_\ell(\log k)$ in the size inequality and can occur at most
three times. Reaching size zero leaves at most one mark. At most
$16(4k+10)10^\ell$ options are ever reserved, with at most three
vertices each, so the same $T$ suffices. Subtract the actual values
of the removed vertices from all surviving marks as before.

For $k\le C\log N<4\log N$, the last two leading costs are both
at most $18(k-\log N)$. Choose the fixed cap sufficiently large
to fit the slack in $\rho$, enlarging the constant in $D$ if needed
for precision. This proves the claimed tradeoff.
