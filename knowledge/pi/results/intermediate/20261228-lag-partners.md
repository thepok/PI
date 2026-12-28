# One anchor and many partners for several mixed word tests

**Label** — `proof sketch`. Write $d_i$ for the fractional decimal digits
of $\pi$, indexed from zero. Fix $m\ge0$ and let $K$ count the
recurrent words of length $m+1$. Take a fixed positive number of
lag progressions $b_a+q_a u$, $0\le u<J_a$, with fixed positive
steps and arbitrary positive initial lags. Let $N$ and $\min_a J_a$
tend to infinity. Put $S_i=\lfloor10^{m+1}\{10^i\pi\}\rfloor$.

There are **two fixed starts per level** $N\le i<j<8N$ with
$S_i-S_j=d10^m$, coming from distinct first digits of difference $d$
and $m$ equal following digits, such that in **every** progression
$$
       J_a^{-1}\#\{u:S_{i+b_a+q_au}=S_{j+b_a+q_au}\}
                                  \ge 1/K-o(1).                 \tag{1}
$$
Thus the [mixed integer labels](20261228-word-score.md) at the successful
lags have exactly the same two signed differences $(53d10^m,d10^m)$.
The [almost-every-lag bound](20261228-branch-lags.md) allows the
starts and $d$ to change at every lag. Here one may even require
$i\equiv j\bmod p$ for any $p=o(\min(N,\min_a J_a))$.

More strongly, for each fixed $0<\epsilon<1/K$, there is **one
anchor** $i$ and there are $\gg\min(N,\min_a J_a)/p$ distinct partners
$j$ satisfying the congruence and all panel bounds with $\epsilon$
instead of $o(1)$. The anchor need not be the earlier start. All
partners have the same leading digit, so the signed differences
relative to the anchor agree. The constant may depend on $m,\epsilon$
and the list of steps. If there are $R_0$ partners, a common set of
$\lfloor c\log R_0\rfloor$ successful lags per progression can still
be found for $\ge\sqrt{R_0}$ partners for some $c>0$. Indeed choose
that many entries uniformly without replacement and independently
across progressions. Each new requirement retains a given partner
with conditional probability at least $(1/K-\epsilon)/2$ for large
levels, so take expectations and choose $c$ small.

In particular (1) gives at least $10^{-m-1}-o(1)$ without any
alphabet assumption. At $m=1$ the following implications use the
**maximum over eligible pairs of the minimum of the panel fractions**,
with value zero when there is no eligible pair.

* A limit inferior below $1/3$ forces a fourth recurrent adjacent pair.
* A limit inferior below $1/4$ forces three recurrent digits.
* A limit inferior at most $2/25$ forces at least 13 recurrent adjacent
  pairs and four recurrent digits.

For a prescribed decimal alphabet $C$ of size $c$, restrict the
eligible pairs to $d_i,d_j,d_{i+1}=d_{j+1}$ in $C$. A limit inferior
below $1/c^2$ forces a recurrent digit outside $C$. The levels of
success may differ for different alphabets. More specifically, to
force a fourth recurrent pair it suffices to beat $1/3$ separately
for each of the 90 branch types $ab,bb$ with $a\ne b$. Indeed a
recurrent graph with at most three edges is strongly connected and
cannot be a cycle by irrationality. Its two crossings and one loop
leave only a single possible unordered branch type in the entire
late tail.

## Proof

Take $M=\lfloor\min(N/32,\epsilon\min_a J_a/8)\rfloor$.
More than $M$ distinct words of length $4M$ occur wholly in $[N,8N)$
by the [periodic core argument](20261228-word-score.md) using the
published irrationality measure of $\pi$. Choose one representative
start per word. Retain at least $M/(p10^m)$ representatives in
one residue modulo $p$ sharing the same final $m$ digits.

For two retained starts $v,w$, let $r$ be the last relative position
at which their words differ. Then $i=v+r,\ j=w+r$ in increasing
order have the required branch. If the pair falls below
$1/K-\epsilon$ in any progression, color its edge
by that progression $a$ and $c=r\bmod q_a$. For any edge of this
color, the two arrays
$$
             \big(S_{v+c+b_a+q_a u}\big)_{0\le u<J_a}
$$
at its vertices agree in a fraction below $1/K-\epsilon/2$. Indeed
moving from $c$ to $r$ shifts the array by fewer than $4M$ entries.
The arrays are over a common alphabet of size $K$ since the original
starts tend to infinity.

In any $n$ such arrays the mean pairwise agreement fraction is at
least $(n/K-1)/(n-1)$ by Cauchy at each coordinate. Thus a single
color cannot have a clique of size $n>1+2/\epsilon$. Thus every
$H=(s+1)^{sn+1}$ representatives contain an uncolored edge, where
$s=\sum_a q_a$. Otherwise successively pick one vertex and retain neighbors
of the most common incident color. Among $sn+1$ picked vertices
some $n$ have the same forward color. In particular with $p,m$ fixed,
$s\log(s+1)=o(\log\min(N,\min_a J_a))$ is allowed by taking $M$
of square root order.

To keep a common anchor, let $R$ be the number of retained words.
Counting $H$-subsets gives at least $\theta\binom R2$ uncolored
edges with $\theta=1/\binom H2$. Form a tree by reading the words
from right to left, so the split of any pair is at its last mismatch.
Discard edges splitting at nodes with at most $\theta R/4$ leaves.
They lie within disjoint maximal subtrees of that size and number
at most $\theta R^2/8$. Charge each remaining uncolored edge to
the endpoint whose child at the split contains fewer leaves, choosing
either endpoint in a tie. That child has at most half the leaves
of its parent. A leaf can thus be charged at no more than
$1+\lceil\log_2(4/\theta)\rceil$ different split nodes. Some leaf
and **one** split node take $\gg_\theta R$ charges. Their common
last mismatch $r$ makes the anchor $v+r$ fixed and all starts $w+r$
distinct. Retain the most frequent of the other nine leading digits.
This proves the stronger assertion, and then (1) by varying $\epsilon$.

## Two signed panels

Take $N=2^k$, $m=1$, $J=8k$ and the two progressions
$$
        L=9N+6+9u,\qquad L=18N+8+9u,\qquad 0\le u<J .
$$
These give respectively $10^L+53$ and $17\cdot10^L+1$ congruent
to 27 modulo 81. Use the unrestricted maximum of the two-panel
minimum above, written $Z_k$.

**Label** — `experiment`. The [integer scan](../../../../workflows/experiments/pi_lag_partners.py) on the
tracked fractional digits gives

| $k$ | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $J$ | 56 | 64 | 72 | 80 | 88 | 96 | 104 | 112 |
| $J Z_k$ for $\pi$ | 3 | 5 | 4 | 5 | 5 | 6 | 7 | 7 |
| $J Z_k$ for a three-pair control | 37 | 43 | 49 | 54 | 61 | 65 | 71 | 77 |

Run the following command at the repository root with Python and NumPy.

~~~text
python workflows/experiments/pi_lag_partners.py --max-level 14
~~~

The default scan stops at 11. The tuples report the minimum count,
the two starts and the two counts, for the digits and the control.
The control keeps the parities at odd indices and sets every even
index to zero. At $k=11$ a maximizing pair for $\pi$ is $3426,3661$
with five agreements on each progression. The control prefix can
be followed by zeros with isolated ones at odd square positions,
ensuring exactly three recurrent pairs.

**Label** — `conjecture`, calibrated after the sweep. For $\pi$,
$\liminf Z_k\le 2/25$. The proved lower bound is $1/100$.
A weaker sufficient condition for 13 recurrent adjacent pairs
is that along a subsequence **each** anchor has $o(k)$ eligible
partners with minimum panel fraction greater than $49/600$, uniformly
in the anchor. Indeed $K\le12$ would give a linear number in $k$
at one anchor by taking $\epsilon<1/12-49/600$.

**Label** — `proof sketch`. Independent uniform decimal digits give
$Z_k\le 2/25$ eventually almost surely. For any fixed pair of starts
at gap $g>0$ the two counts are independent binomials of parameters
$8k,1/100$ for large $k$. Each equality of words tests two equalities
between digits at gap $g$. Their first positions are distinct over
the whole list of tests. These edges form a forest on the integers,
so the digit equalities are independent, by removing leaves. The union
bound over $O(4^k)$ pairs is summable since
$16D(2/25\Vert1/100)>2\log 2$ for binary relative entropy. If $J/k$
tends to infinity instead, the same proof at any fixed excess, with
the panels kept disjoint, shows $Z_k\to1/100$. This attains the
arithmetic lower bound.

The following comparison concerns selected, widely spaced levels only.
Even $Z_k=1$ at every selected level is compatible with the weaker
test on those levels. Use a periodic sample of period $4N$ throughout
each tested band and change only digit $N$. The pair $N,5N$ branches
and agrees perfectly on both panels, which lie beyond the change.
Each anchor has at most one other start in its residue class.
For a nonzero residue gap the comparison edges on the cyclic group
still form a forest for large $k$. Across both progressions the first
positions are distinct and fit in an arc of length $N+O(k)$, less
than half the period. They cannot contain a full nontrivial orbit of
addition by the gap, even an orbit of length two. Uniform independent
digits on one period therefore give the same two independent binomial
laws. A union bound over $O(4^k)$ residue pairs gives some period for
which all nonzero gaps have minimum fraction at most $2/25$. Use
disjoint bands and fill the intervening gaps with growing zero runs
and an isolated one in each gap to get a single irrational. This example makes no claim about intermediate levels.
Without the change at $N$ this also separates the original branch test from
the maximum over unrestricted pairs.
