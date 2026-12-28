# Four remote rows and a signed test for a prescribed digit

**Label** — `proof sketch`. Number the fractional digits $d_n$ of $\pi$
from zero. Use finitely many progressions of lags $b_a+q_a u$,
$0\le u<J_a$, with fixed positive steps and arbitrary positive
initial lags. Write $M=\min(N,\min_a J_a)\to\infty$.
Choose any fixed finite alphabet of remote labels $V_n$. These can
be the digits, words or even a different arbitrary labeling for
each progression at each level.

There is **one anchor** $i$ and there are $\gg_\epsilon M^3$
triples $j<k<l$ of distinct partners, all starts in $[N,8N)$,
with the following properties for each fixed $\epsilon>0$.

* The anchor begins with $ac$ and all partners with $bc$ for
  common digits $a,b,c$ with $a\ne b$.
  Thus in the balance $i+j-k-l$ of the local two-digit integers
  the value is exactly $10(a-b)$.
* On **each** progression, the empirical joint law of the four
  remote labels $V_{i+L},V_{j+L},V_{k+L},V_{l+L}$ over its lags $L$
  is within $\epsilon$ in total variation of a mixture of
  $p^{\otimes4}$ for probability vectors $p$. In particular the
  mixture has each observed marginal correct to within $\epsilon$.

The implicit constant can also depend on the alphabet and the list
of steps. The mixture may depend on the tuple and progression.
The [two-row argument](20261228-lag-partners.md) concerns agreements.
Here for **every** $z$ on the remote alphabet with $|z|\le1$ one has
$$
 C_a(z)=\operatorname{Re}\mathbb E_L
   z(V_{i+L})z(V_{j+L})\overline{z(V_{k+L})z(V_{l+L})}
   \ \ge\ |\mathbb E_L z(V_{v+L})|^4-10\epsilon                \tag{1}
$$
for every row $v$ and every ordering of the signs with two of each.
Indeed the mixture gives the average of $|\sum p_s z(s)|^4$.
Apply Jensen and allow $2\epsilon$ for the score and $8\epsilon$
for the fourth power of the marginal mean.

## Extracting the triples

First consider any sufficiently large collection of rows of arrays,
one array per progression and residue $0\le e<q_a$. All arrays for
one such choice have the same length. For any fixed $\eta>0$ there
is a constant $H$ such that among any $H$ rows one can find 21
whose **every quadruple** has the mixture conclusion with tolerance
$\eta$ on every array. To see this use finite Ramsey on pairs and
quadruples, in a fixed row order. Obtain $4B\ge24$ rows with all
pair agreement rates within $\delta$ and all increasing quadruple
laws within $\delta$ in total variation, separately for each array.
This uses finitely many colors by partitioning the respective compact
sets into pieces of diameter $\delta$.

Split these rows into four consecutive groups of size $B$. For one
array let $p_g(t)$ be the empirical distribution within group $g$
at coordinate $t$. Then for $g\ne h$,
$$
       \mathbb E_t\|p_g(t)-p_h(t)\|_2^2\le2/B+2\delta.
$$
Expand as two within-group agreements minus twice the cross agreement,
allowing for the diagonal. The law averaged over one row from each
group is $\mathbb E_t\bigotimes_g p_g(t)$. Replacing all four factors
by $p_1(t)$ costs at most $(3/2)\sqrt{K(2/B+2\delta)}$ in total
variation for alphabet size $K$. Every increasing quadruple law
is within $\delta$ of the initial average. Choose $B$ large and
$\delta$ small. The final mixture is symmetric, so the order no
longer matters.

For $0<\epsilon<1$ put $R=\lfloor\epsilon M/32\rfloor$. By the
[periodic core argument](20261228-word-score.md) using the
irrationality measure of $\pi$, more than $R$ different words of
length $4R$ occur wholly in the band. Keep one representative
start $v$ for each of at least $R/10$ distinct words ending
in a common digit. For that row use arrays
$(V_{v+e+b_a+q_a u})_{0\le u<J_a}$. Apply the preceding result
with $\eta=\epsilon/2$.

Among the 21 words, read from the right until the first split.
Some child has at least three words. Choose three there and one
in a different child. At the split position $r$ the four starts
advanced by $r$ have the desired local branches. On each progression
use $e=r\bmod q_a$. The additional translation of the arrays by
$\lfloor r/q_a\rfloor$ entries changes the joint law by at most
$4R/J_a<\epsilon/2$. This gives a successful quartet in every
$H$ representatives.

If there are $D$ representatives, counting $H$-subsets gives
$\gg D^4$ successful quartets. The singleton at the split designates
an anchor, so some representative anchors $\gg D^3$. For that
representative group the other words by their last mismatch with
it and their digit there. These groups are disjoint, and the three
partners must be in one group. Groups of size below $\tau D$ supply
at most $\tau^2D^3$ triples. Take $\tau$ sufficiently small. One of
the at most $1/\tau$ remaining groups supplies $\gg D^3$ triples.
Their common split fixes the advanced anchor and keeps the advanced
partners distinct. This proves the assertion.

## A prescribed digit

For a target $w$ use remote digits and put $z_w(w)=-1$,
$z_w(w+r)=1$ for $1\le r\le5$, and $z_w(w+r)=\mathrm i$ for
$6\le r\le9$, reading arguments modulo ten. Each test summand
is $-1,0$ or $1$. If the empirical frequency of $w$ at a row in
one progression is $p_w$, the real and imaginary parts of the
mean sum to $1-2p_w$. Thus the extracted triples satisfy
$$
         C_a(z_w)\ge (1-2p_w)^4/4-10\epsilon                 \tag{2}
$$
simultaneously for all ten targets and all rows.

The **unconditional** floor for the average over the ten targets
is $64/625-10\epsilon$ on each progression for those same triples.
Indeed the average of the ten means is $(2+2\mathrm i)/5$ for any
digit law, so apply Jensen to (1). Under a two-digit restriction
the floor is at least $1/5-10\epsilon$ by the eight missing digits.
Hence a subsequence where every anchor has $o(M^3)$ triples with
minimum panel average above, say, $1/6$ forces three recurrent
digits and therefore four recurrent pairs. All such counts are
uniform over anchors and require the indicated local branches.

For a **single prescribed** $w$ require instead $o(M^3)$ triples
with $\min_a C_a(z_w)>1/6$ at each anchor along a subsequence.
Then for every $\rho<(1-(2/3)^{1/4})/2$, some progression has
frequency at least $\rho$ of $w$ at $\gg_\rho M$ distinct starts.
Take $\epsilon$ small and use (2) on the $\gg M^3$ remaining triples.
For each, one progression works simultaneously for the four rows.
Retain the most frequent progression and count the distinct partners.
This implies recurrence of $w$. The signed input is open for $\pi$.

## Extension to any prescribed word

Take $\ell\ge1$ fixed and use length-$\ell$ remote words as labels
in an alphabet of size $K=10^\ell$. For a target word use $-1$ on
the target, $+1$ on the next $K/2$ labels cyclically and $\mathrm i$
elsewhere. Formula (2) is unchanged. Set
$$
          \tau_K=\tfrac14(1-1/K)^4 .
$$
For each target, suppose that along some unbounded sequence of
levels the maximum over eligible anchors of the number of eligible
partner triples with $\min_a C_a>\tau_K$ is $o(M^3)$. Require all
four starts to be pairwise at least $\ell$ apart. The extraction
still works, since we can use $\asymp M$ representatives and discard
$O_\ell(M^2)$ triples per anchor after fixing the split. Thus on a
common progression $\gg M$ rows have target frequency at least
$1/(3K)$ by (2), taking $\epsilon$ sufficiently small for this $K$.
Arbitrarily late hits follow. If proved for $\pi$ for every word,
even with different subsequences, this would give V1.

For independent uniform digits, the mean for every such quartet is
$(1-2/K)^4/4<\tau_K$. In the experiment's progression scheme
below, for each fixed $\ell$, the dependence graph bound becomes
at most $16(2\ell-1)$ by allowing overlapping words. The same
summable concentration argument gives eventual success for all
targets of this length. This extension has no numerical calibration
here beyond one digit, where the displayed experiment uses $1/6$.

## Calibration

**Label** — `experiment`. Set $N=2^k$, $J=64k^2$ and use two progressions
of length $J$ and step 9 beginning at $9N+6$ and $18N+9J+8$.
The [integer scan](../../../../workflows/experiments/pi_signed_quartets.py) maximizes $J\min_a C_a(z_w)$
over all eligible quadruples of the tracked decimal file.

| $k$ | $J$ | Eligible | Maxima for $w=0,\ldots,9$ |
|---|---:|---:|---|
| 4 | 1024 | 189 | 131, 133, 141, 138, 143, 132, 149, 127, 153, 137 |
| 5 | 1600 | 4433 | 239, 224, 238, 231, 215, 219, 221, 231, 230, 232 |
| 6 | 2304 | 60544 | 330, 326, 330, 326, 320, 330, 334, 323, 333, 327 |
| 7 | 3136 | 951846 | 440, 438, 453, 446, 438, 435, 449, 434, 443, 445 |

All are below $J/6$. On a control with digit 3 at even positions
and 3 or 8 at odd positions according to the tracked parity,
explicit witnesses for target zero give at least $515,765,1129,1527$.
The control prefix may continue with isolated eights at odd squares.

**Label** — `proof sketch`. For independent uniform digits all scores
converge uniformly over the tested quadruples and targets to $64/625$
almost surely. For any fixed distinct starts each summand has this
mean. Its dependence graph over lags has degree at most 12, by taking
differences of starts. Color with 13 colors, apply the bounded-sum
Hoeffding bound within each independent class at a fixed excess
times $J/13$ and sum. The cost $O(\exp(-cJ))$ survives the union
over $O(2^{4k})$ quadruples and is summable. The signed floor for
the ten-target average is therefore sharp for this arithmetic input.

The prescribed test distinguishes streams even with identical
branch positions and identical remote word agreements at every lag.
Take independent fair digits $w,w+1$ and relabel them $w+1,w+2$
modulo ten. Before relabeling the character has mean zero, so the
same concentration proof gives uniform convergence to zero. After
relabeling every summand equals one. In particular a positive
test for a single target is compatible with eight other digits
being entirely absent.
