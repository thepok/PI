# Many simultaneous signed lifts without an extra multiplier

**Label** — `proof sketch`. Put $N=2^k$, $X_n=\{10^n\pi\}$ and
let $q=3^A\to\infty$ with $\log q=o(N)$. This includes the largest
power of three at most $2k$ in [signed lifts](20261227-signed-lifts.md).
The following statements hold on $[N,8N)$ using the irrationality
measure of [Zeilberger and Zudilin](https://arxiv.org/abs/1912.06345).
Under the one-term [Darling estimate](20261227-multiplier-sampling.md#joint-sampling-at-boundedly-many-shifts)
they hold in every prescribed subinterval of $[N,2N)$ of length
at least $\eta N$, for each fixed $\eta>0$.

## Almost all dimensions at nearly maximal height

Fix a positive integer $t$. Put $D=\lfloor\log\log q\rfloor$,
$F=3^{\lfloor\sqrt A\rfloor}$. At all sufficiently large levels
there are $w$ distinct starts within $\lceil\log_{10}q\rceil$ consecutive
places, an integer $r$ by $w$ matrix $B$ of rank $r$ and an integer
vector $a$ with
$$
 w\sim r\sim\frac{\log q}{\log D},\qquad
 \|qBX-a\|_\infty\le(\log q)^{-t+o(1)},\qquad
 q\nmid F h^\top a\quad(0<\|h\|_\infty\le D).                 \tag{1}
$$
Here $X$ lists the selected phases and $h$ is integral. Each row
has equal numbers of $+1$ and $-1$ entries, at most $t$ of each,
and is zero elsewhere. For example $t=2$ gives simultaneous
two-sum collisions after multiplication by $q$, with no small
combination lifting even after multiplication by $F$. The number
of rows is asymptotically best possible since the $(D+1)^r$
combinations with coefficients from $0$ to $D$ must be distinct
modulo $q/F$.

The joint construction improves precision by a power for each
extra summand without losing a fixed fraction of the dimensions.
For $q\asymp k$ and $t=2$, the projected torus errors are
$q^{-1}(\log q)^{-2+o(1)}$, so direct decimal shadowing lasts
about $\log_{10} q$ shifts. One row of this size with the
much smaller unscaled error $10^{-\lfloor\sqrt k\rfloor/4}$
in place of $(\log q)^{-2+o(1)}$ would suffice for the four-pair
test along a subsequence. Even $10^{-\lceil k^{2/5}\rceil}$
suffices by applying [the shorter averaging argument](20261227-signed-difference.md#from-a-single-return-or-a-single-pair-of-labels)
to the projected phase and the entropy argument for one row. Pass to a subsequence
with fixed sign pattern after deleting unused columns. A row then
has at most four columns, giving at least $10^{2/4}>3$ recurrent
pairs even with the wider band of allowed starts.
The reduced denominator exceeds $F$ by (1). The precision gap
remains. In fact (1) holds almost surely for independent fair
11 or 12 blocks by the [one-term control](20261227-multiplier-sampling.md#why-this-cannot-select-the-original-digits)
and the proof below.

## Proof

For any $M$ with $\log(MF)=o(N)$ there is a start $n$, with
room for $\lceil\log_{10}q\rceil$ further shifts, satisfying
$$
       \min_{1\le u\le M}\|Fu X_n\|_{\mathbb R/\mathbb Z}
                      \ge 1/(11M).                             \tag{2}
$$
Indeed otherwise at every start $j$ choose
$|u_j F10^j\pi-p_j|<1/(11M)$ with $1\le u_j\le M$.
Consecutive rationals $p_j/u_j$ multiply exactly by ten since
$|10p_j u_{j+1}-p_{j+1}u_j|<(10u_{j+1}+u_j)/(11M)\le1$.
The initial error therefore gives
$\|s\pi\|\le10^{-7N+o(N)}$ with $s=u_N F10^N=10^{N+o(N)}$,
contrary to $\|s\pi\|>s^{-6.104}$ eventually. On the shorter
interval use the one-term estimate exactly as in
[primitive class](20261227-primitive-class.md).

Write $\epsilon=1/\log D$, $P=\lceil 2t/\epsilon\rceil$,
$C=PD$, $g=\lceil\log_{10}q\rceil$ and take
$$
 M=\lfloor q/(12FCg)\rfloor,\quad
 L=\lceil\log_{10}(C+1)\rceil,\quad w=\lfloor\log_{10}M/L\rfloor .
$$
Then $w\sim\log q/\log D$. Use starts $n+Lj$, $0\le j<w$.
For every nonzero integral $c$ of height at most $C$, the integer
$u=\sum_j c_j10^{Lj}$ satisfies $1\le|u|\le M$ by the radix bound.
Consequently
$$
       |q c^\top X-b|\le Cg,\quad b\in\mathbb Z
                   \quad\Longrightarrow\quad q\nmid Fb.         \tag{3}
$$
Otherwise the norm in (2) would be at most $FCg/q<1/(11M)$.

Color the $t$-subsets $S$ of the $w$ positions by the equal
subinterval of $[0,1)$ containing $\{q\sum_{j\in S}X_j\}$,
where now $X_j$ denotes coordinate $j$ of $X$. Use
$G=\binom{\lceil\epsilon w\rceil}{t}-1$ colors.
Greedily form independent rows $1_S-1_T$ with $S,T$ of the same color,
never using any column more than $P$ times. At any stage fewer
than $2tw/P\le\epsilon w$ columns are saturated since all rows
annihilate the constant vector.
In the quotient by the current row span, the remaining coordinate
vectors span dimension at least $w-\epsilon w-r$ at current rank
$r$. If this is at least $\lceil\epsilon w\rceil$, take that many
independent coordinate images. Two of their $t$-subsets have the
same color and different images of their sums. Their difference
adds an allowable row. Thus the final rank is $(1-o(1))w$.
Subtract the two integer parts at each row to form $a$, with
error below $1/G$. For the stated $h$, $c=B^\top h$ is nonzero
of height at most $PD$ and the total error is at most $rD/G$.
Apply (3). This proves (1).

## A signed criterion at a different scale

Use $G=\lceil 2\sqrt k\rceil$ and the **least** power of three
$q\ge(N/G)^2$.
On the $N$ starts in $[N,2N)$ decompose
$$
              \lfloor Gq X_n\rfloor=G p_n+b_n,\quad 0\le b_n<G.
$$
Take the most frequent $b_n$, breaking ties towards the least,
and let $\mathcal I$ be its starts. Let $R$ be the maximum,
over $a\bmod q$, of the number of ordered pairs $i\ne j$ in
$\mathcal I$ with $p_i-p_j=a\bmod q$. Include the zero residue.
Every pair in this count has the signed error
$|q(X_i-X_j)-(p_i-p_j)|<1/G$.

**Label** — `conjecture`. For $\pi$, $R\le k^3$ for all $k\ge9$.
Even $R=q^{o(1)}$ along a subsequence would imply V1.
This probes fine differences on a large sample, complementary to the
[small doubling test](20261228-word-sumsets.md) on sparse samples.
The number of individual labels can never exceed $q^{1/2+o(1)}$
in this test.

**Label** — `proof sketch`. Write $s=|\mathcal I|\ge\sqrt{q/3}$.
If a word of length $l$ is eventually absent, there are at most
$O_l(10^{hm})$ possible prefixes of length $m$ on these starts,
where $h=l^{-1}\log_{10}(10^l-1)<1$, by inspecting disjoint blocks.
Take $m=\lfloor\tfrac12\log_{10}q\rfloor$. Cauchy gives
$\gg_l s^2 q^{-h/2}$ ordered pairs of distinct starts in a common
prefix class. All their signed residues together take at most
$O(\sqrt q)$ values since $|p_i-p_j|\le q10^{-m}+1$. Therefore
$$
                         R\gg_l q^{(1-h)/2}.                   \tag{4}
$$
In the three-pair case, the Fibonacci bound on prefixes permits
$h=\log_{10}((1+\sqrt5)/2)$ and even $m=\lfloor\log_{10}q\rfloor$.
This gives $R\gg q^{1-h}$.

The zero difference alone cannot give this V1 criterion. A single
decimal using just digits 0 through 8 can have **all** $N$ labels
$p_n$ distinct at infinitely many levels, including in its busiest
class. For example at every sufficiently large even $k$ insert
at $N$ a word of length $N+m-1$, $m=\lceil\log_9 N\rceil$,
with distinct length-$m$ subwords. Such a word comes from an Euler
tour on length-$(m-1)$ words with edges the length-$m$ words.
The graph is balanced and strongly connected by appending letters.
Fill unused digits with zeros. Two different prefixes of length
$m$ in this alphabet separate the tails by at least $10^{-m}/9$,
which exceeds $1/q$ eventually. Thus (4) here forces repetitions
of a genuinely nonzero signed residue.

For comparison, (3) already supplies a set of $\gg\log q$ actual
labels with all nonzero ordered differences distinct, also modulo
$q/F$. Use (2) on the stated wider or conditional band with the
same formulas but $C=2$, and $p_j=\lfloor qX_j\rfloor$ on the
selected coordinates. Equal differences would give (3) with
nonzero $c$ of height at most two and error below four. The
labels themselves are distinct by the two-term case. Pigeonholing
the $G$ colors retains $\gg\sqrt k$ starts in one color with
pairwise distinct ordered differences. The signed error there is
below $1/G$. This is far short of the $\gg\sqrt q$ starts in
the busiest color and gives no bound on its worst multiplicity.

## Calibration

For independent uniform decimal digits $R=O(k^3)$ almost surely.
Put $L=\lceil\log_{10}(Gq)\rceil$. With probability one eventually
no four starts at mutual distances at least $L$ occupy the same
cell of width $1/(Gq)$. Indeed round to $L$ digits and use
independence, at cost $O(N^4/(Gq)^3)$ in probability, summable.
Hence every cell has occupancy $O(L)$. For any fixed residue $a$,
each start is then incident to $O(L)$ of the ordered pairs in
question, since the color is fixed. Greedy selection retains
$\gg R/L^2$ pairs for the maximizing residue, such that endpoints
of different pairs are at distances at least $L$.

For any one pair of distinct starts the phase difference modulo
one is uniform, since it is a nonzero integer multiple of the
input. Thus the probability its difference rounded using the two
$L$-digit prefixes lies within $3/(Gq)$ of $a/q$ is $O(1/(Gq))$,
even for overlapping starts. This event is necessary for the
given signed residue and common color. Across the selected pairs
these prefix events are independent for any fixed selection.
A union bound for $u$ selected pairs costs at most
$q(C N^2/(Gq))^u/u!\le q(C k)^u/u!$. This is summable for
$u=\lceil C'k\rceil$ with sufficiently large $C'$. The argument
gives an unspecified constant, not the conjectured constant one.

**Label** — `experiment`. At $k=9,\ldots,15$ the first 4,700,000
tracked fractional digits give, in order,
$$
 (|\mathcal I|,R)=(100,5),(155,5),(305,5),(614,7),
              (1078,8),(2093,8),(4156,7).
$$
The control choosing independent 11 or 12 blocks failed $R\le k^3$
at each level. The calculation uses 30-place enclosures and counts
all ordered pairs with unequal indices. The [NumPy script](../../../../workflows/experiments/pi_signed_multiplicity.py)
uses integer arithmetic after generating the control. Run it from the
repository root. Each output row gives the level and the two pairs
in the order π, control.
