# Sharp counts for a third aligned digit of a power

**Label** — `proof sketch`. Fix $\epsilon>0$, set
$$
 H=\lfloor(1+\epsilon)\log T\rfloor,\qquad
 G(T)=(\log T)^{3/2}/\log\log T,
$$
and count aligned base-$b$ blocks of length $m\le H$ wholly in
$[T,T^2)$, with fractional digits numbered from zero. Let $E_m$ count
blocks outside the two most frequent values, and $F_m$ be the frequency
of the **third most frequent individual value**, zero if absent.
The maximizing sizes below can differ. The lower bounds still hold
when both maxima are restricted to $1$ and the primes.

Under [Anderson's Theorem 4 as used in the band argument](20261227-common-multiplier.md#external-input-and-scope),
the digits of $\pi$ satisfy
$$
 \max_{m\le H} E_m\gg_\epsilon G(T),\qquad
 \max_{m\le H} F_m\gg_{\epsilon,b}
 \frac{G(T)}{H}\asymp_\epsilon\frac{\sqrt{\log T}}{\log\log T}.
$$
The first bound is uniform in $b\ge2$ and the second holds for fixed
$b$, with a further factor $1/b$ allowed for variable $b$. Thus at
one size **three different digits each occur** at least the indicated
number of times in base $b^m$. No fixed power is obtained.

With just the [one-term separation input](20261228-power-windows.md#many-exceptions-to-every-two-symbol-choice)
for fixed $b$, the two bounds become $\omega(\log T)$ and $\omega(1)$.
With just finite irrationality exponent they are $\gg\log T$ and
$\ge1$. All three pairs of orders are sharp for the respective controls
specified below.

## A uniform supply of exceptions

For the first maximum apply the [growing-menu estimate](20261228-growing-menus.md)
with $r=2$, $\rho=1$ and, if necessary, $\epsilon$ decreased to 1.
This gives many prime sizes, even simultaneously for every phase.
For the one-term assertion on $[T,T^2)$ use the
[packed window estimate](20261228-power-windows.md#many-exceptions-to-every-two-symbol-choice).

## From exceptions to a repeated third value

This step works for arbitrary strings. Test $1$ and the primes
through $H$. Put $B=\max E_m$ over the tested sizes
and, when $B>0$, choose the least tested $m$ with $E_m\ge mB/H$.
For $m=1$ the third frequency is at least $E_1/b$. If $2\le m<8$
take $k=1$. Otherwise take a prime $m/8<k\le m/4$, available by
Bertrand's postulate applied at $\lfloor m/8\rfloor$, using $k=2$
if this floor is one. An exceptional aligned $k$-block meets
at most two aligned $m$-blocks, and only one if $k=1$. By minimality
of $m$, these account for at most $E_m/2$ of the exceptional $m$-blocks.
At most two additional blocks meet incomplete $k$-blocks at the ends.

Every remaining block has one of $k$ phases in a concatenation of
at most nine aligned $k$-blocks from their two-value menu. Hence at
most $2^9 k$ words occur here, padding the concatenation if necessary.
If $E_m\ge8$, at least $E_m/4$ of the original exceptions remain,
so $F_m\ge E_m/(2048k)\ge B/(2048H)$. If $0<E_m<8$ use $F_m\ge1$.
This proves the claimed bounds.

## Simultaneous controls

Fix $0<c<1/2$. In decimal one can impose the menu $\{0,1\}$ in every
power $m\le c\log T$ on the entire tail from $T$, for every large $T$,
while obtaining the following upper bounds for all $m\le H$.

| Assumptions retained | $E_m$ | $F_m$ |
|---|---:|---:|
| Finite irrationality exponent | $O(\log T)$ | $O(1)$ |
| [Full integer Subspace Theorem control](20261227-sparse-subspace.md#arbitrary-prescribed-sites) | $O(f(T)\log T)$ | $O(f(T))$ |
| The same control plus the [decimal tree's band estimates](20261227-distinct-differences.md#the-band-inequalities-and-exceptional-intervals) and distinct positive differences | $O(G(T))$ | $O(G(T)/H)$ |

Here $f$ is any nondecreasing function tending to infinity. In the
first two rows one may even take any $0<c<1$. The field
extensions have the same specialization assumptions as in the cited
construction. The last row uses the stated range of bases of the band
estimates. It does not impose the full all-base preprint hypothesis
or the exponential identity for $\pi$.

Use the [marker tree](20261227-distinct-differences.md#a-tree-of-marker-choices)
with one marker in the middle third of each tile of a band $[P,2P)$,
where $P=2^j$. In the last row use its prescribed number $w(P)$
of tiles, of order $\sqrt{\log P}/\log\log P$. In the second row
use $w(P)=\min(j,\max(1,\lfloor f(\sqrt P)\rfloor))$ nearly equal tiles.
In the first row use a single tile and only bands with $P=4^j$.
In all cases $w$ is eventually nondecreasing and $O(\log P)$.

Choose $c<\sigma<1$, with $\sigma<1/2$ in the last row, and
$D>2(1+\epsilon)$. Require the **one-based**
position $n$ of a marker to be divisible by
$$
 L_P=\prod_{p\le\sigma\log P}
 p^{\lfloor\log(D\log P)/\log p\rfloor}=P^{\sigma+o(1)},
$$
where $p$ denotes primes. The estimate follows from the prime number
theorem since the extra powers cost $o(\log P)$. For every prime
$\sigma\log P<p\le D\log P$, forbid a residue modulo $p$ as soon
as it already contains at least $A w(P)$ earlier markers, for a
sufficiently large fixed $A$. Each history has $O(w(P)\log P)$ earlier
markers. Thus the forbidden proportion at each prime is at most
$C_\sigma/A$.

### Keeping enough positions

The candidate multiples $n=L_P u$ give an interval of
$V=P^{1-\sigma+o(1)}$ integers $u$. Forbidden residue proportions
$a_p$ are unchanged. There are at most $M=O_D(\log P/\log\log P)$
primes. Use inclusion-exclusion through odd order
$s\sim\eta\log P/\log\log P$ for fixed $0<\eta<1-\sigma$.
For a subset of at most $s$ primes the intersection count is
$V\prod a_p$ up to an error at most the product of those primes, by
the Chinese remainder theorem. The total error is bounded by
$$
 2^M(D\log P)^s=P^{\eta+o(1)}.
$$
By the Bonferroni inequalities this odd truncation gives a lower
bound. Its main term divided by $V$ is at least
$$
 \prod_p(1-a_p)-
 \frac{(\sum_p a_p)^{s+1}}{(s+1)!}.
$$
Indeed apply the next even truncation to independent events with
these probabilities. Take $A$ large so $\sum a_p\le s/100$ and
$a_p\le1/2$. The product is at least $e^{-s/50}$ and the subtracted
term is at most $(e/100)^{s+1}$. Thus $P^{1-\sigma+o(1)}$ candidates
remain. In the last row the further exclusions of the marker tree
remove at most $P^{1/2+o(1)}$ candidates. Retain two children at every
step there. The tile lengths and cylinder mass estimates are unchanged,
so the [almost-every-branch argument](20261227-sparse-subspace.md)
applies.

In the second row retain one allowed position per tile and invoke
the prescribed-site result, since the longest gap through $N$ is
$o(N)$. This can delete some markers, which only helps the upper bounds.
In the first row keep one marker in every chosen band. Consecutive
positions satisfy $2n_j<n_{j+1}\le6n_j$ eventually. The decimal is
irrational and has finite exponent by the
[truncation argument](20261228-power-cutoffs.md#finite-exponent-at-the-boundary).

### Counting each word

Every marker after cutoff $T$ has $P\ge T/2$ up to endpoint rounding,
so every $m\le c\log T$ divides $L_P$ eventually. In $[T,T^2)$ all
markers have gaps greater than $H$ and there are at most
$O(\log T\,\max_{P\le T^2}w(P))$ of them. This proves the menu and
$E_m$ bounds. For a block other than $0^m$ or $0^{m-1}1$ to occur,
its unique marker must be in a fixed nonzero residue modulo $m$.
Then $m\nmid L_P$, so $m$ has a prime factor $p>\sigma\log P$,
necessarily at most $D\log P$. This prime is the same at every such
occurrence since $m\le H$ cannot have two prime factors exceeding
$(\sigma/2)\log T$. The fixed residue modulo $m$ fixes one modulo
$p$. At the last occurrence in the window, the greedy cap bounds
the total by $1+A w(P)$. This proves all three bounds for $F_m$.
