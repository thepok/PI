# Frequent words and fourth pairs at short lags

**Label** — `proof sketch`, using Anderson's Theorem 4 as in the
[common multiplier argument](20261227-common-multiplier.md).
Let $d_i$ be the fractional base-$b$ digits of $\pi$, starting at
zero. Take $k\ge2$, $X=N/k$ sufficiently large and
$$
 I=[\lceil\sqrt{Nk}\rceil,N),\qquad
 I_0=[\lceil\sqrt{Nk}\rceil,N-2k],\qquad
 G(X)=(\log X)^{3/2}/\log\log X.
$$
Count lag-$r$ pairs using both indices in $I$. Let $f_4(r)$ be the
fourth largest pair count, and $e(r)$ the number of starts outside
the three most frequent pairs at that lag. Break ties once. Thus
$f_4(r)\le e(r)\le(b^2-3)f_4(r)$. Count length-$k$ words by starts
in $I_0$, allowing overlaps. The right margin lets every digit of
such a word be compared forward at every lag $1\le r<k$.

There is an integer $B\gg G(X)$, with absolute implied constant,
for which both results below hold. In particular $k$ can be any
sublinear length. The pair labels and lags are not prescribed.

## Extra frequent words force many short lags

For an integer $1\le m\le B/2$ let $P_m(k)$ count the distinct
length-$k$ words with at least $m$ occurrences. Set
$$
 A=\{1\le r<k:e(r)\ge m\},\qquad h=|A|.
$$
Either $h=k-1$ or
$$
 P_m(k)\le 1+\sum_{j=0}^{k-1}2^{|A\cap[1,j]|}
                 \le (k-h+1)2^h.                       \tag{1}
$$
In the second case all the counted words use the **same two digits**.
Each lag in $A$ has $f_4(r)\ge m/(b^2-3)$.
Thus even $k+2$ frequent words force one short lag with that many
fourth pairs. For $P_m(k)\ge2^{\delta k}$, $0<\delta\le1$,
at least $\delta k-\log_2(k+1)$ lags do so. If
$P_m(k)>3\cdot2^{k-2}$, every lag does.
For a version with threshold $f_4(r)\ge m$ itself, take
$A=\{r:f_4(r)\ge m\}$ within this range,
$2(b^2-3)m\le B$ and count words with at least $b(m-1)+1$
occurrences.

## Rigidity below the fourth-pair budget

Put
$$
 D=e(1)+\sum_{2\le r<k}f_4(r).
$$
If $D<B$, there are two digits $a\ne c$ such that

* changing at most $D$ digits of $I$ produces a word on $a,c$ in
  which all occurrences of $c$ are at distance at least $k$ apart,
* in the **unchanged** digits each of at least $B-D$ disjoint
  intervals exhibits **all** the words
  $$
  a^k,\qquad a^j c a^{k-1-j}\qquad(0\le j<k)
  $$
  at starts in $I_0$.

In particular, writing $r_{k+1}$ for the $(k+1)$-st largest
length-$k$ count,
$$
 r_{k+1}+e(1)+\sum_{2\le r<k} f_4(r)\ \ge\ B .           \tag{2}
$$
The [earlier rank estimate](20261227-common-multiplier.md#affine-span-and-word-counts)
gives $\gg G(N/b^k)/(bk)$ on its own late window when $N/b^k$ is
large. It needs no hypothesis on short lags. The new alternative
uses $N/k$, with no length loss in the word count if $D\le B/2$.
It leaves open whether the fourth pair occurs at lag one.
When $k$ is much larger than $\log_b N$, even a sequence with
abundant short-lag pairs can have no repeated length-$k$ word.

## The arithmetic input and three-edge menus

Use the $B\gg G(X)$ disjoint packed intervals of $24U$ starts
in $I$ from the common multiplier argument at $X=N/k$.
Here $K\ge8k$, $K\le U/20$, and no $8U$-digit block in the band
has period at most $K$. These are the only arithmetic facts used.

Fix a lag $r<k$ and a packed interval where every internal lag-$r$
edge belongs to a given menu of three ordered pairs. Then the menu
has two digits and consists of either both crossing edges and one
loop, or both loops and one crossing edge.

Indeed a strongly connected component with branching inside it
needs more edges than vertices, forcing the first type. Otherwise
each cyclic component is a simple cycle. A path between distinct
cyclic components requires two loops and a single connecting edge,
the second type. In the remaining case follow the walk in each
residue class modulo $r$. After trimming $4r$ positions from each
end of the interval every remaining edge is on a cycle. The four
edges before and after it each contain a cycle, so an intervening
edge off a cycle would connect distinct cyclic components.
The middle therefore has period $6r$, a contradiction.

## Proof of (1)

For each $r\notin A$ fewer than $m$ intervals meet an internal
edge outside its menu. Thus for any two such lags $r,s$ there
is a packed interval clean for both. Their two-digit alphabets
agree, since otherwise the entire interval would be constant.
Here every position is incident to an internal edge at each lag.

Menus of the first type must have the same loop. Otherwise moving
by $r$ from the digit forbidden to repeat at $r$ forces the other
digit, then moving by $s$ forces the initial digit. Starting with
the other digit use $s$ then $r$. This would give period $r+s$.
Menus of the second type must have the same crossing direction.
If one permits only nondecreases at $r$ and the other only
nonincreases at $s$, rotate each consecutive segment of length
$r+s$ by $r$ positions. Every step is $+r$ or $-s$, so the digit
never decreases along the cycles. Thus it is constant on residues
modulo $\gcd(r,s)$ in each segment and hence on those residues
throughout the interval. This period is again impossible.

Consequently one can designate a digit $c$ and a single reading
direction in which every unmarked menu has just one allowed
successor from $c$. For the first type take the digit without a loop.
For the second type read in the direction making $c$ the endpoint of
the crossing. If only the second type occurs one can choose either
digit and orient accordingly.

Every counted word uses only the common alphabet. An outside digit
at a fixed position would produce $m$ distinct off-menu starts by
comparing forward at any unmarked lag. No internal edge of the word
can be off the corresponding unmarked menu either. In the version
with threshold on $f_4$ instead, an outside digit produces at most
$b$ different pairs, each occurring at most $m-1$ times. The packed
interval argument there uses $e(r)\le(b^2-3)(m-1)$.

Read from the chosen end. After the first $c$, if $j$ positions
remain, each one whose distance from that $c$ is unmarked is
forced. All earlier positions use the other digit. This gives
the sum in (1), including one word without $c$. Bound
$|A\cap[1,j]|\le\min(h,j)$ and sum to finish.

## Proof of (2) and the edit bound

Discard intervals containing an internal lag-one edge outside the
menu, losing at most $e(1)$. On a remaining interval the second
type is impossible at lag one, since a monotone binary word has
a long constant run. Denote the loop digit by $a$ and the other
by $c$. Thus the remaining intervals are binary with no adjacent
$c$'s.

Proceed in order $r=2,\ldots,k-1$. Within each surviving interval
the $c$'s are already at distance at least $r$ apart. At lag $r$
each interval exhibits $aa,ac,ca$. Indeed for $r\ge3$ each of
the first two length-$r$ blocks contains at most one $c$, giving
$aa$. For $r=2$ the absence of $aa$ at lag two would force any
adjacent $aa$ away from the right end to be followed by $cc$,
impossible. The initial segment would then alternate, also impossible.
If $ac$ is absent at lag $r$, each $c$ with room on its left has
another $c$ exactly $r$ earlier. Spacing then makes all $c$'s one
progression from the first $r$ positions until the final $c$.
There is a period-$r$ prefix followed by a constant suffix, one of
them at least $8U$ long. Reverse for a missing $ca$.

There are still more than $f_4(r)$ surviving intervals. Thus each
of $aa,ac,ca$ occurs more than $f_4(r)$ times on $I$, and every
other pair, including $cc$, occurs at most $f_4(r)$ times.
Discard intervals with an internal lag-$r$ pair $cc$ and continue.
At least $B-D$ intervals remain with $c$'s at distance at least $k$.

Each middle $12U$ contains a $c$ by period exclusion, giving all
$k$ placements of a single $c$ with room on both sides. It also
contains $a^k$. Otherwise every consecutive length-$k$ window
inside it would have exactly one $c$, giving period $k$ by
subtraction. The margins ensure the required starts lie in $I_0$.

For the edit assertion replace all digits outside $\{a,c\}$ by
$a$ and replace one endpoint of every original $cc$ pair at
distance less than $k$ by $a$. Each run of outside digits has at
least as many incident off-menu lag-one edges as its length, since
$I$ contains binary digits. These charges are disjoint between
runs and from the lag-one $cc$ edges. The longer $cc$ edges have
just been counted. Thus at most $D$ positions need change.

## Sharpness of the word count

For fixed $k$ and $0\le h\le k-2$ concatenate independent blocks
$u0^{k-1}$ with $u$ uniform on the binary words of length $h+1$.
For $1\le r\le h$ all four binary pairs occur with positive
frequency, and for $h<r<k$ the pair $11$ is impossible. The
length-$k$ words are precisely those binary words whose 1's have
diameter at most $h$, including the all-zero word. Every such word
occurs with positive frequency almost surely by the law of large
numbers on the blocks, placing its first 1 at the start of $u$.
Hence the upper bound $(k-h+1)2^h$ is attained. In decimal this is
an aligned block law of positive dimension, so the
[all-base comparison](20261227-common-multiplier.md#an-all-base-control-with-no-exceptional-exponents)
also applies almost surely. This sharpness is for (1), not a claim
of optimality for $\pi$.
