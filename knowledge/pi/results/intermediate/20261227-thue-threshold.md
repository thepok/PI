# Strict visits by the radix orbit of π to a symmetric interval

**Label** — `proof sketch`, using the arithmetic inputs in
[separation](20261227-shifted-blocks.md#separation) and the
[common multiplier argument](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier).
No priority or local formalization claim is made.

Write $t=0110100110010110\ldots$ for the Thue–Morse word, the fixed point
beginning in 0 of $\mu(0)=01,\ \mu(1)=10$. For fixed integer $b\ge2$ put
$$
 \tau_b=(b-1)\sum_{j\ge0}t_j b^{-j-1}.
$$
Thus $\tau_{10}=.0990900990090990\ldots$. Let $0<\beta<1$. For all large
integers $N$ there are
$$
 \gg_\beta (\log N)^{1/3}/(\log\log N)^{2/3}
$$
disjoint intervals of starts inside $[N^\beta,N)$, pairwise separated by
at least $N^\beta$, with the following simultaneous property. For every
$$
 y=(A\pi+B)/C,\qquad A,B,C\in\mathbb Z,\qquad
 1\le |A|,|C|\le b^{N^\beta},
$$
each interval contains a start $n$, possibly depending on $y$, with
$$
                       \|b^n y\|>\tau_b+b^{-N}.                 \tag{1}
$$
Here $\|\cdot\|$ denotes distance to the nearest integer. This holds for
$y=\pi$ itself, also simultaneously for both signs of $b^n\pi\pm b^{n+r}\pi$
inside the norm for all $1\le r\le N^\beta-1$. The intervals are
common, while a witness $n$ may depend on the sign and $r$.
The argument
even gives (1) with $b^{-\epsilon N}$ for any fixed $\epsilon>0$.

In decimal each such interval for $\pi$ thus has a digit in $1,\ldots,8$
or a start of $099$ or $900$, with the stronger requirement that in the latter
case the tail, complemented for $900$, exceeds $.0990900990090990\ldots$.
This concerns a designated symmetric interval. It improves $1/(b+1)$
for visits with a common multiplier at the cost of fewer intervals. The
[all-arc bound](20261227-strict-shift-gaps.md) permits freely chosen lags.
The result here gives neither a prescribed digit nor a fourth recurrent pair.

## A finite word observation

Call a binary word admissible if each factor, complemented when it starts in
1, is at most the initial segment of $t$ of the same length in lexicographic
order. Every admissible word splits into consecutive pieces of the form
$$
                   (\mu^j(a))^m,\qquad a\in\{0,1\},\quad m\ge1,
$$
with at most **three pieces per $j$**.

Indeed, remove the maximal initial constant run. All doubles in the remainder
have an opposite predecessor in the original word, since $0111$ and its
complement are forbidden. Consecutive double starts there are two or four
apart. Distance three would give $011011$ up to complementation, while
distance at least five gives $0110101$, both too large. Thus all double
starts have the same parity. Remove at most one more letter on the left and
one on the right so that all remaining disjoint pairs are $01$ or $10$.
The middle is $\mu(v)$ with $v$ admissible, since $\mu$ preserves order,
commutes with complement and fixes $t$. Recurse on $v$, stopping on the
empty word. The run and the two possible singletons at each step prove
the assertion.

If on $Q$ successive starts an irrational $y$ satisfies
$\|b^n y\|\le\tau_b+b^{-Q-4}$, their first digits form an admissible
word after relabeling $0,b-1$ as $0,1$. Indeed $\tau_b<1/b$ with gap at
least $(b-1)b^{-4}$ by its fourth digit. Complementing the digits of a
tail starting in $b-1$ gives its distance to one. At any first larger
digit within the first $Q$ places, the excess over $\tau_b$ is at least
$b^{-Q-3}$ since $t$ has no three consecutive ones. This argument also
covers base two.

## What follows just from two-term separation

Even without the common multiplier input, for each fixed $0<\alpha<1$
there is such a strict visit between $N^\alpha$ and $N$ for all large
$N$, for any fixed rational affine image with nonzero slope.
Indeed the decomposition uses $O(\log N)$ pieces. Cutting at
dyadic boundaries still leaves $O(\log N)$ pieces. Each intersection
in a band $[P,2P)$ has length $o(P)$ by the two-term argument below.
Their normalized total cannot cover $\gg_\alpha\log N$ full bands.
The same reasoning is uniform up to $|A|,|C|\le b^{N^\beta}$ if
$\beta<\alpha$. Taking the endpoint of the range to be $\lfloor
N^\gamma\rfloor$ with $\gamma$ sufficiently close to one and raising
the lower exponent slightly gives the margin $b^{-\epsilon N}$ as well.

## Crossing the threshold in a short range of scales

Let $M=2^J$ and
$$
 L=\lceil H J^{2/3}(\log J)^{2/3}\rceil,\qquad V=2^L M,
$$
for a sufficiently large absolute constant $H$. For every fixed $0<\alpha<1$
and all large $J$, every such $y$ with $1\le |A|,|C|\le b^{M^\alpha}$
has a start $M\le n<V$ with
$$
                      \|b^n y\|>\tau_b+b^{-V-4}.               \tag{2}
$$

Use the $L$ consecutive dyadic bands $[P,2P)$ from $M$ to $V$. As in
the common multiplier argument take $h$ dyadic of order $c\sqrt L/\log L$,
with $c>0$ small and fixed first. We may choose $H$ large enough that
$hL\ge1000J$. Set $K=\lfloor M/(2LU_h)\rfloor$, using the cutoff from
Anderson's Theorem 4 with $U_h\ge10h$, $\log U_h=O(h\log h)$.
In particular $\log_2(M/K)=O(\sqrt L)$ and $K\gg M^\alpha$.
At least $L/2$ bands satisfy, with $U=P/h$,
$$
 \|d b^i\pi\|>b^{-6U}
 \qquad(P\le i<2P,\quad 1\le d\le b^K,\quad i,d\in\mathbb Z).   \tag{3}
$$
Indeed the product of one failing multiplier per bad band has base-$b$
logarithm at most $LK\le M/(2U_h)$. As in the linked proof all chosen
exponents exceed Anderson's cutoff for the product and obey its exceptional
inequality, so only $O(h^2(\log h)^2)$ bands fail. Call the others good.

On a good band no word starting there in $y$ of length $8U$ has period
$p\le K/2$. Such a word implies
$$
 \big\||A|(b^p-1)b^i\pi\big\|
 \le |C| b^{p-8U}\le b^{-6U}
$$
by comparing the overlapping digits. Here $K\le U/20$ and
$M^\alpha=o(K)$, so (3) applies.

Independently, in **every** band a piece $(\mu^j(a))^m$ from the digits of
$y$ (using the relabeling above) occupies only $o(P)$ positions, uniformly.
If its intersection had length at least $\eta P$ for fixed $\eta>0$, set
$w=\lfloor\eta P/20\rfloor$. The piece has at most $8w$ different factors
of length $w$. When $p=2^j<w$ use periodicity. Otherwise use aligned tiles
of length $r$, the least power of two at least $w$, in the substitution.
A factor meets at most two such tiles, giving at most $4r$ choices from
their labels and the starting offset. Thus two length-$w$ blocks would
agree at starts $i<i'$ in the band, giving
$$
               \|A(b^{i'}-b^i)\pi\|\le |C|b^{-w}.
$$
The two-term real-phase separation estimate rules this out since
$i,i'=O_\eta(w)$ and $M^\alpha=o(w)$ uniformly.

Suppose (2) fails. Apply the finite word observation to the entire interval
of starts $[M,V)$. Sum the fractions of each good band covered by its pieces.
The result must be at least $L/2$. There are at most $3(1+J+L)$ pieces
in total. Those with $p\le K/2$ cover less than $8/h$ of each good band
they meet. Their total contribution is at most
$$
              (3(1+J+L)+L)8/h < L/8
$$
for large $J$, since cutting the pieces at band boundaries adds fewer than
$L$ intersections. For $p>K/2$ there are only $O(L)$ pieces since
$\log_2(V/K)=L+O(\sqrt L)$. They have $O(L)$ intersections and each
contributes $o(1)$ by separation. This contradiction proves (2).

To get (1), choose fixed $\beta<\gamma<\delta<1$ and $\beta/\gamma<\alpha<1$.
Pack successive ranges $[M,V)$ as above between $N^\gamma$ and $N^\delta$,
skipping one dyadic band between ranges. Their logarithmic lengths are
$O((\log N)^{2/3}(\log\log N)^{2/3})$, giving the stated count, and
$M^\alpha>N^\beta$, $V+4<\epsilon N$ eventually.

## More visits just below the threshold

For $1\le k\le N^\beta$ one gets
$$
 \gg_\beta \frac{(\log N)^{3/2}}{\log\log N\,\log(2k)}
$$
disjoint intervals as in (1), with $\tau_b-b^{-k}$ in place of its right
side. Indeed use the common multiplier argument directly with
$X=N^{1-\beta}$, so $K\ge8N^\beta$ in (3). The period exclusion above
continues to hold since $\log_b|A|,\log_b|C|\le K/8$.
Failure throughout an interval makes the digits admissible, and no piece
can have $2^j\ge k$, since its first $k$ normalized letters then match
$t$ and the remaining portion of $\tau_b$ is strictly less than $b^{-k}$.
There are at most $3\lceil\log_2 k\rceil$ pieces. Group the packed
$24U$ intervals of the linked proof in order, taking
$3\lceil\log_2 k\rceil+1$ at a time and using their convex hull, skipping
one further packed interval between groups for separation. A failure on
the hull would put one whole packed interval inside a single piece,
contradicting period exclusion. For $k=1$ the assertion is immediate.

For fixed $k$ a visit above $\tau_b-b^{-k}$ also occurs on every
subinterval of $[N,2N)$ of length $\gg N$ for all large $N$. Otherwise
the bounded number of pieces there contradicts the uniform $o(N)$
estimate from separation. This last assertion permits even
$|A|,|C|\le b^{o(N)}$.

## Why a fixed improvement needs other input

Every factor of $t$ is admissible. A normalized suffix at an odd position
begins with $001$ or $010$, and even positions reduce to half the index
under $\mu$. Now concatenate independent fair choices of $\mu^j(0)$ and
$\mu^j(1)$, with digits relabeled $0,b-1$, for fixed $j\ge1$. Every
length-$2^j$ window occurs in $t$ before relabeling since all four
two-letter words occur there. All tails therefore have distance to an
integer at most $\tau_b+b^{-2^j}$. These equally weighted block measures
are Ahlfors regular by the aligned grid argument in the
[all-base control](20261227-common-multiplier.md#an-all-base-control-with-no-exceptional-exponents).
That argument and the
[repeated-coefficient control](20261227-shifted-blocks.md#a-three-pair-control-for-the-full-repeated-coefficient-estimate)
apply to each of them, after prefixing an integer part 3 if necessary.
Almost surely both arithmetic estimates used above hold. Thus no fixed
positive addition to $\tau_b$ follows from those estimates alone.
