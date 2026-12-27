# When most multiples contain every word of a growing length

**Label** — `proof sketch`. Let $x$ be irrational, take $M=10^L$
consecutive integer multipliers, and put $K=10^k$, with $k\ge1$
allowed to grow. Decimal words include leading zeros. The block
at start $n\ge0$ consists of the first digits of $\{10^n mx\}$,
using terminating decimals when possible. A word must fit entirely
inside the block to count.
Write $\ln$ for the natural logarithm.

As $L\to\infty$, the following guarantees hold uniformly in $x$
and in the multiplier interval.

* If $L/K-\ln K\to+\infty$, then for all but $o(M)$ multipliers $m$
  **every** length-$k$ word occurs recurrently in $mx$. In fact a
  common set of $M-o(M)$ multipliers has infinitely many common
  starts at which each of their length-$L$ blocks contains all
  these words.
* For one prescribed length-$k$ word, the same assertion about that
  word holds if $L/K\to\infty$.

The two thresholds are sharp for guarantees over all irrationals.
For a single sparse irrational the fraction failing the first test
stays bounded away from zero if $L/K-\ln K$ is bounded above, and
tends to one if $L/K-\ln K\to-\infty$. For the second test
the prescribed word may be taken to be $1^k$.

For $x=\pi$ there is also a finite-window conclusion under the
one-term arithmetic input stated below. Fix $C,\eta>0$. For all
but $o(M)$ multipliers, **every** interval of
$\lceil(1+\eta)L\rceil$ digits starting at an integer in $[0,CL]$
contains all the words in the first assertion, or the prescribed
word in the second, under the respective hypotheses. Each interval
can use one common length-$L$ subblock across all successful
multipliers.

These are statements about a growing family of multipliers.
Neither one selects $m=1$. The argument uses the
[common rotation spacing](20261227-rotation-spacing.md#one-common-start)
and sharpens the [growing-word bound](20261227-rotation-spacing.md#growing-words-on-the-same-samples)
to locate the transition to within a bounded distance in $L/K$. The earlier [multiplier-sampling estimate](20261227-multiplier-sampling.md)
also controls frequencies at lengths below a fixed fraction of
$\log_{10}L$ on proportional windows.

## Transfer from a uniformly random decimal block

Call a start $n$ separated if
$$
             \min_{1\le h\le M}\|h10^n x\|\ge 1/(11M).
$$
There are arbitrarily late such starts. Otherwise at every late
start choose a reduced $p_i/h_i$ with $1\le h_i\le M$ and
$|10^i x-p_i/h_i|<1/(11Mh_i)$. At consecutive such starts,
$$
 |10p_i h_{i+1}-p_{i+1}h_i|
 <(10h_{i+1}+h_i)/(11M)\le1 .
$$
Hence the rationals multiply by ten, as do the signed approximation
errors. An infinite run would make $x$ rational.

At a separated start, the tails of the $M$ streams are pairwise
separated by $1/(11M)$. Each length-$L$ cylinder contains at most
12 tails. Thus if a uniform length-$L$ decimal block fails a test
with probability $p$, at most $12pM$ streams fail at this start.
There are finitely many subsets of the multiplier interval. Some
set of successful multipliers of size at least $(1-12p)M$ repeats
at infinitely many separated starts. This proves the claimed
transfer, including the common subsequence. It works unchanged
for $z+mx$ with a common real $z$, or on an arithmetic progression
of $M$ multipliers with nonzero integer step by absorbing the step
into $x$.

## A bound for one or two target words

Let $k\to\infty$, $a=L/K$, and $r=\lceil2\log_{10} k\rceil$.
In an independent uniform block consider a list of $j=1$ or $2$
distinct length-$k$ words. A shift $1\le h<k$ is compatible for
an ordered pair of words when the first word's suffix of length
$k-h$ equals the second's prefix of that length. Allow the same
word in both places. If no shift $h<r$ is compatible for any such
pair, the probability of missing the entire list is at most
$$
              \exp\big(-(j-O(k^{-2}))a+O(k^{-2})\big).       \tag{1}
$$
For an arbitrary list a uniform upper bound is
$$
              \exp\big(-(j-j^2/9-O(k^{-2}))a+O(k^{-2})\big). \tag{2}
$$

Indeed take disjoint blocks of $B=\lfloor K/k^2\rfloor$ digits.
Inside one block there are $s=B-k+1$ possible starts for each
target. The sum of occurrence probabilities is $js/K$. For two
different starts at distance $h<k$, the joint probability for
each compatible ordered pair is $1/(K10^h)$ and otherwise zero.
Disjoint occurrences cost $1/K^2$ per pair. Thus the first two
terms of inclusion-exclusion give a hit probability at least
$$
 \frac{s}{K}\left(j-j^2\sum_{h=h_0}^{k-1}10^{-h}
                         -\frac{j^2s}{2K}\right)
$$
where $h_0=r$ for (1) and $h_0=1$ for (2). Here $s/B=1-O(k/B)$
and $k/B=o(k^{-2})$. Multiply avoidance probabilities over the
$\lfloor L/B\rfloor$ independent blocks, using $1-u\le e^{-u}$.
The discarded end costs $O(B/K)$ in the exponent. This proves
both bounds.

For a single word, a compatible self-shift $h$ is a period. There
are at most $\sum_{h<r}10^h=O(k^2)$ words with such a short
period. The probability of missing at least one of the $K$ words
is therefore at most
$$
 K\exp\big(-(1-O(k^{-2}))a+O(k^{-2})\big)
 +O(k^2)\exp\big(-(8/9-O(k^{-2}))a+O(k^{-2})\big).
$$
This tends to zero if $a-\ln K\to+\infty$. For $a\le2\ln K$
the error $O(a/k^2)$ is $o(1)$, and for larger $a$ the conclusion
is immediate. For one target use (2). For bounded $k$ use disjoint
length-$k$ samples directly, with miss probability at most
$(1-1/K)^{\lfloor L/k\rfloor}$ per target. The two arguments
cover arbitrary sequences of lengths by taking subsequences.

## Sharpness on one irrational

Take the [sparse example](20261227-rotation-spacing.md#one-common-start)
$x=\sum_{j\ge1}10^{-2^j}$ and $m=0,\ldots,10^L-1$. Its
irrationality follows from the unbounded gaps between infinitely
many ones. For fixed $m>0$ the decimal expansion of $mx$ eventually
consists of copies of the digits of $m$ separated by growing zero
gaps. Indeed sufficiently late summands have disjoint digit blocks
and the finite initial sum terminates before them. Consequently
a length-$k$ word with both endpoints nonzero is recurrent exactly
when it occurs in the length-$L$ decimal representation of $m$
padded on the left with zeros. This holds for $m=0$ too. Under the
chosen sampling this representation is a uniform random block.
Changing to $1,\ldots,M$ alters any fraction by at most $1/M$.

For any one word, let $p_j$ be the probability of avoiding it
in $j$ digits. For $j<k$ this is one, and for $j\ge k$
$$
                 p_j\ge p_{j-1}-p_{j-k}/K.
$$
Indeed a first hit ending at $j$ requires an avoiding prefix of
length $j-k$ and independently a specified final word. Inductively
$p_j/p_{j-1}\ge1-2/K$ for large $k$, since
$(1-2/K)^{-(k-1)}\le2$. Substituting these ratios back gives
$p_j/p_{j-1}\ge1-K^{-1}(1+O(k/K))$. Thus uniformly for
$a=O(k)$,
$$
                         p_L\ge e^{-a-o(1)} .               \tag{3}
$$
In particular $1^k$ has positive failure proportion bounded away
from zero whenever $a$ is bounded.

Let $\mathcal W$ consist of words with both endpoints nonzero and
no self-shift below $r$. Then $|\mathcal W|=0.81K-O(k^2)$. Let
$Z$ count the missing words of $\mathcal W$. When $a-\ln K$ is
bounded above, necessarily $k\to\infty$ and $a=O(k)$, so (1) and
(3) give $\mathbb EZ=(1+o(1))|\mathcal W|e^{-a}$. For a fixed
first word there are only $O(k^2)$ possible second words with a
compatible shift below $r$ in either direction, since only $h$
letters are free for each shift $h$. On all other distinct pairs
use (1) with $j=2$. On these exceptional pairs use (2). Hence
$$
 \mathbb EZ^2
 \le \mathbb EZ+(1+o(1))|\mathcal W|^2 e^{-2a}
                +O(K k^2)e^{-(14/9)a+o(1)} .
$$
The last term divided by $(\mathbb EZ)^2$ is
$O(k^2 e^{4a/9}/K)=o(1)$. The second moment bound
$\Pr(Z>0)\ge(\mathbb EZ)^2/\mathbb EZ^2$ proves the two claims
for simultaneous coverage.

## Locating a common block for $\pi$

Use the one-term form of [Darling's Theorem B as in the
shifted-block note](20261227-shifted-blocks.md#separation).
Write $c(q)$ for the positive part of $q$ remaining after removing
all factors of two and five. For fixed $C'>0$ and $\xi>0$, all
large $L$, $0\le i\le C'L$ and $1\le q\le10^L$, it gives
$$
               \|q10^i\pi\|c(q)>10^{-\xi L}.               \tag{4}
$$
Indeed the height is $10^{O_{C'}(L)}$ and bounded heights give
finitely many positive errors.

In a run of $S$ nonseparated starts beginning at $i$, the reduced
denominators used above obey
$h_{j+1}=h_j/\gcd(h_j,10)$, so $c(h_i)$ divides $h_{i+S-1}$.
Since the signed errors multiply by ten, the last approximation
gives
$$
 \|h_i10^i\pi\|c(h_i)
 < \frac{10^{1-S}h_i c(h_i)}{11M h_{i+S-1}}
 \le 10^{1-S}/11.
$$
By (4) every such run starting at $O(L)$ has length $o(L)$
uniformly. Fix $J=\lfloor\eta L/3\rfloor$ and partition the
nonnegative starts into consecutive intervals of $J$ starts.
In every piece meeting $[0,(C+\eta+1)L]$, choose one separated
start. There are $O_{C,\eta}(1)$ choices in total. Every interval
of $\lceil(1+\eta)L\rceil$ digits beginning at or before $CL$
contains the full length-$L$ sample from at least one of those
starts, since its possible sample starts include a whole piece.
The union bound over the chosen starts gives the claimed common
exceptional set. No arithmetic input is needed for the recurrence
or sharpness arguments.

## Why an arbitrary finite set of starts is different

Here is a separate sharpness example for counts based only on
the number $A$ of distinct $(L+k)$-words on a finite set of
starts. By [the first averaged coverage bound](20261227-word-threshold.md#finite-estimates)
the fraction of multipliers missing at least one word on those starts
is $O_\epsilon((MK)^\epsilon K^2/A)$, since each failed multiplier
loses at least $1/K$ in covered fraction. Let $K=10^k\ge1000$ and $K\le B\le M=10^L$ with $B$
integral. There are an irrational input and a finite start set with
$$
              \frac{3MK^2}{8192B}\le A\le \frac{MK^2}{128B}
$$
such that **every** $1\le m\le B$ misses the same word $5\,0^{k-1}$
on those starts. Thus an upper bound of order $K^2/A$ for the
exceptional fraction, apart from subpower losses, has the correct
dependence on these parameters. This controls both a prescribed
word and the test for all words on arbitrary finite starts.

Put $Q=\lfloor K/32\rfloor$. For each reduced $p/q$ with odd
$3\le q\le Q$ and $0<p<q$, keep the closed interval of radius
$1/(8qB)$ about $p/q$. It lies inside $(0,1)$. Distinct centers
are at least $1/(qq')$ apart and the sum of radii is at most
$1/(128qq')$, so all intervals are disjoint. For any point $y$
in such an interval and $1\le m\le B$, the circular distance from
$my$ to $1/2$ is at least
$$
                  1/(2q)-1/(8q)=3/(8q)>1/K ,
$$
using oddness of $q$. This excludes the entire target cylinder.

Take all the half-open decimal cells of width $1/(MK)$ contained
in these intervals. An interval has length $1/(4qB)$, or
$V=MK/(4qB)\ge8$ cell widths. Even discarding both end cells
leaves at least $V-2\ge3V/4$ full cells and there are at most $V$.
It follows that the number of cells is comparable to
$$
              \frac{MK}{B}
              \sum_{\substack{3\le q\le Q\\q\ {\rm odd}}}
                                      \frac{\varphi(q)}q .
$$
This sum is comparable to $Q$. For the lower bound include $q=1$
and use $\varphi(q)/q\ge1-\sum_{p\mid q,\ p\ {\rm prime}}1/p$.
The total loss is at most
$Q\sum_{j\ge1}(2j+1)^{-2}<Q/4$ by comparison with the telescoping
sum $\sum_{j\ge1}1/(4j(j+1))$. There are at least $Q/2$ odd integers,
and discarding $q=1$ still leaves a lower bound $Q/8$. The sum
is at most $Q$. Combining the bounds on the sum and on the
full-cell count per interval with $K/64\le Q\le K/32$ gives
the two explicit constants.
Finally concatenate the distinct $(L+k)$-words of the retained
cells, append any irrational decimal tail, and use exactly the
starting positions of the concatenated words. Each actual tail
lies in its prescribed cell. The finite examples on different
scales can also be concatenated successively into one irrational
input, inserting one marker and increasingly long zero runs
between scales to ensure irrationality.
