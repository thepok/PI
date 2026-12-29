# Ternary signed projections for weighted arctangent series

**Label — proof sketch.** Use the ordinary Taylor coefficients
$$
 c_j=\frac{(-1)^j}{2j+1}\left(\frac1{2^{2j+1}}+\frac1{3^{2j+1}}\right),
 \qquad x(B)=\sum_{j\ge0}10^{-B_j}c_j .
$$
Removing the weights gives $\arctan(1/2)+\arctan(1/3)=\pi/4$
by tangent addition. No compensating terms are used.

* For $B_j=2^j$ every length-$l$ decimal word has lower frequency
  at least $10^{-l}/3$. In fact the words have uniform frequency
  on all dyadic bands except a set of indices of zero upper Banach
  density. The latter means the fraction of excluded indices
  tends to zero uniformly over long intervals of indices.
* For $B_0=1$ and
  $$
           B_{j+1}-B_j=3^{\lfloor j/\sqrt{\log(j+2)}\rfloor}
  $$
  the number is normal in base ten. Here even the ratio of
  successive positions tends to one.
* An alternative with a short normality proof groups the **odd
  degrees** of the Taylor series into the intervals
  $3^{k-1}<2j+1\le3^k$ for $k\ge0$. Use $B_j=2^{3^k}$ throughout
  each group. This variant needs just a fixed-modulus prime number
  theorem and the same exponential sum estimate.

The proof constructs complete signed graphs with numerator labels
over powers of three. It makes no priority claim. None of the long
decimal windows used here survive on removing the weights.

## Short periods and long intervals

Write $s_n=\sum_{j\le n}10^{-B_j}c_j$ and call $n$ good if
$b_n=-v_3(s_n)\ge 3n/2$. Always
$b_n\le 2n+1+\log_3(2n+1)$. Put $G_n=B_{n+1}-B_n$,
using only positive gaps. For the grouped version use only
$n=(3^k-1)/2$.

Let $T$ be the least common multiple of $p-1$ and $p^{a_p-1}$
for primes $p\le y=2n+1$ with $a_p=\lfloor\log_p y\rfloor$.
Then
$$
 \log T\ll y\log\log y/\log y,\qquad v_3(T)=O(\log n).     \tag{1}
$$
The extra prime powers beyond first powers contribute
$O(\sqrt y\log y)$, including all $p^{a_p-1}$.
For the remaining primes use
[Kalmynin's shifted-prime estimate](https://mathoverflow.net/questions/404131/asymptotics-of-operatornamelcm-2-1-3-1-5-1-7-1-11-1-dotsc).
In detail the primes through $y/\log y$ cost $O(y/\log y)$ by
Chebyshev's bound. Each larger prime $r$ must have $kr+1$ prime
for $k\le\log y$. Here $k$ is even for large $r$. Apply
[Ford, Theorem 2.5](https://ford126.web.illinois.edu/sieve2023.pdf#page=19)
to the forms $u,ku+1$ up to $y/k$. They are admissible and
the local product in the second bound is $k/\varphi(k)$,
since a prime dividing $k$ sees one root instead of two.
This gives $O(y/(\varphi(k)\log^2 y))$ possibilities at each $k$.
Multiply by $\log y$ and sum, using
$\sum_{k\le z}1/\varphi(k)\ll\log(2z)$, which follows by
expanding $k/\varphi(k)=\sum_{d\mid k}\mu^2(d)/\varphi(d)$
and the convergent product for $\sum_d\mu^2(d)/(d\varphi(d))$.

For the first and third versions $\log T=o(n)$ suffices. Use
an arbitrary fixed cutoff $y/K$ instead of $y/\log y$. For
each fixed $k\le K$, $kr+1$ being prime excludes one nonzero
residue of the prime $r$ modulo each fixed prime not dividing $k$.
Using finitely many such moduli and the prime number theorem in
fixed progressions, their upper relative density is at most
$\prod_p(1-1/(p-1))$ over those odd moduli. This can be made
arbitrarily small. Let $K$ grow after taking the limit.

On every good band take a fixed $0<\eta\le1$, put
$i_0=B_n+n^2$, and use $n$ vertices at $i_0+jH$, $0\le j<n$.
Choose $H$ to be the largest multiple of $T$, with $3\nmid H/T$,
such that $nH\le\eta G_n-2n^2$. By (1) $nH\sim\eta G_n$
and $\log H\gg n/\sqrt{\log n}$, uniformly in the three
constructions for fixed $\eta$.
Set $z=10^{i_0}s_n$. Its reduced denominator is $3^{b_n}m$
where $(m,30)=1$ and $\operatorname{ord}_m(10)\mid T$ (order
one for $m=1$). Indeed $n^2$ extra places remove all powers
of two and five and $m$ divides $\operatorname{lcm}(1,\ldots,y)$.
For $j>k$ the signed rational label is
$$
             (10^{jH}-10^{kH})z\pmod1 .
$$
It has denominator $3^{b_n-2-v_3(H)-v_3(j-k)}$ by lifting
the exponent. Thus every edge has reduced exponent at least
$3n/2-O(\log n)$. The corresponding difference for $x(B)$
shadows this label through the $H$ common shifts with error
$O(10^{-n^2})$, since the Taylor series converges absolutely
and at least $n^2$ places remain before $B_{n+1}$.

Each fixed nonzero Fourier frequency of every label has vanishing
average over the $H$ shifts, uniformly in the edges. After reduction
the denominator $Q=3^a$ has $a\asymp n$. Split the $H$ shifts into
as few consecutive pieces as possible of length at most
$\lfloor\sqrt Q\rfloor$, balanced to within one. A piece has
length $L$ with $\log L\gg n/\sqrt{\log n}$. Absorb its starting
position into the unit numerator. In
[Korobov's estimate as stated by Vandehey, Theorem 2.4](https://arxiv.org/pdf/1606.07911#page=5)
the ratio $\log Q/\log(L-1)$ lies between two and
$O(\sqrt{\log n})=o(a)$. The normalized bound
$O(\exp(-c(\log L)^3/(\log Q)^2))$ tends to zero.

This supplies the entropy and spectral conditions of
[signed graphs](20261229-signed-graphs.md) with the present
parameters, with $m$ in the
entropy test tending to infinity sufficiently slowly by
diagonalization over fixed words and with at most two prefixes
for each error. Directly, the squared Fourier mean over the
$nH$ starts is bounded by the shift average of the squared
mean over vertices. Expanding yields $1/n+o(1)$ by the edge
estimates. Thus every fixed word has uniform frequency over
the initial fraction $\eta$ of every good band, up to $o(G_n)$
in counts. By a fixed finite mesh and monotonicity of counts
the error holds uniformly in $\eta\in[0,1]$.

## Which gaps are good?

For the grouped version each endpoint $2n+1=3^k$ maximizes
$2j+1+v_3(2j+1)$ strictly over $0\le j\le n$. Hence it is
good by the unique most negative ternary valuation. Because
these grouped bands have unbounded growth ratios, to deduce
normality for **prefixes inside** a grouped band we need
relative error even at fractions tending to zero. Repeat the
same proof replacing $\eta G_n$ by any integer between
$B_n/n$ and $G_n$. Its logarithm is still $\gg n$ uniformly.
Shorter prefixes are negligible compared to $B_n$. The full
preceding bands have aggregate error $o(B_n)$, proving normality.

For the dyadic version no two consecutive indices can be bad,
since $s_{n+1}-s_n$ has denominator exponent at least $2n+3$.
Through an arbitrary position in $[2^n,2^{n+1}]$, the good
bands cover at least one third of the positions up to $O(1)$.
At the endpoint $2^n$ group the preceding full bands in
consecutive pairs going backwards, each supplying at least a
third. At $2^{n+1}$ do the same, then interpolate linearly.
The uniform errors on good bands sum to $o(2^n)$, proving the
lower frequency.

For the second version two bad indices $n,n+r$ with
$1\le r\le\sqrt n$ are impossible eventually. Multiply
$s_{n+r}-s_n$ by $3^{2(n+r)+1}10^{B_{n+1}}$. Its valuation
exceeds $n/2$, and the terms from the arctangent of $1/2$
have valuation $\ge2n-O(\log n)$. The remaining sum is
$$
 (-1)^n\sum_{l=1}^r
       \frac{(-1)^l9^{r-l}10^{B_{n+1}-B_{n+l}}}{2n+2l+1}.
$$
Every exponent of ten here is divisible by
$3^{\lfloor n/\sqrt{\log(n+2)}\rfloor}$. Multiply by
$\prod_{l=1}^r(2n+2l+1)$ and replace those powers of ten by one.
The result is an integer divisible by
$3^{\lfloor n/\sqrt{\log(n+2)}\rfloor}$ by lifting the exponent.
Yet the integer is nonzero by strict alternating decrease and
has logarithmic size $O(\sqrt n\log n)$, a contradiction.

Finally $B_n\asymp\sqrt{\log n}\,G_n$. Indeed
$t/\sqrt{\log(t+2)}$ has derivative comparable to
$1/\sqrt{\log n}$ on $[n/2,n]$, giving geometric bounds
for $G_{n-j}/G_n$ there, and the earlier terms are negligible.
The bad gaps through $n$ have total length $O(G_n)$ by their
$\gg\sqrt n$ spacing in the last half and the same geometric
bounds. They have density zero in positions. Summing the good
band estimates proves normality.

## Sparsity of exceptional dyadic indices

For the first version fix $r\ge1$. If $n,n+r$ are bad, the
same multiplication and denominator clearing as above, now
omitting the factor $10^{B_{n+1}}$, shows that
$$
 F_r(n)=\sum_{l=1}^r(-1)^l9^{r-l}10^{-2^{n+l}}
              \prod_{1\le j\le r,\ j\ne l}(2n+2j+1)
$$
has valuation $>n/2$ for all large such $n$.
On each parity $n=2s+a$ this is a restricted power series in
$s\in\mathbb Z_3$, since
$10^{-2^{n+l}}=\exp(-2^{a+l}\log(10)\exp(s\log4))$
with the 3-adic logarithm and exponential. Both exponential
series converge in the power series norm since their arguments
have norm at most $1/3$. The series is nonzero by strict alternating
decrease at nonnegative integer $s$ in ordinary real arithmetic.

Such a series has finitely many zeros in $\mathbb Z_3$.
Indeed division by $s-\alpha$ at a zero gives a restricted
series, with coefficient $j$ equal to
$\sum_{t>j} c_t\alpha^{t-j-1}$ for original coefficients $c_t$.
The largest index attaining the maximum coefficient norm drops
by one. By compactness, eventually all these bad pairs must lie
in any fixed union of neighborhoods of the finitely many roots.
Taking arbitrarily small residue classes shows their starting
indices have zero upper Banach density. For fixed $R$, remove
the starts of such pairs for $1\le r\le R$. The remaining bad
indices have spacing greater than $R$. Letting $R$ tend to
infinity proves the assertion. This does not imply normality
for the dyadic weighting since a single bad band can comprise
half of a prefix.


### Prefix uniformity on logarithmic scales

For the dyadic weighting, fix a word $w$ of length $l$ and put
$p=10^{-l}$. Write $A_j(t)$ for the count of its occurrences minus
$p t$ on the first $t$ starts in $[2^j,2^{j+1})$, $0\le t\le2^j$.
The partial-band estimate above is
$\max_t |A_j(t)|=o(2^j)$ on the good bands.

For every fixed tolerance $\epsilon>0$, outside a set of $j$ of
zero upper Banach density, **every** prefix ending at
$2^j\le N<2^{j+1}$ has frequency of $w$ within $\epsilon$ of $p$.
Indeed choose fixed $K$ with $2^{-K}<\epsilon/2$. If the $K+1$
bands $j-K,\ldots,j$ are all good, the earlier starts contribute
at most $2^{j-K}/N$, and the errors of the full good bands and the
last partial one sum to $o(N)$. The excluded $j$ belong to a
finite union of translates of the bad-index set, plus finitely
many initial indices. The same holds simultaneously for any
finite list of fixed words.

There is also a uniform logarithmically weighted conclusion.
Write $v_i=\mathbf1_{\{w\text{ starts at }i\}}-p$, with fractional
starts from zero. Then
$$
 \frac{\sum_{M\le i<N}v_i/(i+1)}
      {\sum_{M\le i<N}1/(i+1)}\longrightarrow0
 \qquad\text{uniformly as }\log((N+1)/(M+1))\to\infty .
$$
Summation by parts bounds the harmonic-weighted error on any
subinterval of a good band by $O(2^{-j}\max_t |A_j(t)|)=o(1)$.
A bad band costs at most $O(1)$. The number of bad bands is
$o$ of the number of bands in any sufficiently long interval
of band indices, by zero upper Banach density. Summing these
bounds (the two partial endpoint bands are harmless) proves
the uniform weighted limit. In particular the weighted
companion has the usual logarithmic word frequencies.

Neither conclusion asserts ordinary normality for the dyadic
weighting: isolated bad bands may still have macroscopic weight
in a prefix. Both use the artificially separated rational
approximants and give no new occurrence in the unweighted
$\pi/4$ or $\pi$.

Research funded by Marcel Richter (thepok).

## Growing words

There is also a positive absolute $c$ such that simultaneously
for every $l\le c\log L$ and every word of that length, its
frequency in the first $L$ starts is

* at least $(1/3-o(1))10^{-l}$ in the dyadic version,
* $(1+o(1))10^{-l}$ in the grouped version.

For the second version the lower bound is
$(1-o(1))10^{-l}$ for $l\le c\log L/\log\log L$.

Here are details. Put $U_n=n$ for dyadic and grouped indices
and $U_n=n/(\log n)^{3/2}$ in the second version. In the graph
proof use $V=\lceil e^{0.01 U_n}\rceil$ vertices in place of
$n$ and test every integer frequency $1\le h\le V$. In the first
and second versions allow any initial segment of the good band
of length $M\ge e^{-0.01 U_n}G_n$. In the grouped version allow
$M\ge e^{-0.01n} B_n$. Choose the largest admissible $H$
with $VH\le M-2n^2$. The lost fraction is $O((VT+n^2)/M)$,
exponentially small in $U_n$. The reduced exponent on each
edge after multiplication by $h$ is at least
$$
          3n/2-2\log_3 V-O(\log n)\ge n .
$$
The piece length in the Korobov estimate still has logarithm
$\gg n$ for the dyadic and grouped versions and
$\gg n/\sqrt{\log n}$ otherwise. Thus the edge Fourier bound
is $O(e^{-aU_n})$ for an absolute $a>0$, including the tiny
shadow error multiplied by $h$. The diagonal costs $1/V$.
Taking the square root and applying the [Erdős–Turán inequality](https://pure.manchester.ac.uk/ws/portalfiles/portal/224503987/FULL_TEXT.PDF#page=36)
with cutoff $V$ gives discrepancy $O(e^{-a'U_n})$ on that
segment for some $a'>0$.

For the dyadic and second versions shorter segments cost at
most $e^{-0.01U_n}G_n$ in counts. Thus if $B_n\le L<B_{n+1}$,
the error summed over good bands of indices $j\ge n/2$ is
$O(Le^{-a''U_n})$, decreasing the constant, since $U_j\gg U_n$
and $B_{n+1}=O(L)$. Earlier bands have total length
$O(Le^{-a''U_n})$ by the growth formulas. In the grouped version
the current error is again $O(Le^{-a''n})$, including the cost
of any short initial segment. The previous group's index is
$(n-1)/3$ and all earlier groups have total length
$O(Le^{-a''n})$. Divide these errors by the cell width,
using $U_n\asymp\log L$ or $U_n\asymp\log L/\log\log L$
respectively and taking $c$ small. The bounds follow from the
fractions of good positions proved above.

## Graphs at the original parameters

For completeness the discrepancy just obtained also gives the
parameters of the original signed graph test on arbitrarily late
bands $[2^k,2^{k+1})$. For dyadic weights take a good band.
For grouped weights take $2^k=B_n$ at a group endpoint and
use the first $B_n$ positions of the gap. In the second version
there is an entire good gap inside each sufficiently late band.
Indeed the two gaps crossing its ends cost $o(2^k)$ because
$G_n/B_n\to0$, and the bad gaps have density zero.

On the selected intervals the discrepancy is
$o(10^{-4\sqrt k})$ since $U_n\gg k/\log k$. Put
$H_0=\lfloor\sqrt k\rfloor$ and let $q$ be the largest power
of three at most $2k$. Choose one vertex with tail within
$10^{-4H_0}$ of each $l/q$ for
$0\le l<\lfloor q^{1/4}\rfloor$. The intervals are disjoint
and discrepancy gives a hit for each. The complete graph with
differences of these labels now works exactly as in
[the original-parameter construction](20261229-lacunary-normality.md#complete-graphs-at-the-original-parameters).
This last construction uses the stronger discrepancy estimate.
The earlier graphs with different parameters enter its proof.
