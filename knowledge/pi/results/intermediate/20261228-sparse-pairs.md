# Sparse signed pairs and the frequencies of all short words

**Label** — `proof sketch`. Use the [signed test](20261228-signed-multiplicity.md) with
$N=2^k$, $G=\lceil2\sqrt{k}\rceil$, and $q=3^A$ the least power
of three at least $(N/G)^2$. Write
$$
 X_i=\{10^ix\},\qquad \lfloor GqX_i\rfloor=Gp_i+b_i,\quad
 0\le b_i<G,\qquad P=3^{\lceil A/2\rceil},\quad D=q/P.
$$
Only signed residues of norm $\le D$ modulo $q$ will be used,
including zero. Two labels in the same interval of $D$ consecutive
integers always pass the residue restriction.

## A sample covering the digits once

Put $d=\lfloor\log_{10}P\rfloor$, $s=\lfloor N/d\rfloor$ and take
one start $N+vd$ for $0\le v<s$. Count the ordered pairs of
different sampled starts with $b_i=b_j$ and
$|p_i-p_j|_q\le D$ across **all** colors. Call the count $C$ and put
$$
                 Z_k=\frac{GqC}{s(s-1)(2D+1)} .
$$
Each pair has signed lift error below $1/G$. Sorting within colors
and advancing two pointers counts the pairs in $O(s\log s)$ time
and $O(s)$ storage, even with repeated labels.

**Label** — `conjecture`, calibrated after the sweep.
For $\pi$, $Z_k\le 1+1/k$ at every $k\ge9$.

**Label** — `proof sketch`. Even $\log(1+Z_k)=o(k)$ on a
subsequence implies V1. At all levels it implies decimal normality.
If $Z_k\le k^{O(1)}$ eventually, then for $L\to\infty$ the relative
error of the frequency on $[0,L)$ of each word of length $r$ is
$$
          O\left(\sqrt{\frac{10^r\log\log L}{\log L}}\right)
          \quad\text{when } 10^r\log\log L\le\log L .            \tag{1}
$$

Compare the [Fourier collision test](20261227-fourier-tensor.md)
on overlapping blocks. Here the sample uses disjoint blocks and the
frequency estimate will have matching examples even at zero score.
One $d$-digit word meets at most eleven bins
$\lfloor PX_i\rfloor=\lfloor p_i/D\rfloor$. Equal bins and colors
give counted pairs. For the empirical law $\mu$ of the $s$
nonoverlapping words, Cauchy therefore gives
$$
        10^d\sum_v\mu(v)^2\le 11GP\,(s+C)/s^2\ll k+Z_k .          \tag{2}
$$
In particular its relative entropy against uniform is at most
$J=\log(c(k+Z_k))$ by Jensen, for an absolute $c$. The first $m$
of these words have the same bound with $J_m=J+2\log(s/m)$.

Here is a bound avoiding a factor $r$ in the entropy cost for
overlapping occurrences. For $r\le d/2$, put $p=10^{-r}$,
$n=d-r+1$, and let $Y$ count the occurrences of any one such word
inside a $d$-digit string. Under the uniform law $U$ on these strings,
$$
        \log\mathbb E_U e^{t(Y-np)}\ll npt^2
                      \qquad(|t|\le1/4).                      \tag{3}
$$
In fact, group the $n$ starts into consecutive groups of $r$,
with just the last group possibly shorter. For $a\le r$ starts in
one group, its count $V$ satisfies
$\mathbb E_U\binom Vj\le ap/9^{j-1}$ for $j\ge1$. The first
selected start costs $p$. Each subsequent gap $g$ costs at most
$10^{-g}$ by the fresh digits if the overlap is consistent, and these
bounds sum to $1/9$. Expand $(1+z)^V$ with $z=e^t-1$. The linear
term is exactly $apz$ in expectation and all higher terms together
are $O(apt^2)$ even for $|t|\le1/2$. This gives the centered bound
for one group. Groups of the same parity use disjoint digits.
Multiply their bounds and apply Cauchy to the two parity classes
with parameter $2t$ to prove (3).

For the empirical law of the first $m$ words, Jensen applied to the
exponential divided by its density against $U$ gives
$t\mathbb E(Y-np)\le J_m+O(npt^2)$. Choosing either sign with magnitude
$\min(1/4,\sqrt{J_m/(np)})$ bounds the absolute internal frequency
error by $O(\sqrt{pJ_m/d}+J_m/d)$. This proves the subsequence
assertion for each fixed word.

For a partial band take all its complete sampled words. Boundary
crossings and the remainder cost $O(mr+d)$ starts. Since
$(m/s)\log(s/m)$ is bounded, the absolute count error is at most
$$
             O\left(N\big(\sqrt{pJ/k}+(J+r)/k\big)+d\right)
$$
uniformly in the cutoff, also for $m=0$. Sum over dyadic bands,
bounding positions below $\sqrt L$ trivially. This gives normality
under the all-level assumption and (1) when $J=O(\log k)$ since
then $r=O(\log k)$ in the indicated range.

## Sharp scale even with zero score

There exists one decimal with $Z_k=0$ at every sufficiently large
level such that the prefix of length $2^{k+1}$ omits $9^{r_k}$ for
$$
             r_k=\lceil\log_{10}(100k/\log k)\rceil .
$$
Thus the order of the range of $10^r$ in (1) cannot be enlarged
by any unbounded factor, even under the smallest possible upper
bound on the score.

Indeed in each band choose $s$ distinct $d$-digit blocks starting
and ending with zero and avoiding $9^{r_k}$. There are at least
$$
        10^{d-2}(1-2/10^{r_k})^{d-2}\gg
                    (N/\sqrt k) k^{-1/25} > s
$$
for large $k$, using the [elementary avoidance count](20261228-word-sumsets.md#scope-and-sharpness),
$d\le k$ and $10^d\asymp N/\sqrt k$. Tile them in any order and
fill all unused places and early bands with zeros. Runs cannot cross
the boundaries and $r_k$ is eventually nondecreasing. Distinct block
integers differ by at least ten, also on the circle modulo $10^d$,
so the actual tails differ by at least $9/10^d$ in circle distance.
Hence the rounded labels differ by more than $D$, since $q/10^d\ge D$
and $p_i=\lfloor q X_i\rfloor$. This proves the claim.

The same decimal can witness sharpness of (1) at $r=1$.
Require additionally at least $n/10+0.1\sqrt{n\log k}$ zeros in
the $n=d-2$ internal positions of each block. Under uniform sampling,
the probability of this requirement is at least $k^{-1/4}$ eventually.
Indeed sum the binomial probabilities over $\lfloor\sqrt n\rfloor$
counts just above the threshold. For each proportion $a$ there,
Stirling gives a lower bound of order
$n^{-1/2}\exp(-n D(a\Vert 1/10))$ where the binary relative entropy
is at most $(a-1/10)^2/0.09$ by $\log t\le t-1$.
Conditional on the zero count, the avoidance probability increases
weakly with that count. Replacing a uniformly chosen nonzero digit
by zero preserves avoidance and couples successive counts. Thus
the joint probability is at least the product, since conditioning on
an upper tail of counts can only increase the avoidance probability.
Even after the factor $k^{-1/4}$ there are more than $s$ choices.
All complete blocks now have positive zero bias, giving relative
error $\gg\sqrt{\log k/k}$ at dyadic endpoints from the last band
alone. This matches the upper bound in order.

## Restricted maximum in the busiest color

The busiest-color test itself can also be restricted to these
small residues. With all starts and only its winning color (least index in a tie), let
$R_D$ count the maximum multiplicity there among $|a|_q\le D$.
For its $s_*\ge N/G$ starts replace $C$ in (2) by
$(2D+1)R_D$, remove the factor $G$ on the right, and use $s_*$
in place of $s$. The resulting bound is $O(1+R_D)$.
An eventual word-avoider has exponentially few admissible $d$-words
as a fraction of $10^d$, by testing disjoint slots. Cauchy then
forces $R_D$ exponentially large in $k$. Thus $R_D=q^{o(1)}$
even on a subsequence suffices for V1 on the original winning color.

## Metric calibration

For uniform random $x$, $Z_k=1+o(1/k)$ almost surely. Here are
details accounting for the dependence of nearby starts.
Truncate each sampled tail at $H=\lceil6\log_{10}N\rceil$ digits.
The probability that any label changes is $O(sGq10^{-H})$,
summable. Each truncated label can be coupled to a uniform label
with error $\epsilon=O(Gq10^{-H})$ by extending its digits.
Labels at distance at least $H$ have independent defining blocks.

The independent uniform pair probability is $p_0=(2D+1)/(Gq)
\asymp1/N$. There are $O(s)$ ordered pairs closer than $H$ since
$H/d$ is bounded. For these a hit requires the true phase difference
modulo one to lie within $(D+1)/q+2\cdot10^{-H}$ of zero. That
difference is uniform by integer multiplication. Their expected
count is $O(s/P)$, negligible even after multiplying by $k^2$
relative to $s^2p_0\asymp N/k^2$. Markov gives a summable exception.

The remaining pair count has expectation
$s(s-1)p_0+O(sp_0+s^2\epsilon)$. In the variance expansion,
if one of four indexed endpoints is at distance at least $H$ from
all other three, conditioning on the others gives covariance
$O(\epsilon)$ since each fixed label has the same number of
partners. Quadruples with no isolated endpoint number $O(s^2)$
by bounded neighborhoods, including coincidences. Each costs
$O(p_0+\epsilon)$. The variance is therefore
$O(s^4\epsilon+s^2p_0)$ and Chebyshev at relative error $1/k^2$
gives a summable bound. This proves the calibration.

## Finite comparison

**Label** — `experiment`. Run
`python workflows/experiments/pi_sparse_pairs.py --full --busiest`
with Python 3.10+ and the tracked 4,700,000 fractional digits.
The default stops at 18 and omits the optional busiest-color check.
Thirty digits enclose each input and both endpoints certify the
reported label using the open right endpoint. The controls replace
every nonoverlapping 9 by 8 or 99 by 98, respectively, in the same
input. Both rules apply to the infinite digit stream and exclude
the indicated word.

| $k$ | sample size | $C(\pi)$ | $Z_k(\pi)$ | avoid 99 | full winning size | $R_D(\pi)$ | least maximizing nonnegative residue |
|---:|---:|---:|---:|---:|---:|---:|---:|
|16|16384|3362|0.986058|1.002483|8273|5|2968|
|17|32768|12096|0.997810|1.048130|14678|6|11113|
|18|65536|16086|0.995197|1.066468|29330|5|2142|
|19|131072|64356|0.995391|1.048969|58608|7|8808|
|20|209715|55476|1.005526|1.062150|117152|5|22495|
|21|419430|66254|1.000732|1.067736|210434|5|4911|

At levels 9 through 21 the $\pi$ sample passes all thirteen tests.
The 9-avoider fails every level and the 99-avoider fails 18, 20, 21.
For the optional last columns the script counts every pair in the
restricted range by incrementing the histogram at its shorter
distance once per unordered pair, twice at zero. Reverse order
accounts for the opposite residue. Zero had count zero at all six
levels. These are exact restricted maxima and only lower bounds on
the unrestricted signed maxima. There is no unbounded-level
estimate here for $\pi$.
