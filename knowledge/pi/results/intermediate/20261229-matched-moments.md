# Both strict comparisons for moment-matched samples of π digits

**Label — proof sketch.** Use [interval rank](20261227-interval-rank.md),
whose arithmetic input is the integer Subspace Theorem for curve
periods. Fix an integer base $b\ge2$ and $C>0$. Write $d_i$ for
the fractional digits of $\pi$ from zero. Let $I$ be any $N$
consecutive digit positions starting in $[0,CN]$. The following
hold uniformly for all sufficiently large $N$.

* Choose any $k\le (\log_2 N)/4$ distinct offsets $s$ between
  zero and $N^{1/3}$. On these positions take **any two different
  probability distributions with the same mean offset**. Translate
  them together. At some start inside $I$ the first distribution
  gives a strictly larger weighted mean digit than the second,
  and at another start it gives a strictly smaller one.
  All readings stay in $I$. The probabilities can be arbitrary
  real numbers chosen after seeing the digits.
* On the entire range $0\le s\le R=\lfloor N^\theta\rfloor$ with
  fixed $0<\theta<1$, this holds if the distributions agree in
  moments of orders $0,\ldots,m-1$, with
  $m=\lceil (R+1)/((1-\theta)\log_2 N)\rceil$. Even at
  $R=\lfloor N/8\rfloor$ one can take $m=\lceil(R+1)/3\rceil$.
  Thus both signs hold on a subspace of dimension proportional
  to the interval length.
* If just three adjacent pairs recur, every assertion holds
  for **each of the three pair indicators** separately, using
  starts with room for a further digit. In the first assertion,
  for instance, take any two distinct equal-sized sets with
  equal sums of offsets and union of size at most $(\log_2 N)/4$.
  Each set, on translation, can capture strictly more of the
  chosen pair than the other. There is no density or spacing
  hypothesis on the isolated digit.

The first assertion also gives a single strictly positive probability
distribution on all admissible starts for which the expected digits at
the chosen offsets lie **exactly on one affine line** as functions
of the offset. In the second assertion one gets a polynomial of
degree below $m$. These conclusions concern the original digits.
They do not give a fourth adjacent pair.

## A sign theorem

Write $E$ for unit forward shift. Take a nonzero real polynomial
$P(z)=\sum_{s=0}^R p_s z^s$ with at most $k$ nonzero coefficients,
divisible by $(1-z)^m$, $1\le m\le R\le N/100$. Suppose
$$
          2^k (bN)^{1+20R/N}(100R/N)^m\le1 .                   \tag{1}
$$
Then $f_i=(P(E)d)_i$ takes both signs for starts with $i+[0,R]$
in $I$. In fact, for each sign, the sum of absolute values over
starts of that sign is at least
$$
                  2^{-k-1}(bN)^{-20R/N}\sum_s |p_s| .           \tag{2}
$$
The first assertion uses (1) with $m=2$. The longer ranges use
the refinement below. Divisibility
is equivalent to $\sum_s s^j p_s=0$ for $0\le j<m$ using the
falling-factorial basis.

For the assertion about positive probabilities, project the digit
vectors at all admissible starts orthogonally to the space of
coefficient vectors annihilating the indicated moments. The two
strict signs in every nonzero direction imply that zero is interior
to their convex hull in that space. One can give every vector a
small positive mass, then compensate using that interior ball.
The unprojected mean vector therefore belongs to the span of the
moment columns. For a three-pair tail, the isolated-letter indicator
$u_i$ is an affine function of $d_i$ with nonzero slope. The two
crossing indicators are $u_i,u_{i+1}$, and the loop indicator is
$1-u_i-u_{i+1}$. For the last one one may apply the sign theorem
to $(1+z)P(z)$ if there is parameter slack. To retain the exact
stated ranges for all three indicators, the proof below instead
applies directly to each indicator stream.

## Volume of translates

Write $M(P)$ for Mahler measure, the absolute leading coefficient
times the product of $\max(1,|\alpha|)$ over the roots.
Let $a$ be the start of $I$, and put $J=[a+\lfloor N/4\rfloor,
a+\lfloor N/2\rfloor]$. We claim
$$
               \left(\sum_{i\in J}|f_i|^2\right)^{1/2}
                        \ge (bN)^{-20R/N} M(P).                 \tag{3}
$$
Take the raw digit Hankel matrix $H$ with starts at the first
$\lfloor N/8\rfloor$ positions of $J$ and columns at offsets
$0,\ldots,L-1$, $L=\lfloor N/16\rfloor$. It has full column
rank by interval rank. The same holds with each three-pair
indicator in place of the digit. Indeed a dependence would give
an affine relation in the digit columns at offsets through $L$
whose linear part is a nonzero multiple of the proposed relation
by $1,z$ or $1+z$. This contradicts the affine rank conclusion
with the same margin. In each case $H$ is integral, so its
column volume $\sqrt{\det H^tH}$ is at least one, and its operator
norm is at most $bN$.

Let $B$ have the $L-R$ coefficient columns of $z^jP$,
$0\le j<L-R$, padded to length $L$. In Gram–Schmidt, subtracting
any combination of earlier columns gives a polynomial $P Q$ with
$Q$ monic. Its coefficient Euclidean norm is at least
$M(P Q)=M(P)M(Q)\ge M(P)$, by the circle mean formula for
Mahler measure, Jensen and Parseval. Thus the volume of $B$ is at
least $M(P)^{L-R}$. Complete its column space by an orthonormal
basis $U$ of the orthogonal complement. Multiplying $[B,U]$
by $H$ multiplies volume by the volume of $H$, while the columns
of $HU$ increase the volume of $HB$ by at most $(bN)^R$.
Each column of $HB$ is a subvector of $(f_i)_{i\in J}$.
The product bound for volume and $R/(L-R)\le20R/N$ prove (3).

## Sparsity and Mahler measure

For a polynomial with $k$ terms one has
$$
                         \|P\|_1\le 2^{k-1} M(P),               \tag{4}
$$
where $\|\cdot\|_1$ is the sum of absolute coefficients.
Here are details. For degree $n$ we use $M(P')\le nM(P)$.
Reflect every root outside the unit disk to its reciprocal
conjugate and adjust the scale to preserve boundary modulus,
obtaining $P_0$. On $|z|=1$ the summands $z/(z-\alpha)$ of
$zP'/P$ keep their imaginary parts under reflection, and their
real parts have the form
$1/2+(1-|\alpha|^2)/(2|z-\alpha|^2)$. Reflection turns each
negative correction positive. Thus $|P'|\le |P_0'|$ on the circle
away from the roots. All roots of $P_0'$ are in the closed disk
by Gauss–Lucas, so the circle mean formula proves the derivative
bound.

Remove any initial monomial from $P$. For $k>1$ let $n$ be the
resulting degree. Both $zP'/n$ and $P-zP'/n$ have $k-1$ terms,
and Mahler measure at most $M(P)$, using the derivative bound on
the reversed polynomial for the second one. Induction gives (4),
starting with a monomial.

## Cancellation against a positive averaging window

Set $P=(1-z)^m Q$. Expanding $(1-z)^{-m}$ through degree $R-m$
gives $\|Q\|_1\le\binom Rm\|P\|_1$. With
$D=\lfloor N/(8m)\rfloor$, let $w$ be the indicator of
$[a,a+\lfloor N/2\rfloor]$ convolved with $m$ copies of the
uniform probability on $[0,D-1]$. Then $0\le w\le1$, it equals
one on $J$, and its support has room for every offset in $I$.
Each differenced uniform measure has absolute sum $2/D$. Hence
$$
 \left|\sum_i w_i f_i\right|
    \le b N(2/D)^m\binom Rm\|P\|_1
    \le b N(100R/N)^m\|P\|_1.                                  \tag{5}
$$
Indeed expand and collect weights at each digit. These weights are
the convolution of $w$ with the coefficients of $P$. Use
$D\ge N/(16m)$ and $\binom Rm\le(eR/m)^m$.
By (1), (3) and (4), the right side is at most half the lower
bound for $\sum_i w_i|f_i|$ from (3). Taking the positive and
negative parts proves (2).

## Longer filters

Since $M(Q)=M(P)$, we have $\|Q\|_1\le 2^{R-m}M(P)$ by
(4). Thus with the same convolution construction, for any initial
interval of length at most $N$ and width $D$ of the uniform factors,
$$
             \left|\sum_i w_i f_i\right|
                    \le b N\,2^R D^{-m} M(P).                  \tag{6}
$$
Always use $n=N-R$ available starts, or $N-R-1$ for pairs,
and an initial indicator of the first $n-m(D-1)$ starts.

For $R=\lfloor N/8\rfloor$, $m=\lceil(R+1)/3\rceil$, take $D=9$.
The weights equal one throughout
$J=a+[\lceil11N/32\rceil,\lfloor17N/32\rfloor]$, since the
two end regions have length $8m$ each. In the volume argument
use the first $\lfloor5N/32\rfloor$ rows of this $J$ and
$L=\lfloor9N/64\rfloor$ columns. Interval rank still applies
and the translated outputs still fit in $J$.
Since $R/(L-R)\le9$ for large $N$, the absolute weighted sum
$\sum_i w_i|f_i|$ is at least $(bN)^{-9}M(P)$.
But $2^R9^{-m}\le(8/9)^{R/3}$. Thus the signed sum is strictly
smaller in magnitude, giving both signs.

## One adjustment of the uniform law

For $R=\lfloor N^\theta\rfloor$ take
$m=\lceil (R+1)/((1-\theta)\log_2 N)\rceil$ and
$D=\lceil 2N^{1-\theta}\rceil$. Then $m(D-1)=O_\theta(N/\log N)$.
The original $J$ in (3) lies on the plateau. Equations (3) and (6)
give
$$
      \left|\sum_i w_i f_i\right|\le \eta\sum_i w_i|f_i|,
 \qquad \eta=(bN)^{1+20R/N}2^R D^{-m}=o(1/\log N).
$$
Indeed $2^R D^{-m}\le 2^{-m-1}$. This proves both signs.
If $m$ is increased to $\lceil4(R+1)/(3(1-\theta)\log_2 N)\rceil$,
use $D=\lceil2N^{3(1-\theta)/4}\rceil$ instead. The last exponential
bound still holds and $m(D-1)=O_\theta(N^{1-(1-\theta)/4})$.

For the first assertion take $R$ equal to the largest offset,
$m=2$, $\lambda=1/50$, $D=\lfloor N^{1-\lambda}/m\rfloor$.
Use (3), (4) and the first inequality in (5) instead of (6).
The same bound for the signed sum holds with
$$
 \eta=2^{k-1}(bN)^{1+20R/N}
                 (4eR/N^{1-\lambda})^m=O(N^{-\lambda}),
$$
since $1/4+1+2(1/3-49/50)<-1/50$.

Write $v_i$ for the projected digit vectors above. The symmetric
convex set $\{\sum_i t_i w_i v_i: |t_i|\le\eta\}$ has support
function $\eta\sum_i w_i|f_i|$ in each tested direction. Hence
it contains $-\sum_i w_i v_i$ by separation. The corresponding
weights $(1+t_i)w_i$ give the claimed strictly positive law on
normalization. In total variation its distance to uniform is
$O(\eta+m(D-1)/N)$ since the weights equal one except on the two
end regions before the adjustment. Thus the costs are $O(N^{-1/50})$
for the sparse offsets and $O_\theta(1/\log N)$ for the sublinear
range, improving to $O_\theta(N^{-(1-\theta)/4})$ with the larger
moment count. A single law yields all moment identities on the
chosen offsets simultaneously.

## A comparison with very unequal spacings

For any fixed $K>0$ the two values
$$
             d_i+d_{i+r+s},\qquad d_{i+r}+d_{i+s}
$$
occur in **both strict orders** for every $r,s\ge1$ with
$rs\le KN$, using $i\in I$ and allowing the other indices past
$I$. Each order occurs at a number of starts tending to infinity
uniformly. The same holds for each recurrent pair indicator in
the three-pair case. If $r+s\le N/2$, using just the first half
of $I$ keeps the digits inside $I$, trimming one more start for pairs.

Use $P=(1-z^r)(1-z^s)$ so that $\|Q\|_1=rs$ for $m=2$.
The smoothed sum in (5) is $O_b(rs/N)=O_{b,K}(1)$, independently
of how far the readings extend. Yet $\sum_{i\in J}|f_i|$ tends
to infinity. Split $J$ into any fixed number of consecutive pieces
of comparable length. On each, interval rank applies with at most
four singleton offsets bounded by $(K+1)N$, so each piece has at
least one nonzero integer value. For pair indicators use the same
affine substitution, with at most eight singleton offsets.
This proves divergence of both signed masses and hence of both
counts since $|f_i|\le4b$.

## Many separated changes of sign, for π and its reciprocal

This section additionally assumes [Anderson v1.0, Lemma 3](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits.pdf#page=3)
as used in [asymmetric jets](20261229-asymmetric-jets.md) and
[reciprocal jets](20261229-reciprocal-jets.md). Fix a base, an
integer $m\ge2$ and $0<\eta<1$. Put $H=\lfloor\log_2 X\rfloor$.
Among the first $X$ fractional positions there are
$\gg H^{3/2}/\sqrt{\log H}$ disjoint intervals, common to both
numbers and all the following choices. In each interval **both**
strict signs occur for every filter of either kind, with all
readings inside that interval.

1. Take the iterated difference $\prod_{j=1}^m(1-E^{r_j})$
   for positive integer lags satisfying
   $\max r_j\le X^{1-\eta}$ and $\prod_j r_j\le X^{m-1-\eta}$.
   Thus for $m=2$ the two outer digits beat the two inner ones
   and lose to them, for every $rs\le X^{1-\eta}$.
2. Take any nonzero real polynomial $P(E)$ divisible by
   $(1-E)^m$ of degree at most $X^\rho$, where
   $0<\rho<1-1/m$ is fixed, with at most
   $(m(1-\rho)-1-\eta)\log_2 X$ nonzero coefficients.
   This part has content when the coefficient of $\log_2 X$ is
   positive. The intervals may depend on $\rho$.

This gives at least that order of sign changes in each output
after deleting zeros. If one of the numbers has just three
recurrent pairs, both conclusions hold on the same intervals
for each of its three pair indicators. Locations of the positive and negative
values inside each interval can depend on the filter and the number.

Take $\sigma<1$ sufficiently close to one in terms of $m,\rho,\eta$.
Let $h$ be a power of two of order $\kappa\sqrt{H/\log H}$.
Use dyadic bands $[B,2B)$ with $X^\sigma\le B\le X/2$.
Apply the [short digit window](20261228-mask-bases.md#a-short-digit-window)
to both numbers with parameter $32h$ and $\epsilon=1/20$.
The two jet estimates discard only $O(h^2\log h)$ bands together,
leaving $\gg_\sigma H$ for small enough $\kappa$.
In each remaining band use all $h$ tiles of length $N=B/h$.

On each tile the volume proof of (3) above applies verbatim.
Indeed with the original $J$ the Hankel matrix uses a segment
of length $\lfloor N/8\rfloor+\lfloor N/16\rfloor-1$ starting
at some $i\in[B,2B)$. This length is between $i/(32h)$ and $i$.
The short-window result excludes a recurrence of degree at most
$9/20$ of that length, more than the maximum column offset.
If a column dependence has actual degree $t<L-1$, use the
shorter segment of length $\lfloor N/8\rfloor+t$, still in range.
For a pair indicator substitute the affine digit formula above.
Applying $E-1$ removes the constant, loses one row and leaves
a nonzero digit relation of degree at most $t+2$. Its degree
is still below $9/20$ of the adjusted segment length. The
weights in (5) leave room for the extra pair digit. Hence the
required full rank holds without any fixed bound on $i/N$.

In the first case $R=\sum r_j=o(N)$,
$M(P)=1$ and $\|Q\|_1=\prod r_j$. The weighted signed sum
in (5) is bounded by $O_{b,m}(N^{1-m}X^{m-1-\eta})=o(1)$,
whereas (3) gives an absolute weighted sum at least $1-o(1)$.
In the second case the left side of (1) is bounded by
$X^{(m-1)(1-\sigma)-\eta+o(1)}=o(1)$.
Both calculations use $\sigma>1-\eta/(2m)$, and we can
also require $\sigma>\rho$. This proves both assertions.

## A common near-uniform law for several powers

The [joint rank theorem](20261228-joint-ranks.md) permits a
simultaneous signed version, not just independently chosen laws
for each stream. Fix any finite list of distinct nonzero integer
exponents $e_j$, allowing negative ones, and write $d_{j,i}$ for
the base-$b$ fractional digits of $\pi^{e_j}$.

In each proportional window $I$ as above choose arbitrary sets
$S_j\subset[0,R]\cap\mathbb Z$, $R=\lfloor N^{1/3}\rfloor$, with
$$
     K=\sum_j |S_j|\le\frac{\log N}{4\log\log N}.
$$
Here logs are natural. On the common admissible starts (reserve
$R$ places on the right), there is **one** strictly positive
probability law at total variation distance $O_{b,(e_j)}(N^{-1/24})$
from uniform, under which the expected digits at $S_j$ lie on
an affine line in the offset for **every** $j$. The slopes and
intercepts can differ. The law may depend on the chosen sets.

Moreover every nonzero real collection of filters $P_j$ supported
on $S_j$ with $(1-z)^2\mid P_j$ separately takes both strict signs
in the single mixed output
$$
        f_i=\sum_j(P_j(E)d_{j,\bullet})_i .
$$
For example this applies to any real linear combination of
second differences of $\pi$ and of $1/\pi$ at distinct offsets
within the stated budget, provided the combined filters are not
all zero. It forbids a permanent one-sided comparison even when
the coefficient ratio is chosen after seeing the window.

Indeed, the real numbers represented by these streams, together
with one, are rationally independent by transcendence of $\pi$,
and lie in the curve-period field, including for negative
exponents. Apply joint rank on a central proportional
subinterval $J$ to the full contiguous offsets $[0,R]$ in each
stream. Their total number is $o(N)$. The selected $K$ columns
are independent, so choose $K$ rows with a nonzero integral
minor. Writing $p$ for the concatenated coefficient vector,
Hadamard's bound on the cofactors of this minor gives
$$
 \max_{i\in J}|f_i|
       \ge \frac{\|p\|_1}{K^2(b\sqrt K)^{K-1}}
       \ge N^{-1/8-o(1)}\|p\|_1 .
$$
Here the trivial empty case is omitted; the estimates are uniform
in the offset choices.

Set $n=N-R$ and $D=\lfloor N^{23/24}\rfloor$. On the $n$
admissible starts use weights $w$ obtained by convolving the
indicator of the first $n-2(D-1)$ starts with two uniform laws
on $[0,D-1]$. They lie in $(0,1]$ throughout, equal one in the
central proportional interval $J$, and differ from one at only
$O(D)$ endpoints. For $Q_j=P_j/(1-z)^2$,
$\sum_j\|Q_j\|_1\le\binom R2\|p\|_1$. Expanding the differences
as in (5) therefore gives
$$
   \left|\sum_i w_i f_i\right|
       \le O_b(N R^2/D^2)\|p\|_1
       =O_b(N^{-1/4})\|p\|_1.
$$
Since $\sum_i w_i|f_i|\ge\max_{i\in J}|f_i|$, this is
at most $\eta\sum_i w_i|f_i|$ for $\eta=N^{-1/12}$ and all
sufficiently large $N$. The strict signs follow. The same
zonotope argument used above, now projecting the concatenated
rows onto the direct sum of the moment-annihilating coefficient
spaces, adjusts each weight by a factor $1+t_i$, $|t_i|\le\eta$,
to annihilate every direction simultaneously. Normalizing gives
the stated total variation bound $O(D/N+\eta)$.

If a stream has the three-pair form, including the successor
offsets in its budget makes the same law balance the three
pair indicators affinely as well, by their linear formulas.
This is joint information about a *weighted average*, not
simultaneous pointwise signs for all filters. In particular
the [sparse integer-subspace control](20261227-sparse-subspace.md)
has all the joint rank inputs over its own coefficient field,
and only three recurrent pairs in its original digit stream.
No new recurrent digit or pair of $\pi$ is proved. A further
input testing a forbidden joint row or nonlinear carry, rather
than these linear averages, is needed.

Finite control: the T173 Machin enclosure certifies the first
1200 fractional digits of $\pi,\pi^2,1/\pi$ by exact rational
endpoint multiplication and inversion. For offsets
$0,1+h,2+2h$ in each stream ($1\le h\le40$), the stacked
nine columns have rank nine modulo 101 on each of three
100-start windows beginning at $20,200,500$. Twenty exact
integer checks on the two-box convolution also agree with
the second-difference expansion across the three streams.
These 120 rank and 20 convolution checks are only finite
controls; the asymptotic conclusion uses joint rank.

Research funded by Marcel Richter (thepok).
