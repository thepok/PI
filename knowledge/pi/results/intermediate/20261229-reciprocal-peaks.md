# A common nonzero Fourier peak for reciprocal marker sets

**Label — proof sketch with an exact finite check.** Suppose $\pi$
and $1/\pi$ each have only two recurrent decimal digits. Use the
marker choices of [every position](20261229-every-position.md#choosing-the-markers).
In particular, when there are just three recurrent pairs in each
stream and both loop digits are prime to three, take the isolated
digits as markers. Use fixed cutoffs and write $A,B$ for the two
sets of positions, $r_n$ for their cross-sum counts. Assume
$$
                        r_n\le16\quad\text{eventually}.             \tag{1}
$$
There is no spacing assumption. For $S=A,B$ put
$$
 s=|S\cap[1,N]|,\quad F_S(t)=\sum_{j\in S\cap[1,N]}e^{2\pi ijt},
 \qquad E_S(H)=\sum_{d=1}^H R_S(d;N)
$$
using the [positive difference counts](20261229-reciprocal-differences.md).
Write $a,b$ for the two sizes. Then $ab\asymp N$. Set
$H=\lfloor cN/(a+b)\rfloor\asymp\min(a,b)$ for a sufficiently
small fixed $c>0$. There is an absolute integer $D$ such that at
every sufficiently large $N$ there is **one** frequency $t$ within
$O(1/H)$ of some $j/D$, $1\le j<D$, satisfying all three bounds
$$
 |F_A(t)F_B(t)|\gg\sqrt{NH},\quad
 |F_A(t)|\gg\sqrt{\frac{NH}{b+E_B(H)}},\quad
 |F_B(t)|\gg\sqrt{\frac{NH}{a+E_A(H)}}.                           \tag{2}
$$
The hypothesis therefore excludes simultaneous square-root Fourier
bounds even with losses $\min(a,b)^{1/4-\epsilon}$ on these small
arcs. Under (1), **each** set separately satisfies at this same
frequency
$$
             |F_S(t)|\gg\sqrt{s\,|S\cap[1,H]|}.                    \tag{3}
$$
In fact, writing $S'$ for the other set, any interval of length
$2H+1$ contains $O(H/|S'\cap[1,H]|)$ members of $S$. Add all
members of $S'\cap[1,H]$ and use the bounded representation
count. Thus $s+E_S(H)\ll sH/|S'\cap[1,H]|$, which gives (3)
from (2) and $ab\asymp N$. For example, if the two counts grow
as $N^{\alpha+o(1)},N^{1-\alpha+o(1)}$ for $0<\alpha<1$, both
Fourier sums are at least $s^{(1+\min(\alpha,1-\alpha))/2-o(1)}$
in terms of their own sizes.

If the maximum positive difference multiplicity in each set
is $N^{o(1)}$, then **both** Fourier sums have size at least
$N^{1/2-o(1)}$ at the same nonzero frequency. Indeed $a,b\le
N^{1/2+o(1)}$ by counting pairs, so $a,b,H=N^{1/2+o(1)}$ and
$E_A(H),E_B(H)\le N^{1/2+o(1)}$. This rules out even one set
with a fixed power saving from its total size in these arcs in
that regime. The repeated-difference estimates alone permit
polylogarithmic multiplicities.

The proof uses the reciprocal relation. It does not exclude
concentrated spectra or show a fourth recurrent pair. For (2)
one may replace (1) by
either $\sum_{n\le X}(r_n-16)_+=o(X)$ or
$$
       \limsup_{X\to\infty}\frac1X\sum_{n\le X}r_n
                                      <499/63=7.9206\ldots .     \tag{4}
$$
This allows unbounded spikes with no second moment assumption. In the case (4), $c$ may depend
on the strict margin.

## Two compulsory levels on a carry orbit

The upper bound on $ab$ follows by summing $r_n$ through $2N$,
and the lower by the weighted count (2) of every position.
Both cardinalities tend to infinity. Use the normalized carry
$T_j$ of that paper with a common fixed cutoff $L$ after any
exceptional digits. If necessary increase the cutoffs, which
preserves the hypotheses. In the proof below the transforms
and counts can still use the original sets. The finitely many
removed markers affect only $O(a+b)$ additional coefficients
through $2N$, with bounded contributions per coefficient.
Here $A(2N)+B(2N)\ll a+b$ follows by monotonicity and the
two-sided estimate for the product at $N$ and $2N$.

Far enough inside an interval empty of both marker sets, $T_j$
modulo one has exact denominator $q=3^\alpha7^\beta$ with
$4\le\alpha\le8$, $0\le\beta\le2$. The fractional part advances
by multiplication by ten modulo one throughout the interval.
Take $D$ the order of ten modulo $3^8 7^2$. Every such orbit has
at least two **distinct** points strictly above $7/9$. Indeed
the translation subgroups in [the rational orbit calculation](20261229-every-position.md#a-rational-orbit)
give equally spaced subsets of size at least 21 for
$\alpha\ge6$ or $\beta=2$. For the remaining grids use

~~~python
from math import gcd
for q, period in [(81,9), (567,18), (243,27), (1701,54)]:
    orbit = {pow(10,j,q) for j in range(period)}
    assert pow(10,period,q) == 1 and len(orbit) == period
    assert min(sum(9*(n*x % q)>7*q for x in orbit)
               for n in range(q) if gcd(n,q)==1) >= 2
    assert min(max(567*(n*x % q) for x in orbit)
               for n in range(q) if gcd(n,q)==1) >= 499*q
~~~

Thus every orbit also has a point at least $499/567$.
First suppose the total excess over 16 is $o(X)$.
For comparison with the convolution put
$$
 r^N_n=[z^n]\Big(\sum_{a'\in A\cap[1,N]}z^{a'}\Big)
                \Big(\sum_{b'\in B\cap[1,N]}z^{b'}\Big),\qquad
 Z_i=\sum_{\ell\ge1}10^{-\ell}r^N_{i+\ell}\quad(i\in\mathbb Z).
$$
On $1\le i\le N/2$ we have
$$
 \sum_i |Z_i-T_i|=o(N),\qquad
 \sum_i (Z_i-16/9)_+=o(N).
$$
In the first estimate the two linear marker terms in the carry
and the cutoff changes cost $O(a+b)=o(N)$ by geometric summation.
Beyond $N$ even $r_n\le n$ makes the truncation loss negligible.
The second estimate follows by the same summation of excesses.

For $1\le i\le N/4$ consider $[i,i+DH+D]$. All but at most
$(DH+D+2L+20)(a+b)$ such starts avoid markers on this interval
with the extra left margin $2L+10$, ignoring a bounded initial
segment. Choose $c$ small. The average over these starts of
$$
 \frac{1}{H}\sum_{s=0}^{D-1}\sum_{v=0}^{H-1}
   \left(|Z_{i+s+Dv}-T_{i+s+Dv}|+(Z_{i+s+Dv}-16/9)_+\right)
$$
is $o(1)$ by summing first in $i$. Thus for $\gg N$ starts this
quantity tends uniformly to zero and the orbit rule holds.

At any of the two indicated residues $s$ write the fractional
part as $\theta\in(7/9,1)$. Then
$$
                 Y_{i+s}=\frac1H\sum_{v=0}^{H-1} Z_{i+s+Dv}
                            =\theta+o(1).
$$
Indeed among the lifts $\theta+m$, $m\in\mathbb Z$, only
$\theta$ is in $[0,16/9]$, with all others a fixed positive
distance outside. Quantitatively for $Z\ge0$,
$|Z-\theta|\ll |Z-(\theta+m)|+(Z-16/9)_+$ uniformly on the
finite grids. The two levels differ by at least $1/(3^87^2)$.
By telescoping over at most $D$ neighbors and bounded overlap,
$$
                    \sum_{i=1}^N|Y_{i+1}-Y_i|\gg N .
$$

Under (4) instead, work with all starts $1\le i\le N-DH-D$,
dropping the excess terms from the estimates. The truncation
error in the first estimate remains $o(N)$ since even at
$n>N$ both the truncated and original representation counts
are bounded by $a+n-N$. At the highest residue in each retained
orbit, $Y_{i+s}\ge499/567-o(1)$, since $Z$ is nonnegative and
the finitely many possible fractional parts stay away from one.
But the sum over all these starting positions of $Y_i$ is at
most $\sum_{n\le N}r_n/9+o(N)$, by the same tail bound. Choose
$c$ sufficiently small relative to the margin in (4) so that
the excluded starts cost less than half that margin after scaling
by $1/9$. For $\gg N$ retained starts $Y_i$ must then be a fixed
amount below $499/567$. Telescoping gives the same absolute
difference bound.

## Isolating nonzero frequencies without a second moment

Write $e(t)=\exp(2\pi it)$, $K(t)=H^{-1}\sum_{v<H}e(Dvt)$
with $v$ starting at zero. Use the Fourier series convention with
positive exponents. The transform of $Y$ is the product of that
of $Z$ with $\overline K$. In both alternatives
$\|Z\|_1=ab/9=O(N)$ and $\sum_{i=1}^N|Y_{i+1}-Y_i|\gg N$.
We isolate the desired arcs in this first-moment estimate,
before taking squares.

Fix a large constant $M$ and put
$$
      B_*(t)=(1-H\|Dt\|/M)_+,\qquad
      B_0(t)=(1-DH\|t\|/M)_+ ,
$$
where $\|t\|$ denotes distance to the nearest integer.
For $H>2M$ the first bump has Fourier coefficients supported on
$Dv$, with values
$$
 w_v=(M/H)\operatorname{sinc}^2(Mv/H),\qquad
 \operatorname{sinc}(x)=\sin(\pi x)/(\pi x)
$$
extended continuously at zero. This follows by convolving two
intervals. They are nonnegative and sum to one by evaluation at
zero. Multiplying $\overline K$ by $B_*$ changes its coefficient
sequence in $\ell^1$ by at most
$$
 2\sum_{v\in\mathbb Z} w_v\min(1,|v|/H)
       \ll (1+\log M)/M .
$$
Indeed translating the uniform window by $Dv$ has the stated
cost, and we can split the sum at $H/M$ and $H$ using
$w_v\ll\min(M/H,H/(Mv^2))$ for $v\ne0$.
This costs $O(N(1+\log M)/M)$ in the absolute first differences
by the convolution inequality.

Subtract $B_0$ from $B_*$. The coefficients of $B_0$ are
$\rho\operatorname{sinc}^2(\rho v)$ with $\rho=M/(DH)$.
Their total variation is $O(\rho)$ since the derivative of
$\operatorname{sinc}^2$ is absolutely integrable. Thus the
subtraction costs only $O(N\rho)=o(N)$ in absolute differences,
placing the difference operator on the coefficients of $B_0$.
Choosing $M$ large enough, the filtered sequence still has
absolute first differences summing to $\gg N$ on $[1,N]$.
Their squared sum there is $\gg N$ by Cauchy.

The multiplier $B_*-B_0$ is between zero and one and supported
in the desired union $\mathcal I$ of nonzero arcs. The transform
of $Z$ is $F_A F_B$ times a geometric series of modulus at most
$1/9$. Parseval and the preceding lower bound therefore give
$$
             \int_{\mathcal I} |F_A F_B|^2 |K|^2\,dt\gg N .
$$

Finally $\int |K|^2=1/H$ and
$$
 \int |F_S K|^2
     \le \frac{s+2E_S(DH)}H
     \ll_D \frac{s+E_S(H)}H .
$$
The last step partitions the sites into consecutive blocks of
length $H$. Pairs at distance at most $DH$ lie at most $D+1$
blocks apart, so their count is bounded by $O_D(1)$ times
the sum of squared occupancies, at most $s+2E_S(H)$.
In the retained integral, the subset where any one bound in
(2) fails contributes at most $O(\eta^2 N)$ when the proposed
lower constants are $\eta$. This uses respectively the three
integrals of $|K|^2, |F_B K|^2, |F_A K|^2$. Taking $\eta$ small
leaves a common frequency.
