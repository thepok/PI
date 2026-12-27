# How many different decimal words survive multiplication?

**Label** — `proof sketch`. There is an exact threshold, in terms
of the entropy of the words in $x$, between almost complete coverage
by most multipliers and a vanishing fraction of words for **every**
multiplier. The [short-window sampling result](20261227-multiplier-sampling.md)
concerns frequencies in a different range of lengths.

## Finite estimates

Take $M=10^L$, $K=10^k$, with $k,L$ positive integers. Consider any
nonempty set of starts $I$ in the decimal expansion of any real $x$.
Use the terminating convention and number the fractional digits
from zero. Write $A$ for the number of distinct length-$(L+k)$
words in $x$ on $I$ and $P_m$ for the number of distinct length-$k$
words in $mx$ on the **same starts**. Then for each $\epsilon>0$
$$
 P_m\le\min(K,2A)\quad (1\le m\le M),\qquad
 \frac1M\sum_{m=1}^M\left(1-\frac{P_m}K\right)
 \ll_\epsilon (MK)^\epsilon\frac KA .                         \tag{1}
$$
There is also a bound useful on the sparse side.
$$
 \frac1M\sum_{m=1}^M\frac{K}{P_m}
 \ll_\epsilon 1+(MK)^\epsilon\frac KA .                       \tag{2}
$$
For the first bound, a single input interval of width $1/(MK)$
maps into a circular interval of width at most $1/K$, meeting
at most two output cells. Both averaged bounds can be used
to count **recurrent** words, by taking a sufficiently late
cutoff for the finitely many expansions.

### A sample with one representative per word

Choose one actual tail $\{10^i x\}$ for each of the $A$ input words
and let $\nu$ be uniform on these points. For $R\ge1$,
$$
            \sum_{|j|\le R}|\widehat\nu(j)|^2
                 \ll (R+MK)/A .                              \tag{3}
$$
Indeed, the normalized interval kernel supported on
$[-1/(4R),1/(4R)]$ has Fourier transform bounded away from zero
in this range. Its convolution with $\nu$ has integral one and
supremum $O((R+MK)/A)$ by the number of input cells an interval
of length $1/(2R)$ can meet. Apply Parseval.

Now let $f_m$ be the density after pushing $\nu$ forward by
multiplication by $m$ on the circle and smoothing with the same
kernel at $R=K$. Put $E_m=\int |f_m-1|^2$. The middle half of
every missing output cell has zero density almost everywhere, so
$1-P_m/K\le2E_m$. The support has length at most $3P_m/(2K)$
and Cauchy gives $K/P_m\le3(1+E_m)/2$. By Parseval again,
$$
 E_m\ll\sum_{h\ge1}\min(1,K^2/h^2)|\widehat\nu(mh)|^2.
$$
For $1\le h\le D$ a positive frequency $j=mh$ arises at most
$\tau(j)\ll_\epsilon j^\epsilon$ times, where $\tau$ counts
divisors. Indeed $a+1\le p^{\epsilon a}$ for every exponent $a$
when $p^\epsilon\ge2$, and finitely many smaller primes cost
a bounded factor each. For $D\ge K$, sum (3) up to $MD$. After
division by $M$ the contribution without the weight is at most
$O_\epsilon((MD)^\epsilon D/A)$. Use $D=K$ and then
$D=2^jK$ with weights $O(2^{-2j})$ on the successive shells.
Taking $0<\epsilon<1$ proves (1) and (2).

## The threshold

Write $p_x(r)$ for the number of distinct recurrent length-$r$
words in $x$ and let
$$
 h=\lim_{r\to\infty}\frac{\log_{10}p_x(r)}{r}
   =\inf_{r\ge1}\frac{\log_{10}p_x(r)}{r}.
$$
The limit follows from $p_x(r+s)\le p_x(r)p_x(s)$, by splitting
into blocks of fixed size and a remainder. We have $0\le h\le1$,
and $h=1$ exactly for disjunctive inputs. Indeed any word that
occurs only finitely often makes one of the ratios strictly less
than one. If every word occurs, each word recurs by considering
extensions with arbitrarily long prefixes before the word.

Fix $t>0$ and take $k=\lceil tL\rceil$. For all but a proportion
tending to zero of $1\le m\le M$,
$$
             p_{mx}(k)=M^{\min(t,(1+t)h)+o(1)} .             \tag{4}
$$
More precisely the exceptional fraction for any fixed positive
loss in the lower exponent is polynomially small in $M$, by
(2) and Markov's inequality, since $A=M^{(1+t)h+o(1)}$.
The upper bound is uniform in $m$. If $t<(1+t)h$, (1) gives
a polynomially small missing fraction outside a polynomially
small set of exceptions. If $t>(1+t)h$ the covered fraction is
polynomially small for **every** multiplier. On the boundary
(4) asserts only the exponent. The typical conclusions apply
also on arbitrary subsets of $[1,M]$ of size $M^{1-o(1)}$ since
the exceptional fraction at fixed loss has a power saving.

These claims involve neither random digits nor frequencies in
the original expansion. For instance a decimal concatenating
all binary strings avoiding `11` in increasing order of length,
separated by zeros, has precisely the corresponding recurrent
language. Its $h=\log_{10}\varphi$, where $\varphi=(1+\sqrt5)/2$,
gives the exact transition at $t=h/(1-h)$. There are only
three recurrent pairs in this control.

## Individual tests on the original digits

If an irrational has only three recurrent pairs then the recurrent
graph is two digits with one loop forbidden. Indeed it is strongly
connected, and a directed cycle would give a periodic tail.
Hence $p_x(r)\ll\varphi^r$. In particular, at $M=10^{3k}$,
finding **even one** $1\le m\le M$ with
$$
                       p_{mx}(k)\ge10^{0.85k}
$$
for arbitrarily large $k$ would prove four recurrent pairs,
since $4\log_{10}\varphi<0.85$. The same implication holds
using just finite intervals whose starting positions tend to
infinity. The same proof for a two-digit tail uses
$M=10^{2k}$ and $10^{0.91k}$, since $3\log_{10}2<0.91$.

For a prescribed decimal word $w$ of length $r$, put
$b_r=r^{-1}\log_{10}(10^r-1)$. If $w$ is missing beyond a cutoff,
on starts beyond it one has
$$
 P_m\le 2\cdot 10^{r-1}(10^r-1)^{\lfloor(k+L)/r\rfloor}.
                                                               \tag{5}
$$
Split each input word into disjoint length-$r$ pieces. For any
$t>b_r/(1-b_r)$ this permits only a vanishing fraction of
$k$-words at $k=\lceil tL\rceil$. Thus a positive covered
fraction for a single multiplier on windows starting arbitrarily
late with $L$ tending to infinity would
select the original target $w$, even if the successful multiplier
changes. Conversely disjunctivity supplies almost complete recurrent
coverage at each fixed $t$ by (1).

The [short-multiplier experiment](20261227-short-coverage.md)
instead uses $L=o(k)$ and a finite time budget. A positive
coverage fraction there would require an actual lower bound
for $\pi$. The estimates (1) and (2) alone cannot give one.
