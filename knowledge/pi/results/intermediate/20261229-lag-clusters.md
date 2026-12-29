# Clusters of four-pair lags in every proportional range for π

**Label** — `proof sketch`. Fix an integer base $b\ge2$ and index
fractional digits $d_i$ of π from zero. Take integers $R,L,W$ with
$1\le L<W=o(R)$ and $X=W/L\to\infty$. Call a positive lag $s$
good if at least four distinct ordered pairs $(d_i,d_{i+s})$
occur with both indices in
$$
                        I=[L,L+64R).
$$
For **every** integer $R\le r\le2R$, there is an interval of
length $W$ within $[r-o(R),r+o(R)]$ containing
$$
                         \omega(\log X)                         \tag{1}
$$
distinct good lags. The ratio to $\log X$ tends to infinity
uniformly. The lags can share a position at one end of a witnessing
pair, with the same end and pair label throughout. This common
position need not witness the other three labels.

The input for (1) is the externally verified
[integer Subspace Theorem for curve periods](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace).
Under the extra [common multiplier estimate](20261227-common-multiplier.md)
using Anderson's Theorem 4, the count within one such interval is
at least
$$
                c_b G(X),\qquad G(X)=\frac{(\log X)^{3/2}}{\log\log X}.
                                                                    \tag{2}
$$
For $L=1$ and $W=\lfloor R^\kappa\rfloor$ with any fixed
$0<\kappa<1$, every fixed subinterval of positive relative length
in $[R,2R]$ has $\omega(G(R))$ good lags under this input. Apply
(2) at arbitrarily many fixed, separated fractions of the range.

This localizes [four-pair distances](20261227-lag-distances.md).
The earlier large count over a range between different powers does
not by itself place a growing cluster inside each proportional range.
The interval of length $W$ is found within the stated neighborhood.
The result gives neither a single fixed lag nor a fourth recurrent
adjacent pair. For example, with $R$ near $\sqrt N$ and $W$ near
$N^{1/8}$, a cluster near any prescribed $r\in[R,2R]$ uses only
the first $N$ digits for large $N$.

## Arithmetic input for the basic count

For fixed $C$, distinct starts $0\le i<i+p\le Cn$ cannot have the
same length-$n$ word once $n$ is large. This is the
[two-shift separation](20261227-shifted-blocks.md#separation).
For clarity it follows directly from the integer theorem above.
An equality gives an integer $a$ with
$$
              |\pi(b^{i+p}-b^i)-a|\le b^{-n}.
$$
For the integer vector $(a,b^i,b^{i+p})$ take at infinity the
displayed linear form up to sign and the last two coordinates.
Use coordinate forms at all primes dividing $b$. The product
over the places is at most $b^{-n}$ since the last two coordinates
cancel with their finite factors. The height is $b^{O_C(n)}$.
The rows are independent and π is a curve period by its arctangent
integral. Along an infinite sequence of such equalities with
$n\to\infty$ the heights must tend to infinity by irrationality.
A subsequence would lie in one fixed proper rational subspace.
If $p\to\infty$, dividing a nonzero rational relation by $b^{i+p}$
forces its first and last coefficients to vanish, then also the
middle one. For a fixed $p$ apply the same argument to $(a,b^i)$
with coefficient $(b^p-1)\pi$. Division by $b^i$ contradicts
irrationality again. These two subsequence cases suffice.

Consequently any block of length proportional to $R$ starting at
$O(R)$ excludes every period up to half its length, by applying
separation to the overlap. In particular no subinterval of $I$
of length at least $40R$ can have period at most $18R$.

## One label with a determined neighbor

If all positive lags through $3R$ are good, use anchor $r$
and the positions $p\in[L,W)$. The lags $r-p$ are good, and one
pair label occurs for at least $(W-L)/b$ of them. Otherwise the
[three-edge argument](20261227-frequent-words.md#the-arithmetic-input-and-three-edge-menus)
applies on the whole interval $I$. Indeed a bad lag $s\le3R$ either
uses a binary alphabet with

* both crossings and one loop, or
* both loops and one crossing,

or else gives period $6s$ after trimming $4s$ digits at each end.
That would leave at least $40R$ digits, impossible. Every position
is incident to an edge, so the same two digits cover all of $I$.

The one-loop cases have a common loop. Opposite missing loops would
give period the sum of their lags by taking the two steps in the
order forcing each first digit to change twice. The one-crossing
cases have a common direction. Opposite directions at lags $s,t$
make rotation by $s$ monotone on every segment of length $s+t$
using the steps $+s,-t$. Each cycle is constant, giving period
$\gcd(s,t)$ by sliding the segment. Both periods are excluded.

Label the digits $0,1$ so all bad lags through $3R$ have $00$.
These labels are independent of numerical order. If all those
bad lags have $01$, then at each bad lag **all successors of 1
agree**. Otherwise all bad lags have $10$, so **all predecessors
of 1 agree**. In this latter case a bad lag displaying $11$ forces
the predecessor of every 1 to be 1 whenever it is in range.

## Using one mismatch twice

Take $W\le U/4$ and $U\le R/20$. Suppose the blocks of length
$U$ starting at $r$ and $3r$ have no period from 1 to $W$.
Take a set $E$ of 1 positions in $[L,W)$, with $m=|E|\ge4$.
We produce at least $m/4$ good lags in a single interval of length
$W$ inside $[r-2U,r+2U]$, with the stated common anchor.

**Determined successors.** Take any positive difference $\Delta$
of two elements of $E$. Find $t,t+\Delta$ in $[r,r+U)$ with
different digits. For each $p\in E$ at least one of
$$
                         t-p,\quad t+\Delta-p
$$
is good. Otherwise the two translates of $E$ by these lags are
each monochromatic. They overlap because $\Delta\in E-E$, yet
they contain the differing digits at $t,t+\Delta$, respectively.
Keep the anchor giving at least $m/2$ good lags.

**Determined predecessors.** Pick 1 positions $y$ in $[r,r+U)$
and $q$ in $[3r,3r+U)$, possible by exclusion of period one.
If at least $m/2$ lags $y-p$ with $p\in E$ are good, use $y$.
Otherwise take the set $E_0$ of $p$ giving bad lags, each displaying
$11$. Thus all positions in
$$
                      F=q-y+E_0
$$
carry 1 by the predecessor rule applied at $q$. They lie between
$2r-U$ and $2r+U+W$ and span less than $W$. Choose a positive
$\Delta\in F-F$ and a mismatch $t,t+\Delta$ in $[r,r+U)$.
For each $z\in F$ at least one of
$$
                          z-t,\quad z-t-\Delta
$$
is good. Otherwise translating $F$ backwards by these lags gives
two overlapping monochromatic sets with different labels. Keeping
one anchor gives at least $|F|/2$ good lags.

All translated sets used here lie in $I$, and every lag tested
is positive and at most $3R$. In either case the retained lags
are a translate or reflection of a subset of a set of diameter
less than $W$. For fixed anchor the other positions all carry 1,
which proves the common-label assertion.

## Obtaining the two counts

For any fixed small $\epsilon>0$ the two blocks pass the period
test with $U=\lfloor\epsilon R\rfloor$ for all large $R$, uniformly
in $r$. Since $W=o(R)$, we may let $\epsilon$ decrease sufficiently
slowly to obtain $U=o(R)$ with $U\ge4W$. We can use all of $E$
from the early interval in the binary case. For any fixed $M$,
split each full dyadic band in $[L,W)$ into $M$ nearly equal pieces.
Every piece in every sufficiently large band contains both labels
by two-shift separation at period one. There are
$\log_2 X-O_M(1)$ eligible bands. Taking $M$ arbitrarily large
proves (1).

For (2) apply the common multiplier result at endpoint $W$ and
parameter $X=W/L$, with word length one. Its $\gg G(X)$ disjoint
intervals have starts at least $\lceil W/\sqrt X\rceil\ge L$
and below $W$. Each contains two different digits, hence both
labels of the binary alphabet.

## How close to a prescribed lag on most scales

Here is a quantitative refinement using the
[varying-cofactor rank estimate](20261228-mask-bases.md#a-rank-budget-for-occurrence-streams)
under the additional hypotheses recorded there. For each sufficiently
large integer $h$, apart from $O_b(h^2\log^2 h)$ dyadic values of
$R$, the mismatch argument works with $U=\lceil 8R/h\rceil$ for
every $r\in[R,2R]$ and $W\le U/4$. We may drop $R<h^2$ and the
finitely many initial scales as well.

Indeed remove the exceptional bands and the bounded number of
neighbors needed to cover starts through $6R$. In the cited
estimate set $k=1,\tau=1$, take $a=W+1$ columns and
$T=U-a+1\ge2a$ rows. The required digit length is $U$, which is
between $i/h$ and $i$ for $i=r,3r$. In the binary case both
indicator matrices have rank $a$, since each affine basis uses
both labels. A period through $W$ would repeat two columns.
This proves the assertion. Taking $h$ a small constant times
$\sqrt J/\log J$ gives this conclusion on any prescribed fraction
less than one of the bands $2^j$ with $J/2\le j\le J$ for large $J$.

For $L=1$ and $W=\lfloor R^\kappa\rfloor$, using (2) at centers
separated by $6U$ inside $[R+2U,2R-2U]$ gives $\gg h$ disjoint
clusters. On those scales there are therefore
$$
                    \gg_{b,\kappa,\gamma}\frac{(\log R)^2}{(\log\log R)^2}
$$
good lags in $[R,2R]$, where $0<\gamma<1$ is the prescribed
fraction of bands.

For this last conclusion, beyond two-shift separation only the
common multiplier input is needed.
To see this directly, take $h$ as above and fix a single multiplier
for the whole range $2^{J/2}\le R\le 2^J$,
$$
        D=\prod_{p=1}^{\lfloor2^{J/8}\rfloor}(b^p-1),
        \qquad \log_b D=O(2^{J/4}).
$$
Apply the [exceptional interval estimate](20261227-common-multiplier.md#external-input-and-scope)
to this $D$. Its initial cutoff $U_h(1+\log_b D)$ is below
$2^{J/2}$ for large $J$ since $\log U_h=O(h\log h)$. Each of its
$O(h^2\log h)$ exceptional intervals meets $O(\log h)$ dyadic
bands. Discard the corresponding $R$ and neighbors so $[R,6R]$
avoids the exceptional integers. The desired fraction of bands
remains by taking the constant in $h$ small enough.

On the remaining scales, period $p\le 2^{J/8}$ in a block of
length $U=\lceil 8R/h\rceil$ at $R\le i\le6R$ would give
$$
          \|D b^i\pi\|\le D b^{-(U-p)}\le b^{-i/h},
$$
contradicting the estimate. Here we multiplied the period bound
by the integer $D/(b^p-1)$. Now run the proof at the narrower
width $\lfloor R^{\min(\kappa,1/8)}\rfloor$. It fits inside the
specified width and still yields $\gg_{b,\kappa} G(R)$ lags per cluster.

## Comparison with sparse supports

For these last choices of $L,W$ the
[distinct-differences control](20261227-distinct-differences.md)
shows the limits of the bounds from two-shift separation and
the indicated common multiplier tests in decimal. Write
$H(R)=\sqrt{\log R}/\log\log R$. Every good lag for that number
needs two 1 positions $x<y$. For $R\le y-x\le2R$ with both in
$I$, there are $O(H(R))$ possible $y$ by the tile schedule,
and $O(G(R))$ possible $x$. This gives the same upper order
$O(H(R)G(R))$ for the whole band.

Moreover any one interval of length $W$ in this band gives
$O_\kappa(G(W))$ such lags. Put $B=R^{(1+\kappa)/2}$. Among
the possible $y$ at most one can have a partner $x\le B$,
since these $y$ lie in an interval of length at most $W+B$,
while their spacing is $\gg R/H(R)$. This one endpoint gives
$O(G(R))$ lags. For $x>B$ the spacing of the possible $x$ is
$\gg B/H(R)\gg W$, leaving at most one per $y$. Finally
$G(R)\asymp_\kappa G(W)$. This control concerns the digit
estimates only. It has no claimed exponential identity for π.
