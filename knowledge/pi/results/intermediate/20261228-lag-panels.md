# Relative gaps at prescribed lags or many smaller exponents

**Label** — `proof sketch`, using the [two-term real-phase estimate](20261227-shifted-blocks.md#separation)
and, for the near-optimal power of the logarithm, the
[rotation estimate](20261227-narrow-powers.md#arithmetic-and-a-probability-measure).
The two alternatives concern the original tails $x_i=\{10^i\pi\}$.
There is no auxiliary multiplier on $\pi$.

## A window estimate

Fix $\kappa>0$. Let $K\to\infty$, $N\ge4K$ be integers and
$\Lambda\subseteq\{0,\ldots,K\}$ any nonempty set. Put
$$
 A=\lfloor\kappa\log_3 K\rfloor,\qquad H=\lfloor A/\log A\rfloor.
$$
Write $\alpha=\log_{10}3$. Let $P\to\infty$ be any denominator with
$|\alpha-p/P|<P^{-2}$, $(p,P)=1$ and $P=o(A)$. For instance take
the largest such denominator up to $\sqrt A$.

For $u,v\in\Lambda$ distinct write
$d_{uv}(j)=\|x_{N+u+j}-x_{N+v+j}\|$, using circle distance.
Count the **distinct** exponents $P\le b<2P$ such that
$$
              |3^b d_{uv}(j)-1|<8/b
              \quad\text{for some }u,v,\ 0\le j\le N/4.
$$
Call this count $S$, and put $\rho=\log(1+S)/\log P$.

Then $\Lambda$ partitions into at most $K^{\kappa\rho+o(1)}$ classes
with the following property for **every** pair $u,v$ in the same class.
There is one interval of at most $H+4$ consecutive shifts inside
$[0,N/4]$ such that, for every real $1\le c\le10$, on either prescribed
side of $c$ there are $j$ in this interval and $A\le a<A+H$ satisfying
$$
                     |3^a d_{uv}(j)-c|<c A^{-1+o(1)}.         \tag{1}
$$
The interval can depend on the pair. All other choices may depend on $c$
and the sign. In particular these are true distances near $c/3^a$,
of size $K^{-\kappa+o(1)}$. No reduction modulo one is made after
multiplication by $3^a$. Both starts stay in $[N,2N)$.

Thus a single class contains at least $|\Lambda|K^{-\kappa\rho-o(1)}$
offsets. From one of them the positive lag magnitudes to the others
can all be taken distinct by choosing the smallest offset.
For $\kappa<1$ this gives at least $K^{1-\kappa-o(1)}$ distinct lags
on the full offset set under the cited arithmetic input. One can instead choose the offsets to be an arithmetic progression
or any prescribed separated set.

At the inverse-square scale $\kappa=2$, $\Lambda=\{0,\ldots,K\}$,
every sufficiently large window satisfies at least one of the following.

* At least $P^{0.48}$ smaller exponents pass the test for $S$.
* At least $K^{0.04-o(1)}$ distinct lags give (1), with the same
  lags working for the whole interval of targets.

The first alternative infinitely often forces at least three recurrent
digits, since $0.48>\log_{10}3$ by the alphabet bound of the
[relative-gap argument](20261227-relative-gap.md#the-rescaling-argument).
The second gives no such inference. In particular $a$ can vary with the
lag. The estimate does not give a positive density of successful
exponents or a hit of one prescribed exponent.

There is a stronger **opposite** test. With $N=4K$ and $\kappa=2$,
if at arbitrarily large $K$ at most $K^{0.04}$ positive lags through
$K$ give even the single target $c=1$ in (1), allowing either sign,
then at least **four** digits recur in $\pi$. One can use the explicit
radius $A^{-1+\epsilon}$ for any fixed $\epsilon>0$. At these
scales the two starts are earlier than the relative-gap test window
$[M_a,2M_a)$, since $M_a/K\to\infty$ uniformly in this panel.
No such upper bound on successful lags has been established.

## Rotating a gap

For all distinct offsets write $d=d_{uv}(0)$, $D=-\log_{10}d$.
Uniformly $D=o(N)$ by two-term separation with exponents at most $2N$.
For any positive integer $B$ and interval $B\le b<B+R$ with
$D\ge (B+R)\alpha$, the relevant logarithms modulo one are
$$
                  b\alpha-D-\log_{10}c .
$$
If $R$ is a denominator as above, they lie within $1/R$ of a translated
uniform grid by replacing $\alpha$ in the varying part by its rational
approximant. Some point has distance at most $3/(2R)$ to an integer.
Choose $j$ to cancel that integer. Then $0\le j\le D+2$ and
$$
           |3^b 10^j d/c-1|<4/R
$$
for large $R$. For $B\to\infty$ this guarantees $10^jd<1/2$, so
$10^j d=d_{uv}(j)$ exactly. Taking $B=R=P$, $c=1$, proves that
every pair of distance at most $3^{-2P}$ contributes to $S$.

With $B=A,R=H$, the rotation estimate gives arc counts equal to
length times $H$ up to $H^{o(1)}$ uniformly in the initial point.
Thus both open sides of zero are reached within $H^{-1+o(1)}$,
giving (1). The shift $j$ is always within two of $D-b\alpha$, so all
shifts fit in the stated short interval. If one uses any $H\to\infty$
with $H=o(A)$ that is itself a denominator, the elementary grid
argument alone gives (1) with relative error $8/H$, taking the two
neighbors on opposite sides within $3/H$. This version needs no
estimate on the irrationality exponent of $\alpha$.

## The number of classes

Consider the decimal prefix tree of the $x_{N+u}$, $u\in\Lambda$.
Set $l_0=\lceil 2P\alpha\rceil$, $m=\lfloor\log_{10}P\rfloor$.
At every prefix of length $l\ge l_0$ there are at most
$$
                         1+C S(m+1)                            \tag{2}
$$
descendant prefixes $m$ places deeper, for an absolute $C$.

Indeed take the smallest actual tail in the prefix as origin. Each
other tail is at ordinary distance $d\le10^{-l}$ from it and so
contributes a smaller exponent $b$ as above. Write $z=10^l d$.
For some such $b$ and some integer $t=j-l$,
$$
                     z=10^{-t}3^{-b}(1+O(1/P)).
$$
The portion $z<10^{-m}$ meets at most two translated grid cells
of size $10^{-m}$. For a fixed $b$, only $m+O(1)$ integers $t$
can put $z$ in $[10^{-m},1]$. Each such interval of possibilities
has length $O(1/P)$ and meets $O(1)$ grid cells. This proves (2),
also when $S=0$ since then every prefix is a singleton.

At depth $l_1=\lceil(A+H)\alpha\rceil$ the number of prefixes is at most
$$
        10^{l_0}(1+C S(m+1))^{\lceil(l_1-l_0)/m\rceil}
                     \le K^{\kappa\rho+o(1)} .
$$
Here $l_0=o(\log K)$ and $\log(m+1)=o(\log P)$. The occupied prefixes
are the claimed classes, since two members have $D\ge(A+H)\alpha$.

For the opposite test let $h$ denote base-ten recurrent word entropy,
the infimum of $\log_{10}p(t)/t$ over the recurrent word counts $p(t)$.
For each fixed $t$, eventually only recurrent $t$-words occur in the
window. Hence the number of depth-$l_1$ classes is at most
$10^t p(t)^{\lfloor l_1/t\rfloor}$ by concatenating disjoint blocks.
If there are at most $K^\theta$ successful lags, every class has at
most $1+K^\theta$ members. Comparing these estimates along the
subsequence gives $h\ge (1-\theta)/\kappa$ for $\theta\ge0$.
At $\kappa=2,\theta=0.04$ this is $0.48>\log_{10}3$.

The small-count premise has the expected direction for a uniform
input. Indeed take $N=4K$, $\kappa=2$ and radius $A^{-3/4}$.
For each fixed pair of distinct starts the difference modulo one is
uniform, by the nonzero integer multiplier. Across all pairs of starts
in $[4K,8K)$ the expected number of hits, summing over **all**
$a\ge A$ at $c=1$, is
$O(K^2 A^{-3/4}\sum_{a\ge A}3^{-a})=O(A^{-3/4})$.
Thus on $K=2^{m^2}$ almost surely there are no hits at all for
large $m$, by summability. Empty panels at
arbitrarily large scales for $\pi$ would give $h\ge1/2$.

## A classical deadline and a limitation

There is a version using only a finite irrationality measure of $\pi$.
With the [classical exponent 7.104 used in the ternary-order note](20261227-ternary-order.md#how-much-arithmetic-input-is-needed)
one has $D\le 6.104(N+K)$ for large $N$, by applying the estimate
to $10^{N+u}-10^{N+v}$. Replace $N/4$ by $8N$ in **both** tests,
and take $H=o(A)$ tending to infinity through approximation denominators.
Use the elementary grid version of (1) with radius $8/H$, including
in the opposite test. Both starts then stay in $[N,10N)$. This
does not retain the shorter deadline or the $A^{-1+o(1)}$ error.

For the [distinct-differences control](20261227-distinct-differences.md)
and $N=4K$, $\Lambda=\{0,\ldots,K\}$, one has $S\asymp\log P$,
yet every lag through $K$ works in (1). For the upper bound each
length-$\lceil2P\alpha+3\log_{10}P\rceil$ block in the window contains
at most one marker, by the tile spacing and $P=o(\log N)$.
Any qualifying distance is therefore, up to relative error $O(P^{-3})$,
a power of ten or a power of ten times $1-10^{-r}$ for some $r\ge1$.
Taking logarithms modulo one puts $b\alpha$ within $O(1/P)$ of only
$O(\log P)$ phases, since all $r>\log_{10}P$ can be grouped.
The denominator grid gives the bound.

Conversely choose an initial offset $u$ equal to 0 or
$\lceil4P\rceil$ so that at least $3P$ zeros follow before the next
marker. For $1\le r\le\lfloor(\log_{10}P)/2\rfloor$, the distance
to the tail at $u+r$ has logarithm modulo one equal to
$\log_{10}(1-10^{-r})$ up to $o(1/P)$ by the next marker spacing.
These phases are separated by $\gg P^{-1/2}$, so rotating the gaps
gives distinct smaller exponents. Finally, for any lag through $K$,
one can choose a start near $N$ so both tails begin with at least
$l_1$ zeros. In an interval of $4l_1$ candidate starts, each of the
two translated intervals encounters at most one marker and excludes
at most $l_1$ candidates. Use the resulting offset as a preliminary
common shift of $u=0,v=r$ for the given lag $r$. It costs $O(l_1)$
of the $N/4$ shift budget. The control satisfies the same separation
input, so rotation proves (1). This shows why even many successful
lags at the inverse-square scale do not settle the original test.
