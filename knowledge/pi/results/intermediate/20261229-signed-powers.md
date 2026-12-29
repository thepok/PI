# Signed changes and all fixed higher degrees

**Label** — proof sketch, with the same external input as the
[change alternative](20261229-change-alternative.md).
The [higher-power argument](20261229-sparse-powers.md) starts from few
nonzero digits. Here sparsity concerns **changes**, with no sign
restriction on either the input changes or the polynomial coefficients.
The quadratic change alternative gives a better input threshold in
degree two.

Fix an integer base $b\ge2$, degree $r\ge3$ and $0<\theta<1$. Put
$$
 H=\lfloor\log_2 X\rfloor,\quad L=\lceil\log_2 H\rceil,\quad
 G=H^{3/2}/\log H,\quad T=\lfloor X^\theta\rfloor .
$$
Use one-based fractional digits and let $D_p(y,X)$ count unequal
digits at $v,v+p$ for $1\le v\le X-p$. Allow
$$
 y=(a\pi+c)/d,\qquad Q(Z)=D^{-1}\sum_{i=0}^r A_i Z^i,
$$
with integer parameters of absolute value at most $b^T$,
$d,D>0$, $aA_r\ne0$. At each sufficiently large $X$, if one such
$y$ and $1\le p\le T$ have
$$
                 F=D_p(y,X)\le c_* G\,(H/L)^{1/r},             \tag{1}
$$
then under Anderson's Theorem 4 there are $\gg G^r$ disjoint
intervals of $8P$ starts, $P=100(r+10)T$, inside $(T,X-T-1)$,
with both properties below. Constants depend only on $b,r,\theta$,
and $c_*>0$ is sufficiently small.

* On **each** interval the length-$k$ words of $Q(\pi)$ span
  $\mathbb R^k$ affinely for every such $Q$ and $1\le k\le T+1$.
  In particular $D_t(Q(\pi),X)\gg G^r$ for every $1\le t\le T$.
* Put $\Lambda=D|a|^r(b^p-1)^r$. There is one sign $\epsilon$
  independent of $Q$ and of the interval, equal to $+1$ for even
  $r$, such that the digits of
  $m\epsilon\operatorname{sgn}(A_r)\Lambda Q(\pi)$ on each
  interval begin with at least $T$ zeros followed by a nonzero
  digit within the interval, for every integer $1\le m\le b^T$.

In binary with $y=\pi,p=1,Q(Z)=Z^r$ and even $r$, the runs are
in $\pi^r$ itself. Thus, for example, either the binary change count
through $X$ in $\pi$ exceeds $c_*G\,(H/L)^{1/4}$ eventually or
every positive integer multiple of $\pi^4$ contains arbitrarily
long zero runs. The decimal alternative uses the decimal change count in the first branch and
$9^4\pi^4$ and its positive integer multiples in the second.

With only the integer Subspace Theorem the input threshold is
$F=O(H(H/L)^{1/r})$ with any fixed implied constant. Replace the
output count by $\omega(H^r)$, including for changes. These are
uniform statements along the scales satisfying the input condition.

## Separated sites and light neighborhoods

Keep $\sigma=(1+\theta)/2$ and the selection from the
[change alternative](20261229-change-alternative.md#many-changes-with-a-clean-left-neighborhood).
Write $u_v=d_{v+p}(y)-d_v(y)$ and $S=\{v\le X-p:u_v\ne0\}$.
With $h\asymp\kappa\sqrt H/\log H$ a power of two, that argument
gives $\gg H$ dyadic bands $(N,2N]$ with
$2^{\sigma H}\le N\le 2^{H-2}$, each with $h/8$ selected sites
$n\in S$ having preceding gap $>N/H^4$. Only the multiplier
$|a|(b^p-1)$ is needed. The gap argument applies since
$2N/(hF)>N/H^4$. In the Subspace Theorem version take any large
fixed dyadic $h$ and all bands in that range.

Discard bands with
$$
           |S\cap[N/H^5,3N]|> C_0 F L/H .
$$
Each site is in $O(L)$ sets, so $\gg H$ bands remain for a large
constant $C_0$. Among their selected sites retain a common sign of
$u_n$, leaving $\gg hH$ sites. Let $\delta$ be that sign. Choose
$r$ sites $n_1<\cdots<n_r$, with respective scales $N_i$, and
require $N_i\le N_{i+1}/H^6$. This discards at most
$O_r(hL(hH)^{r-1})$ tuples among $\gg (hH)^r$. The sums
$s=\sum n_i$ are separated by $\gg 2^{\sigma H}/H^4$. Indeed at
the last differing coordinate, the gap before the larger site
dominates all smaller coordinates in both tuples. The sums are below
$3X/4$ for large $X$.

For all $i<j$ also require
$$
       (n_j+[N_i/H^5,4N_i])\cap S=\varnothing .             \tag{2}
$$
Each $v\in S$ violating this for some pair is near just one
possible $n_j$ by the gap before the larger of two candidates.
It then excludes $O(L)$ scales $N_i$, hence the total number lost
is $O_r(FhL(hH)^{r-2})$.

## Excluding all collisions using two summands at one scale

Set $W=\lfloor 2^{\sigma H}/(10H^4)\rfloor$.
Discard a tuple if its sum is within $W$ of a sum of at most $r$
members of $S$, allowing repetitions, **two** of which belong to
$[N/H^5,3N]$ for the same retained band, with the larger of those
two at least $N/(2r)$. This costs
$$
                   O_r(F^r L/H)                             \tag{3}
$$
tuples. Indeed a choice of the larger summand gives $O_r(1)$ possible
bands, and the other summand has $O(FL/H)$ choices. The remaining
at most $r-2$ terms have $O_r(F^{r-2})$ choices. Each competing sum
can spoil at most one candidate by the spacing just proved. Thus
(3) and the loss from (2) leave
$\gg (hH)^r$ tuples by (1).

Here is why this restricted collision test suffices. For a sum of
at most $r$ sites within $W$ of $s$, remove its largest term
against $n_r$, then the next against $n_{r-1}$, and so forth.
Before treating $n_i$ all previously removed terms have the form
$n_j+q_j$, $j>i$, where $0\le q_j<N_i/H^5$. Thus the remaining sum
is between $n_i-W-rN_i/H^5$ and $n_i+W+2rN_i/H^6$. Its largest
term is at least $N_i/(2r)$ and at most $3N_i$. If this term is
below $n_i$, it is lower by more than $N_i/H^4$. Another term
must then be at least $N_i/H^5$, which triggers precisely the
discard in (3). Hence the largest is $n_i+q_i$ with $q_i\ge0$.
When $i>1$, all offsets removed so far now sum to at most
$W+2rN_{i-1}$, in fact $W+2N_{i-1}(1+O_r(H^{-6}))<4N_{i-1}$.
Apply (2) separately to each offset to obtain the induction
condition for the next step.

Consequently exactly $r$ sites occur, one $n_i+q_i$ at each
scale, all $q_i\ge0$ and $\sum q_i\le W$. Conversely all such
tuples of sites occur in the convolution in all $r!$ orders since
their ranges are disjoint.

## Recovering the signs

Put $Z=(b^p-1)y=z_0+\sum_{v\ge1}u_v b^{-v}$ with $z_0$ integral.
At each selected site
$$
       U_n=\sum_{q\ge0}u_{n+q} b^{-q},\qquad
       b^{-p}\le|U_n|\le b,\qquad \operatorname{sgn}(U_n)=\delta .
$$
The lower bound is [the signed-tail estimate](20261229-change-alternative.md#signed-changes-cannot-cancel-the-main-contribution).
The sign follows by comparing the first unequal digits of the two
irrational tails. Substitute
$\pi=(dZ-c(b^p-1))/(a(b^p-1))$ into $\Lambda Q(\pi)$.
After absorbing $z_0$ the coefficients in the signed digit series
are integers bounded by $b^{P/20}$ for large $X$, by the binomial
formula and $|z_0|\ll_b b^{2T}$. The leading coefficient is
$C_r=A_r d^r\operatorname{sgn}(a)^r$.

For $l=s-P$ we have modulo one
$$
 b^l\Lambda Q(\pi)\equiv
 b^{-P}\left(r! C_r\prod_{i=1}^r U_{n_i}+O_{b,r}(b^{-W/2})\right).
$$
Indeed the interval $[s-W,s+W]$ contains only the mixed terms just
identified. Earlier terms through $s-W$ yield integers, and later
terms (including those beyond $X-p$) are bounded after rescaling
by $O_{b,r}(b^{P/20}(X+W+1)^r b^{-W})$ by counting ordered
representations. The product tails obey the same bound.

With $\epsilon=(\delta\operatorname{sgn}(a))^r$, multiplication
by $m\epsilon\operatorname{sgn}(A_r)$ for $1\le m\le b^{8T}$
gives a positive representative between $b^{-2P}$ and $b^{-P/2}$.
This proves the zero runs. Also
$\|mb^l Q(\pi)\|\ge\Lambda^{-1}b^{-2P}>b^{-3P}$.
The [short multiplier argument](20261229-change-alternative.md#turning-the-separation-into-affine-span)
with $8P$ starts, the first $4P$ rows and $4T$ columns proves the
span since its upper bound is at most $4T(8bT)^2 b^{-4P}$.
All these assertions are simultaneous in the allowed coefficients.

For the independent version, (3) costs $O(H^r)$ with a constant
depending on the implied bound for $F$, and (2) costs
$o_h((hH)^r)$ at any fixed $h$. First take $h$ sufficiently
large, then take the lower limit in $X$, then let $h$ grow.

## Increasing the degree when the change count is near the lower bound

Under Anderson's input, suppose $F\le C G$ with $C$ fixed, still
allowing $y,p$ to move. There are $c_0,c_2>0$ depending only on
$b,\theta,C$ such that **simultaneously** for
$2\le r\le c_0\log H$ the conclusions hold on at least
$$
                         (c_2 G)^r/r!
$$
intervals of length $8P$ in degree $r$. The intervals across all
degrees can be disjoint, and the same sign $\delta$ works in the
formula for $\epsilon$. For the largest even degree in this range
the number is at least $\exp(c_3(\log\log X)^2)$ with $c_3>0$.
In particular, on any such scales for $D_1(\pi,X)$ in binary,
these are zero runs for the corresponding even power of $\pi$
itself, simultaneously with its positive multiples through $2^T$.

To check uniformity, the number $B$ of retained one-sign sites
is $\gg G$ independently of $r$, and $B\le F$. Start with
$\binom Br$ tuples. At most
$O((BhL+FhL)\binom{B-2}{r-2})$ contain a nearby band pair or a
pair violating (2). The relative loss is $O_C(r^2 L/H)$ where
the subscript also allows $b,\theta$. For (3) count unordered
competitors. The larger member of the offending pair has
$O(\log(2r))$ possible bands. The remaining multiset of at most
$r-2$ entries has $\binom{F+r-2}{r-2}$ choices by padding with
zeros. Thus the loss relative to $\binom Br$ is at most
$$
 O_C\left(\frac{r^2 L\log(2r)}{H}\right)(F/B)^r=o(1)
$$
uniformly for sufficiently small $c_0$, using $r^2=o(B)$.
The induction needs only $r=o(H)$ here. Distinct tuples even at
different degrees have sums separated by the same estimate, by
using the largest site in the symmetric difference and the smaller
sites on its two sides.

The binomial coefficient bound on the substituted polynomial still
holds, since $|dz_0-c(b^p-1)|\ll_b b^{3T}$ and factors exponential
in $r$ are absorbed by $b^{P/20}$. The product tail with its factorial has at most
$r!\binom{j+r-1}{r-1}\le r(j+r)^{r-1}$ contributions at offset $j$.
The error estimate remains valid
with an extra factor $O_b(1)^r(r+1)$ in the bound before replacement
by $b^{-W/2}$, by summing $b^{-j}(X+W+j+1)^r$ geometrically.
Also $r!=b^{o(T)}$. All margins and the short multiplier proof
therefore hold uniformly.

## A larger signed-change threshold in degree three

**Label** — proof sketch. Use the notation and input of
[the change alternative](20261229-change-alternative.md).
Set $H=\lfloor\log_2 X\rfloor$, $L=\lceil\log_2 H\rceil$,
$G=H^{3/2}/\log H$, $T=\lfloor X^\theta\rfloor$ with $0<\theta<1$.
At every sufficiently large $X$, if
$$
                  D_1(\pi,X)\le c H^2/L
$$
for a sufficiently small fixed $c>0$, then simultaneously
$$
        D_1(\pi^2,X)\gg G^2,\qquad D_1(\pi^3,X)\gg G^3
$$
under Anderson's Theorem 4. With only the integer Subspace Theorem,
the same hypothesis gives $\omega(H^2)$ and $\omega(H^3)$.
There is no sign condition on changes and no sparsity assumption on
the square. The quadratic conclusion already follows from the
change alternative. The cubic threshold improves $G(H/L)^{1/3}$
from the direct count of competing triples.

The uniform versions for degrees two and three above and in the
[quadratic note](20261229-change-alternative.md) hold as well.
Take one $y=(a\pi+c_0)/d$ and lag $1\le p\le T$ witnessing
$F=D_p(y,X)\le c H^2/L$, with the same coefficient bounds
as in the change alternative. In degree three all cubic images
$Q(\pi)$ with the indicated height bound have the common intervals
of affine span, lag-change conclusion and signed multiple runs
of the signed higher-degree argument. We only need to replace
the collision count. Here are the details.

### Dyadic scales of bounded sums

For a finite real set $S$, the number of powers of two $J$
for which some signed sum of at most six elements, repetitions
allowed, has absolute value in $[J/4,4J]$ is $O(|S|)$.
Indeed take one residue class modulo six of the exponents and a
positive absolute value for each represented scale. Successive
values have ratio at least four, so all their subset sums are
distinct. If there are $q$ such values their subset sums are
represented by integral coefficient vectors on $S$ of $\ell^1$
norm at most $6q$. Hence for $s=|S|>0$,
$$
          2^q\le 2^s\binom{s+6q}{s}\le (2e(1+6q/s))^s.
$$
This bounds $q/s$ absolutely.

### Three sites

Use the separated-site construction with
$\sigma=(1+\theta)/2$ and $h\asymp\kappa\sqrt H/\log H$,
or any sufficiently large fixed dyadic $h$ in the independent
version. Let $A$ be the set of change sites through $X-p$.
There are $\gg H$ dyadic bands $(N,2N]$ between $2^{\sigma H}$
and $2^{H-1}$, so $N\le2^{H-2}$, with $h/8$ selected sites having preceding gap
greater than $N/H^4$. Retain only bands with
$$
              S_N=A\cap[N/H^5,3N],\qquad |S_N|\le\eta H
$$
for small fixed $\eta>0$. This loses $O(FL/(\eta H))$ bands
by bounded overlap of order $L$. Choose $c$ small after $\eta$.
Keep a common sign of the selected changes. There remain $\gg hH$
sites, with constants independent of $h$. Choose triples
$n>m>l$ with scales $N>J>K$ respectively and
$N\ge H^6 J$, $J\ge H^6 K$.
Require also
$$
 (n+[J/H^5,4J])\cap A=(n+[K/H^5,4K])\cap A
 =(m+[K/H^5,4K])\cap A=\varnothing .
$$
The gap before a higher site ensures any offending marker
is near just one such site, and costs $O(hL)$ choices of the
lower site. The total loss from insufficient scale separation
or these tests is $O((hH)^2hL+Fh^2HL)$, a small fraction of
$(hH)^3$ for our choice of $c$. The sums are mutually separated
by $\gg 2^{\sigma H}/H^4$ by the gap at the highest differing
site.

Put $W=\lfloor2^{\sigma H}/(10H^4)\rfloor$. Consider a sum
$v+w+z$ of at most three sites from $A$ within $W$ of $n+m+l$,
padding by zeros and taking $v\ge w\ge z\ge0$.

**If $v<n$**, then $v,w\in S_N$. In fact the gap before $n$
implies $w\ge(n-v-W)/2>N/H^5$. For each $n$ discard choices
where either $J$ or $K$ occurs as a dyadic scale in the bounded
sum lemma for $S_N$. This loses $O(\eta(hH)^3)$ triples in all.
For each fixed $n,z$, all affected pairs $(m,l)$ still under
consideration now have their $J$ scales within a factor four
of each other. Indeed if $J\ge 8J'$ for two such pairs, then
$$
       (v+w)-(v'+w')=m-m'+l-l'+O(2W)\in[J/4,4J],
$$
contradicting the discard. Thus there are $O(h)$ choices of
$m$. For each fixed $m$ the same comparison at scale $K$ gives
$O(h)$ choices of $l$. Removing these remaining collisions costs
$$
             O(hH(F+1)h^2)=o((hH)^3).
$$

**If $v\ge n$**, then $q=v-n$ lies in $[0,J/H^5)$ by the first
test, and $v\in S_N$. If $w<m$ the gap before $m$ forces
$z\ge m-w-q-W>J/H^5$, so $w,z\in S_J$. But then
$$
           v+w+z-n-m\in [K/4,4K].
$$
For each $n,m$ remove all $K$ occurring in the bounded sum lemma
for $S_N\cup S_J$. This costs $O(\eta(hH)^3)$ triples.
In the remaining case $w\ge m$, both offsets $v-n,w-m$ are
at most $l+W<4K$, hence below $K/H^5$ by the other two tests.
The gap before $l$ now forces $z\ge l$.

Choosing $\eta$ sufficiently small leaves $\gg(hH)^3$ triples.
The only contributions in the radius-$W$ interval are precisely
the six orders of $n+q_1,m+q_2,l+q_3$ with nonnegative offsets
of sum at most $W$, whenever all three sites are changes.
The signed-tail product and short multiplier argument apply
unchanged. In the independent version the constants $\eta,c$
can be fixed independently of $h$, so taking the lower limit in
$X$ and then letting $h$ grow gives the stated little-omega bounds.
