# Two-dimensional progressions with arbitrary spacing and collisions

**Label** — proof sketch. Fix an integer base $b\ge2$ and use zero-based
fractional digits of $\pi$. Given positive integers $r,s,U,V$ and
an integer $a$, put
$$
  R(n)=\#\{(u,v)\in([0,U)\times[0,V))\cap\mathbb Z^2:
                            n=a+ru+sv\}.
$$
Predict a digit at $n$ by $f(R(n))$. Allow $f$ real-valued and
piecewise linearly recurrent on the nonnegative integers. Partition
its domain into consecutive integer intervals. On piece $j$ require
a nonzero homogeneous linear recurrence of degree $d_j$ wherever
it fits. Require nonzero constant coefficient, since otherwise
one can first separate the discarded leading places as singletons
and strip the corresponding powers of the shift. This costs at most
a constant factor, using degree one on singletons. Set $D=\sum_j(1+d_j)$. All coefficients, partitions, steps,
side lengths and origins can be chosen after seeing the digits.
The array need not fit inside the tested interval.

For any fixed bound on $D$, on $[N^\theta,N)$ with $0<\theta<1$
there are $\omega(\log N)$ disjoint intervals on each of which
**no such prediction is exact**. Under the modified Anderson
estimate of [mask bases](20261228-mask-bases.md#a-short-digit-window)
this improves to
$$
               \gg_{\theta,b,D} G(N),\qquad
                  G(N)=\frac{(\log N)^{3/2}}{\log\log N}.
$$
It therefore costs at least this order of edits plus pieces to
generate the digits by concatenating factors of the models, with
fresh parameters on every piece. Allow insertions, deletions and
substitutions. Each untouched interval without a join would be an
exact factor, and an edit or join can spoil at most two of the
disjoint tests.

This applies to a three-pair tail with isolated markers obtained
from the **sumset of any two finite arithmetic progressions** by
adding or deleting markers. Use $f(0)$ for the loop digit and a
single other value on $k\ge1$. There is no uniqueness requirement
on the sums. One can instead use a threshold, a residue of the
multiplicity modulo a fixed integer, or an affine function of the
multiplicity. With $h$ as in the band argument below, for a single rectangular
array this improves the
$\gg\sqrt h$ discrepancy bound per band in
[sparse progressions](20261228-sparse-progressions.md#higher-dimensional-progressions)
to $\gg h$, also allowing the indicator of an improper array.
The order $G(N)$ for the edit bound is sharp for the short-window
input alone in decimal by the
[cofactor control](20261228-cofactor-controls.md) with $O(G(N))$
isolated ones, compared with a constant prediction. It does not
exclude arbitrary three-pair tails.

## Frequent pair labels after marking an arbitrary sumset

Let $A$ be the sumset of any two finite integer arithmetic
progressions, intersected with $[N^\theta,N)$. Write $m$ for the
smaller number of starts inside or outside $A$ in this interval.
For each fixed $k\ge1$ count the observed labels
$$
      (d_n,\ldots,d_{n+k-1},\mathbf1_A(n)),
$$
where $d_n$ denotes the actual digit. For some $T(N)=\omega(\log N)$,
or $T(N)=G(N)$ under the modified Anderson input, uniformly over $A$
there are $k+2$ affinely independent labels with counts at least
$$
                         c_{b,k,\theta}\min(m,T(N))             \tag{1}
$$
when $m>0$. In particular for $k=2$ at least one side has three
noncollinear frequent adjacent pairs, or both sides have two
frequent pairs with nonparallel differences. If only three pairs
recur and $m\ge T(N)$, some pair occurs $\gg T(N)$ times
**on each side**, even if the set is selected using the digits.
Moreover every one of the three pair supports differs from every
such sumset in $\gg T(N)$ places, **without** the condition on $m$.
Indeed its indicator is affine in the pair, with nonzero linear
part, since the three recurring pairs are noncollinear. The disjoint
tests below apply to this affine function.

In fact the local bound below allows predicting
$$
                  (Q(E)d)_n=f(R(n))+y_n                         \tag{2}
$$
for a nonzero real polynomial $Q$ in the forward shift $E$ and
any real sequence $y$ satisfying a linear recurrence on the tested
interval, subject to the order budget below. Thus each of the
disjoint tests also excludes every affine equation on the labels
with a nonzero digit coefficient. Use $Q$ of degree below $k$,
$y=0$ and $f$ constant on $j\ge1$, with $f(0)$ free. Take the
number of disjoint tests at least a constant times $T(N)$. To
prove (1), discard labels below threshold. This deletes fewer
starts than both $m$ and the number of tests by choosing $c$
small, since the alphabet is fixed. The remaining labels have
both final bits. Any proper affine span would therefore give
an equation with a nonzero digit coefficient holding throughout
an untouched test, impossible.

The deletion argument even gives full affine span after removing
fewer than $c_{b,\theta}\min(m,T(N))$ arbitrary starts, simultaneously
for $1\le k\le N^\theta$. Use good bands above $N^{(1+\theta)/2}$
so the degree budget covers this entire range. Thus one may extract
$\gg_{b,\theta} \min(m,T(N))/(k+2)$ disjoint affine bases greedily,
without asserting high counts for individual labels at growing $k$.

## A local bound with variable cost

Let $P$ be dyadic, $h$ a large integer and $B=\lceil P/h\rceil$.
Assume $P\ge10h$ and take a band $[P,2P)$ obeying the short-window estimate with
$\epsilon=.002$. Let $B_0\ge B$ be any integer and in (2)
bound the sum of $\deg Q$ and the recurrence order for $y$ by
$B_0$. An interval of agreement inside the band has length
$$
                         \ll DB_0 .                              \tag{3}
$$
In particular exact agreement on a band requires $D\gg h$ even
with a single global recurrence of unrestricted degree for $f$.
Here take $Q=1$, $y=0$ and $B_0=B$. More generally, if $D=o(h)$,
the residual sequence $(Q(E)d)_n-f(R(n))$ over the whole band
requires recurrence order $\gg P/D$ for each nonzero fixed-degree $Q$.

The short-window result excludes a nonzero recurrence of degree
$\le .498M$ on any segment of $M\ge 2B$ actual digits in the band.
Consequently in (2) the model stream $f(R(n))$ cannot satisfy a
nonzero recurrence of degree $k'$ on a segment of $M\ge 2B$
places with $k'+B_0\le .498M$. Indeed multiply its polynomial
by $Q$ and the recurrence polynomial of $y$ to obtain a nonzero
recurrence on the actual digits, restricting to starts where the
product fits. This gives two useful exclusions on the model.

* On a segment of length $M\ge 10B_0$ it cannot have a recurrence
  of degree at most $M/3$.
* Two blocks at distance $d\ge1$ cannot agree for
  $l\ge1.02d+3B_0$ places, since $E^d-1$ on $M=d+l$ places
  would satisfy $d+B_0\le .498M$.

For the first version of the theorem the input holds eventually for each
**fixed** $h$, independently of Anderson. In the
[integer Subspace Theorem argument](20261229-change-alternative.md#independent-bound-from-the-integer-subspace-theorem)
take $q=cb^i$, $1\le c\le b^{m/2}$, $i/h\le m\le i$, and $p$
nearest to $q\pi$. A violation $\|q\pi\|\le b^{-.5005m}$ makes the
product of the two archimedean forms $q,\pi q-p$ and the coordinate
forms at primes dividing $b$ at most $c b^{-.5005m}\le b^{-.0005m}$.
This saves a fixed power of height, impossible since $p/q\to\pi$.
The recurrence conclusion then follows as in the short-window proof.
For the Anderson version only $O_b(h^2\log^2 h)$ bands fail.
Omit the first $O(\log h)$ bands if necessary.
Take $h$ of order $\sqrt{\log N}/\log\log N$ with a sufficiently
small constant in that version. In either version pack $\gg h/D$
disjoint intervals longer than the bound in (3) with $B_0=B$ on each of
$\gg_\theta\log N$ good bands. In the first version let fixed $h$
increase after taking the lower limit.

## One long step gives a rotation

The short-window bound on recurrence order is used only for
segment lengths at least a constant $M_0(b)$ with $\epsilon$
fixed. Throughout the local argument we may enlarge $B_0$ to
$\max(B_0,M_0(b),10)$, costing only a constant factor in (3).

For the rest of the proof write $B$ for $B_0$.

Put $g=\gcd(r,s)$ and $\ell=rs/g$. Outside $n\equiv a\bmod g$
the prediction is constant. If $g>4B$, a factor of length $20B$
would already contain $4B$ consecutive identical model symbols,
contradicting the second exclusion at lag one for $B\ge 10$. Assume
$g\le4B$ and by exchanging the axes $r\ge s$. On the active lattice
$n=a+gt$ the permissible $u$ belong to the interval
$$
 I(n)=\left[\max\left(0,\frac{n-a-s(V-1)}r\right),
              \min\left(U-1,\frac{n-a}r\right)\right]
$$
and satisfy $u\equiv ct\bmod(s/g)$, where $c$ is the inverse
of $r/g$ modulo $s/g$ (use $c=0$ at modulus one).

Take $K=10^{11}$. If $r\ge KB$, in any $KB$ consecutive places
each endpoint of $I(n)$ increases by less than one. Thus there
is a subinterval of length at least $KB/4$ on which the set
$I(n)\cap\mathbb Z$ is fixed, by rounding the two endpoints.
For a fixed interval of integers the residue counts have only
two consecutive values. The larger value occurs on a cyclic
interval of residues. Consequently on the lattice the prediction
is a two-cut rotation code of slope $c/(s/g)$, allowing a constant
code. This step allows completely arbitrary $f$.

Take $B'=\lceil40B/g\rceil\ge10$ so $40B\le gB'\le44B$. The subinterval
contains $10^7 B'$ complete strings of length $g$ beginning at
active sites. By [the two-cut repetition lemma](20261229-rotation-deletions.md#a-repetition-inside-any-two-cut-coding)
two blocks of rotation letters at distance $q$ agree for at least
$1.02q+3B'$ letters. Expanding each letter with the $g-1$
constant fillers gives a forbidden model agreement at distance
$gq$. This proves (3) in this case.

## Short steps and a varying number of representations

Suppose $r,s<KB$. On any interval where the active-site counts
are confined to a fixed pair of consecutive integers the prediction
is a real linear combination of $1$, the active lattice indicator
and $R(n)$. Such an interval has length $<40KB$. Indeed for the
forward shift $E$, $(E^r-1)(E^s-1)$ annihilates the first two
streams and leaves at most four nonzero entries on $R$, by
telescoping the two index ranges. An interval of length $40KB$ would contain
a subinterval of length $6KB$ avoiding those entries, contradicting
the first arithmetic consequence.

Split at the boundedly many changes of formula for
the endpoints of $I(n)$ and where the interval becomes empty.
Empty fibers give a constant word. Else put
$$
   w(n)=\frac{\sup I(n)-\inf I(n)}{s/g}.
$$
It has slope $0$ or $\pm1/\ell$ on each piece. At every active
site the count is $\lfloor w(n)\rfloor$ or $\lfloor w(n)\rfloor+1$,
by counting points of the residue class in a closed interval.

If $\ell>200KB$, a stretch of $100KB$ places in one piece would
have a substretch of $40KB$ with constant $\lfloor w\rfloor$,
impossible. Otherwise split each nonconstant piece according to
the partition for $f$. At a boundary $k$ between $k-1$ and $k$
split the real range of $w$ at $k-1$ and $k$, using half-open
intervals. Where $k-1\le w<k$, the two consecutive count values
give the previous $40KB$ bound. On every remaining interval all
active counts belong to a single piece $j$ of $f$. Each piece
occurs in at most one such interval per monotone range.

On that interval increasing $n$ by $\ell$ preserves its active
residue class and the permissible congruence for $u$. Each moving
endpoint increases by exactly $s/g$. Thus at active sites the
count changes by $+1$ or $-1$ according to the slope of $w$.
If $T_j$ is the recurrence polynomial for $f$ on this piece,
$T_j(E^\ell)$ or its reversed-polynomial version annihilates the
active outputs wherever the relation fits. Multiply by $E^\ell-1$
to kill the constant inactive outputs too. The degree is at most
$(d_j+1)\ell$, so this interval has length $O((d_j+1)KB)$ by the
same arithmetic consequence. Constant $w$ was already handled by
the two-value bound. Summing proves (3).
