# A cube of competing sums in higher powers

**Label — proof sketch.** Assume [Anderson v1.0, Lemma 3](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits.pdf#page=3)
as in [asymmetric jets](20261229-asymmetric-jets.md) and
[reciprocal jets](20261229-reciprocal-jets.md).
Fix $z=\pi$ or $1/\pi$, an integer base $b\ge2$, a degree $r\ge4$
and $0<\theta<1$. Set
$$
 H=\lfloor\log_2 X\rfloor,\quad G=H^{3/2}/\sqrt{\log H},
 \qquad 0<\epsilon_r<\frac{1/2-1/r}{1+r(2^{r-2}-2)}.
$$
Write $D_p(y,X)$ for the number of digit disagreements at lag $p$
inside the first $X$ fractional digits of $y$.
On every sufficiently large prefix, if
$$
                  D_1(z,X)\le G H^{1/r+\epsilon_r},              \tag{1}
$$
then $D_1(z^r,X)\gg G^r$. In even degree, every fixed positive
integer multiple of $(b-1)^r z^r$ has $\gg G^r$ disjoint runs
of at least $\lfloor X^\theta\rfloor$ zeros each followed by a
nonzero digit, within this prefix. In particular for $r=4$
the exponent of $H$ admitted on the input side can be $1.775$ (choose $\epsilon_4=0.025$)
apart from the displayed logarithm.

Use the full uniform conclusions of
[signed powers](20261229-signed-powers.md), with $z$ in place
of $\pi$, $G$ as here and $D_p(y,X)\le G H^{1/r+\epsilon_r}$ on **one**
$y=(az+c)/d$, $1\le p\le T=\lfloor X^\theta\rfloor$.
The integer parameters have absolute value at most $b^T$,
$a\ne0,d>0$. Then the $\gg G^r$ common intervals of $8P$ starts
there, $P=100(r+10)T$, work for all polynomial images
$Q(z)=D^{-1}\sum_{j=0}^r A_j z^j$ with integer coefficients
and denominator subject to the same height bound, $A_r\ne0,D>0$.
In particular the length-$k$ words span affinely for $k\le T+1$,
and there are signed zero runs for multiples of
$D|a|^r(b^p-1)^r Q(z)$ with the sign convention there.
This is a sparse-change alternative. It does not show that either
number satisfies (1) or specify a word in $z$ itself.

The direct bound on competing tuples there would allow only
$O(G(H/\log H)^{1/r})$ input changes even after updating the
digit estimate. The power saving here comes from the scarcity
of simultaneous collisions on a Cartesian product. We need to
count **distinct target tuples** that admit a competitor, with
no upper bound on the number of competitors for a given target.

## The selected sites

Use $\sigma=(1+\theta)/2$ and let $h$ be a power of two of order
$\kappa\sqrt{H/\log H}$ for sufficiently small fixed $\kappa$.
Put $A=\{1\le v\le X-p:d_{v+p}(y)\ne d_v(y)\}$, with digit positions
starting at one, and $F=|A|$. Write $\lambda=1/r+\epsilon_r$.
For $\gg H$ dyadic bands $(N,2N]$ with $2^{\sigma H}\le N\le2^{H-2}$
take $\asymp h$ sites of $A$ per band with preceding gap $>N/H^4$
in $A$, using the [simultaneous change estimate](20261229-asymmetric-jets.md#a-simultaneous-change-count-and-a-quadratic-alternative).
For the reciprocal use (1) of reciprocal jets with parameter
$h$ and $\delta=1/(4h)$ in that same argument. The gap test works
since $hF\ll H^{2+\lambda}=o(H^4)$.

As in [the higher-degree selection](20261229-signed-powers.md#separated-sites-and-light-neighborhoods)
retain only bands with
$$
       |A_N|\ll F(\log H)/H,\qquad A_N=A\cap[N/H^5,3N].
$$
The discarded fraction can be made arbitrarily small by summing
the sizes and using the $O(\log H)$ overlap. Keep one sign of the
digit differences and one residue class of the band exponents
modulo a fixed integer $l$ with $2^l>100r$. We still have $\gg G$
sites and at most $O(h)$ per band. Take decreasing $r$-tuples
$n_1,\ldots,n_r$ of these sites, their scales $N_1,\ldots,N_r$
decreasing by factors at least $H^6$. Require
$$
       (n_j+[N_k/H^5,4N_k])\cap A=\varnothing\quad (j<k).
$$
These restrictions leave $\gg G^r$ tuples. The losses relative
to $G^r$ are $O_r((G+F)h(\log H)/G^2)=o(1)$ as in the linked
proof. Distinct sums are separated by $\gg 2^{\sigma H}/H^4$.
Set $W=\lfloor2^{\sigma H}/(10H^4)\rfloor$.

Consider a competitor $v_1\ge\cdots\ge v_r$ from $A\cup\{0\}$
within $W$ in sum of a target tuple. A competitor is bad if
some $v_i<n_i$. At the first such $i$, the earlier offsets
$v_j-n_j$ are nonnegative and each below $N_i/H^5$.
Indeed before each step the sum remaining is at most
$n_i+W+\sum_{k>i}n_k$. If $v_i\ge n_i$, the offsets through
that step sum to at most $W+\sum_{k>i}n_k<4N_{i+1}$ when
$i<r$, and the exclusions give the next bound. All preceding
$v_j$ are thus in $A_{N_j}$. The gap before $n_i$ forces
$$
  v_{i+1}+\cdots+v_r>N_i/H^4-W-rN_i/H^5.
$$
Hence $i<r$, and both $v_i,v_{i+1}$ belong to $A_{N_i}$.

## A dense set of collisions would give a cube

Suppose along a subsequence $\gg G^r$ different targets have
bad competitors with the same first failing index $i$. Fix the
first $i$ target **scales** by averaging. Put $k=r-i$,
$D_0=k-1$ and $S=\bigcup_{j\le i}A_{N_j}$. There remain
$$
    M\gg h^r H^k
$$
targets with those scales. Choose one bad competitor per such
target. The competitors are distinct since the target sums
are more than $2W$ apart. Mark just these $M$ entries in
$$
                  S^{i+1}\times (A\cup\{0\})^{D_0}.
$$
Each mark determines its target. Call the last $k$ scales of
that target its labels, an unordered set of $k$ different
dyadic numbers. Among the marks, each specified list of $j$
distinct required labels occupies at most $O_r(H^{-j})$ of
the mass, by counting choices for the other scales and at most
$O_r(h^r)$ choices of sites per scale tuple. Constants can also
depend on the supposed positive fraction of affected targets.

Say a collection of distinct labels is free if each member $J$
passes the following test. No signed sum of at most $12r$ sites, allowing repetitions,
from $S$ and the selected sites in the **strictly larger** bands
of the collection has absolute value in $[J/4,4J]$.
For any fixed finite real set of size $s$ the number of dyadic
bands reached by such sums is $O_r(s)$, by the
[bounded sums lemma](20261229-signed-powers.md#dyadic-scales-of-bounded-sums)
with $12r$ instead of six in the coefficient-vector count.
Thus for two independent uniform marks the chance that the two
lists overlap or their union fails to be free is at most
$$
       O_r((1+|S|+h)/H)\le H^{-1/2+\lambda+o(1)}.               \tag{2}
$$
Indeed overlapping lists cost $O_r(1/H)$. For disjoint lists,
the mass of each assignment of the $2k$ labels is $O_r(H^{-2k})$.
Fix all but the tested label, and its order among them. There
are $O_r(|S|+h)$ forbidden choices. Sum over orders and slots.
If $k=1$ the only lower target site is within $W$ of a signed
sum on $S$, so its band is forbidden. This contradicts (2).

Now $D_0\ge1$. The density $\delta$ of marks in the product obeys
$$
    \delta=\frac M{|S|^{i+1}(F+1)^{D_0}}
       \ge H^{-r\epsilon_r-o(1)}
$$
since $|S|\le H^{1/2+\lambda+o(1)}$, $F\le H^{3/2+\lambda+o(1)}$.
For each of the $D_0$ final coordinates draw two independent
uniform choices, forming a random cube with $2^{D_0}$ corners.
At every corner draw its own independent uniform first $i+1$
entries from $S$. The chance all entries are marked is at least
$$
                     \delta^{2^{D_0}}\ge\delta^2 H^{-r\epsilon_r(2^{D_0}-2)-o(1)}.         \tag{3}
$$
In fact let $f$ be the conditional probability of a mark given
the last coordinates. The expectation of its product over the
cube dominates $(\mathbb E f)^{2^{D_0}}$. Averaging over the two
choices in the last coordinate first gives a square, so Jensen
bounds this below by the square of the average product on a
face. Induct, applying Jensen also to the conditional face means.

We may require the following two extra properties.

* For every pair of opposite corners, their labels are disjoint
  and their union is free. Their entries are independent before
  conditioning on marks, hence the probability that both are
  marked and violate the requirement is bounded by $\delta^2$ times (2).
* For any two different corners sharing just one final coordinate
  by construction, their labels overlap in at most one place.
  Before conditioning on marks the joint law is that of independent
  entries conditioned to agree at that coordinate, an event of
  probability $1/(F+1)$. Two independent marks share at least
  two labels with probability $O_r(H^{-2})$. Thus both corners
  being marked and violating this condition costs at most
  $O_r(\delta^2(F+1)/H^2)\le\delta^2 H^{-1/2+\lambda+o(1)}$.

Both costs, even summed over all pairs, are smaller than (3)
because $r\epsilon_r(2^{D_0}-2)\le r\epsilon_r(2^{r-2}-2)<1/2-\lambda$. Fix a cube with these
properties.

## Too many labels for the number of coordinates

For any two opposite corners **the union of their labels is the
same**. Indeed their competitor sums together have the same
contribution from the final $D_0$ coordinates for every diagonal.
All other competitor entries and the first $i$ sites of each
target lie in $S$. Subtract the two relations for different
diagonals. If the two unions differ, take the largest label $J$
in their symmetric difference. Its band contributes just one
site, in $(J,2J]$. Smaller bands contribute at most
$8rJ/2^l<J/4$ in absolute value and the error is at most
$4W=o(J)$. The larger bands are common to both unions.
Moving all other terms to one side gives a forbidden signed
sum of at most $12r$ sites for the free union containing $J$.
The same reasoning applies to two single marked entries with
identical final coordinates and individually free labels.

For $D_0=1$ the last observation alone suffices. All but $o(M)$
marks are individually free by (2). For each fixed final entry
they have just one list of labels, leaving $O_r(h^r)$ choices of
target sites. Thus $M\ll_r(F+1)h^r=o(H^2 h^r)$, a contradiction.

For $D_0\ge2$ walk from a corner to its opposite by flipping
one coordinate at a time. At each step each label lost must
occur at the **opposite of the next corner**, by the common
union property. That corner shares just the flipped coordinate
with the current corner. At most one label can therefore be
lost per step. But all $k$ initial labels must disappear in
$D_0=k-1$ steps. This contradiction proves that only $o(G^r)$
targets admit bad competitors.

## Consequence for the digits

At each of the remaining $\gg G^r$ sums $s$ the only terms within
radius $W$ are therefore from $r$ sites $n_j+q_j$ with $q_j\ge0$
and $\sum q_j\le W$. Conversely all such selections of change
sites occur in all $r!$ orders. The neighborhoods are disjoint.
The [signed product argument](20261229-signed-powers.md#recovering-the-signs)
now applies without change. In particular with $\Lambda=D|a|^r(b^p-1)^r$
we have modulo one
$$
 b^{s-P}\Lambda Q(z)=
 b^{-P}\left(r! A_r d^r\operatorname{sgn}(a)^r
 \prod_{j=1}^r U_{n_j}+O_{b,r}(b^{-W/2})\right)
$$
where $U_{n_j}$ are the signed difference tails there, with
common sign and magnitude in $[b^{-p},b]$. Only the constants
in the bound on the integer part of $y$ use the chosen value of
$z$, and both are bounded. The signed zero runs and affine spans
follow as in that proof. For the special assertion in even degree
use $a=d=p=D=A_r=1$, $c=0$, all lower coefficients zero.
