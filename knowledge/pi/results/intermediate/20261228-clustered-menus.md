# Three recurrent values in every power with growing clusters

**Label** — `proof sketch`. Use the notation $K_m,X,P$ and natural
$\log^*$ of [recurrent menus](20261228-recurrent-menus.md).
With constant periodic background zero, let $U(L)$ be the largest
number of nonzero entries in $L$ consecutive positions of a point of
$X$. Positions are zero-based. The following two decimal examples
can be required to satisfy the arithmetic conclusions below.

* For the first, $K_m=3$ for **every** $m\ge1$, $P=\{0^\mathbb Z\}$,
  and $U(L)=\log^*L+O(1)$. The number of recurrent length-$L$ words
  is $2L+1+O(\log L)$, with an error of order $\log L$ along a
  subsequence. The shift $X$ is countable.
* For the second, $K_m\le4$ for every $m$, with equality infinitely
  often, and $P=\{0^\mathbb Z\}$. The shift $X$ is uncountable and
  $U(L)\asymp 2^{\log^* L}$.

The first growth rate is sharp when $K_p\le3$ for all large primes,
$P=\{0^\mathbb Z\}$ and the shift contains a point with just **one**
nonzero entry. More generally, if some point has a finite positive
number $A$ of nonzero entries, then
$$
                       U(L)\le A\log^*L+O_x(1).                 \tag{1}
$$
This leaves open the maximal growth for three templates when no
nonzero finitely supported point exists.

## The upper bound with a finite point

For every sufficiently large prime $p$, besides $0^p$ there is
a nonzero recurrent aligned template with at most $A$ nonzero
digits. Indeed take arbitrarily late copies of the finite-support
point on a window of radius $p$ about one nonzero entry. The block
containing that entry has the required property. For the remaining
template use the bound $U(p)$.

Put $H=\lceil(\log L)^2\rceil$. By the
[initial sparsity estimate](20261228-recurrent-menus.md#the-periodic-points)
summed over nonzero digits, $U(H)=O_x(H^{1/6})$.
In a sufficiently late copy of a length-$L$ maximizer, all nonzero
positions occupy at most $R=A+U(H)$ residues modulo each sufficiently
large prime through $H$. If there are $R+1$ positions, the product
of their positive pair differences has log at most
$O(R^2\log L)=o(H)$ and is divisible by all these primes,
a contradiction. Hence $U(L)\le U(H)+A$. The
[iteration bound](20261228-recurrent-menus.md#larger-sieve-and-sharper-iteration)
gives (1).

## Three exact templates

Set $a_0=0$, $a_1=10$ and
$$
 a_{j+1}=a_j+10\operatorname{lcm}(1,\ldots,a_j)
 \quad (j\ge1).
$$
Use the decoration $A_j$ on $[0,a_j]$ with a 1 at zero and a 2
at each $a_1,\ldots,a_j$, zero elsewhere. Place these decorations
on a zero background with indices tending to infinity, intervening
gaps tending to infinity, and starting positions eventually divisible
by every fixed integer. We give an arithmetic realization below.

For $a_{h-1}<m\le a_h$, the first block at a late decoration
contains $A_{h-1}$ padded on the right. Every later 2 there is at
offset $a_h\bmod m$ in its own aligned block, since the increments
after $a_h$ are multiples of $m$ and at least $10m$.
Thus precisely three templates recur, including the zero block.

The shift consists exactly of zero, the translates of a single 2,
and the translates of $A_\infty$ padded on the left by zeros.
Indeed windows at bounded offsets from decoration starts give
the last type. When the distance from all starts tends to infinity,
the growing gaps between 2s leave at most one visible.
All three types occur by taking limits in late decorations.
This proves the claims about periodic points and countability.

There are $L$ recurrent words containing a 1, one for each offset,
and $L+1$ having at most one 2 and no 1. For a word with multiple
2s and no 1 the start in $A_\infty$ is positive and at most
$a_{h-1}$, where $h$ is the largest index with $a_h-a_{h-1}<L$.
This is $O(\log L)$ by the exponential size of the increment.
At $L=a_h$ all starts from 1 through $a_{h-1}$ see both $a_{h-1}$
and $a_h$ and give distinct last positions of a 2. Hence the
extra term really reaches order $\log L$.

For both hierarchies here a sequence $s_j$ of spans grows between
$\exp(c_1s_j)$ and $\exp(c_2s_j)$ at the next step for fixed
$c_1,c_2>0$, by the prime estimates in the recurrent-menu note
and the negligible contribution of higher prime powers. Thus
$\log^*s_j=j+O(1)$. Indeed for the towers $R_0=1$, $R_{i+1}=\exp R_i$,
the inequalities $R_{j-d}^2\le s_j\le\sqrt{R_{j+d}}$ propagate
for large indices after fixed shifts $d$. Take $s_j=a_j$.
The prefixes $A_j$ give $U(L)\ge\log^*L-O(1)$ and (1) with $A=1$
gives the reverse bound.

## Four templates

Use the [subset sums](20261228-recurrent-menus.md#a-four-template-example)
$F_j\subseteq[0,S_j]$ there, with generators $L_i$, taking the
indicator of $F_j$ as decoration under the same placement rules.
Its recurrent language is unchanged from the infinite subset-sum
example. Every finite word there appears inside a sufficiently long
decoration. Conversely a length-$L$ word at a late decoration agrees
with the same word around a translated copy of $F_j$ in the infinite
example, since neighboring copies are at distance at least
$L_{j+1}-S_j\to\infty$. The same template proof applies at every
fixed size because the decoration starts are eventually aligned.
In particular four templates recur at $m=L_i/2+1$ for $i\ge2$,
and no periodic point has a nonzero digit.

For $S_j<L\le S_{j+1}$ a length-$L$ window sees at most one
$F_{j+1}$ copy, while one such window contains $F_j$. Thus
$2^j\le U(L)\le2^{j+1}$, giving the asserted order by the tower
comparison with $s_j=S_j$. For any $\delta_i\in\{0,1\}$, center
late decorations on $\sum_{i\le j}\delta_i L_i$ and take a
two-sided limit along a subsequence. For each fixed $i$ the
entry at offset $L_i$ equals $1-\delta_i$. Indeed no combination
of the other generators with coefficients of modulus at most two
can cause a carry, by domination of all smaller terms. This gives
uncountably many points.

## Arithmetic realization

Let $F$ be any fixed countable real curve-period subfield, adjoining
all real algebraic numbers first. Under the specialization input in
[sparse Subspace Theorem](20261227-sparse-subspace.md), the two
numbers $x_3,x_4$ may be taken algebraically independent over $F$,
with the integer theorem there holding over the **joint** coefficient
field $F(x_3,x_4)[i]$ at infinity. Each separately can also satisfy
the [band inequalities (1)](20261227-distinct-differences.md#the-band-inequalities-and-exceptional-intervals)
with any prescribed fixed range constant. The same construction
over the real algebraic field alone uses the classical algebraic
specialization. There is no exponential identity for either example
required here.

Use a separate [marker tree](20261227-distinct-differences.md#a-tree-of-marker-choices)
for each construction, replacing its single 1 with a decoration.
In a sufficiently late dyadic band $[P,2P)$ let
$h=\lfloor c\log(2P)\rfloor$ for any fixed $0<c<3/4$.
Use the largest decoration with
span at most $h$. In each tile $[t,t+V)$ allow starts $n$ only
in its middle third and divisible by $\operatorname{lcm}(1,\ldots,h)$.
The candidate count is $P^{1-c+o(1)}$ since $V=P^{1+o(1)}$ and
$\log\operatorname{lcm}(1,\ldots,h)\sim h$ by the
[prime number theorem](https://mathworld.wolfram.com/ChebyshevFunctions.html).
The decoration fits inside its tile and the required gaps and
divisibilities follow.

In fact in the first example for **every** $m\le c\log T$
exactly three aligned values occur on the entire tail of starts
at least $T$, for all large $T$. A decoration meeting this tail
belongs to a band with $2P>T$, so it is aligned at size $m$.
Its index is at least $i-1$ where $a_{i-1}<m\le a_i$.
Thus even if the decoration ends before the first separate 2,
its first block is already the correct $A_{i-1}$ padded on the right.

Apply the same rational exclusions before keeping two children,
testing bases through $V^\alpha$ with $1/4<\alpha<1-c$.
For fixed $W,b$ at most one candidate is lost. All completions
in digits $0,1,2$ have a common depth-$t$ prefix, and candidates
differ at the earlier start. The minimum separation is now
$(7/9)10^{-t-V}$, still larger than twice the test radius.
The cost $O(V^\alpha\log P)$ is negligible. In the band argument
the tile for exponent $i$ and base $b\le i^{1/4}$ has length
$V=i^{1+o(1)}$ uniformly, hence $b\le V^\alpha$ for large $i$.
Thus the original band argument applies. The same proof allows
$c<1$ if one needs the band estimates only in every fixed base,
by taking $0<\alpha<1-c$.
Even distinct positive differences of the
**decoration starts** can be required by the same exclusions.

Under fair conditional choices a complete tile identifies the
child, and a partial tile either identifies it or leaves both
possible. Thus exactly the same cylinder mass bounds and the
same maximum tile lengths apply. The $7/9$ separation suffices
unchanged for the [two prefix estimates and the summable bound (5)](20261227-sparse-subspace.md#a-conditional-bound-on-a-finite-prefix).
The rest of that proof needs only the integer theorem at one real
algebraic specialization for each polynomial system, and countability
of the coefficient field. Indeed the real algebraic specialization
of degree larger than any fixed minor bound over the finitely
generated coefficient subfield already belongs to our enlarged $F$.
First select $x_3$ by this proof over $F$. Apply the proof again
over the countable real field $F(x_3)$, where the preceding step
supplies the theorem at every specialization because the real
algebraic numbers were included. This gives $x_4$ and the joint
assertion.
