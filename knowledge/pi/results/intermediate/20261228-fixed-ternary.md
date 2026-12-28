# The prescribed ternary level or a long return at a nearby level

**Label** — `proof sketch`. Put $N=2^k$, $Q=3^A$ with $A=o(N)$,
$B\to\infty$ integral with $B\le A/2$, and $I=[N,8N)$.
Fix an integer $J\ge2$ and put $M=100J$. Write $x_i=10^i\pi$.
Take any integer $W$ with $W/B\to\infty$ and $W\le |I|$.

* Let $S$ be the maximum number of distinct primitive labels
  $p\bmod mQ$ in one class $p\equiv b\bmod m$ with
  $|mQx_i-p|<1/J$, $i\in I$, for one $m\le 332M$ coprime to 30.
  Require all starts in one interval of $W$ consecutive starts.
  Primitive means $(p,mQ)=1$.
* Let $D$ be the greatest nonnegative integer $d$ attained in
  $|mqx_i-p|<10^{-d}$ with $i\in I$, $m\le M$, $(m,30)=1$,
  $(p,mq)=1$, and $q$ a power of three satisfying
  $Q3^{-B}<q\le MQ$, **excluding $q=Q$**. Use zero for an empty set.

Then
$$
                        \max(S,D/B)\longrightarrow\infty.       \tag{1}
$$
In particular, on any sequence with bounded $S$, the alternative
is a primitive return whose decimal depth divided by $B$ tends to
infinity. It supplies **more than any fixed multiple of $B$** distinct
labels at one nearby denominator in one class, again in one window
of length $W$. The assertion holds
for every choice of growing $B$, including $B=o(A)$.
It refines the [primitive class estimate](20261227-primitive-class.md)
for fixed $J$ by keeping the prescribed $Q$ unless this stronger
alternative holds. It gives no rate of divergence.

For example, one can take $Q$ the largest power of three at most
$2k$. If all the nearby, different denominators have depth
$O(\log k)$ for $B=\lfloor A/2\rfloor$, the exact-level class count
tends to infinity. This is a sufficient condition only.

The time range uses just
[Zeilberger and Zudilin's bound](https://arxiv.org/abs/1912.06345)
on the irrationality measure of $\pi$. Under the one-term estimate
of [multiplier sampling](20261227-multiplier-sampling.md) the same
holds in any interval of fixed positive relative length in $[N,2N)$.

## A sparse divisibility fact

For fixed $C,s$ and a fixed finite set of signed integer coefficients,
any sum of at most $s$ terms $c_j10^{e_j}$ with $0\le e_j\le CB$
divisible by $3^B$ is zero for all sufficiently large $B$.

Here is the signed version of the argument in
[Bugeaud, Theorem 2.1 and §3](https://arxiv.org/pdf/1609.07926#page=4).
Along a putative infinite sequence of nonzero examples, minimize
the number of nonzero terms and fix the coefficients by subselection.
One term is impossible. Apply the quoted Subspace Theorem to
$(10^{e_j})_j$, with coordinate forms at infinity, two and five.
At three replace the first coordinate form by $\sum c_j X_j$.
The forms are independent at each place. The product of their
absolute values is at most $3^{-B}$, since the first three places
cancel. This is below the required negative power of the height
$\le10^{CB}$ for sufficiently small fixed exponent. On a subsequence
there is a fixed rational dependence among the coordinates.
After passing to a further subsequence each pairwise exponent gap
is constant or diverges in absolute value. A dependence is impossible
if all gaps diverge, by dominance of the largest term with nonzero
coefficient. A constant gap allows us to combine two terms with
a new fixed integer coefficient, contradicting minimality. Here
minimality is taken over all fixed coefficient lists.

## Coding the orbit

Suppose along a subsequence $S\le S_0$ and $D\le C_0 B$.
At every $i\in I$ call the start regular if
$\min_{1\le h\le M}\|hQx_i\|\ge1/(11M)$.

At a regular start choose $z_i=p/m$ from the
[first row construction](20261227-ternary-order.md#a-unimodular-pair-at-one-start).
Indeed the two consecutive convergents to $Qx_i$ across denominator
$M$ have errors in the linear forms below $1/M$ and denominators
below $11M$ by regularity. Add $u$ times the second row to the first
with $1\le u\le30$ chosen to make $m$ coprime to 30 and $3\nmid p$.
The unit determinant excludes at most one residue modulo two or
five and at most two modulo three. This gives $m\le332M$, a
primitive row, and $|Qx_i-z_i|<1$ with $|mQx_i-p|<1/J$.

At any other start choose a reduced $z_i=p/h$, $1\le h\le M$,
with $|hQx_i-p|<1/(11M)$. On consecutive nonregular starts
$z_{i+1}=10z_i$, since clearing denominators bounds the integer
difference strictly below $(10h_{i+1}+h_i)/(11M)\le1$.

Let $F=\operatorname{lcm}(1,\dots,332M)$ and use integers
$$
 u_i=Fz_i,\qquad d_i=u_{i+1}-10u_i,\qquad |d_i|\le11F.
$$
Only edges touching a regular start can have nonzero $d_i$.
Mark all regular starts and every start with $3^B\mid u_i$.
In any interval of $W$ starts there are at most
$R=1+S_0\sum_{m\le332M}m$ possible marked
residues $u_i\bmod3^B$. Indeed a regular label modulo $mQ$
determines $Fp/m$ modulo $3^B$, since $3^B\mid Q$.

Every unmarked run has length $O(B)$. Otherwise take a run of
length $l$ with $l/B\to\infty$. After at most $\lceil\log_2 M\rceil$
steps the denominator $h$ is coprime to ten by the exact recurrence.
At this position $i$, with $l'$ positions left counting this one,
$$
 |hQx_i-p|<10^{1-l'}/(11M)
$$
by propagation to the last position, since $h$ now stays fixed.
Write $c=v_3(h)$ and $v=v_3(p)$. Since $3^B\nmid Fp/h$ we have
$v<B$. Reduce to $m=h/3^c$, $q=Q3^{c-v}$ and numerator $p/3^v$.
This has $(m,30)=1$, is primitive, and has depth at least $l'-1$.
If $q\ne Q$ this contradicts the bound on $D$. If $q=Q$, use the
same witness at offsets $jT\le B$ with $T=\operatorname{ord}_m(10)$,
taking $T=1$ for $m=1$. The numerators multiplied by $10^{jT}$ are
in one class modulo $m$ and distinct modulo $Q$ since $Q/9>B$ is
the order of ten there. This contradicts bounded $S$.

## Lifting short repetitions

For every $i$ except the last $O(B)$ starts choose the first $R+1$
marks at or after $i$. They lie within $O(B)=o(W)$ steps. Two of them
at offsets $a<b$ have equal residue modulo $3^B$. Write
$$
 P_j=u_{i+j}-10^j u_i=\sum_{t<j}10^{j-1-t}d_{i+t},\quad
 L_i=10^b-10^a,\quad w_i=(P_a-P_b)/L_i .
$$
Here $P_j$ depends on $i$. For $j\le b$ the sum has at most
$2(R+1)$ nonzero terms, since all regular starts are marked.
We have $|w_i|\ll F$ by the geometric series and
$$
                   L_i(u_i-w_i)\in3^B\mathbb Z .
$$
Therefore $L_iL_{i+1}(w_{i+1}-10w_i-d_i)$ is an integer divisible
by $3^B$. On expansion it has boundedly many signed terms with
fixed bounded coefficients and exponents $O(B)$. The sparse
divisibility fact makes it zero, uniformly in $i$. Thus
$u_i-w_i$ multiplies exactly by ten throughout this interval.
No inversion of $L_i$ modulo three is used.

Since $|FQx_i-(u_i-w_i)|\ll F$, propagation from the first to the
last retained start implies
$$
 \|s\pi\|\le10^{-7N+o(N)},\qquad
 s=L_N FQ10^N=10^{N+o(N)} .
$$
This contradicts $\|s\pi\|>s^{-6.104}$ for sufficiently large $s$.
In the shorter window, the multiplier preceding the initial power
of ten is $10^{o(N)}$ and the exponent on the right is
$-\eta N+o(N)$ for window length $\eta N$, contradicting the cited
one-term estimate. This proves (1).

In the alternative with bounded $S$, the longest unmarked run
divided by $B$ tends to infinity. Indeed the lifting contradiction
uses only a bound of order $B$ on run lengths on any subsequence. Offsets $jT$ within its first
$\min(\lfloor l'/2\rfloor,\lfloor q/18\rfloor,W-1)$ steps yield the
asserted number of nearby labels, since $q>Q3^{-B}\ge3^{A/2}$
and $T\le M$. One can also choose a fixed $m,b$ on a subsequence.
Neither a long run at a different level nor unbounded multiplicity
in a small class supplies the precision in the
[repeated-residue criterion](20261227-repeated-residues.md).


## The local window threshold is sharp over comparison inputs

The requirement $W/B\to\infty$ in (1) cannot be lowered to $W=O(B)$
uniformly, even for irrationality exponent two and the one-term
separation used here. Take $k=10j$ for all large integers $j$, let
$Q=3^A$ be the largest power of three at most $2k$, and take
$B=\lfloor A/2\rfloor$. Construct one decimal $x$ on these disjoint
scales. At start $N$ put the first $8N$ fractional digits of
$$
     Y/Q,\qquad Y=\sum_{1\le t\le 8N/B} d_t10^{-tB},
                          \qquad d_t\in\{3,6\}.
$$
Use independent fair choices for all these coefficients and
independent fair digits 3 or 6 outside the prescribed intervals.

For $N\le i<8N$ write $y_i=Q10^i x$. Up to error at most $Q10^{-N}$
this equals a multiple of three plus the remaining tail of
$10^{i-N}Y$, since $Q$ and all $d_t$ are multiples of three.
If the next marker is $l$ digits ahead, $1\le l\le B$, that tail
lies between $3\cdot10^{-l}$ and $7\cdot10^{-l}$ for large $B$.
For $l>C_J$ with $C_J$ sufficiently large, $my_i$ for $m\le332M$
is within $1/4$ of a multiple of three. No primitive hit at $Q$
is possible there. Every window of length $O(B)$ therefore has
only $O_J(1)$ eligible positions for bounded window ratio.

For any competing $q$, set $f=\max(1,Q/q)\le3^B$. Then
$f m q10^i x=m\max(1,q/Q)y_i$, with integer coefficient at most
$M^2$. If $l\le C_J$, advance $l$ places, so the new gap is
$B$. Otherwise stay put. After this bounded shift $u$, the
distance of $10^u f m q10^i x$ to the nearest integer is at least
$10^{-B}$, by the same tail bounds, taking $C_J$ large enough.
The estimates still hold $C_J$ steps beyond $8N$ by the unused
margin. Thus $D\le(1+\log_{10}3)B+O_J(1)$, regardless of the
coefficient choices.

For completeness, almost surely, for every fixed positive integer
$C$ and rational $1/3\le\theta<1/2$, for all sufficiently large
integers $r$,
$$
 |10^i x-p/h|\ge10^{-r}
 \quad(0\le i\le Cr,\ 1\le h\le10^{\theta r},\ p\in\mathbb Z).   \tag{3}
$$
This contains the one-term bound used above and at $i=0$ gives
irrationality exponent two by letting $\theta$ approach $1/2$.

Indeed fix $2\theta<a<b<1$. In the absolute fractional positions
$[i+ar,i+br]$ choose a subinterval of length $\gg_\theta r$
inside one construction block or one gap, staying $\gg_\theta r$
away from its ends. There is at most one boundary in the original
interval because successive boundaries $N,9N,1024N,\ldots$ have
ratio at least nine. Inside a block retain the independent bits
with positions $N+tB$ in this subinterval, and inside a gap the
ordinary independent digits. There are $\gg_{C,\theta} r/\log r$
bits since any block met has $Q=O_C(\log r)$.

Condition on all other choices. The possible real values of
$10^i x$ have diameter $O(10^{-ar})$ and pairwise distances
$\gg_C10^{-br}/\log r$. In a block, before truncation, this follows
from the first differing marker and the divisor $Q$. Truncation
changes differences by at most $2\cdot10^{i-9N}$, negligible
relative to the contribution of the last selected marker since it
lies $\gg_\theta r$ positions before the end. In a gap it follows
directly from ordinary decimal spacing for the alphabet 3 and 6.
Distinct rationals tested in (3) have spacing at least
$10^{-2\theta r}$. At most one rational can be in range and it can
exclude at most one bit pattern. The failure probability is at most
$2^{-\Omega_{C,\theta}(r/\log r)}$ per $i$. Sum over $i,r$ and
use Borel–Cantelli, then take the countable intersection.
