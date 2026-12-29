# Superlinear complexity at the actual Salikhov cutoff

**Label** — proof sketch, using the amplitude check linked below. Use the actual modified Salikhov rationals $y_n=-a_n/b_n$
and $m_n=\lfloor n\omega\rfloor$ of
[cutoff words](20261229-cutoff-words.md). For $d\ge1$ put
$$
 D_n^{(d)}=\lfloor10^{m_n}y_n\rfloor\bmod10^d,\qquad
 B_n=\mathbf1_{D_n^{(1)}\ge5}.
$$
Thus $D^{(2)}=A$ and $B$ is exactly the one-bit observation there.
Write $p_W(k)$ for the number of length-$k$ words on a stream $W$,
$p_W^*(k)$ for the number recurring infinitely often and $h_W$ for
its natural-log word entropy.

* For **every sufficiently large fixed $d$**,
  $p_{D^{(d)}}(k)/k\to\infty$.
* If the decimal digits of $\pi$ have arbitrarily long blocks
  of any one fixed period $q$, then **the original one-bit stream**
  satisfies $p_B^*(k)\gg_q k^2$. This includes every case of
  finitely many recurrent rectangle lags under the three-pair
  hypothesis. In those cases both $B$ and $A$ have recurrent
  complexities between order $k^2$ and order $k^3$, improving the
  previous upper bound.
* For **every $d\ge6$**, $h_{D^{(d)}}=\omega h_\pi$.
  Thus six digits suffice for equality in the entropy comparison.
  In particular $h_{D^{(6)}}=\omega\log10$ is equivalent to decimal
  disjunctivity of $\pi$. The equality to this maximal possible
  rate for these observations is open.

These are language counts. They need not hold on $N\le n<2N$ at
$k\asymp\log N$. The one-bit lower bound can come entirely from
the approximation error. It gives no prescribed digit of $\pi$
and does not decide the conjectures about short observations.

## Arithmetic and the two angles

Use the [signed asymptotic and irrational phase](20260906-salikhov-mod5-support.md#signed-asymptotic-for-the-actual-integral)
for the [Zeilberger–Zudilin integral, Part II](https://arxiv.org/pdf/1912.06345#page=9).
For the roots $\Lambda,\alpha,\bar\alpha$ of
$\chi(X)=108X^3-2359989X^2+138304X-2048$ put
$\rho=|\alpha|$, $R=\Lambda/\rho$, $\omega=\log_{10} R$ and
$\tau=\arg(\alpha)/(2\pi)$. Then $5<\omega<6$ and
$$
 10^{m_n}(\pi-y_n)=K10^{-\{n\omega\}}
               \cos(2\pi n\tau+\psi)+O(1/n).                  \tag{1}
$$
The [amplitude bound](20261229-cutoff-rotations.md#bounding-the-actual-amplitude) gives $7<K<14$, so no shift of the cutoff is
necessary even for the binary test.

The local phase argument gives $\tau$ irrational. No positive
power of $\Lambda$ is rational by its smaller conjugates, and
$R^2=108\Lambda^3/2048$, so $\omega$ is irrational too.
Moreover $1,\omega,\tau$ are rationally independent. Otherwise
$\omega=r+s\tau$ with rational $r,s$, so $e^{2\pi i\omega}$
is algebraic since $e^{2\pi i\tau}=\alpha/\rho$ is algebraic.
The pairs $(1,\omega)$ and $(\log 10,2\pi i)$ then contradict
the [externally checked Four Exponentials statement](https://math.mit.edu/~drew/schanuel/#FourExponentials),
since all four exponentials would be algebraic. This is the
extra external input for the periodic-block case.

## If constant runs are bounded

Suppose no sufficiently late run has length $L$. Choose $d$ so large
that $\eta=(2K+3)10^{-d}$ satisfies
$(10^6+1)\eta<10^{-L}$. At sufficiently late equal observations,
the two true circle points $x_n=\{10^{m_n-d}\pi\}$ have circular
distance at most $\eta$ by (1).

Suppose two length-$k$ observation words agree. Then at each of
the first $k-1$ steps the increments of $m_n$ agree too. Otherwise
one increment is 5, the other 6. At the position with increment 5,
comparison before and after the step gives
$\|9\cdot10^5 x_n\|\le(10^6+1)\eta$. Thus $\{10^5 x_n\}$
is within $10^{-L}/9$ of some $j/9$, forcing $L$ copies of the
digit $j$, including the two endpoints. This is impossible.
With equal increments, signed differences of the two true points
in $[-\eta,\eta]$ multiply literally by $10^5$ or $10^6$ at
each step, since the possible integer discrepancy has modulus
below one. The initial distance is at most $\eta 10^{-5(k-1)}$.

For any fixed $C>0$, all observation words starting in
$[k,(1+C)k]$ must therefore be different for large $k$ by
[two-shift separation](20261227-shifted-blocks.md#separation).
Indeed the two powers of ten have distinct exponents of order
$O_C(k)$, with difference times $\pi$ within $10^{-4k}$ of an
integer. The cited argument applies the
[integer Subspace Theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200)
to the integer and those powers. Let $C$ increase. This proves
superlinearity in this case, with an unspecified fixed threshold on
$d$ because the bound on run lengths is unknown.

## If a fixed period occurs on arbitrarily long blocks

Choose one length-$q$ pattern repeated to arbitrary lengths.
Pass to a subsequence so that its alignment modulo $q$ is fixed.
Let $\gamma_j\in[0,10]$ be ten times the infinite periodic tail
starting after position $m_n-1$ in this pattern when
$m_n\equiv j\bmod q$. Keep the value 10 on all nines.
For arbitrarily long index intervals, all the sampled locations
lie inside the periodic block and arbitrarily far from its ends.
On such intervals the true expression $10^{m_n}\pi$ modulo ten
is uniformly close to $\gamma_{m_n\bmod q}$.

Consequently $B$ contains recurrently every finite word obtained
away from the cuts of the following torus coding. Translate by
$(\omega,\tau)$ on
$(\mathbb R/q\mathbb Z)\times(\mathbb R/\mathbb Z)$ and observe
$$
  F(u,v)=
  \mathbf1_{\lfloor\gamma_{\lfloor u\rfloor}
                   -K10^{-\{u\}}\cos(2\pi v)\rfloor\bmod10\ge5}.
                                                               \tag{2}
$$
Take $0\le u<q$, absorbing $\psi$ into the initial second coordinate.
Indeed a word off the cuts persists on a small open box with a
positive margin. By rational independence the rotation visits
that box in bounded gaps, by compactness, and (1) has vanishing
error. The periodic intervals may be trimmed by a growing length
at both ends and still have unbounded length.

Here are details giving $\gg_q k^2$ words at every sufficiently
large $k$. At a vertical cut $u=j$ the two outputs are computed
from $\gamma_{j-1}-z/10$ and $\gamma_j-z$, respectively, with
$z=K\cos(2\pi v)$ and indices taken modulo $q$. On
$-6<z<6$ the second output jumps at least twice and the first
at most once, since their successive jump spacings are 5 and 50.
Thus on some open arc of $v$ they differ strictly away from
thresholds. There is a rectangle crossing the vertical cut
in which the two half-rectangles carry different constant labels.
There is also a smooth cut inside some strip $j<u<j+1$.
Choose $5r$ with $0<|\gamma_j-5r|\le5$ and take $u$ close enough
to $j$ so that $0<10^{u-j}|\gamma_j-5r|<K$. On a small
rectangle the corresponding level curve
$$
        \cos(2\pi v)=10^{u-j}(\gamma_j-5r)/K
$$
is the only cut and is the graph of a real analytic function of $u$.

Choose a small test rectangle $I\times J$ in initial-coordinate
space. Make $J$ short and then $I$ sufficiently shorter so that
there are two disjoint open sets of translations with these properties.

1. For the first set the translated rectangle crosses the vertical
   cut in its middle half, with the two constant labels on its sides.
2. For the second set the translated rectangle crosses the smooth
   cut, with its graph inside the middle half of $J$ for every $u\in I$
   in initial coordinates. Each upward crossing changes the bit in
   the same direction.

Such open sets exist by translating the rectangle center to the
respective cut points and allowing sufficiently small perturbations.
By equidistribution $\gg k$ times $0\le t<k$ belong to each set.
The vertical cuts in initial coordinates are distinct since $\omega$
is irrational. Their strips give different words by looking just at
the first set of times. In each strip choose an initial $u$ for
which all the second-set crossings are distinct. Indeed two graphs
cannot coincide on an interval. Their equations would take the form
$\cos(2\pi(v+t\tau))=c_t10^u$ with fixed nonzero $c_t$ on the
graph, forcing two translated cosines to be proportional on an
interval of $v$. This requires $(t-t')\tau\in\tfrac12\mathbb Z$.
Thus the finitely many equalities can be avoided by analyticity,
as can the remaining vertical cuts. Varying $v$ through $J$
now gives $\gg k$ distinct words in that strip, avoiding all
other threshold points. This proves the claimed quadratic lower
bound. Since $B$ is a projection of every $D^{(d)}$, the case
$q=1$ completes the superlinearity proof.

## A sharper upper bound for rare words

For the more general observation
$D_n=\lfloor M\{10^{m_n+s}y_n\}\rfloor$, with fixed $M,s$,
and any $\epsilon>0$,
$$
 p_D^*(k)\ll_{\epsilon,M,s} k^2
             p_\pi^*(\lceil(\omega+\epsilon)k\rceil).         \tag{3}
$$
Use the [five-ambiguity exclusion](20261229-cutoff-words.md#uniform-control-at-digit-boundaries).
For an actual start $n$, put $\Delta_j=m_{n+j}-m_n$,
$x=\{10^{m_n+s}\pi\}$ and $\lambda=\alpha/\Lambda$.
The main terms before quantization are
$$
  10^{\Delta_j}\big(x-\Re(Z_n\lambda^j)\big)
                   \bmod1,\qquad |Z_n|=K10^{s-\{n\omega\}},
$$
with error $O_s(1/n)$ and $10^{\Delta_j}|\lambda|^j\le10$.
For a recurrent word take $n$ so late that the first
$\lceil(\omega+\epsilon)k\rceil$ digits of $x$ recur and
$1/n\le10^{-\epsilon k}$. Replace $x$ by that truncation.
The total error is $O_s(10^{-\epsilon k})$. At most
$O_{\epsilon,M,s}(1)$ sites can be within a sufficiently large
constant times this error of a threshold. Indeed the same is true
for the untruncated main terms by applying the cited exclusion
with $N=\lfloor10^{\epsilon k}\rfloor$ in a bounded number of
subblocks, restarting the exact main terms at each subblock.

For a fixed truncation keep only the two real parameters of $Z_n$.
For each $j$ the two possible values of $\Delta_j$ are selected by
a circular cut in $|Z_n|$ since $\{n\omega\}$ determines the choice.
For both choices draw the lines at the thresholds and both edges
of the error strips. There are $O_{s,M}(1)$ such lines per choice
within the bounded parameter annulus because the variable part has
bounded range. The arrangement of $O(k)$ circles and lines has
$O(k^2)$ faces in total, including edges and vertices. Indeed each
new distinct curve meets each earlier one at most twice. On every
face containing an actual sample only the bounded number of
ambiguous sites can vary. This proves (3). In the three cases of
[fixed rectangles](20261229-fixed-rectangles.md), recurrent word
counts on $\pi$ are $O(k)$ and there are arbitrarily long periodic
blocks. The two claimed bounds for $A,B$ follow.

## The entropy lower bound including width six

For any stream over a finite alphabet, the entropy from recurrent
word counts equals that from all words. For fixed $l$ all sufficiently
late length-$l$ words recur, so split every long word beyond this
cutoff into length-$l$ pieces and a remainder. Taking $l\to\infty$
gives the equality by submultiplicativity. Thus (3) and then
$\epsilon\downarrow0$ give $h_D\le\omega h_\pi$.

For the converse take $D=D^{(d)}$, $d\ge6$, $M=10^d$ and $s=-d$.
Fix a block length $r$. For fixed increments, a fixed list of $r$
symbols and fixed phase corrections, the allowed true starting
point $x$ satisfies
$$
                 10^{\Delta_j} x\in C_j\bmod1,\qquad 0\le j<r ,
$$
where $C_j$ are closed arcs of length $1/M$ obtained by translating
the symbol cells. The resulting set is covered by $O(r^2)$ arcs of
length at most $10^{-\Delta_{r-1}}/M$. To see this, on $C_j$ the
next expansion has factor at most $10^6\le M$. It is injective
apart from a possible identification of the two endpoints.
Working backwards, a specified point at time $j$ therefore has
at most $j+1$ admissible initial points, since at each step a
finite set gains at most one preimage beyond its size. When the
$j$th constraint is imposed, its two endpoints cut the previous
admissible set at at most $2(j+1)$ points, including possible
isolated points. Thus there are $O(r^2)$ components. The final
constraint gives the stated length.

For this fixed $r$ the same conclusion with three times the width
holds if all arcs are enlarged by a sufficiently small common
$\delta_r>0$, uniformly over the translations and increment lists.
Otherwise take a converging subsequence of bad configurations with
enlargements tending to zero. Every limit of admitted points belongs
to the limiting exact set, so enlarging its finite cover to three
times its width covers all admitted points eventually, a contradiction.

For a recurrent word of length $k$ fix its increment pattern through
time $k$, costing at most $k+1$ choices, and put $Z_n$ in a complex
bin of diameter below $\delta_r/30$, costing $O_r(1)$ choices for
the whole word. Take $n$ arbitrarily large. Formula (1) shows that
the phase errors throughout the word are below $\delta_r$ when
using the bin representative. In each consecutive group of $r$
observations the allowed true starting points therefore have the
preceding cover, using the increments relative to that group.
Each covering arc meets only $O(1)$ decimal cylinders of depth
equal to the shift through the end of the group, since the last
additional expansion is at most $M$. Consequently there are
$O(r^2)$ choices for each such segment of true digits. The
remainder costs $O_r(1)$ choices.

Every recurrent $\pi$ word of length $\lfloor\omega k\rfloor-6$
occurs within such a concatenation, since its start is within
five positions after some $m_n-d$ and $\Delta_k\ge\lfloor\omega k\rfloor$.
Choose the occurrence so late that the observation word recurs too.
Thus
$$
 p_\pi^*(\lfloor\omega k\rfloor-6)\le
 C_r(k+1)p_D^*(k)(C r^2)^{\lfloor k/r\rfloor}
$$
with $C$ independent of $r$. Take logarithms, divide by $k$, let
$k\to\infty$ and then $r\to\infty$. This proves the reverse
inequality. Full decimal word entropy is equivalent to occurrence
of every word by submultiplicativity.
