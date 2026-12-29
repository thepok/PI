# Sparse deletions and local decoding of one rotation

**Label** — proof sketch. Put $G(N)=(\log N)^{3/2}/\log\log N$.
Call a word a rotation code here if its letters are two arbitrary
digits according as $u+n\alpha$ on the circle lies inside or outside
one half-open arc. Allow equal digits, arbitrary real slope and phase,
and arbitrary arc length.

Fix any integer base $b\ge2$, integer $A\ge1$ and $0<\theta<1$.
Allow an arbitrary table which at each source position reads
$r\le N^\theta$ consecutive rotation letters and emits a string
of **one to $A$ digits**. The reading position advances by one.
The table, $r\ge1$ and all rotation parameters may depend on $N$
but stay fixed during a decoding.

In $[N^\theta,N)$ the digits of $\pi$ contain
$\gg_{\theta,A} G(N)$ disjoint intervals **none of which is a
factor of any such decoding**. In particular this rules out
every rotation code on each interval.
This uses the [short-window estimate](20261228-mask-bases.md#a-short-digit-window).
One needs $\gg_{\theta,A} G(N)$ edits plus restarts even
allowing a fresh slope, phase, arc and table at every restart.
An edit can insert, delete or change a single letter. Indeed away
from edits and joins each unbroken interval is a factor of a
decoding. Each edit or join can intersect
or split at most two of the disjoint intervals.

Thus if a three-pair tail has its isolated markers obtained by
thinning a rotation visit set, the **deleted** markers alone
must meet this lower bound. The same holds if a local rule
using up to $N^\theta$ rotation letters makes initial thinning
decisions and one counts only the additional changes to the
predicted digits. Piecewise schemes are allowed after charging
the switches. This strengthens the
$\omega(\log N)$ error conclusion of
[rotation rigidity](20261228-rotation-rigidity.md#where-the-arithmetic-enters)
in the two-cut case. It does not exclude arbitrary sparse markers.
The stronger bound here uses the modified determinant estimate
in the linked short-window argument. Its order is sharp for this
decimal input alone by the
[cofactor control](20261228-cofactor-controls.md) with $O(G(N))$
ones, compared with a constant code.

The distinction between two approximation estimates matters here.
Below we construct an irrational three-pair decimal obtained from a
single fixed irrational rotation by deleting
$O(\log N(\log\log N)^2)=o(G(N))$ ones through $N$. It passes the
full repeated-coefficient estimate and, in decimal, even
$$
       \|c10^i\xi\|>10^{-6U}
       \quad(i\ge0,\ 1\le c\le10^{U/20},\ i,c\in\mathbb Z)             \tag{1}
$$
for every sufficiently large real $U$, uniformly in $i$.
This includes all large decimal tests of
[common multiplier](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier)
and applies also to powers of ten. No estimate for its other bases
is asserted in (1).

## A repetition inside any two-cut coding

Let $B\ge10$, $M=\lceil2000B\rceil$. For every slope there is a
reduced fraction $p/q$, $1\le q\le M$, with
$$
       \delta=|q\alpha-p|\le 5/M,\qquad q\delta\le 0.47 .
$$
Use the last continued fraction convergent through denominator $M$,
or one of the two just before it. The last has error $<1/M$ or
zero. Whenever $q_j\delta_j>0.47$, the bound
$\delta_j\le1/q_{j+1}$ gives $q_j>0.47q_{j+1}$, so going back at most
twice costs a factor at most $0.47^{-2}<5$ on the error. A first
convergent of denominator one reached in this way suffices.
Three consecutive failures are impossible. For adjacent failures
the determinant identity $q_j\delta_{j+1}+q_{j+1}\delta_j=1$
implies $r+1/r<1/0.47$ for $r=q_{j+1}/q_j$, hence $r<3/2$.
The next ratio is at least $1+1/r>3/2$.

Against a translation by $q$ the code differs only on two
arcs of length $\delta$. Each receives at most $L\delta+8$
visits in any $L$ steps. Indeed the centered indicator of such
an arc is the difference of two translated fractional-part
functions displaced by $\pm q\alpha$. The sum telescopes to
two sums of $q$ consecutive fractional parts. Each is within
four of $q/2$ by comparison to the translated $p/q$ grid,
since the displacements have one sign and magnitude $\le1/q$,
with at most two wraps. The zero-error case is immediate.

In a word of length $L=\lceil10^7 B\rceil$ put
$l=\lceil1.02q+3B\rceil$. There are at least $L-q-l$ possible
starts for $l$ matching comparisons at shift $q$, and mismatches
ruin at most $l(2L\delta+16)$ starts. Since $2l\delta<0.98$
and $q+17l<0.02L$, some start survives. In particular the
agreement extends past the shift by a fixed fraction and by
at least $3B$.

## The arithmetic that excludes these words

Use $\epsilon=0.02/A$ in the short-window estimate with
$h=\lfloor c_{\theta,A}\sqrt{\log N}/\log\log N\rfloor$.
Taking $c_{\theta,A}>0$ small, at least half the complete dyadic
bands $[P,2P)$ in $[N^{(1+\theta)/2},N)$ qualify. Use $B=P/h$,
so $N^\theta\le B$ for large $N$. Pack $\gg_A h$ disjoint
words of length $A(L+2)$ per qualifying band, where
$L=\lceil10^7 B\rceil$.

If one is a factor of a decoding, it contains $L$ consecutive
whole outputs. Apply the repetition argument to the corresponding
$L$ rotation letters. At the surviving source start the first
$l-r+1\ge1.02q+2B$ output strings match those $q$ sites later.
Let $d\le Aq$ be the length of the first $q$ of these strings.
The matching digit blocks therefore start at $i,i+d$ in the band
and have length $l'\ge d+0.02q+2B$. Thus
$$
                  \|(b^d-1)b^i\pi\|\le b^{-l'}.
$$
Take $n=\max(2d,\lceil i/h\rceil)\le i$ for large $N$. Then
$b^d-1\le b^{n/2}$ and $n/2+\epsilon n/4<l'$, a contradiction.
It is the coefficient range up to $b^{n/2}$ at almost the same precision exponent
which lets the argument use such short repetitions.

The decoding also includes any fixed finite partition into
half-open arcs whose cuts belong to at most **two orbits** of
the same irrational rotation. Take a source arc with one
endpoint from each orbit, or two distinct points from the
single orbit. A fixed finite range of translates of this arc
includes all desired cuts among its endpoints. Enlarge the range
until two phases with the same membership vector must have
distance less than the smaller length of the arc and its
complement. This is possible by density, as phases farther
apart are distinguished by a whole interval of translations
of uniformly positive length. For phases this close, each
translated arc has at most one endpoint between them. Equality
of memberships therefore puts them in the same partition cell,
using a consistent half-open convention. A phase shift makes
the finite range a forward block, as required.

## A comparison using sparse deletions

Take $\alpha=(3-\sqrt5)/2$, and the mechanical word
$w_n=\lfloor(n+1)\alpha\rfloor-\lfloor n\alpha\rfloor$.
It has isolated ones and at most $l+1$ length-$l$ factors, since
the initial phase is cut only at $-j\alpha$ for $0\le j\le l$.
Two translates at distance $r\ge1$ cannot agree for $10r$
consecutive comparisons. Indeed the disagreement set contains
an arc of length $\min(\alpha,\|r\alpha\|)\ge1/(3r)$.
The last bound follows by taking the norm of $r\alpha-p$ for
nearest $p$, its conjugate having modulus $\le\sqrt5 r+1/2$.
Every $10r$ consecutive phases meet that arc. Take the first
Fibonacci number $Q=F_k>5r$, so $Q\le10r$ and
$|Q\alpha-F_{k-2}|=\varphi^{-k}<1/(2Q)$ by the Fibonacci
formula with $\varphi=(1+\sqrt5)/2$, $F_1=F_2=1$.
The $Q$ phases are shifted from a regular grid by errors of one
sign spanning at most $1/(2Q)$, giving gaps $\le 3/(2Q)$.

Give $\xi$ integer part 3 and start with fractional digits $w_n$
indexed from zero. On each sufficiently late band $[P,2P)$,
$P=2^j$, tile it equally with the least power of two at least
$(\log j)^2$ tiles. In each tile of length $V$ let $t$ be its
midpoint, $R=\lfloor V^{3/4}\rfloor$. Change just one original
one to zero in $[t,t+R)$. There are $\gg R$ candidates by
telescoping the floors. This gives the claimed deletion count
and retains exactly the three recurrent pairs $00,01,10$.

For each history at this tile, test every dyadic integer
$4R\le W\le4t$, putting $e=t-W/4$. Discard any candidate
admitting a binary completion with
$$
          |\xi-p/(c10^e)|\le 10^{-e-9W/8},
          \qquad 1\le c\le10^{W/20},\quad p,c\in\mathbb Z .
$$
All candidates agree through the first $t$ digits. Distinct
centers have spacing $\ge10^{-e-W/10}=10^{-t+0.15W}$.
Different candidates have completions at least
$(8/9)10^{-t-R}$ apart. Thus each test loses at most one
candidate. Keep two after the $O(\log t)$ tests.

Give the children equal conditional probabilities. Almost surely
the [full repeated-coefficient estimate (3)](20261227-shifted-blocks.md#a-three-pair-control-for-the-full-repeated-coefficient-estimate)
holds simultaneously for all finite prime sets. Indeed use the
[whole height range proof](20261227-distinct-differences.md#separation-on-a-whole-height-range)
unchanged except for its maximal tile length. Each complete tile
still identifies one binary choice and a partial tile identifies
at most one more bit. Up to the truncation $2^{k+O_r(1)}$ the
maximum length is $O_r(2^k/(\log k)^2)$, giving a summable
failure probability $O_{S,r,\eta}(\exp(-c_{r,\eta}(\log k)^2))$.

## Why the weaker precision test always passes

Suppose (1) fails, and choose dyadic $U\le W<2U$. In
$J=[i+W/4,i+2W)$ there can be no midpoint $t$ with $4R\le W$.
Indeed $i\le e\le i+7W/4$, so
$\|c10^e\xi\|\le10^{-6U+7W/4}\le10^{-5W/4}$, contrary to its
test. Thus $J$ contains at most one deletion. If it contains a
midpoint with $4R>W$, that tile covers all of $J$ since
$V/R\to\infty$ uniformly there. If there is no midpoint, only
the immediately preceding midpoint can contribute a deletion.
Consequently $J$ has an unchanged interval of length at least
$0.8U$ for large $U$.

Put $l=\lceil U/18\rceil$. Among the first $l+2$ starts in
this unchanged interval, two, $s,s+r$ with $1\le r\le l+1$,
have identical $l$-words by the factor count. Thus
$\|(10^r-1)10^s\xi\|\le10^{-l}$. But $10^i\xi$ is within
$10^{-6U}/c$ of some $p/c$. After multiplication by
$(10^r-1)10^{s-i}$ the error is at most $10^{-2U+r}/c$.
The corresponding rational must be integral since
$10^{-l}+10^{-2U+r}/c<1/c$. It follows that
$$
              \|(10^r-1)10^s\xi\|\le10^{-2U+r}/c .
$$
Both fractional tails have digits zero or one, so this is their
ordinary distance and forces agreement for $10r$ comparisons.
A discrepancy there would cost at least $(8/9)10^{-10r}$.
All compared digits lie in the unchanged interval since
$12(l+1)<0.8U$, contradicting the Fibonacci spacing bound.
This proves (1) and separates the two decimal inputs.


In fact the thinned word fails the decimal short-window bound
on at least $\exp(c\sqrt h)$ dyadic bands at parameter $h$, for
some fixed $c>0$ and $\epsilon=0.02$. Take band indices
$h\le j\le\exp(2c\sqrt h)$. Each band has $O((\log j)^2)$
deletions, fewer than the $\gg h$ disjoint test words in the
repetition proof for $A=r=1$ and small enough $c$. Here use
$B=2^j/h$, so rounding is harmless throughout this range.
An untouched word supplies the forbidden repetition. This exceeds
the permitted $O(h^2\log^2 h)$ exceptional bands. Thus the
lower bound on deletions genuinely uses information beyond
the weaker tests passed by this control.
