# Shrinking rotation targets cost quadratically many markers

**Label** — proof sketch. Suppose the digits of $\pi$ in a fixed
integer base have just three recurrent pairs. Use the usual
relabeling so that the marker digit 1 is isolated. Fix
$0<\theta<1$, put $H=\log N$ and $G=H^{3/2}/\log H$, and count
markers in $[N^\theta,N)$ by $M$.

On each complete dyadic band in this range predict markers by
$$
       u+n\alpha\bmod 1\ \in [-a w(n), (1-a)w(n))\bmod 1,
       \qquad 0\le a\le1,\quad 0\le w\le1 .                     \tag{1}
$$
The width is nonincreasing and convex. The slope, phase, asymmetry
and entire width function may be chosen anew on every band.
In particular the test includes $\|n\alpha\|$ against a shrinking
threshold, with a consistent endpoint convention. Let $E$ count
wrong predictions on the complete bands. Then
$$
               E+\sqrt{H(1+M)}\gg_\theta G .                     \tag{2}
$$
In fact on $\gg_\theta H$ bands, independently of the predictors,
either the errors number $\gg_\theta \sqrt H/\log H$ or the
markers number $\gg_\theta H/(\log H)^2$.

Thus a shrinking-target explanation, even up to $o(G)$ errors,
forces $M\gg_\theta H^2/(\log H)^2$. This improves the generic
$\gg_\theta G$ marker bound. In particular it excludes such models
in the full range $M=o(H^2/(\log H)^2)$, even for slopes with
unbounded partial quotients and without any assumption equating
target width and visit frequency. The
[sparse cofactor control](20261228-cofactor-controls.md) shows that
the arithmetic input alone permits $M=O(G)$.

There is a separate restriction on the width itself. No fixed
model with
$$
              w(t)=o\!\left(\frac{\log t}{t(\log\log t)^2}\right)
$$
can give the marker positions up to $o(G)$ errors, **regardless**
of how many visits its slope produces. This rules out, for
example, the threshold $(\log n)^{3/4}/n$ for every slope.

## Converting actual hit counts into fixed arcs

On $[P,2P)$ let $m$ be the number of predictions equal to one.
We claim that the predictions in the **second half** are a
concatenation of $O(\sqrt{1+m})$ ordinary single-arc rotation
words. The assertion is uniform even at rational slopes.

For large $P$ choose a reduced $p/q$ by Dirichlet, with
$$
    1\le q\le P/(10\sqrt{1+m}),\qquad
    \delta=|q\alpha-p|\ll\sqrt{1+m}/P .
$$
Write $w_*=w(3P/2)$. In each complete $q$-block in the first
half the phases differ from a translated regular grid by at most
$\delta$, after absorbing the starting phase. The smaller target
of width $w_*$ is contained in every target there. Counting the
grid points in its interior trimmed by $\delta$ at both ends gives
at least $q w_*-O(1+q\delta)$ hits per block. There are
$\gg P/q$ blocks. Hence
$$
                    q w_*\ll 1+q m/P\ll\sqrt{1+m}.
$$

In the second half use $np/q$ instead of $n\alpha$ and translate
both target endpoints by $-u-n(\alpha-p/q)$. Each lifted endpoint
ranges over length at most $w_*+P\delta/q$. Thus each can encounter
only $O(1+q w_*+P\delta)=O(\sqrt{1+m})$ grid levels in
$q^{-1}\mathbb Z$. Each is convex or concave, so its strict
and weak comparisons to any one level change only boundedly
often. This includes tangencies and constant segments. Split
where any comparison changes. On each resulting piece the set of
accepted grid residues is a fixed circular interval, hence gives
an ordinary rotation code of slope $p/q$. This proves the claim.
Independently one can use $\lceil P w_*\rceil$ in place of
$m$ in the choice of approximant and skip the first-half grid
count. This gives $O(\sqrt{1+P w_*})$ pieces, proving the
separate width restriction by the same argument below.

By the [rotation deletion proof](20261229-rotation-deletions.md#the-arithmetic-that-excludes-these-words)
with one digit per output, on $\gg_\theta H$ bands their second
halves each contain $\gg_\theta h$ disjoint intervals which cannot
be any ordinary rotation word, with $h=\sqrt H/\log H$. Indeed
each interval needs only a sufficiently large constant times $P/h$
positions and one can pack them entirely in that half. This is
where the short-window arithmetic for $\pi$ enters. The intervals
each require an error or a split. Thus if $e$ is the band error
count and $m_0$ its actual marker count, then
$$
        h\ll_\theta e+\sqrt{1+m}\le e+\sqrt{1+m_0+e}.
$$
This gives the band alternative and (2) by summation and
Cauchy–Schwarz, using $H=o(G)$.

The count in (2) also holds for convex widths without monotonicity.
Use the middle half of each band and take the maximum there as
$w_*$. By convexity it is attained at one endpoint, and the
adjacent outer quarter has width at least $w_*$ throughout.
That quarter supplies the same lower count on the grid. Both
endpoints range over the same bounded lengths on the middle half,
and the proof there is unchanged.

## A sparse comparison under weaker arithmetic

For any fixed $C\ge1$ there is an irrational three-pair decimal
with $\Theta_\theta(G)$ markers and just $o(G)$ deletions from
**one** fixed model (1) on the tail. It satisfies both the
[full repeated-coefficient estimate (3)](20261227-shifted-blocks.md#a-three-pair-control-for-the-full-repeated-coefficient-estimate)
for all finite prime sets and the following decimal tests, which
include the [unmarked-band inequalities](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier)
in that base for sufficiently large fixed $C$. For all sufficiently large $P=2^j$ and all
$P\le i<2P$,
$$
  \frac P{C h_j}\le U\le\frac P8,\quad h_j=\sqrt j/\log j
  \quad\Longrightarrow\quad
  \|c10^i\xi\|>10^{-6U}\qquad(1\le c\le10^{U/20},\ c\in\mathbb Z).
                                                                    \tag{3}
$$
The varying-cofactor input used for (2) is stronger in decimal.
The comparison asserts no other bases in (3).

Use $\alpha=(3-\sqrt5)/2$, $a=u=0$ and, eventually,
$$
         w(t)=K\frac{\sqrt{\log_2 t}}{t\log(\log_2 t)}
$$
for $K$ sufficiently large in terms of $C$. This is decreasing
and convex by differentiation. Take integer part 3, initial
fractional zeros and then the indicators in (1). From the
[Fibonacci estimates](20261229-rotation-deletions.md#a-comparison-using-sparse-deletions)
every $l$ consecutive phases have spacing at least $1/(3l)$ and
maximum gap at most $3/l$ for large $l$. Indeed the largest
Fibonacci denominator $Q\le l$ exceeds $l/2$ and the first $Q$
phases lie on a translated regular grid with perturbations of
one sign spanning at most $1/(2Q)$. Thus each late band has
$\asymp_K h_j$ markers. Markers are eventually isolated since the
targets shrink. Their consecutive gaps tend to infinity.

Tile that band equally with the least power of two at least
$j^{3/8}$ tiles, of length $V$. At each tile midpoint $t$
put $R=\lfloor V/100\rfloor$. Delete just one marker in
$[t,t+R)$, with $\gg_K j^{1/8}/\log j$ candidates by the gap
bound. This costs $O(H^{11/8})=o(G)$ deletions through $N$.

In each tile after each previous history use all integers
$W=4\lceil(1.05)^s\rceil$ with $s\ge1$ integral and
$4R\le W\le4t$. For $e=t-W/4$ discard a candidate if any
binary completion could have
$$
       |\xi-p/(c10^e)|\le 10^{-e-9W/8},\qquad
                    p,c\in\mathbb Z,\quad 1\le c\le10^{W/20}.
$$
As in the rotation deletion proof one test costs at most one
candidate. Distinct centers have spacing at least $10^{-t+0.15W}$
in a prefix cell of length $10^{-t}$, while completions from two
candidates are separated by at least $(8/9)10^{-t-R}$. There
are $O(\log j)$ tests since $t/R=O(j^{3/8})$. Keep two candidates
equiprobably. The same [height range argument](20261227-distinct-differences.md#separation-on-a-whole-height-range)
gives the repeated-coefficient estimate almost surely. The maximal
tile length through $2^{k+O_r(1)}$ is $O_r(2^k/k^{3/8})$, each
tile identifies one binary choice and the resulting failure bounds
$O_{S,r,\eta}(\exp(-c_{r,\eta} k^{3/8}))$ are summable.

## Verifying (3)

Suppose (3) fails. Choose $W$ from the geometric list with
$U\le W\le1.1U$. In $J=[i+W/4,i+4W)$ no midpoint $t$ can
have $4R\le W$. Indeed $0\le e-i\le 15W/4$, so
$\|c10^e\xi\|\le10^{-6U+15W/4}<10^{-9W/8}$, impossible.
If there is a midpoint, its tile covers $J$ since $V>25W$.
Otherwise at most two consecutive tiles meet $J$. Consequently
there is at most one deletion in $J$ and
$U\ll P/j^{3/8}$ by the tile lengths through $3P$.

Freeze the target width on $J$ at its left end. The drift is
$O_K(h_j U/P^2)=o(1/U)$ by the last bound. Phase spacing gives
at most one discrepancy from this freezing. After accounting for
the possible deletion, there is an unchanged interval of length
at least $1.24U$. On it we have a fixed rotation with arc width
$w_0\ge 100/U$ by the choice of $K$, and $w_0<1/2$.

Take $l=\lceil0.051U\rceil$. Among the first $2l+1$ starts
two, $s,s+r$ with $1\le r\le 2l$, have equal $l$-words since
there are at most $2l$ translated cuts. Hence
$\|(10^r-1)10^s\xi\|\le10^{-l}$. Yet $10^i\xi$ is within
$10^{-6U}/c$ of a rational $p/c$. Multiplying by
$(10^r-1)10^{s-i}$ gives error at most $10^{-1.6U+r}/c$.
The multiplied rational must be integral since
$10^{-l}+10^{-1.6U+r}/c<1/c$. Thus the two binary tails at
$s,s+r$ agree for $D=\lfloor1.10U\rfloor$ digits, by the
first-discrepancy bound $(8/9)10^{-D}$ and the fact their
ordinary distance is at most $1/9$. All comparisons lie in the
unchanged interval since $2l+D<1.24U$ eventually. But the
disagreement set contains an arc of length
$\min(w_0,\|r\alpha\|)\ge\min(100/U,1/(3r))>3/D$. The first
$D$ phases meet it by the gap bound, a contradiction.
