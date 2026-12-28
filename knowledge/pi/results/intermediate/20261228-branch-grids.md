# Common branching words with high rank on almost all grids

**Label** — `proof sketch`. Fix integer base $b\ge2$, memory
$k\ge1$, positive integer $D$, $\rho>0$ and $0<\epsilon<1$. Put
$s=b^k$, $N(T)=\log T$. Use the [local encoding conventions](20261228-local-encoding.md)
for the fractional digits of $\pi$, but let $f$ be **any** real
function on the $s$ contexts of length $k$, including the current digit.
No injectivity is assumed. Fix integers $h,r\ge k-1$ and put
$l=h+1+r$. Look at length-$l$ words indexed by $-h,\ldots,r$.
Call a pair $v,w$ branching if they agree at negative indices and
differ at zero. Say that a code detects them if for at least one
$j=0,\ldots,r$ its values on the length-$k$ contexts ending at $j$
in $v,w$ differ.

There are $c=c(b,k,D,h,r)>0$ and $\kappa>0$ such that at every large
$T$ there is a branching pair $v,w$ of words **both occurring in the
window** for which the following holds simultaneously for
all detecting codes. Use $H=\lfloor T^c\rfloor$,
$E=\lfloor\kappa N(T)\rfloor$, and complete blocks in $[T,T^{1+\rho})$.

* At every length $m\le H$ and every phase the affine dimension of
  the coded blocks after any $E$ deletions is positive.
* Call a length bad if this dimension can be at most $D$, allowing
  any such code, phase and deletions. For each prime power $q=p^j$
  dividing any bad length, let $d_q$ be the minimum possible
  dimension over all such choices at any multiple of $q$ through
  $H$. Then
  $$
                  \sum_q\frac{\log p}{d_q}\le(1+\epsilon)\log T.
  $$
  In particular the lcm of **all** bad lengths is at most
  $T^{(1+\epsilon)D}$ and there are only $T^{o(1)}$ bad lengths.

The published irrationality measure suffices. Under
[Anderson's estimate](20261227-common-multiplier.md#external-input-and-scope)
the same holds with $N(T)=(\log T)^{3/2}/\log\log T$.

In particular, one can take **$k+1$ affinely independent length-$k$
words**, each of whose binary occurrence indicators has dimension
above $D$ outside this same exceptional set of lengths, in every
phase and after any $E$ deletions. Indeed take the contexts ending
at $0,\ldots,k-1$ in the two words. At each end the contexts
differ, so both indicators detect the pair. The $k$ differences
of the context vectors have distinct first nonzero positions,
giving affine span $\mathbb R^k$. This counts occurrences by end
position. In particular at $k=2$ there are three noncollinear pairs.

At every $k$, both single-digit indicators of $v_0,w_0$ and all
digit partitions separating them work on the same good grids.
Edits to raw digits can also be allowed, charging $k$ units of
the deletion budget for each edit, since only that many blocks
can be affected in any phase. The chosen digits remain unspecified.

## A periodic sequence on grids of composite lengths

Write $K=s^D$. We use the following elementary fact about a periodic
scalar stream $y$ with $R$ nonzero Fourier coefficients over its
period. At each length $m$ in a nonempty family $\mathcal M\subset
[1,H]$, suppose that on some phase the list of $m$-blocks has
at most $K$ distinct values. Either $y$ has a period at most
$HK^K$, or
$$
     \log\operatorname{lcm}(\mathcal M)\le
              2(K+1)\log R+O_K(1).                         \tag{1}
$$

Indeed translate to the chosen phase and write the sequence as a sum
of $c_\lambda\lambda^t$ over the $R$ distinct roots of unity in
its support. Group these roots into fibres $F$ of $\lambda\mapsto
\lambda^m$. For each fibre the vector
$$
        \sum_{\lambda\in F}c_\lambda(1,\lambda,\ldots,\lambda^{m-1})
$$
belongs to the span of the aligned blocks by Fourier inversion in
the block index. That span has dimension at most $K$. Whenever a
collection of fibres has total size at most $m$, its vectors are
independent by the Vandermonde determinant.

If $m\ge R$ there are at most $K$ fibres. The block sequence obeys
a recurrence of order at most $K$ with characteristic roots the
distinct $\lambda^m$. There are at most $K^K$ states of $K$ blocks,
so periodicity gives the first conclusion, including the zero stream.

Otherwise $R>m$ for all $m\in\mathcal M$. At most $K$ fibres
have size at most $m/(K+1)$. For a uniform random support root
$Z$, the other fibres therefore have probability at least $1/(K+1)$.
For $q=p^j\mid m$ they give the conditional entropy bound
$$
        \mathsf H(Z\mid Z^q)\ge
          \frac{(\log q-\log(K+1))_+}{K+1}.
$$
Indeed $Z^q$ determines $Z^m$, and within each large fibre the
uniform root has entropy at least $\log(m/(K+1))$, of which
$Z^q$ reveals at most $\log(m/q)$. Take the highest power $q$
of each prime dividing the lcm, choosing any witnessing multiple.
The sum of these conditional entropies is at most $\log R$.
In the prime-power coordinates of the cyclic group of roots,
$Z^q$ determines all coordinates except possibly the $p$-coordinate.
Apply the chain rule, since conditioning on all other coordinates
can only decrease each term. Discarding $q<(K+1)^2$ at bounded
cost proves (1).

## Choosing the pair

Take $\eta=\epsilon/40$ and the $n\asymp N(T)$ disjoint intervals
from the [aligned rank proof](20261228-aligned-rank.md#no-short-recurrence-on-the-later-part-of-each-interval),
inside the window and below $T^{1+\eta}$, leaving a final
buffer of at least $H+r$ positions per interval. Choose $\kappa$ so small
that $E\le\eta n/b^{2l}$. Let $J$ count all partitions of the $s$ contexts,
put $\tau=1/(4J)$ and set
$$
B=H^a,\qquad B_*=(sB+1)^s,\qquad C=(B_*+1)^{bl+s},\qquad
X=\lfloor T^{\tau/(1000K)}\rfloor,
 \qquad U=(C+4)H+l.
$$
Here $a$ is a sufficiently large integer depending on $s,D$ for the scalar
filter trials below, and then $c$ is sufficiently small depending on
$s,D,a,h,r$. In particular $C\log(C+2)=o(T)$, so every second segment
excludes raw recurrences of order $\le C$ by the cited argument.
Recurrences always have nonzero end coefficients, with order zero
allowed for the zero stream.

**First case.** Every initial segment contains $U$ consecutive raw
digits obeying a recurrence of order $\le B_*$. Continue by that
recurrence. By the
[polynomial argument](20261228-local-encoding.md#encoding-and-decoding-a-long-recurrence)
the continuation takes values in the digit alphabet, and every
recoding of its contexts has a recurrence of order $\le C$.
Indeed the polynomial vanishing on the digit alphabet has degree
$b$ and a context lookup has interpolation degree at most $k(b-1)$.

Mark the first failure $t$ of the raw continuation after the stretch,
which occurs by the end of the second segment. Take the actual and
predicted words on $[t-h,t+r]$. Both occur in this interval of the
construction. Indeed the predicted word's indicator on the continued
stream is a polynomial in shifted digits of degree at most $l(b-1)$,
so satisfies a recurrence of order at most $C$ in both directions.
If absent on the original stretch it would vanish at $U-l+1>C$
consecutive starts, hence everywhere, impossible.

Keep $n'\ge n/b^{2l}$ intervals with the same pair of words.
Every detecting code has its first mismatch at $t+j$ with one
fixed $j\in[0,r]$ for that code, after agreement on at least
$(C+4)H$ positions. Use these shifted marks for the code in question.
Adding a common $j$ leaves coincidences modulo any size unchanged.

For each choice of length $m\le H$, phase, detecting code and
affine space of dimension $d$ containing all but $E$ blocks, discard
at most $E$ of these intervals containing an exceptional complete
block. In the rest both the actual and predicted blocks at the mark
lie in the space, by the
[first-failure argument](20261228-aligned-rank.md#first-failures-detect-pivot-coordinates)
using $C+1$ predecessors. This excludes $d=0$ and leaves at most
$d$ residues of the marks modulo $m$ by the leading coordinates
of the direction space. For each $q$ choose a minimizing multiple.
Counting coincidences of ordered pairs of distinct marks modulo
$q$ as in the [weighted sieve](20261228-rank-sum.md#proof-of-the-simultaneous-bound)
gives
$$
 (1-3\eta)\sum_q\frac{\log p}{d_q}
           \le (1+\eta)\log T,
$$
since $E/n'\le\eta$ and $D/n'\le\eta$ for large $T$.

**Second case.** Some initial segment has no such raw stretch.
For each partition $P$ of the contexts, identify its classes with
distinct integers and let $y^P$ be the resulting coded stream.
Use all codes with exactly this partition into equal-value classes.
For each $m\le H$ for which some such code fits an affine space
of dimension $\le D$ on one phase with at most $E$ exceptions,
choose one witness, preferring a dimension-zero fit if possible.
Call the partition strong if it has a dimension-zero fit or if
the log lcm of its witnessing lengths is at least $\tau\log T$.

Every witness gives at most $K$ aligned $y^P$-blocks outside its
exceptions. Indeed an affine space of dimension $\le D$ projects
injectively onto at most $D$ coordinates, and each has at most $s$
values. The original code and $y^P$ recover each other letterwise.

Inside $X$ consecutive positions of this initial segment pack
disjoint pieces of length $2U+40B+4H$ with a central part of length
$2U$, leaving $20B+2H$ places on either side. Discard pieces
meeting exceptional blocks of any selected witness. Only $O(JEH^2)$
pieces are lost, leaving $\gg X/U$ pieces for sufficiently small $c$.

**Common recurrence on one piece.** On some remaining central part
every strong $y^P$ obeys a recurrence of order at most $B$.
Otherwise one strong $P$ fails this on $\gg_s X/U$ pieces.
It cannot have a dimension-zero fit, since that gives period
$m\le H$ on each central part. For every prime power dividing
the lcm of its witnessing lengths, choose a witnessing multiple
$m_q$. Thus $\sum_q\log p\ge\tau\log T$.

Use the scalar [fixed-dimension rank reduction](20261228-rank-sum.md#fixed-dimension-up-to-a-power-of-t)
on these pieces for $y^P$. Here are the details of the inputs.
Each such piece supplies a word of length $10B+H$ starting on the
chosen phase of a largest $m_q$, with at least $H$ places of buffer
on both sides, whose core $[2B,8B)$ has no recurrence of order
$\le B$. Otherwise the cores at successive such starts overlap in
at least $5B$ digits. Their periodic or recurrent extensions agree
by the product recurrence and cover the central part.
The aligned block spans have dimension at most $K$ at all $m_q$.
The reduction uses only these hypotheses on the list of words.
Its terminal filter stage takes $O_K(1)$ restarts with degrees
at most $H^{O_K(1)}$, which determines a sufficient $a$.
The list loses at most a factor $H^{O_{K,a}(1)}$.
Choose $c$ small enough to leave $M\ge\sqrt X$ starts and
$H=o(\sqrt X)$. At every $q$ at least half the retained starts
occupy at most $4K$ classes modulo $m_q$, hence modulo $q$.
The ordered pair sieve gives
$$
      \sum_q\log p\le16K(\log X+o(1))<\tau\log T,
$$
a contradiction.

**Recovering the next digit.** On this common part, each strong
$y^P$ extends to a periodic stream. Indeed, extend by its recurrence
in both directions. The polynomial vanishing on the at most $s$
values propagates by the tensor power argument. Consecutive states
lie in a finite set and the transition is invertible. This extension
has $R\le B$ Fourier modes, since every support root must be a root
of the recurrence. For each witness of this partition, recode the
extension by the associated real code, interpolating on the class
labels with degree at most $s-1$. Every affine equation for this
witness on aligned blocks propagates on the entire phase by the
tensor power argument with transition raised to $m$, since it
holds for more than $(B+1)^s$ successive blocks. Thus the aligned
class blocks on the extension still take at most $K$ values.

A dimension-zero witness gives period $m\le H$ directly. Otherwise
(1) forces a period at most $HK^K$, on choosing $c$ so small that
$2(K+1)\log B+O_K(1)<\tau\log T$.

Suppose that every branching pair of length-$l$ words occurring
in this central part is detected by some strong class function.
Choose at most $s$ strong class functions spanning all of them.
These still detect every such pair. Their joint stream has period
at most $(HK^K)^s$ on the central part. At every center with the
required $h$ digits before and $r$ after, the preceding $h$ raw
digits and the phase of that stream determine the current digit.
Indeed two centers with the same data have identical coded outputs
through relative position $r$, so cannot give a branching pair.

This is a deterministic evolution with at most
$b^h(HK^K)^s\le B_*$ states for large $T$. After a transient of
at most $B_*$ steps the raw stream must have period at most $B_*$
through the remaining centers. Since $2U-h-r-B_*>U$, this contradicts
the choice of initial segment.

Thus some branching pair in the central part escapes all strong
partitions. Every code detecting it belongs to a
weak partition, so dimension zero is impossible and the log lcm
of all bad lengths is at most $J\tau\log T$. This bounds the
weighted sum as well, since $d_q\ge1$. In both cases the reciprocal
bound implies the stated lcm bound by multiplication by $D$.
The count follows by
[prime replacement](20261228-rank-sum.md#fixed-dimension-up-to-a-power-of-t).

## A common pair on whole bands of windows

For sufficiently small fixed $\delta>0$ depending on $\rho,\epsilon$,
one pair works simultaneously for every $T$ in
$[Y,Y^{1+\delta}]$ for all large $Y$. Even the **union** of bad
lengths over the band has lcm at most $Y^{(1+\epsilon)D}$.
Apply the result with $\epsilon/2$ on the common subwindow
$[Y^{1+\delta},Y^{1+\rho})$, taking
$(1+\delta)(1+\epsilon/2)<1+\epsilon$ and $\delta<\rho$.
The common test includes every needed length and allows at least
the required deletions after decreasing $\kappa$ once.
Any bad fit restricts to that subwindow. By pigeonholing, a fixed
pair works on arbitrarily late such bands.

## One pair of limiting sequences

For fixed $b,\rho$ there are two bi-infinite sequences $x,y$ in the
recurrent shift of the digits of $\pi$, agreeing at all negative
indices and differing at zero, with the following simultaneous
property. Along one sequence of windows $[T_j,T_j^{1+\rho})$ take
length bounds $H_j\to\infty$ and deletion budgets $E_j\to\infty$.
Outside one common set of $H_j^{o(1)}$ exceptional lengths through
$H_j$, the minimum affine dimension over phases and allowed deletions
tends to infinity for **each** fixed finite-memory code that
distinguishes $x$ and $y$ anywhere. In particular for every fixed
$k$ this applies to at least $k+1$ affinely independent word
indicators, chosen consistently from the same two sequences.

Take $k=h=r=D=j$ with $\epsilon=1/2$. Choose $T_j$ successively
so large that $H_j,E_j\ge j$ and the number of bad lengths is at
most $H_j^{1/j}$. Pass to a subsequence on which the centered
branching pairs stabilize on every finite interval. All finite
words in the limits recur because the sampled words occur at
arbitrarily late positions. Each fixed code distinguishing the limits
at some time is eventually among the tested ones by ignoring excess
memory. The exponent in the length bound may shrink. No assertion
is made that one fixed length ultimately avoids the exceptional sets.
