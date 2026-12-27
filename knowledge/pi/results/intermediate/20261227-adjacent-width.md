# One adjacent width with a sharp threshold for four recurrent pairs

**Label** — `proof sketch`. Write $x_i=\{10^i x\}$ for an
irrational $x$, $g_i=x_{i+1}-x_i$ as a real number, and
$$
 I_h=[.09h,h/11],\quad
 S_h=(-\infty,9/110]\cup I_h\quad (1\le h\le9).
$$
Measure ordinary distance. With $P_\pm(x)=
\min_h\limsup_i\operatorname{dist}(\pm g_i,S_h)$, each score
is either zero or at least
$$
                        \delta=9/11000 .
$$
Exactly three decimal pairs recur if and only if one score is zero.
Thus four recurrent pairs are equivalent to both scores reaching
$\delta$. This uses single adjacent widths without a third tail.
The controls below attain the jump.
Here four recurrent pairs means at least four distinct ordered
pairs of consecutive digits occurring infinitely often. The counts
use the usual decimal expansion, indexed from zero.

There is an unconditional stronger assertion in one unspecified
direction, using the **same width for all nine tests**. For every
irrational input,
$$
 \min_h\operatorname{dist}(|g_i|,S_h)>1/1210                 \tag{1}
$$
infinitely often. For actual $\pi$, conditional on [Darling's one-term bound](20261227-shifted-blocks.md#separation),
for any fixed $\epsilon,\eta>0$ every sufficiently late window
$[N,(1+\eta)N)$ has such a width with the right side increased
by $10^{-\epsilon N}$. The largest gap between such witnesses there,
including the end gaps, is $o(N)$. Under the packed-band input to
[the common multiplier argument](20261227-common-multiplier.md), there are
$\gg_\beta(\log N)^{3/2}/\log\log N$ witnesses of a common sign
in $[N^\beta,N)$ for each fixed $0<\beta<1$. The sign is unspecified,
and the two-orientation statement for $\pi$ stays open.

For at least four recurrent pairs, **three starts in total** suffice
arbitrarily late to witness every signed test strictly above
$\delta$, even at equality of a limiting score. The converse proof
below guarantees infinitely many strict escapes per test. Use (1) and retain
one sign recurring infinitely often. For the other sign, one
escape from a single $S_h$ must be above $9/110+\delta$.
It can fail to escape at most one other $S_j$ because the expanded
positive intervals are disjoint. Pick a later witness for that
remaining test if necessary. The chosen starts can have arbitrarily
large mutual separation. Two starts do not suffice in general.
Use isolated markers 1 and 2 alternately with gaps tending to
infinity. The positive widths approach $.09$ or $.18$ or are at
most $.02$ eventually, so no single one escapes all nine.
Negative widths automatically fail to escape the upward sets.

## Why the scores have a jump

Recall the exact recurrence
$$
             10g_i-g_{i+1}=d_{i+1}-d_i                    \tag{2}
$$
for the decimal digits. The sign of $g_i$ is that of the next digit
change at or after $i$. Indeed equal consecutive digits give
$g_{i+1}=10g_i$ and a digit change has its sign by (2).

If exactly three pairs recur the digits are eventually $a,a+h$
with one isolated, by the strongly connected recurrent graph.
Reflect to make the upper one isolated. Subtract $a/9$ and divide
by $h$ on the digit tail. Every digit rise now has terminal tail
in $[.1,10/99]$ and width in $[.09,1/11]$. Earlier positive
steps through equal digits divide this width by powers of ten.
Thus $g_i\in S_h$ eventually in the original scale.

Conversely suppose for one fixed $h$ every late $g_i$ is within
$\delta$ of $S_h$. At a digit rise from $a$ by $d>0$, set $g=g_i$.
If $g\le9/110+\delta<.09$, the identity
$$
              x_{i+2}=a/9+(100/9)g-d                      \tag{3}
$$
gives $x_{i+2}<a/9$. The next digit rise must therefore start
strictly below $a$. Indeed a tail below $a/9$ either starts below
$a$ or exits a run of $a$'s downwards.

Otherwise $.09h-\delta\le g\le h/11+\delta$.
By (2), $d$ is $h$ or $h-1$. The second possibility would give
$$
              1-.1h-10\delta\le g_{i+1}\le1-h/11+10\delta.
$$
This whole interval lies above $9/110+\delta$, and above
$h/11+\delta$ if $h\le5$, below $.09h-\delta$ if $h\ge6$.
Thus $d=h$. Since $h/11+\delta\le.09h+.009$, (3) implies
$x_{i+2}<a/9+.1$, strictly by irrationality. This tail either
starts in a digit at most $a$, or starts with $a+1$ and has
$x_{i+3}<a/9$. In the latter case the next digit rise again starts
below $a$. Hence the starting digits at successive rises never increase.
They stabilize, as there are infinitely many rises. From then on
the rise always jumps by $h$, returns immediately to $a$ and
waits there for the next rise. This proves the claimed equivalence
and jump after reflection.

For sharpness let $x$ concatenate $0^r91$ for $r=1,2,\ldots$.
It has four recurrent pairs. At a digit rise $g_i\to.819$ from
above, so the distance to $I_9$ tends to $\delta$. Other positive
steps have limiting upper bound $.0819$, within $\delta$ of
$9/110$. This gives $P_+=\delta$.

## A single simultaneous escape

Put $e=1/1210$, $s=9/110+e$.
Suppose (1) fails on a string of indices. Call a magnitude small
if at most $s$, and large otherwise. Each large magnitude lies
in $[.09h-e,h/11+e]$ for some $h$. Work modulo one and label
each large $g_i$ by the residue
$r_i=\operatorname{sgn}(g_i)h\bmod11$ in $\{1,\ldots,10\}$.
Then
$$
 g_i\equiv r_i/11+u_i\pmod1,\qquad
             -r_i/1100-e\le u_i\le (11-r_i)/1100+e .
$$
For positive $g_i$ the upper bound can be replaced by $e$ and
$r_i\le9$. For negative $g_i$ the lower bound is $-e$ and
$r_i\ge2$.

In fact every large step is followed, while the string continues,
by a large step of complementary residue $11-r_i$, with
$u_{i+1}=10u_i$. To check this reflect so $g_i>0$, $r_i=h$.
Modulo one the next value is
$$
                 (11-h)/11+10u_i .
$$
It is in $[s,1-s]$, since its minimum is at least
$.1-10e>s$ and its maximum is $10/11+10e=1-s$.
Endpoint equalities are impossible by irrationality. For a smaller
residue $r\le10-h$ the separation from its highest possible value
is at least
$$
 1/11-10h/1100-11e-(1+h)/1100 .
$$
When $h\le8$ this bound is positive. For $h=9$ the only smaller
residue is 1, which has upper error $e$ and gives separation zero
at worst, again strict. A larger residue would require
$1/11\le11e+10/1100$, impossible. This proves the assertion.
Two consecutive small steps satisfy $g_{i+1}=10g_i$ by (2)
since $11s<1$.

Consequently any infinite string of failures gives a nonzero
error growing tenfold forever in the small or large regime,
impossible. In a finite string of length $m$ at least $m/2$
successive errors grow tenfold. At the first such index $i$
this gives $\|99\cdot10^i x\|\ll10^{-m/2}$.
For $x=\pi$ the [shifted-block estimate](20261227-shifted-blocks.md#separation) for one term
rules this out when $m$ is any fixed positive fraction
of $N$ and the indices are $O_\eta(N)$. At a successful index
the distance above the rational threshold is $>10^{-\epsilon N}$
for large $N$ by that same estimate after clearing fixed
denominators. This gives the stated uniform conclusion.

For the count take the common-multiplier packing at $X=N^{1-\beta}$.
On each packed interval of $24U$ starts the one-term estimate
$\|c10^i\pi\|>10^{-6U}$ holds for every fixed positive integer
$c$ once $N$ is large enough. A failure string covering that interval
would contradict it with $c=99$. The same estimate with fixed
denominators cleared gives margin $>10^{-7U}$ there. Select the
more frequent sign among the disjoint intervals.
