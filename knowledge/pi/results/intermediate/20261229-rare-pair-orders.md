# When a prescribed order of adjacent pairs is rare

**Label — proof sketch.** Use the three-pair notation of
[ordered pairs](20261229-ordered-pairs.md). Relabel the two
digits $0,1$ so that 1 is isolated, and write $A=00$, $B=01$,
$C=10$. Count triples of pair starts in increasing arithmetic
progression, with all digits inside the interval. The four orders
considered here are
$$
                        BCA,\quad CBA,\quad ABC,\quad ACB .
$$

* In **every** sufficiently late $[N,2N)$ of the actual digits of
  $\pi$ in any fixed base, either four distinct pairs occur, or the
  three labels have the above form. In the latter case, if at least
  $\delta N$ digits are markers, each of the four orders occurs at
  $\gg_\delta N$ **distinct steps**. This includes $\gg_\delta N$
  steps of size $\gg_\delta N$, even if the loop $A$ has vanishing
  frequency. The constant may also depend on the base.
* If just three pairs recur in $\pi$, count occurrences of each
  order through position $N$ in the eventual tail. A count
  $o(N^2)$ for **any one** order is equivalent to convergence of
  the empirical pair frequencies $(A,B,C)$ to $(1,0,0)$ or to
  $(0,1/2,1/2)$. In particular all four counts are then $o(N^2)$.
  At the other extreme, all four counts are $\gg N^2$ for all
  large $N$ if and only if all three pairs have positive lower
  frequency. In fact one such lower bound on an order suffices.

The second assertion holds for any word with this tail. Below is a
sharp inverse statement on individual finite windows that yields both
assertions. It also explains why the marker hypothesis in the first
assertion differs from requiring positive frequencies of *all* pairs.
The [dyadic comparison](20261229-forward-steps.md#why-the-direction-and-window-restrictions-matter)
with sparse clusters prevents the same proportional-step conclusion
from the arithmetic inputs alone. These results leave the fourth
recurrent pair open.

## A single transition in the pair indicators

For length $n$ binary words without adjacent ones write
$Q_i=\mathbf1_{\{B,C\}}(P_i)$ on their adjacent pairs $P_i$.
Along any sequence with $n\to\infty$ the following are equivalent.

1. The count of $BCA$ is $o(n^2)$.
2. The count of $CBA$ is $o(n^2)$.
3. Up to $o(n)$ entries, $Q$ is a string of zeros followed by a
   string of ones. Either part may be empty.

For $ABC,ACB$ the two strings occur in the opposite order, by
reversing the word. The assertion concerns the indicator. A long
stretch almost entirely on $B,C$ need not stay close to a single
alternating phase. A changed entry can affect only $O(n)$
progressions, giving the easy implications.

Suppose one of the first two counts is $o(n^2)$. Work with
$\sigma=1$ for $BCA$ and $\sigma=-1$ for $CBA$. Write $S$ for
the markers $z$ with $z+2\sigma$ unmarked, omitting a bounded
margin. Then $|S|=o(n)$. Indeed each progression $x,y,z$ in $S$
at step $d\ge3$ gives the desired order on pair starts
$$
             x-1,y,z+1\qquad\text{or}\qquad x,y-1,z-2
$$
respectively, by isolation. This mapping is injective.
If $|S|\ge\epsilon n$, [Roth's theorem](https://terrytao.wordpress.com/2010/04/08/254b-notes-2-roths-theorem/)
gives $\gg_\epsilon n^2$ such progressions. To see the count,
choose a fixed length $k$ for density $\epsilon/2$. For each
$3\le q\le\epsilon n/(4k)$ partition each class modulo $q$
into consecutive $k$-term blocks and a remainder. The remainders
cost at most $\epsilon n/4$ sites. At least $\epsilon n/(4k)$
blocks meet the density threshold. Each resulting progression
can be counted for at most $k$ choices of $q$ by its step.

The maximal runs of markers at spacing two therefore number $o(n)$,
by using their last or first markers according to $\sigma$.
Consequently $Q$ has $o(n)$ changes. Regard it as a function $f_n$
on $[0,1]$ constant on cells of width $1/n$, padding the last cell
with zero. We claim
$$
 \int_{0<x<y,\ 2y-x<1}
        f_n(x) f_n(y)\big(1-f_n(2y-x)\big)\,dx\,dy=o(1).        \tag{1}
$$
Indeed whenever the first two factors equal one we can move their
cell indices to marker positions $u,v$ by at most one. Away from
the diagonal and boundaries the tested starts are $u-1,v,2v-u+1$
or $u,v-1,2v-u-2$. The last is within a bounded number of cells
of $2y-x$. The cells near a change of $Q$ cost $o(1)$ in the
integral by the bounded density of $2y-x$. All other contributing
cell pairs give one of the counted witnesses with bounded
multiplicity. This proves (1).

## Why the limit cannot mix the two states

Pass to a subsequence with $f_n$ converging weakly to a density
$0\le f\le1$, for example by uniform convergence of the cumulative
integrals along a subsequence. Suppose $f$ has a Lebesgue point
of value $0<\rho<1$. By magnifying about this point we get binary
functions $g_j$ on $[0,6]$ converging weakly to the constant $\rho$
and still satisfying (1) with upper endpoint 6. Indeed take
intervals $[a,a+6r_j]$ at the point $a$ with $r_j\downarrow0$.
For each fixed $r_j$ choose $n_j$ so large that the uniform
cumulative error is $o(r_j)$ and the original integral $o(r_j^2)$,
then substitute $a+r_j x$.

Take $X=[0,1]$, $Y=[2,2+h]$ with $0<h<1/4$ fixed. Draw $y,z$
independently on $Y$ with law $\mu_j$ proportional to $g_j(y)\,dy$.
Equation (1) and the uniform convergence of the cumulative integrals
give
$$
       \mathbb E_y\int_X |g_j(t)-g_j(2y-t)|^2\,dt=o(1).        \tag{2}
$$
Indeed the one-sided loss on $g_j(t)=1$ is $o(1)$, while both
functions have integral $\rho+o(1)$ uniformly in $y$. Write $F_j$
for the period-one extension of the restriction to $X$. Since
$2z-(t+2(z-y))=2y-t$, applying (2) twice on the common part
of the two intervals shows
$$
  \mathbb E_{y,z}\int_X |F_j(t)-F_j(t+2(z-y))|^2\,dt
                       \le 2h+o(1).                            \tag{3}
$$
The uncovered part has length at most $2h$.

For all integers $|l|\ge1/h$ we have
$|\widehat\mu_j(2l)|\le 1-c_\rho$ for large $j$, independently
of $h$. Indeed the law has density at most $2/(\rho h)$.
The fraction of $Y$ carried into any arc of length $\rho/10$
by $y\mapsto 2ly\bmod1$ is at most $2\rho/10$, by counting
periods. Taking the arc centered at the mean direction bounds
the real projection away from one. Parseval makes the left
side of (3) equal to
$$
      2\sum_l|\widehat F_j(l)|^2(1-|\widehat\mu_j(2l)|^2).
$$
All fixed nonzero modes of $F_j$ tend to zero, while the
nonconstant energy tends to $\rho(1-\rho)$ by binarity.
Choosing $h$ sufficiently small in terms of $\rho$ contradicts
(3).

Thus $f=\mathbf1_E$ almost everywhere. Weak convergence is now
strong in $L^1$, by integrating against $\mathbf1_E$ or first
approximating $E$ by finite unions of intervals. Hence (1) holds
with zero right side for $\mathbf1_E$. Almost every $x<y$ in $E$
with $2y-x<1$ has $2y-x\in E$.

From every interior density point $a$ of $E$ a right interval
belongs to $E$ up to null sets. In fact for small $r$ the holes
in $[a-r,a]$ have measure below $r/20$. For $a<t<a+r/2$ take
$x\in[a-r,a-3r/5]$ and $y=(x+t)/2$. Excluding holes in $x,y$
costs at most $3r/20$, so almost every such $t$ belongs to $E$
by the change of variables. A full interval extending rightwards
from $a$ then doubles its length by the same reflection property,
until reaching 1. This proves $E$ is a final interval up to null
sets, allowing the empty set. As every subsequence admits this
further subsequence, the asserted $o(n)$ editing bound follows.

## Consequences for prefixes and steps

For prefixes let $p_N$ be the proportion of nonloop pairs. If a
forward order has count $o(N^2)$, the final-interval description
on the first $2N$ pairs gives
$$
                 p_N=(2p_{2N}-1)_++o(1).
$$
If $p_N$ does not tend to zero, start at a sufficiently large
$N_0$ with $p_{N_0}$ bounded away from zero. On successive
doublings the proportion stays bounded away from zero and tends
to one by the displayed recursion. Monotonicity of the number
of loop positions fills the intermediate scales. For a reverse
order use $1-p_N$ instead. Counts of $B,C$ differ by at most
one, proving the upper-density equivalence. If all three pair
frequencies are bounded below, even the first fixed small
fraction of each prefix contains linearly many of both states.
Either single-transition description on that prefix is then
impossible, since a positive proportion of both states also
remains after this initial fraction. The converse follows by
charging occurrences to any one label.

Finally suppose in $[N,2N)$ a specified order has only $o(N)$
steps along a subsequence, and there are at least $\delta N$
markers. Reverse if necessary. The count is $o(N^2)$, so there is
a proportional interval with only $o(N)$ starts carrying $A$.
For $\pi$ the [one-term bound](20261229-change-alternative.md#independent-bound-from-the-integer-subspace-theorem)
excludes every proportional stretch of bounded period. This also
forces the asserted local three-label form if fewer than four
pairs occur, by the directed graph argument in ordered pairs.

In the first quarter of this interval take $\gg_\delta N$
markers $x$ of one parity with $x+2$ also marked. There are
enough since each failure gives $A$ at $x+1$. In the last
quarter there are $A$ starts of both parities, since successive
$A$ starts have odd gap and a proportional alternating stretch
is impossible. Choose such a start $t$ with $t-\tau$ of the
parity of $x$, where $\tau=1$ for $BCA$ and $-2$ for $CBA$.
The candidate middle markers for $x,x+2$ are
$$
                 y=(x+t-\tau)/2,\qquad y+1 .
$$
Except for $o(N)$ choices one is marked, as otherwise $y$ reads
$A$. The resulting steps are $y-x+\sigma$ or $y-x+\sigma-1$.
Each value has multiplicity at most two and is proportional to
$N$. This contradicts the assumed step count, proving the first
assertion.
