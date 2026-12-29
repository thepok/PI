# One law balancing a logarithmic number of four-label observations

**Label — proof sketch.** Fix an integer base $b\ge2$,
$0<\delta<\min(\beta,1/2)$ and $\beta<1$. Use either $\pi$
or $1/\pi$. For every sufficiently large $N$ there are at least
two different digit values $a$ each admitting
$\omega((\log N)^2)$ distinct lags $N^\delta\le r\le N^\beta$
with the following property. Under the interpolation input of
[asymmetric jets](20261229-asymmetric-jets.md) and
[reciprocal jets](20261229-reciprocal-jets.md), the count per
digit improves to $\gg (\log N)^3/\log\log N$.
Write $u_i=\mathbf1_{d_i=a}$ and $v_i=(u_i,u_{i+r})$.

Let $L=\lfloor c\log N\rfloor$ with small fixed $c>0$.
Even after prescribing any set of at least $L/2$ offsets in
$[0,L)$, one can retain a subset $S$ of size $\gg L$ so that

* among the actual vectors $(v_{i+s})_{s\in S}$ there are
  **at least $3|S|+1$ distinct patterns**, affinely independent
  in their four-label indicator coordinates,
* a single strictly positive probability law on **all** starts
  $i$ with $[i,i+r+L)\subset [N^{\delta/2},N)$ makes
  $\Pr(v_{i+s}=a')$ an affine function of $s\in S$ simultaneously
  for every one of the four labels $a'$. Its total variation distance
  to the uniform law is $O((\log N)^7/N)$,
* for arbitrary real payoffs $g_s$ on the four labels, **chosen
  separately at every offset**, the sum $\sum_{s\in S}g_s(v_{i+s})$
  takes both strict signs if $\sum_s g_s(a')=\sum_s s g_s(a')=0$
  for each label and some $g_s$ is nonconstant.

All choices of $S$ and the law precede the payoffs. On an eventual
two-digit tail the digits used are necessarily the two recurrent
ones, so the four labels are actual pairs up to renaming. The
[lagged comparisons](20261229-lagged-comparisons.md) allow the full
offset interval for a **common** payoff multiplied by scalar
coefficients. The law there may depend on the pair of offset
distributions. Here one law works simultaneously for every two
equal-mean offset distributions supported on $S$ and every label.

## Passing from scalar to joint rank

Use just the successful-lag construction and the rational-payoff
rank step of [lagged comparisons](20261229-lagged-comparisons.md#from-a-displacement-to-arbitrary-comparisons).
Their arithmetic input is the integer Subspace Theorem for curve
periods, with the additional jet inputs for the stronger count.
The quoted success test gives the indicated digits and lags
for which **every nonconstant rational payoff** on $v_i$ has
$L$ independent consecutive translates on
$$
 J_0=[\lceil N^{2\delta/3}\rceil,\lfloor 3N/5\rfloor].
$$
Indeed their displacement is $\operatorname{lcm}(1,\ldots,2L)$.
Use their small constant for $L$. Put
$J_1=[\lceil N^{2\delta/3}/2\rceil,\lfloor 2N/3\rfloor]$,
containing $J_0+[-L,L]$.
For $0\le s<L$ let $B_s$ have three columns on $J_1$, the
indicators at $v_{i+s}$ of the three labels other than $00$.
Every nonzero rational combination gives a nonconstant payoff.

Here is a packing observation. For a rational space $V$ of
dimension $t\ge1$ on $J_1$, at most
$$
                         O((tL^2)^{1/3})                       \tag{1}
$$
offsets have $B_s w_s\in V$ for some nonzero rational
three-vector $w_s$. Fix one such vector at each bad offset.
More generally a subset of these vectors contained in a
$q$-dimensional rational subspace, $1\le q\le3$, has at most
$O_q((tL^{q-1})^{1/q})$ indices. Assume $t\le L$ since the
other case is trivial. For $q=1$ this follows by rank on $J_0$.

For the induction let $n$ indices have vectors in a fixed
$q$-plane. If at least $n/2$ are in a hyperplane of that
plane, induction suffices. Otherwise there are $\gg_q n^q$
ordered independent $q$-tuples, by extending one vector at a
time. Fix the $q-1$ differences $d_j=s_j-s_1$ from the first
offset, and put $d_1=0$. On $J_0$, evaluate $B_{s_j}w_{s_j}$
at $i-d_j$. These columns become $B_{s_1}w_{s_j}$ and belong
to the sum of the $q$ corresponding translates of $V$,
of dimension at most $qt$. Hence $B_{s_1}w$ belongs to that
sum for **one fixed nonzero rational vector** $w$ in the plane,
independent of the tuple. The scalar rank bound permits at most
$qt$ possibilities for $s_1$. There are $O_q(L^{q-1})$ choices
of differences. This proves (1).

Start $V$ with the ones column and greedily add all three
columns of a prescribed offset whenever they increase dimension
by three. By (1) we can do this for $\gg L$ offsets before half
the interval is blocked. This proves the pattern bound on the
chosen offsets, by row rank. We will discard at most three quarters
of them.

## Keeping a quantitative margin

Take a square nonsingular submatrix $A$ of the concatenated
indicator columns without the ones column, of order $n\asymp L$.
All entries are zero or one and $|\det A|\ge1$. Since the operator
norm is at most $n$, at most $n/4$ singular
values are below $n^{-3}$. Indeed $k$ such values imply
$1\le n^{n-k}n^{-3k}$. Let $U$ have as
columns the corresponding $k$ orthonormal right singular vectors.
Pick $k$ rows $T$ of $U$ maximizing the absolute determinant.
Every row is a combination of those rows with coefficients
bounded by one by Cramer's rule. Thus for every $y$ in the
column space of $U$,
$$
                     \|y\|_2\le\sqrt{nk}\,\|y_T\|_2 .
$$
Delete the entire offset triple touched by each index of $T$.
For a vector $x$ on the retained columns padded by zeros, let $y$
be its orthogonal projection onto that space of small singular
values. Then $\|y_T\|_2\le\|x-y\|_2$, so
$$
             \|Ax\|_2\ge
             \frac{n^{-3}}{1+n}\|x\|_2 .                \tag{2}
$$
When $k=0$ no deletion is needed. The remaining set $S$ still
has size $\gg L$ and retains the affine rank assertion.

## One law for all comparisons

Subtract $g_s(00)$ from each payoff. These constants sum to zero
and their first moments sum to zero. Write $x$ for the remaining
three coefficients per offset and $f_i$ for the total payoff.
The polynomial for each of the three indicators is divisible by
$(1-z)^2$ and the quotient has absolute coefficient sum at most
$L^2$ times that of the polynomial, by two partial summations.

On the admissible starts take weights $w$ given by convolving the
indicator of the interval shortened at its right by $2(D-1)$
with two uniform probability laws on $[0,D)$,
$D=n^7$. They are positive, at most
one, and equal one throughout $J_1$. Moving one difference to
the initial indicator and one to a uniform factor gives
absolute sum at most $4/D$ for the twice differenced weights.
Consequently
$$
 \left|\sum_i w_i f_i\right|\le
     4L^2\sqrt n\,\|x\|_2/D,\qquad
 \sum_i w_i |f_i|\ge\|Ax\|_2.
$$
The ratio of the first quantity to the second for nonzero
$x$ is $O(n^{13/2}/D)=o(1)$ by (2). This proves both signs.

For the law, let $W$ be the space of coefficient vectors satisfying
the two moment constraints per label, padded by zeros on deleted
columns. The functional on $AW$ taking $Ax$ to $-\sum_i w_i f_i$
is well defined. By the first bound and (2) it has norm at most
$4L^2\sqrt n(1+n)n^3/D=o(1)$. Represent it by an inner product
with an $n$-vector of this norm. Add its entries to the weights
of the $n$ rows of $A$, where all original weights were one.
This keeps every weight positive and annihilates the weighted
sum for all $x\in W$ simultaneously. After normalization,
each probability as a function of $s\in S$ is orthogonal to the
joint kernel of the two moment constraints for that label,
hence affine. The omitted label follows by subtraction from one.
The smoothing changed the all-ones vector in absolute sum by
$O(D)$ and the correction costs $O(\sqrt n)$ at most. Since
there are $\asymp N$ starts this gives the claimed variation bound.

The result permits a sparse set of isolated marks with all
positive distances distinct, as in the control in lagged
comparisons. For such a set there is at most one start of a
coincidence per lag. This proof upgrades the simultaneous
comparisons and pattern count, without forcing a repeated
coincidence or any new label at lag one.

## One offset set for many lags

One can keep a single $S$ of size $\gg (\log N)^{1/4}$ for a
positive fraction of the successful lags, even simultaneously for
the two selected digits (with a possibly different lag family
for each digit). The law may still depend on the lag and digit.
Take a uniformly random ordered sample of $\lfloor c_0 L^{1/4}\rfloor$
different offsets in the prescribed set. For a fixed digit and
successful lag, by (1) the probability of failing to increase rank
by three at any stage is at most
$$
      O\left(\sum_{j<c_0 L^{1/4}} ((3j+1)/L)^{1/3}\right)
                    =O(c_0^{4/3}).
$$
Take $c_0$ small enough to make this less than $1/8$.
The expected sum of the two failed fractions is below $1/4$.
Some sample therefore works at more than half the lags of each
digit. For this shared set the variation bound may
weaken to $N^{-1+o(1)}$. Indeed $n\asymp L^{1/4}$, and the
least singular value is at least $n^{1-n}$ by the determinant.
Keep all columns and take $D=n^{2n}=N^{o(1)}$ in the same proof.
The correction norm is at most $4L^2\sqrt n\,n^{n-1}/D=o(1)$.

## Sharpness of the pattern count

Modify the same control by choosing each new mark $n_k$ at
distance at least $k^4$ beyond $n_{k-1}$, requiring every new
positive difference to be at distance greater than $k$ from
every previous positive difference. This excludes $O(k^4)$
candidate sites beyond the lower bound. Choose the first
permitted site, so $n_k\asymp k^5$ and consecutive gaps are
$O(k^4)$. Positive differences remain distinct, since two new
ones have different earlier endpoints. The productive subblocks
still exist in every required exponent range as in the
[control argument](20261229-lagged-comparisons.md#a-control-with-just-one-coincidence-per-lag).
Indeed each such block well inside $[P,2P)$ has length
$\gg P/\log N$ and mark gaps $O(P^{4/5})$. Two marks in its
first half rule out every period up to half its length.

Restricted to marks in $[N^{\delta/2},N)$, any two distinct
positive differences now differ by more than $2L$ for large $N$.
For unequal later endpoints this follows from the construction
since all indices $k$ here are $\gg N^{\delta/10}$. For equal
later endpoints use the gaps of the earlier ones. At a successful
lag $r$ the difference $r$ itself occurs among marks in this
range. Thus in the two windows of length $L$ at distance $r$,
each can have at most one mark, and if both have a mark they
must be at identical offsets. The patterns on $S$ are therefore
limited to the all-background pattern and three possibilities
at each single offset, exactly $3|S|+1$ by the proved lower bound.
This tests sharpness under the productive-subblock input alone.
