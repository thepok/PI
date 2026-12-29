# Arbitrary mixtures of shifted π windows have full rectangular rank

**Label** — `proof sketch`. Fix the base $b\ge2$, a positive integer
$t$, and $C,\epsilon>0$. Write $d_n$ for the fractional digits of
$\pi$, starting at zero. Choose **any distinct** starts $0\le s_i\le CN$
and **any nonzero** complex vector $c$ of length $t$. Both can
depend on $N$. Put $w_n=\sum_i c_i d_{s_i+n}$. For all sufficiently
large $N$, if $1\le h\le(1-\epsilon)N$, the rows
$$
                 (1,w_n,\ldots,w_{n+h-1}),\qquad 0\le n<N          \tag{1}
$$
span $\mathbb C^{h+1}$. In particular **every** nonzero linear
combination of these $N$ by $h$ digit matrices has full column
rank. For $h\le CN$ the rank without the ones column is always
$\min(N,h)-o(N)$ by trimming and transposing.

For instance no complex scalar $\lambda$ makes the difference of
two such windows $d_{s+n}-\lambda d_{s'+n}$ satisfy a recurrence
of order below $(1/2-\epsilon)L$ over a length-$L$ sample with
$s,s'=O(L)$, $s\ne s'$. Here a recurrence can include an additive
constant. The [union of intervals theorem](20261227-interval-rank.md)
would require the **sum** of the widths of disjoint windows to
fit in $N$ with slack. Here the shared shape of the coefficients
in a relation is essential.

## Consequences for actual words

For the tuples $v_n=(d_{s_i+n})_i$, collect the distinct words
over $0\le n<N+h-1$. These tuples affinely span dimension $t$ by
(1) with $h=1$. If there are precisely $t+1$ of them, **every**
nonconstant function on those tuples, including each occurrence
indicator, is an affine function with a nonzero linear part.
Thus it satisfies (1) at the same width, with no change in the
argument even for a nonlinear rule chosen after seeing the words.
In particular, at every lag with just three observed pairs
all three indicators have this property. This holds for lags
proportional to the sample length as well as fixed lags.

The theorem requires substantial variation at observed words.
It does not specify any of them or force a fourth adjacent pair.

## Reducing arbitrary coefficients to small algebraic ones

Suppose (1) fails on a sequence of scales. We may assume $h$ tends
to infinity by enlarging it inside the same slack if needed.
Put $a=\lfloor\epsilon N/4\rfloor$. The shifts $0,\ldots,a$ of
a dependence give $a+1$ independent relations on $n<N-a$ at
width $h+a$, each with a constant term. Indeed the nonconstant
coefficients are shifted copies of a single nonzero polynomial.
The ordinary matrix without the constant column therefore has
column deficiency at least $a$.

After passing to a subsequence and scaling the weights, assume
the same coordinate of $c$ is one. The entries of the remaining
matrix are linear polynomials in the other $t-1$ weights with
integer coefficients bounded by $b$. By the
[rank specialization lemma](20261229-small-rank-point.md),
we can change those weights to algebraic numbers of logarithmic
height $O(\log N)$ in a common number field of degree $D=O(1)$
while retaining column deficiency at least $a/2$. For instance,
allow a rank increase of $\epsilon N/16$. For $t=1$ the normalized
weight is already one. Fix $D$ along a further subsequence.
The embedded field and its multiplication table can still vary.

### Integer matrices for the weights

Represent multiplication by each new weight in a common rational
basis. Multiplying all the resulting matrices by a common
positive integer gives integer $D$ by $D$ matrices $B_i$ with
entries $N^{O(1)}$. Here are details of the size bound.

* For each weight the leading coefficient of its primitive minimal
  polynomial clears it to an algebraic integer. These coefficients
  and all conjugates are polynomially bounded by the degree and
  height bounds. Choose a primitive element $\theta$ as an integer
  linear combination of the cleared weights with bounded
  coefficients. Indeed each pair of distinct embeddings excludes
  one proper hyperplane and a grid with more values per coordinate
  than the number of pairs suffices. Thus its conjugates too have
  polynomial size.
* In the power basis of $\theta$ the trace pairing matrix is
  nonsingular by the Vandermonde determinant on the conjugates.
  It is integral with polynomially bounded entries. For each
  cleared weight, pairing its products with basis elements against
  that basis gives another integral matrix of polynomial size.
  Inverting the trace matrix and undoing the clearing gives the
  assertion by Cramer's rule, since there are boundedly many
  entries.

In particular any nonzero rational combination of the $B_i$
**as a matrix** is invertible, since it is multiplication by a
nonzero field element. Replacing the digit mixtures by these
matrix blocks represents the linear map over $\mathbb Q$ after
restricting scalars and applying one common scaling. Its column
deficiency is at least $Da/2$. Indeed ranks over the number field
agree with ranks under the complex embedding by the minor test,
and each free variable in its kernel has $D$ rational coordinates.

There is thus a nonzero vector polynomial $A(X)=\sum_{j<h+a}A_j X^j$
with $A_j\in\mathbb Z^D$, all entries bounded by $b^{\sqrt N}$,
such that, with $E$ the forward shift,
$$
 F(X)=\sum_i B_i X^{s_i},\qquad
             (F(E) A(E)d)_n=0\qquad(0\le n<N-a).               \tag{2}
$$
In fact let $m=D(h+a)$ and feed all vectors with coordinates
in $[0,\lfloor b^{\sqrt N}\rfloor]$ to a basis of original rows.
They give at most $(N^{O(1)}b^{\sqrt N})^{m-Da/2}$ distinct outputs,
fewer than the inputs, so two have the same image. Also $F$ is
nonzero by distinctness of the starts and the normalized weight.

### Removing a root at the base

If $F(b)=0$ or $A(b)=0$, divide the vanishing factor by $X-b$
entrywise. Repeat as needed, denoting the final factors by
$F_*,A_*$. Division is integral and never increases the maximum
entry bound. Indeed solving from the constant term gives each
quotient coefficient as a sum of original coefficients times
negative powers of $b$, of total absolute weight at most
$1/(b-1)$. At every step the output $y_n$ for the new product
has integer entries bounded by $b^{o(N)}$, since all degrees
are $O(N)$. Equation (2) for the old product gives $y_{n+1}=b y_n$
over the indicated range. The bound at $N-a$ forces $y_0=0$,
so (2) persists on the whole range. This reasoning is uniform
over the divisions. Neither factor can become the zero polynomial.

Pass to limits of $s_i/N$ and group equal limits. Each group
occupies an interval of width $o(N)$ and different groups are
separated by gaps of size $\gg N$. Whenever $F(b)=0$, each group
vanishes on its own. In fact remove the first group's initial
power of $b$ and reduce modulo the power reaching the next group.
Every entry of the remaining first-group value is $b^{o(N)}$
in absolute value and divisible by that power, hence zero.
Continue in order. Division of each group separately preserves
its support interval, so this applies at every division.
All new coefficient matrices remain in the rational span of
the original ones.

It follows that
$$
 M=F_*(b)\ne0,\qquad \|M^{-1}\|\le b^{o(N)}.                   \tag{3}
$$
Indeed $M$ is a bounded sum of powers of $b$ times integer
matrices of size $b^{o(N)}$. Take the last group with nonzero
value, factoring out its initial power. Its resulting integer
matrix is invertible by the multiplication representation,
and its inverse has size $b^{o(N)}$ by the adjugate formula.
All preceding groups after this normalization are exponentially
small and cannot spoil the inverse bound. Restoring the factored
power only improves it.

### Where π enters

Put $q=A_*(b)\ne0$. Then $\|q\|_\infty\le b^{h+a+o(N)}$.
Each shift satisfies $\sum_{n\ge0}d_{k+n}b^{-n-1}=\{b^k\pi\}$.
Summing the final version of (2) with the same weights and
bounding the tail gives, for some integer vector $p$,
$$
            \|\pi Mq-p\|_\infty\le b^{-N+a+o(N)}.              \tag{4}
$$
The [moving matrix estimate](20261229-moving-matrices.md) applies
by (3), taking $S$ to contain the prime divisors of $b$. It gives
a lower bound $b^{-h-a-o(N)}$. This contradicts
$N-h-2a\ge\epsilon N/2$ and proves (1).

The [sparse three-pair control](20261227-sparse-subspace.md)
also has the required transcendence and Subspace Theorem input
under the same external hypothesis. The proof transfers to it.
Thus even uniformity over every complex weight cannot by itself
give a fourth recurrent pair.

## Isolated offsets for weights of small height

Suppose the normalized weights already belong to number fields
of bounded degree and have logarithmic heights $o(N)$. Allow
a consecutive interval of $h$ offsets **anywhere** in $[0,CN]$
and a bounded number of extra distinct offsets outside that
interval. Then the ones column and all the selected columns
still have full column rank under the same slack.

In fact the preceding integer multiplication matrices now have
size $b^{o(N)}$. No specialization is needed. Take $a=o(N)$
tending to infinity such that
$$
      a\gg 1,\qquad
      \frac{\log N+\log(1+\max_i\|B_i\|)}{a}\longrightarrow0.
$$
For example with numerator $L$ take $a=\lceil\sqrt{NL}\rceil$.
Amplify by shifts as above, taking the union of the enlarged offset intervals.
The same input and output count gives nonzero integer vector
coefficients of size $b^{o(N)}$ since the number of columns is
$O(N)$ and the deficiency is at least $Da$. Explicitly take
the logarithm of the box side to be a sufficiently large
constant times $N(\log N+\log(1+\max_i\|B_i\|))/a$.

Merge the enlarged intervals when adjacent or separated by a
gap smaller than $\ell=o(N)$, with $\ell$ exceeding the base-$b$
logarithm of $N$ times the maximum coefficient bound by at least
$\log_b N$. There remain one interval of length at most $h+o(N)$
and boundedly many of length $o(N)$. The root divisions for $A$
now preserve each interval by the same divisibility argument.
After removing an interval's initial power the value is bounded
by its length times the coefficient bound times $b$ to that
length, strictly below the power reaching the next interval.
Thus $A_*(b)=b^v z+u$ for a nonnegative offset $v$, an integer
vector $z$ with entries at most $b^{h+o(N)}$ in absolute value
and a sum $u$ of boundedly many shifted small vectors from the
other intervals. Use the
[affine estimate](20261229-moving-matrices.md#affine-terms-and-smaller-costs)
on $(b^v M)z+Mu$, which is a nonzero integer vector, to contradict
(4) again.

As a result, for such weights, $h\le CN$, and any fixed integer
$D'\ge1$ with $D'h\ge(1+\epsilon)N$, arbitrary complex labels of
the $N$ rows can be interpolated by a polynomial of degree at most
$D'$ in their $h$ entries. Divide the rows into $D'$ consecutive
groups of sizes differing by at most one. For each target row
adjoin it to each group where absent. By transposition each
enlarged group has independent rows, since its size is below $h$
with linear slack. Take one linear form per enlarged group, one
at the target and zero on the other rows in that group. The
product realizes the unit vector.

Here the height hypothesis lets us amplify by only $o(N)$
shifts, so isolated offsets still cost $o(N)$. The specialization
argument for unrestricted complex weights used linearly many
shifts and does not directly give this last step.

## Finite certificates and failures

**Label** — `experiment`. Run from the repository root with
Python 3.10+ and assertions enabled.

```text
python workflows/experiments/pi_mixture_rank.py
```

For $t=2,3$ and $h=N-t+1$ the maximal minors **without the
ones column** are homogeneous polynomials of degree $h$ in the
weights. They number $\binom{N}{t-1}$, the dimension of that
space. Nonsingularity of their evaluation matrix modulo $65537$
proves they span over $\mathbb C$, so have no common projective
zero, including when the first weight vanishes. The script uses
complementary minors of the left kernel, which only scales rows
and changes fixed column signs. A failed determinant test alone
would be inconclusive.

| Rows | Starts | Width certified for every nonzero mixture |
|---|---|---|
| 10 | All 78 pairs from $0,\ldots,10,17,200$ | 9 |
| 10 | All 286 triples from the same set | 8 |
| 24 | $(0,1,2),(0,17,200),(0,24,48)$ | 22 |
| 64 | $(0,1),(0,17),(17,200)$ | 63 |

At $N=5$ the starts $(101,193)$ with weights $(1,-1)$ have
kernel vector $(0,1,-1,1)$ at width four. The starts $(23,55,236)$
with weights $(-1,2,-1)$ have kernel vector $(1,-1,-1)$ at width
three, even though every constituent pair passes width four.
The same tests on the first four rows certify the next smaller
widths for the two sets of starts. These examples preclude a
universal finite assertion at $h=N-t+1$.
