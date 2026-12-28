# Growing affine dimension on aligned prime grids

**Label** — `proof sketch`. Fix $\rho>0$ and $0<\epsilon\le1$.
For all sufficiently large integers $T$, in every integer base $b\ge2$,
let
$$
 1\le d\le c_{\epsilon,\rho}\log T,\qquad
 H=\lfloor(1+\epsilon)d\log T\rfloor ,
$$
where $d$ is integral and the constant is sufficiently small. For
$\gg \epsilon H/\log H$ primes $p\le H$, at **every** phase modulo
$p$, and for **every** affine subspace of dimension at most $d$
in $\mathbb R^p$, at least $\gg_{\epsilon,\rho}\log T$ complete
$p$-blocks of $\pi$ in $[T,T^{1+\rho})$ at that phase lie outside
the subspace. Use fractional digits starting at zero. Blocks are
vectors of digits, counted with multiplicity.

In particular, at one such prime and any phase, even after deleting
a sufficiently small multiple of $\log T$ blocks, we can still
find $d+2$ affinely independent vectors. For decimals this reaches
$d$ of order $\log T$ at lengths of order $(\log T)^2$. Every
labeling of these $d+2$ points by two signs is realized by a single
affine threshold on their $p$ coordinates. Indeed the augmented rows
$(1,v)$ have full row rank, so one can interpolate prescribed signs.

The proof uses the published irrationality estimate and prime number
theorem in the [finite-window note](20261228-power-windows.md). Under
[Anderson's estimate](20261227-common-multiplier.md#external-input-and-scope)
one can simultaneously raise the range to
$d\le c_{\epsilon,\rho}G(T)$ and the number of exceptions to
$\gg_{\epsilon,\rho}G(T)$ with $G(T)=(\log T)^{3/2}/\log\log T$.
For fixed $b,d$ under the [one-term bound](20261227-shifted-blocks.md#separation)
one can instead use any window $[T,(1+\gamma)T)$ for fixed $\gamma>0$,
with the number of exceptions tending to infinity.

## No short recurrence on the later part of each interval

Use the [disjoint intervals and sieve](20261228-growing-menus.md#disjoint-intervals-and-a-sieve)
with $r=d+1$, $\eta=\epsilon/40$, $n\ge(d+1)/\eta$. We strengthen
the requirement on the second segment to exclusion of **all**
nonzero homogeneous linear recurrences of order at most
$B=\lceil H^{1000\log H}\rceil=T^{o(1)}$. A
recurrence of order $h$ has the form $\sum_{j=0}^h a_j x_{t+j}=0$
with $a_0 a_h\ne0$, for all starts that fit. Order zero means an
all-zero segment.

Here is the arithmetic check. For a segment $[i,i+l)$ obeying such a
relation, the integer matrix of its length-$(h+1)$ windows has rank
at most $h$. A nontrivial integer relation $A$ of degree at most $h$
and coefficient bound $M=(b(B+1))^{B+1}$ exists by minors. Indeed
take a maximal set of independent columns and express one further
column in their span on independent rows by Cramer's rule, clearing
the determinant. Rank zero allows $A=1$.

Write $E$ for the forward digit shift. If $A=(X-b)C$, then
$y_t=(C(E)x)_{i+t}$ obeys $y_{t+1}=b y_t$ for $0\le t<l-h$.
The quotient is integral with coefficients bounded by $M$, by division
from the constant term. Since $|y_{l-h}|\le b(B+1)M<b^{l-h}$,
integrality gives $y_0=0$ and the same vanishing rows survive division.
Repeat to obtain $A_*(b)\ne0$. Taking $c=|A_*(b)|$, cancellation of
the first $l-h$ fractional places in the linear combination gives
$$
 1\le c\le (B+1)M b^B,\qquad
 \|c b^i\pi\|\le (B+1)M b^{-l+h}.
$$
Here $\|\cdot\|$ denotes distance to the nearest integer.
The losses in base-$b$ logarithms are $O(B\log(B+2))=T^{o(1)}$, uniformly
in $b$, and $H=O((\log T)^3)$.

On $[2P,15P)$ this gives a rational approximation with denominator
$c b^{2P}$ and error at most $b^{-15P+o(P)}$, impossible since
$15>2\cdot7.104$. On any proportional segment in the fixed-base
variant take $L=l$, $t=1$, $\alpha=\epsilon'=1/4$ in the one-term
estimate. Passing to its truncated $y_i$ adds at most $c b^{-l}$,
giving $\|c y_i\|\le b^{-l+o(l)}<b^{-l/2}$, a contradiction. Here
$n$ can be an arbitrarily large fixed number of intervals with the
prime-count constant uniform in $n$. On the second $8U$
digits of a packed interval it contradicts the unmarked condition
excluding $c\le b^K$, $\|c b^i\pi\|\le b^{-6U}$ in the
[common multiplier argument](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier),
since both $K$ and $U$ are at least a constant times $T$ there.

## Small dimension forces a local recurrence

For each prime $p\le H$ for which some phase $u_p$ and affine
space $A_p$ of dimension at most $d$ have fewer than $\eta n$
exceptions, fix such choices. Call these primes restricted and
write $V_p=\operatorname{span}(A_p)$, of dimension at most
$e=d+1$. As in the menu proof, we may suppose their log sum
exceeds $H/2$, so those with $p\ge H/4$ have log sum at least
$H/5$. Let $J$ be the largest restricted prime.

In the initial segment of **each** interval choose a stretch of
length $\lfloor T^{1/1000}\rfloor$ with no exceptional block for any
restricted prime, including $H$ digits of buffer at both ends.
Only polylogarithmically many positions are lost to exceptions.

Claim that the stretch contains $(B+3)H$ consecutive digits obeying
a recurrence of order at most $B$. Suppose otherwise. Cut the stretch
into disjoint pieces of $10BH$ digits, discarding any final remainder.
In each piece we can select a word $W$ of length $L+H$, $L=10B$,
starting at phase $u_J$ whose core $W[2B,8B)$ does **not** obey
any such recurrence.

Indeed, if all these cores obey recurrences, extend each core by
its recurrence in both directions. Consecutive cores overlap in
at least $5B$ digits. The difference of their extensions obeys
the product recurrence of order at most $2B$ and vanishes on the
overlap. Thus all extensions agree everywhere by propagation.
The cores cover the piece except for $O(B)$ digits at its ends,
contradicting the supposition.

We will retain $T^{1/1000-o(1)}$ of the selected starts such that
for **each** restricted prime at least half the retained starts
occupy at most $4e$ residues modulo it. The half may depend on $p$.
This contradicts the [pair-count sieve](20261228-growing-menus.md#disjoint-intervals-and-a-sieve).
Indeed, with $X_0=T^{1/1000}$ it would bound the restricted log sum
by $(0.032+o(1))d\log T<H/5$.

### Pivots of a list of words

For a linear space of vectors call the possible first nonzero
indices its pivots. There are exactly as many as its dimension by
echelon reduction. Subspaces inherit subsets of these indices.
Pivots in a prefix are exactly those of the prefix projection.

Group a current list of starts $s$ by $a=(u_p-s)\bmod p$.
Suppose the output on each word is a linear combination of its
shifts by nonnegative multiples of $p$, with the same coefficients.
Use an output prefix short enough that a further $H$ output entries
always exist. At each offset congruent to $a$ the output block of
length $p$ lies in $V_p$ whenever it fits, since all its summands
are aligned there. If $j\ge p$ is a pivot in the output span for
one class, then
$$
                     (j-a)\bmod p
$$
is a pivot of $V_p$. Indeed take a linear combination realizing
that first nonzero entry and inspect the containing aligned block.
The buffer allows the same combination even at the last pivot.
Thus each such index $j$ can be a pivot in at most $e$ classes.

First use the unfiltered prefix $W[0,L)$ of rank $D$, meaning
the dimension of its linear span over the current list. If $D>4e$,
the first $p$ entries have rank at most $e$ since $p\le J$ and the
starts are $J$-aligned. A class of rank greater than $D/2$ therefore
uses more than $D/4$ of the common pivot indices at positions
$j\ge p$. Hence at most $4e$ such classes exist at each restricted
prime. If they cover at least half the list for every such prime
we are done. Otherwise restrict at one prime to a class of rank
at most $D/2$ containing at least a fraction $1/(2H)$ of the list.
Repeat until done or until $D\le4e$. The total loss factor is at
most $(2H)^{O(\log L)}=T^{o(1)}$.

### Removing the first pivots by a common filter

The remaining words have unfiltered rank at most $4e$. Maintain a
nonzero real polynomial $R$, initially 1. For a polynomial $F$ of
degree $f\le B$ use the prefix
$$
             (F(E)W)[0,L-f)
$$
of its output. The original word gives a further $H$ entries.
No selected word can have zero prefix output, since after stripping
any leading power of $E$ that would give a recurrence on the core.
If $R\mid Q$, the $Q$ output prefix factors linearly through the
$R$ prefix by applying $(Q/R)(E)$, with the indicated lengths.

Let $D$ now be the rank of the $R$ prefixes. For each restricted
prime $p$ choose a nonzero polynomial
$$
    Q_p(X)=\sum_{j=0}^{\deg R+4ep} c_j X^{pj}
$$
divisible by $R$ whose output vanishes at the first $p$ positions
of every current word. Divisibility costs at most $\deg R$ linear
equations, and vanishing costs at most $4ep$ more by the unfiltered
rank bound. Let $r_p$ be its output rank.

* If some $r_p<D/2$, replace $R$ by $Q_p$ and restart.
* Otherwise, at any restricted prime the classes of $Q_p$ rank
  at least $r_p/2$ are at most $2e$ in number. All pivots now
  have $j\ge p$, so this follows from the same pivot count.
  If they cover at least half the starts at each prime, stop.
  Otherwise at a failing prime restrict to one remaining class
  with at least a fraction $1/(2H)$ of all starts. Its $R$ rank
  is at most $D-r_p+r_p/2\le3D/4$ by factorization. Restart.

Every restart decreases the positive rank by a factor at most $3/4$,
beginning at most $4e$. There are at most $10\log H$ restarts for
large $H$, and the list loses at most another factor $T^{o(1)}$.
Each new filter has degree plus one at most $H^5(1+\deg R)$, so
even the last trial has degree below $B$. This verifies all prefix
lengths and finishes the proof of the claim.

## First failures detect pivot coordinates

Extend one such recurrent stretch in each interval forward. Mark
the first failure $t$, which must occur by the end of its second
segment. For a restricted prime $p$ discard the fewer than $\eta n$
intervals containing a complete exceptional $p$-block. In every
remaining interval the phase-$u_p$ block containing $t$ and its
$B+1$ predecessors fit, by the length of the stretch and the final
buffer. All these blocks are in $A_p$.

The **predicted** block at $t$ also lies in $A_p$. In fact the
recurrence of order $h\le B$ represents the predicted digit stream
by an $h$-dimensional state of consecutive digits. Block starts
advance the state by a fixed matrix, the $p$-th power of the
one-step transition. Augment the state by a constant one. Every
affine equation evaluated on the predicted blocks is now a linear
functional of this augmented state and obeys the characteristic
recurrence of order $h+1$ by Cayley–Hamilton. It vanishes on the
$B+1$ predecessors, hence on the next block. This covers $h=0$
as well.

The actual and predicted blocks first differ at coordinate
$(t-u_p)\bmod p$. The first nonzero coordinates of vectors in the
direction space of $A_p$ admit at most $d$ possible indices, since
vectors of distinct leading indices are independent. The $n$ marks
therefore occupy at most $d$ classes modulo each restricted prime
after the allowed discards. The same sieve gives
$$
 \sum_{p\ \mathrm{restricted}}\log p
 \le\frac{1+\eta}{1-3\eta}d\log T
 \le (1+\epsilon/8)d\log T.
$$
The prime number theorem now gives the assertion.

This concerns aligned grids. The [full span at consecutive starts](20261227-common-multiplier.md)
does not by itself control a single phase. Conversely, high affine
dimension alone gives no prescribed digit. Even digits from a binary
alphabet can span the whole ambient space. The threshold observation
says nothing about predicting labels on unseen data or about V1.
