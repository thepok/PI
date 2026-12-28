# One branching pair for all detecting codes and dimensions

**Label** — `proof sketch`. Fix integer base $b\ge2$ and memory length
$k\ge1$. Write $s=b^k$, $L=\log T$, and fix $\rho>0$, $0<\epsilon\le1$.
Use the base-$b$ digits $x_i$ of $\pi$ in $[T,T^{1+\rho})$, with
zero-based fractional positions. A code is **any** real function on
the $s$ words of length $k$, applied at $i$ to $x_{i-k+1},\ldots,x_i$.

Use [branching pairs](20261228-branch-grids.md) with $k-1$ digits
on either side of the central position. They are two words $v,w$
on $[-k+1,k-1]$ agreeing before zero and differing at zero. A code
detects the pair if it distinguishes the length-$k$ contexts ending
at some common index $j\in[0,k-1]$ in the two words.

For all sufficiently large $T$ one can choose a **single** branching
pair occurring in the window with the following property.
For every $1\le d\le c_{\epsilon,\rho,b,k}\log T$, put
$h=\lfloor(1+\epsilon)d\log T\rfloor$. At $\gg\epsilon h/\log h$
primes $p\le h$, for **every** multiple $m$ of $p$ through
$H=\lfloor L^{11/4}\rfloor$, every alignment modulo $m$, every detecting code
and every affine space of dimension at most $d$ in $\mathbb R^m$,
at least $\gg_{\epsilon,\rho,b,k}\log T$ complete coded blocks lie
outside the space. The primes can depend on $d$. Under the
[Anderson input](20261227-common-multiplier.md#external-input-and-scope)
the dimension range and number of exceptions both extend to order
$L^{3/2}/\log L$.

This includes both individual digit indicators of $v_0,w_0$, every
subset mask distinguishing them and the indicators of **all**
length-$k$ words inside $v$ and $w$. These include an affine basis
of $\mathbb R^k$ by the triangular argument of the branching note.
Choose $c_{\epsilon,\rho,b,k}$ small enough that $d\le D_*$ below.
There is no alphabet factor in $h$. The pair need not persist across
windows, and no digit is prescribed. Compared to the branching note
this gives a growing dimension range on a shorter range of lengths.

## Weighted statement and the choice of a subspace

Use the $n$ disjoint intervals of the [menu argument](20261228-growing-menus.md#disjoint-intervals-and-a-sieve),
with $\eta=\epsilon/40$. Here $n\asymp_{\epsilon,\rho} L$ or
$n\asymp_{\epsilon,\rho}L^{3/2}/\log L$ with Anderson. All marks lie
below $T^{1+\eta}$. On each second segment the same arithmetic input
excludes a raw period $T^{o(1)}$. The initial segments have length
at least $T^{1/2}$ and we use a final buffer of length $H+k$.

Call an unordered branching pair an edge only when both words occur
wholly in the window. Their number is bounded by the count of all
possible pairs. Put
$M_0=b^{3(k-1)}\binom b2$, $n_0=\lfloor n/M_0\rfloor$ and
$D_*=\lfloor\eta n_0\rfloor$. For each edge $e$ and prime power
$q=p^j\le H$, minimize the affine dimension $d_{q,e}$ over all
multiples $m\le H$ of $q$, phases, codes detecting $e$, and deletion
of at most $D_*$ blocks. We prove that some one edge satisfies
$$
 d_{q,e}>0\ \text{for all }q,\qquad
 \sum_{q:\ d_{q,e}\le D_*}\frac{\log p}{d_{q,e}}
                       \le (1+\epsilon/8)L .                     \tag{1}
$$
This gives the assertion by the prime number theorem, since the log
sum of primes with $d_{p,e}\le d$ is at most $(1+\epsilon/8)dL$.

Assume (1) fails for every edge. Fix a minimizing witness
$(m,f,u,A)$ for every $(q,e)$ with $d_{q,e}\le D_*$, recording the
length, code, phase and affine space. Write $d_w=d_{q,e}$ for a
witness $w$. The codes with $d_w=0$ span a space $F_0$. Give all
other witnesses weight $\omega_w=(\log p)/d_w$.

Start with the span of all chosen codes. Repeatedly replace it by
a proper subspace containing $F_0$ if the discarded positive-weight
witnesses cost at most $L/(4s)$, charging at each $q$ the **maximum**
discarded weight there, or zero. Retain the witnesses in the resulting
space, taking their span at each step. After at most $s$ steps the
terminal space $F$ still detects each edge. Indeed a zero-dimensional
witness survives, or the initial weight for that edge exceeded
$(1+\epsilon/8)L$ and the cost bounds its losses. Every proper
subspace of $F$ containing $F_0$ misses witnesses of cost greater than
$L/(4s)$.

Take a basis of $F$ among retained codes and write $Y_i$ for their
vector of outputs. Every retained code is a scalar projection of $Y$.
Knowing the previous $k-1$ raw digits and the next $k$ vectors
including the current one determines the current digit at every
center with its word wholly in the window. Otherwise
the two possible words give an edge detected by no member of $F$.

## A long recurrence of the coded vectors

In each initial segment take a clean stretch of length
$X=\lfloor T^{1/(1000s)}\rfloor$ with buffers of $H$ digits,
free of all exceptional blocks of all witnesses. Only polylogarithmically
many positions are excluded. Put $B=\lceil H^{1000s\log H}\rceil$.
The stretch contains $\lfloor\sqrt X\rfloor$ consecutive positions
obeying one common scalar recurrence of order at most $B$, including
order zero for an identically zero vector.

Here are the changes to the [vector rank descent](20261228-local-encoding.md#rank-descent-for-several-encodings)
that establish this claim. Otherwise choose vector words of length
$10B+H$ with nonrecurrent core $[2B,8B)$, one in each disjoint
piece of length $2\lfloor\sqrt X\rfloor$. As in that argument,
successive recurrent cores would have the same two-sided extension
by their product recurrence on the overlap. There are
$X^{1/2-o(1)}$ available starts. Use the same ranks of prefixes
of length $10B-\deg R$ after filtering by $R$, beginning at $R=1$.
The vector rank $D$ stays positive. For a scalar trial supported
on shifts divisible by $m$, each pivot after the first $m$ indices
is a pivot for at most $d_w+1$ alignment classes modulo $m$.
Consequently at most $4(d_w+1)$ classes have more than half its
positive scalar rank if that rank exceeds $4H$ or if the first
$m$ outputs vanish.

* While $D>4sH$, scalar ranks below $D/s$ do not supply a basis.
  Their span together with $F_0$ is still proper, since each
  zero-dimensional witness has rank at most $H$ by periodicity
  on the clean stretch. The other witnesses thus have cost
  above $L/(4s)$. Test coverage by the high-rank classes on these
  witnesses. A failure to cover half the list permits restriction
  to a low class of relative size at least $1/(2H)$, decreasing
  $D$ by at least $D/(2s)$.
* Once the unfiltered rank is at most $4sH$, initialize $R$ to
  the product of $z^m-1$ for a basis of the zero-dimensional
  witnesses, or 1 for an empty basis. All projections in $F_0$
  now vanish. For each positive-weight retained witness take a
  nonzero trial in powers $z^{mj}$, $0\le j\le\deg R+4sHm$,
  divisible by $R$ and killing the first $m$ scalar outputs.
  Divisibility and vanishing impose at most $\deg R+4sHm$
  equations by the unfiltered rank bound. If scalar trial ranks
  below $D/(2s)$ together with $F_0$ span $F$, multiply the trials
  for a basis modulo $F_0$, keeping $R$ as a divisor. The resulting
  vector rank is less than $D/2$. Otherwise the qualifying witnesses
  cost more than $L/(4s)$. A failure of coverage as above decreases
  $D$ by at least $D/(4s)$ since each trial projection factors
  through the current vector output.

The list loss in the first stage is $(2H)^{O(s\log B)}=X^{o(1)}$.
In the second stage there are at most $20s\log H$ restarts for
large $H$, with loss at most $2H$ per restart and degree plus one
growing by at most $H^6$ per step. The initial degree is at most
$sH$, so the trials fit below $B$. Thus coverage must succeed.
At each $q$ choose a qualifying witness of largest weight if any.
At least half the remaining $J=X^{1/2-o(1)}$ starts occupy at most
$4(d_w+1)\le8d_w$ classes modulo $m$, hence modulo $q$.
Counting ordered distinct pairs as in [rank sums](20261228-rank-sum.md)
bounds their cost by
$$
              32\left(\log X+\frac{\sum_{q\le H}\log p}{J}\right)
                        < L/(4s).
$$
Indeed each pair pays at most the logarithm of its distance over
all prime powers. This contradiction proves the claim.

## Shrinking the period before decoding

Extend the recurrence in both directions. The extension stays in
the original alphabet of at most $s$ vectors. To see this, project
generically to a scalar taking distinct values on all distinct vectors
in the alphabet and the countable extension, avoiding countably
many proper hyperplanes. The product polynomial vanishing on the
projected alphabet vanishes along the entire scalar sequence by the
invertible tensor-power argument of local encoding since
$(B+1)^s<\lfloor\sqrt X\rfloor$. Finite alphabet and invertibility
now give periodicity. Each retained projection has all its blocks
at its witnessing alignment in $A$, everywhere on the extension.
Indeed affine equations evaluated on those blocks obey recurrences
of order at most $B+1$ by the augmented state, and vanish on
that many consecutive blocks inside the clean recurrence stretch.

Write the periodic extension as a finite Fourier sum
$\sum_\lambda v_\lambda \exp(2\pi\mathrm i\lambda t)$ at index $t$,
with nonzero vector coefficients and frequencies in $\mathbb Q/\mathbb Z$.
There are at most $B$ frequencies by the recurrence. The aim is a
period $T^{o(1)}$, which finite alphabet alone at order $B$ need
not supply.

Call a prime power $r\le H$ heavy if the sum of weights of retained
positive-weight witnesses with $r\mid m$ is at least $L/(8s)$,
now **summing** witnesses at the same $q$. Then
$$
                 \sum_{r\ {\rm heavy}} r\ll_s H(\log H)^2/L .
$$
Indeed for $r$ a power of $\ell$, witnesses indexed by powers of
$\ell$ contribute at most $M_0\log H=o(L)$. For the others,
write $m=p^a c$, $(p,c)=1$. All relevant $r$ divide $c$, so their
sum per witness is at most $c(1+\log c)$ by the divisor sum, with
$c\le H/q$. Sum using $\omega_w\le\log p$ and
$\sum_{p^j\le H}(\log p)/p^j=O(\log H)$, the latter obtained by
counting factors of $H!$.

Let $P$ be the lcm of the heavy powers and the lengths of a basis of
zero-dimensional witnesses. There are $O_s(\sqrt{H/L}\log H)$ heavy
powers by distinctness, so
$\log P\ll_s\log H+\sqrt{H/L}(\log H)^2=o(L)$.
The zero-dimensional projections have periods dividing $P$.
Write $S$ for the frequencies with $P\lambda\ne0\bmod1$ and $R=|S|$.

For each $\lambda\in S$, the kernel on $F$ of projection at its
coefficient $v_\lambda$ is proper and contains $F_0$.
Hence witnesses detecting the coefficient have weight above $L/(4s)$.
At each witness of length $m$ filter by
$E^{\operatorname{lcm}(P,m)}-1$ with $E$ the unit shift. This kills
all frequencies outside $S$. For the given $\lambda$ some prime power
in its order fails to divide $P$. The filter can kill it only if
that prime power divides $m$, costing less than $L/(8s)$ by the
definition of heavy, or nothing if the power exceeds $H$.
Thus **each** frequency in $S$ remains detected with total weight
at least $L/(8s)$.

Fix one positive-weight witness. Let $S_w\subseteq S$ be its detected
surviving frequencies. Group them by equal $m\lambda\bmod1$.
Sampling the filtered projection in blocks at the witnessing alignment
shows that the vectors
$$
      \sum_{\lambda\ {\rm in\ group}}
          c_\lambda(1,z_\lambda,\ldots,z_\lambda^{m-1}),
              \qquad z_\lambda=\exp(2\pi\mathrm i\lambda)
$$
all belong to the complexified direction space of $A$.
Indeed the filter subtracts two aligned blocks and the distinct
group multipliers $z_\lambda^m$ can be separated by Vandermonde
inversion along successive blocks. All $c_\lambda$ are nonzero.

Write again $m=p^a c$, $(p,c)=1$, and $q=p^j\mid m$.
For $p^a\ge2(d_w+1)$ at most $d_w$ groups have size at most $2c$.
Otherwise $d_w+1$ such vectors would be independent by Vandermonde
on at most $2c(d_w+1)\le m$ distinct frequencies. Each larger group
has at most $c$ elements with no other group member differing by
a rational of $p$-power order, since a fiber of multiplication by
$m$ is a translate of a cyclic group of order $p^a c$.
Let $N_p$ count the elements of $S$ with another element of $S$
differing by a nonzero rational of $p$-power order. We have
$$
                     |S_w|\le 2c d_w+2N_p .
$$
Witnesses with $p^a<2(d_w+1)$ have total weight $O_s(\log H)$,
since $1/d_w\le3/q$ there.

Finally $\sum_p N_p\le R\log_2 R$ for $R>0$. Indeed under the
uniform law on $S$, the expected base-two logarithm of the number
of choices for the $p$-primary component with the others fixed
is its conditional entropy, at least $N_p/R$. Sum these entropies
by the chain rule, since conditioning on all other components only
reduces entropy. Only finitely many components occur. Summing the
last display against the weights, using $c\le H/q$ and at most
$M_0\log H$ weight per prime, gives
$$
 R L/(8s)\ll_s R\log H+ H\log H+R(\log H)\log(2R).
$$
Since $R\le B$ and $\log B=O_s((\log H)^2)$, this gives
$R\ll_s H\log H/L$.

The difference $Y_{i+P}-Y_i$ has precisely these $R$ frequencies
and at most $s^2$ vector values. Its shifts span dimension at most
$R$ over the reals. Restriction to some $R$ scalar coordinates is
injective on this span, and each coordinate takes at most $s^2$
values across the shifts. Thus the rational dimension of their
span is at most $s^2R$. There is a rational annihilator of degree
at most $s^2R$. If $\mathcal D$ lists the distinct orders of these
frequencies, its cyclotomic factors imply
$\sum_{m\in\mathcal D}\varphi(m)\le s^2R$. The maximal prime powers
in their lcm have totients summing to at most twice this, by
assigning each to an order containing it and using that factors at
least two have product at least their sum when there are two or more.
The only possible factor one is $\varphi(2)$. Thus the prime powers
sum to at most $4s^2R$, giving log lcm $O_s(\sqrt R\log(2R))=o(L)$
for $R>0$. For $R=0$ the difference vanishes. Together with $P$
this proves that $Y$ has a period $T^{o(1)}$.

## Returning to the original digits

The previous $k-1$ raw digits and the position in this short period
give at most $b^{k-1}T^{o(1)}$ states. While the next $k$ vectors
remain in the stretch, every realized state determines the current
digit and the next state. There is therefore a repeated
state within the first half of the long recurrence stretch. Cycling
between those occurrences gives a valid periodic raw prediction
which agrees throughout the second half of that stretch except
possibly at its final $k-1$ positions.

Mark the first failure $t$ after the guaranteed agreement, which
may occur in those last $k-1$ positions and must occur by the end
of the second segment. The actual and predicted words centered
at $t$ both occur in the interval. Indeed an earlier copy of the
predicted word fits inside the agreement stretch by short periodicity.
Some one edge $e$ occurs in this way at at least $n_0$ marks.
For each original witness for this edge, shift the marks by the
same $j\in[0,k-1]$, the first index at which its code detects the
edge. This does not change differences of positions. Discard at
most $D_*$ intervals containing a complete exceptional block.
At the surviving shifted marks the predicted aligned block lies in $A$ by the
[first-failure argument](20261228-aligned-rank.md#first-failures-detect-pivot-coordinates),
since the preceding half stretch contains more than enough complete
blocks for the short period and the memory buffer. The original and
predicted blocks first differ at the shifted mark. Thus $d_w>0$ and these
marks occupy at most $d_w$ residues modulo $m$, hence modulo $q$.
This also excludes every zero-dimensional witness for this edge.

Counting ordered pairs of marks, each indicated $q$ contributes
at least $((1-\eta)^2-d_w/n_0)/d_w\ge(1-3\eta)/d_w$ after
normalization by $n_0^2$, using just $n_0$ of the marks.
The first-failure bound gives
$(1+\eta)L/(1-3\eta)\le(1+\epsilon/8)L$ in (1), a contradiction.
