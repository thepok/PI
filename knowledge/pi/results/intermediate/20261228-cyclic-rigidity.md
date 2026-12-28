# Sharp recurrent word counts for simultaneous tails

**Label** — `proof sketch`. Let $s\ge2$ and let $X$ consist of all
limits of one-sided decimal digit tails along starts tending to infinity.
Its length-$n$ words are exactly the recurrent words. Write $p(n)$ for
their number, $T$ for the shift, and $F$ for the image of $X$ on the
circle under decimal evaluation. As in
[simultaneous tails](20261227-simultaneous-tails.md), suppose
$$
 \{(x_i-x_0)_{1\le i<s}:x_0,\ldots,x_{s-1}\in F\}=\mathbb T^{s-1}.
                                                               \tag{1}
$$
Put $b=10^{1-1/s}$, $h=\log b$, using natural logarithms. Then
$$
                 C=\liminf_{n\to\infty}p(n)b^{-n}\ \ge\ s.       \tag{2}
$$
This is sharp. At equality $X$ contains one of the following systems,
including all its cyclic shifts. There are $s$ slots repeated cyclically,
with all digits allowed except for either

* one slot fixed to a single digit, or
* two distinct slots with respective alphabets $A,B$ of sizes 2 and 5,
  with every residue modulo 10 represented exactly once as $a-d$
  for $a\in A,d\in B$.

Every sequence respecting these slots belongs to $X$. Extra sequences
can also occur. In the equality case we give the sharp
simultaneous lower bounds for **every** $p(n)$ below. In particular
every word through length $\lfloor(s-1)/2\rfloor$ recurs. Even
$C\le s+10^{-6s}$ forces this last conclusion and
$$
      \liminf_{n\to\infty,\ s\nmid n}p(n)b^{-n}>s+0.19.          \tag{3}
$$
It follows unconditionally under (1) that the lower limit off multiples
of $s$ exceeds $s+10^{-6s}$. These slack constants are not optimized.

All claims about $\pi$ here are conditional on (1), for instance from
test 1 of the linked note. The extremal examples pass that test at
every large level and still miss a word. The argument generalizes
[difference rigidity](20261227-difference-rigidity.md). Finite
information in the remote future replaces the eigenfunction argument.

## An independent product after conditioning on finitely many phases

As in the linked notes, covering by length-$n$ cylinders and
submultiplicativity give $p(n)\ge b^n$. Assume $C$ finite, so the
topological entropy is $h$. Choose an ergodic invariant lift $\lambda$
on $X^s$ of Haar on the right of (1). Indeed, lift successive uniform
meshes and take a weak limit, then a limit of shift averages. An extreme
invariant lift is ergodic since Haar is ergodic for multiplication by
10. Haar is also ergodic for every positive power by the independent
digit description.

Write $\mu_i$ for the ergodic marginal laws and $W_i$ for their
length-$n$ prefixes. Each joint prefix under $\lambda$ has probability
at most $(2\cdot10^{-n})^{s-1}$ by its image under (1), including
endpoint aliases. Thus
$$
 snh-(s-1)\log2\ \le\ H_\lambda((W_i)_i)
       \ \le\ \sum_i H_{\mu_i}(n)\ \le\ s\log p(n).
$$
All marginal entropy rates are $h$. The relative entropy against the
product on prefix partitions is the gap between the joint entropy and
the sum. It is nondecreasing and bounded along a subsequence, so
$\lambda\ll\bigotimes_i\mu_i$. Indeed, grouping into any cylinder
union $E$ and its complement bounds
$\lambda(E)\log(1/(\bigotimes_i\mu_i)(E))$ by the relative entropy
plus $\log2$. Approximation by cylinder unions for the sum of the
measures proves the assertion.

For each marginal $\mu$, $H_\mu(n)-nh$ increases to a limit at most
$\log C$, since stationary entropy increments decrease to $h$.
Let $\mathcal T$ be the intersection of the completed sigma fields
of all digits after time $m$, over $m\ge1$. Every finite partition
$Z$ measurable in $\mathcal T$ has entropy at most $\log C$.
Indeed its mutual information with the first $n$ digits is bounded by
the mutual information of those digits with the entire suffix after $n$,
which equals
$$
  \lim_{m\to\infty}(H_\mu(n)+H_\mu(m)-H_\mu(n+m))=H_\mu(n)-nh.
$$
Now let $n$ tend to infinity. Both information limits follow by
approximating finite partitions by finite digit tests.

The shift preimage acts on $\mathcal T$ as an automorphism modulo null
sets. Indeed the completed suffix fields are the ranges of successive
preimages, and preimage is injective on the measure algebra. Hence
$\mathcal T$ is a finite cyclic partition. To see this, an atomless
part of positive mass would allow finite partitions of arbitrarily
large entropy by equal subdivision. An atom has translates of equal
mass forming one finite orbit of full mass by ergodicity. Call the
conditional laws on these atoms the phases of $\mu$.

The remote future of the product is the product of the remote futures.
Conditional expectations onto the suffix fields act on simple tensors
by taking the individual conditional expectations. Pass to the limit
in $L^2$ by decreasing orthogonal projections and use density.
Consequently any product of phases of the $s$ marginals is ergodic
for the simultaneous shift to a common multiple of the cycle lengths.
Indeed an invariant event on that phase product, extended by the empty
set on the other phase products, is invariant modulo product null sets
for this power. It is thus measurable in the remote future and constant
on the phase product.

On every phase tuple of positive $\lambda$-mass, the conditional law
is therefore the independent product, by invariance under the same
power and absolute continuity (apply the pointwise ergodic theorem).
Its difference projection is Haar by the same reasoning, since that
projection is dominated by a constant times Haar. No two coordinates
of this tuple can have the same phase law. The difference of any
two coordinates is a surjective linear projection of the Haar
difference vector and is itself Haar. Otherwise their difference
has Fourier coefficients equal to the squared moduli of the Fourier
coefficients of this law under decimal evaluation. Haar difference
would force the law to project to Haar, contradicting $h<\log10$.

## Counting the phases

Collect all phases of the distinct marginal laws, counting identical
laws just once. They are mutually singular by ergodicity of distinct
marginals and disjointness of phases within each marginal. Write
$r$ for their count, $\nu_i$ for the phases, $\tau$ for the shift
permutation, and $H_i(n)$ for prefix entropies. The preceding argument
gives $r\ge s$. Put $a_i(k)=H_i(k)-H_i(k-1)$. Since
$a_i(k+1)\le a_{\tau i}(k)$ by dropping conditioning, the limits
$$
          h_i=\lim_{k\to\infty}a_{\tau^{1-k}i}(k)
$$
exist from above. Their average on each cycle equals $h$, because
the uniform mixture on that cycle is the corresponding marginal and
mixing finitely many laws changes average entropy by a bounded amount.
In particular
$$
 H_i(n)\ge\sum_{j=0}^{n-1}h_{\tau^j i},\qquad
 E_n=\frac1r\sum_i H_i(n)-nh
      \quad\text{is nonnegative and nondecreasing}.
$$
For any weights $w_i$, the entropy of the prefix of the mixture is
$H(w)+\sum_i w_iH_i(n)-o(1)$ uniformly in the weights. Indeed one
can classify the phase with error tending to zero under each law by
approximating disjoint full-measure sets by cylinders. Thus the
conditional entropy of the phase tends uniformly to zero. Uniform
weights and weights proportional to $\exp(H_i(n))$ give respectively
$$
 C\ge r\exp(\sup_n E_n),\qquad
 p(n)\ge(1-o(1))\sum_i\exp(H_i(n)).                              \tag{4}
$$
This proves (2). When $C<s+1$, every occupied tuple uses all $s$
phases exactly once. In particular the independent difference of any
two distinct phases is Haar.

## Cyclic masks at equality

When $C=s$, all $E_n$ vanish, so all entropy increments equal their
individual lower bounds. The digits in each phase are independent,
with successive laws given by its phase itinerary. On a cycle of
length $d$, the product of the first-digit alphabet sizes is at most
$b^d$ by the entropy of $X$, since all corresponding product sequences
belong to $X$. It is at least $b^d$ by the sum of the individual
entropies, with equality only at uniformity. As $10^{d(s-1)/s}$ is
an integer, $s\mid d$. Hence there is a single cycle.

For $1\le l\le5$ the Fourier transform at $l$ of each projected
phase is an infinite product. Factors after the first do not vanish
because at digit $j\ge2$ the points lie in an arc of length at most
$9l/10^j<1/2$ turns and the deviations from 1 are summable. Haar
difference for any two phases forces the product of their first-digit
Fourier coefficients, one conjugated, to vanish. By conjugacy the
difference of the uniform digits is uniform modulo 10.

Thus for each pair of distinct slots the product of alphabet sizes
is divisible by 10. At most one size fails divisibility by 2, and
at most one fails divisibility by 5. Every other slot is full. Since
all sizes multiply to $10^{s-1}$, the only possibilities are exactly
the two patterns stated above. In the two-slot case the digit
difference represents each residue once, so $|A\cap B|=1$.

## Sharp bounds at every length when C equals s

Write $n=ms+u$, $0\le u<s$, and $x=10^{-m}$. For the two-slot pattern
let $t$ count the cyclic windows of $u$ slots containing both
restrictions. For the one-slot pattern set $t=u$, as if both
restrictions were at the same slot. Then
$$
 \frac{p(n)}{10^n}\ge
 1-(1-x)^{s-2u+t}(1-x/5)^{u-t}(1-x/2)^{u-t}(1-x/10)^t.         \tag{5}
$$
Use the convention $0^0=1$. Indeed, choose a uniform length-$n$ word.
The $s$ events of respecting a given phase are mutually independent.
At each digit position the two possible restrictions from different
phases are independent because $|A\cap B|=1$. For a single fixed
slot the events concern disjoint positions. The individual phase
probabilities are $x,x/5,x/2,x/10$ with multiplicities as in (5).

The smallest right side occurs at $t=\max(0,2u-s)$ since
$(1-x)(1-x/10)\le(1-x/5)(1-x/2)$. This minimum is achieved for
every $n$ at once by putting the two slots $\lfloor s/2\rfloor$
apart on the cycle. Indeed the overlap size at distance $d$ is
$(u-d)_++(u-s+d)_+$. Take $A=\{0,1\}$ and
$B=\{0,2,4,6,8\}$. A single sequence respecting this pattern and
listing every allowed block of length a multiple of $s$ from a fixed
phase, in increasing lengths, has exactly the desired recurrent
language. Formula (5) holds with equality by counting its words,
giving $C=s$ along multiples of $s$. For every fixed residue $u$
the sharp lower limit in the equality case is
$$
       10^{u/s}\big(s-1.3u+0.4(2u-s)_+\big).                    \tag{6}
$$
This follows by expanding (5) to first order in $x$.

Every listed pattern can realize test 1 of simultaneous tails at every
large level. Use the same nonresonant offsets as the linked note and
round down to the $2H$-digit mesh. Place the $s$ rows in different
start residues modulo $s$. Add a common translation from right to left,
allowing carries and working modulo one. In each column either one
row requires a prescribed digit or two different rows require $A,B$.
The translation digit exists uniquely in the latter case because
$A-B$ represents every residue once. The errors in the differences
after restoring arbitrary tails are at most $2\cdot10^{-2H}$.
There is ample room in the dyadic bands to interleave a repeated
listing of all allowed blocks in the correct phase and fill the gaps
with legal digits. This gives (1) while the recurrent language is
exactly that of the pattern. A digit outside one restricted alphabet
cannot repeat for $s$ positions.

Equality need not exhaust $X$. In the spare gaps of this example put
one copy of such an excluded constant word per band, flanked by growing
runs of a digit legal in every slot. The additional recurrent words
of each length $n$ must meet one of these isolated copies against a
constant background. There are at most $n+s-1$ possibilities, so $C$
is unchanged.

## Explicit stability

Write $\delta=C-s\le10^{-6s}$ and $a=\log(C/s)\le\delta/s$.
By (4), $r=s$ and $E_n\le a$. Each first-digit law $P_i$ is within
$\sqrt{2\delta}$ in total variation of uniform on some set $A_i$.
Here are details. Sample the phase $I$ uniformly and an $n$-word
$W$ from it along a subsequence realizing $C$. Its mixture law has
relative entropy at most $a+o(1)$ against uniform on the $p(n)$ words,
by the mixture formula. Given the prefix of length $n-1$ and $I$,
write $Q$ for the last-digit law, $L$ for uniform on all allowed
continuations of that prefix. Then
$$
 \mathbb E D(Q\Vert L)\le a+o(1),\qquad
 \mathbb E D(Q\Vert P_{\tau^{n-1}I})\le a .
$$
For the first inequality use the chain rule against the uniform
word law and add at most $H(I\mid W_1,\ldots,W_{n-1})=o(1)$.
The second left side is $E_1-(E_n-E_{n-1})$.
Pinsker's inequality and the squared triangle inequality give expected
squared total variation between $L$ and $P_{\tau^{n-1}I}$ at most
$2a+o(1)$. Selecting a good prefix for each terminal phase and using
finiteness of the possible uniform laws proves the claim.

Set $k_i=|A_i|$. Coupling with disagreement $v\le\sqrt{2\delta}$
bounds $|H_i(1)-\log k_i|$ by $-v\log v+v+v\log9\le10^{-2s}$.
Since $\sum_i(H_i(1)-h_i)\le\delta$,
$$
      \sum_i|h_i-\log k_i|\le\epsilon=s10^{-2s}+\delta.
$$
In particular the integer $\prod_i k_i$ is $10^{s-1}$, as two
distinct integers up to $10^s$ have log gap at least $10^{-s}$.

For any phase the length-$j$ law has relative entropy at most
$j\delta$ against the product of its own marginals, by summing
the discrepancies over all phases to get $sjE_1-sE_j$. Thus its
total variation from the product of the uniform laws on the successive
$A_i$ is at most
$$
              (\sqrt{j/2}+j\sqrt2)\sqrt\delta.                  \tag{7}
$$
At $j=6$, replacing a phase by this uniform product and dropping
later digits changes its Fourier coefficient at $1\le l\le5$ by
at most $2(\sqrt3+6\sqrt2)10^{-3s}+10\pi\,10^{-6}<0.00006$.
The modulus of the product of uniform factors in positions 2 through
6 is at least $\prod_{j=2}^6\cos(45\pi/10^j)>0.15$. Thus for any
two phases one first-digit factor is below $0.0004$ in modulus at
each $l$, by their Haar difference. Fourier inversion modulo 10
gives discrepancy less than $0.001$ in each probability for the
difference of their independent uniform digits. The denominator
divides $k_i k_j\le100$, so the probabilities are exactly $1/10$.
The same alphabet classification follows as at equality.

There is just one cycle. Indeed on a cycle of length $d$ write the
product of alphabet sizes as $10^d/w$, where $w\in\{1,2,5,10\}$
by the classification. The entropy comparison gives
$|d\log10-s\log w|\le s\epsilon<10^{-s}$. Thus $10^d=w^s$ by
integer separation, forcing $d=s$.

The bound (7) for $1\le j\le2s$ is strictly less than $10^{-2s}$,
so every word allowed by the pattern through that length recurs.
In particular all words through length $\lfloor(s-1)/2\rfloor$
recur by (5), which on these lengths counts only the pattern itself.
For arbitrary $n=ms+u$, the lower bounds on $H_i(n)$ in (4)'s
derivation lose at most $\epsilon$ from the log word counts of the
corresponding pattern phases, since complete cycles have exact sum.
Thus (4) gives the bound (6) multiplied by $e^{-\epsilon}$ on each
residue. To verify (3), set $y=u/s$. The logarithm of
$10^y(1-1.3y+0.4(2y-1)_+)$ is concave on each half of $[0,1]$,
zero at the endpoints and $\log(0.35\sqrt{10})>0.10$ at the midpoint.
For $u\ne0$ the lower bound is therefore at least
$s\exp(0.20/s-\epsilon)>s+0.19$.
