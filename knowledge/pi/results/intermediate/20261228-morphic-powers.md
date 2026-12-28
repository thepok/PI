# Recurrent digits in powers of a base for morphic words

**Label** — `proof sketch`. Let $x$ be a non-eventually periodic morphic
word. Write $K_m$ for the number of length-$m$ words occurring infinitely
often at zero-based positions divisible by $m$. In a base-$b$ digit
stream these are the recurrent digits in base $b^m$.

* For every sufficiently large prime $p$, $K_p\gg_x\log p$.
  For every large $H$, at least $\gg_x H/\log H$ primes $p\le H$
  satisfy $K_p\gg_x\sqrt H$.
  In particular a morphic expansion in even one base excludes a
  witness to [MathOverflow 484996](https://mathoverflow.net/questions/484996).
* If the generating substitution has polynomial growth of degree $d$,
  then for every $m\ge2$,
  $$
           K_m\gg_x \frac{m}{(2d)^{\omega(m)}}=m^{1-o(1)},       \tag{1}
  $$
  where $\omega(m)$ counts distinct prime factors. Thus the lower bound
  is linear at prime sizes and at sizes with boundedly many prime factors.
  Constants may depend on the chosen morphic presentation.
* Under the arithmetic input of [shifted blocks](20261227-shifted-blocks.md#separation),
  the digits of $\pi$ in any fixed base disagree with each fixed
  exponentially growing morphic word at $\omega(\log N)$ positions
  in their first $N$ places. Thus **if** those digits are morphic,
  (1) holds for some $d\ge2$. The alternative that they are not morphic
  is left open. There is no unconditional new digit or word for $\pi$.

Compared to the [automatic bound](20261228-recurrent-menus.md#automatic-words),
the prime estimates now apply to arbitrary substitutions with
the same order on average. For context, [Smith, Theorems 3–5](https://arxiv.org/pdf/1903.09905#page=14)
characterizes polynomial growth by zigzag words, including the
multilinear case in degree at most two. [Graham, Theorem 1](https://hexagonmath.org/pdf/2612.00462v1#page=2)
treats a different complexity measure, the size of a dictionary for
factor decompositions. Neither result is needed in the proof.

## A finite list of recurrence sequences for all recurrent words

Write $x=\rho(\sigma^\infty(a))$ with a nonerasing substitution
$\sigma$, $\sigma(a)=au$, $u\ne\varnothing$, and a nonerasing output
morphism $\rho$. A coding is enough, but allowing variable-length
output makes normalization easy. If the original substitution erases,
first take a power killing every mortal letter, meaning every letter
whose image eventually vanishes. Project onto the surviving letters
after each substitution. This is nonerasing there, since a surviving
letter must have a surviving descendant. Use one full substitution
followed by the original coding as the new output on surviving letters.
The fixed point is unchanged after output, since the deleted letters
have empty image. The projected fixed point is infinite for the same
reason. The projected seed remains prolongable with unbounded length.
This normalization preserves polynomial degree and exponential growth,
since its emitted lengths are the original lengths at an arithmetic
progression of levels.

Retain only letters reachable from $a$. By taking a further fixed
power we may assume that every letter on a directed cycle occurs
in its own image, and that the first-letter and last-letter maps
are idempotent. Indeed take a sufficiently large multiple of all
cycle lengths and of the periods of both finite maps. The infinite
word is unchanged.

Put
$$
     \ell_n(w)=|\rho\sigma^n(w)|,\quad S_n=\ell_n(a),\quad
     v_n=\rho\sigma^n(u).
$$
Then $x=\rho(a)v_0v_1\cdots$ and $v_n$ starts at $S_n$.
For any fixed finite word $w$, prefixes and suffixes of any fixed
length of $\rho\sigma^n(w)$ stabilize, truncating if the word is
shorter. For prefixes before output, induct on the requested length.
For a letter $c$ write $\sigma(c)=f z$ where $f$ is the first
letter. By idempotence $\sigma(f)$ starts with $f$. Its iterates
are nested and either grow unboundedly, or $\sigma(f)=f$ by
nonerasing. In the latter case the remaining shorter prefix comes
from $\sigma^{n-1}(z)$. Concatenation gives the assertion for words.
Suffixes work in reverse, and nonerasing output preserves stabilization.
In particular $|v_n|\to\infty$, since otherwise a bounded subsequence
of the nondecreasing $|\sigma^n(u)|$ would force stabilization of
$v_n$ and ultimate periodicity.

**Claim.** There is a finite list of eventually strictly increasing
integer linear recurrence sequences $T(n)$, independent of the word
sought, such that every recurrent word $W$ starts at
$$
                         T(n)+c_W                                \tag{2}
$$
for all sufficiently large $n$, for some member of the list and an
integer $c_W$. Each member can be taken between $S_n$ and $S_{n+1}$.

If $W$ crosses the boundary between $v_n$ and $v_{n+1}$ infinitely
often, fix one recurrent split. Stabilization gives (2) with
$T(n)=S_{n+1}$. Otherwise $W$ occurs inside $v_n$ infinitely often.
Examine $v_n$ as the concatenation of the images
$\rho\sigma^{n-j}(c)$ of the letters $c$ of $\sigma^j(u)$, starting
at $j=0$.

* If the occurrence crosses some fixed boundary on infinitely many
  levels, fix a split there. For the prefix $w$ to its left in
  $\sigma^j(u)$ take $T(n)=S_n+\ell_{n-j}(w)$. The whole left
  suffix and right prefix needed for the split stabilize.
* Otherwise select a letter occurrence whose image contains $W$
  infinitely often. If this letter $c$ has no self-loop, pass to
  the next level of descendants. One can work inside that letter
  alone, retaining the prefix before it in the ambient word.
  A path through letters without self-loops cannot repeat a vertex
  by normalization. Thus the descent depth $j$ is bounded by the
  alphabet size.
* At a letter with $\sigma(c)=l c r$ fix one such self-copy.
  Let $w$ precede this letter in $\sigma^j(u)$. Some fixed image
  $\rho\sigma^s(c)$ contains $W$. Every higher image contains this
  image via the chosen self-copy. Its offset inside
  $\rho\sigma^{n-j}(c)$ is $\sum_{i=s}^{n-j-1}\ell_i(l)$.
  Accordingly take
  $$
        T(n)=S_n+\ell_{n-j}(w)+\sum_{i=0}^{n-j-1}\ell_i(l),
  $$
  absorbing the omitted initial sum and the position in the fixed
  image into $c_W$.

The internal choices have $S_n\le T(n)<S_{n+1}$ since each denotes
a proper boundary or a letter start. Thus they are strictly increasing
where defined. There are finitely many choices of all data except
the absorbed constants and the threshold. Each $\ell_n$ is computed
from a fixed integer incidence matrix. Sums and fixed shifts still
satisfy an eventual monic integer linear recurrence by Cayley–Hamilton.
This proves the claim.

## From starts to aligned blocks

At each $m\ge2$ some recurrent length-$m$ word $W$ has no period
$\le m/2$. Otherwise consecutive windows on a tail have periods
$d,e\le m/2$. For $d\ne e$ their overlap of length $m-1\ge d+e$
forces their periodic continuations to agree, by comparing positions
$d$ apart over $e$ consecutive sites. Equal periods need only $d$
common sites. Either way the tail would be periodic.

By the [crossing argument](20261228-recurrent-menus.md#counting-starts-by-residue-classes),
this $W$ starts in at most $4K_m+1$ recurrent residues modulo $m$.
Thus it suffices to count residues in (2). The offset does not
change their cardinality.

For every sequence on the finite list, discard an initial segment
and remove all factors of the variable from its recurrence polynomial.
We obtain a recurrence with nonzero constant coefficient. Its companion
matrix is invertible modulo every prime outside a fixed finite set.
Hence modulo such primes the sequence is purely periodic from a fixed
cutoff, since the state space is finite and the transition is bijective.
Its first $t$ terms from this cutoff are distinct integers bounded by
$\exp(O_x(t+1))$. Taking $t=\lfloor c_x\log p\rfloor$ with small $c_x$
gives $t$ distinct residues, all recurring beyond any threshold in (2).

For the second prime estimate multiply the positive pair differences
of those $t$ integers, over every sequence on the finite list.
The logarithm of this product is $O_x(t^3)$. A prime yielding
fewer than $t/2$ distinct residues on even one sequence divides
at least $t/2$ factors, counting multiplicity. Indeed a residue
occupied $j$ times contributes $\binom j2\ge j-1$ equal pairs.
The total log weight of these primes is $O_x(t^2)$. With
$t=\lfloor c_x\sqrt H\rfloor$ and $c_x$ sufficiently small, this
is at most $H/4$. The elementary bound $\sum_{p\le H}\log p\ge H/2$
for large $H$ leaves $\gg H/\log H$ primes with enough distinct
residues, even after excluding the finite exceptional set.
This proves both estimates.

## Polynomial growth

The directed graph counts letter occurrences with multiplicity.
If any reachable strongly connected component contains two outgoing
edges from a single vertex within the component, then from that
vertex there are two distinct closed walks of the same positive
length, by returning and repeating to equalize lengths. Concatenation
gives exponential growth. Otherwise all cyclic components are
simple cycles, hence single self-loops after the normalization above.
The incidence matrix is triangular up to reordering, with diagonal
entries zero and one. Consequently all $\ell_n(w)$ are eventually
polynomials in $n$, by Cayley–Hamilton and finite differences.
In this case $S_n$ has degree $d\ge2$ since
$S_{n+1}-S_n=|v_n|\to\infty$. Each recurrence in (2) is then eventually
a polynomial $F(n)$ of the same degree $d$, with the same leading
coefficient as $S_n$ by the bounds $S_n\le T(n)\le S_{n+1}$.

It suffices to bound the image modulo $m$ of $G=d!F\in\mathbb Z[X]$.
Integrality follows from the integer values on all sufficiently large
integers by Newton interpolation at consecutive nodes. Every residue
of $G$ is realized infinitely often on the tail, and multiplication
by $d!$ cannot increase the residue count for $F$. Put $A$ equal to
the leading coefficient of $G$.

For $p\ge2d$ with $p\nmid d! A$, at least $p-d+1$ residue classes
have nonzero derivative. Among these take at least $p/(2d)$ distinct
image values by the degree bound. Each such value lifts to every
value above it modulo $p^j$, by varying the next digit of the input
and using the unit derivative. This gives at least $p^j/(2d)$ values.
For the remaining finitely many primes put $t=v_p(d!A)$. At some
$i=0,\ldots,d-1$ we have $v_p(G'(i))\le t$ since the $(d-1)$st
difference of $G'$ is $d! A$. For distinct $y,z\equiv i\bmod p^{t+1}$,
the divided difference $(G(y)-G(z))/(y-z)$ agrees with $G'(i)$
modulo $p^{t+1}$. This gives at least $p^{j-2t-1}$ values modulo
$p^j$ by taking inputs distinct modulo $p^{j-t}$ in that class
when $j>2t+1$. The smaller exponents are trivial. The Chinese
remainder theorem now proves (1), absorbing a fixed constant for
the exceptional primes. Here $\omega(m)=o(\log m)$ follows from
$m\ge\omega(m)!$.

## Exponential growth and the digits of $\pi$

Fix an integer base $b\ge2$. The only arithmetic input is that for
every fixed $C$, all length-$L$ blocks of $\pi$ beginning at positions
$0\le i\le CL$ are pairwise distinct for sufficiently large $L$.
This follows from [Darling, Theorem B](https://hexagonmath.org/2612.03455v1)
as in [shifted blocks](20261227-shifted-blocks.md#separation), using
the two coefficients $\pi,\pi$ and inputs $b^i,-b^j$ with $i\ne j$.
Their parts prime to the set of primes dividing $b$ are both one.
Equal blocks would give $\|(b^i-b^j)\pi\|\le b^{-L}$, contradicting
the estimate with a sufficiently small fixed exponent.

Suppose $S_n$ grows exponentially. We have $S_n\gg\lambda^n$ for some
$\lambda>1$ by the closed-walk argument and nonerasing, and
$S_{n+1}/S_n$ is uniformly bounded because a single substitution
has bounded expansion per letter. Thus for some $\delta>0$ a positive
proportion of the first $J$ indices satisfy
$S_{n+1}\ge(1+\delta)S_n$ for every large $J$, by summing logarithms.
At these indices $|v_n|\ge\delta S_n$.

Choose $h$ so large that every letter in $\sigma^h(u)$ occurs
infinitely often in $\sigma^\infty(a)$, by discarding all the
finitely occurring letters. Since $\sigma$ is nonerasing and output
lengths per letter are bounded above and below,
$|v_{n+h}|\gg |v_n|$. Thus at each selected $n$ some infinitely
recurring letter $c$ has $\ell_n(c)\gg S_n$. For each such letter
fix two occurrences strictly after the seed within a common prefix
$\sigma^R(a)$. Applying $\rho\sigma^n$ gives two identical blocks of
length $\gg S_n$ in $x$ at distinct starts in $[S_n,C S_n)$, both
ending by $C S_n$ for some fixed $C$.

For any fixed mismatch budget $D$, if this interval has at most $D$
disagreements between $x$ and the digits of $\pi$, at most $2D$
relative sites in the two blocks are affected. A common contiguous
subinterval of length $\gg_D S_n$ remains equal, contradicting the
arithmetic input for large $n$. Therefore the mismatch count on
these intervals tends to infinity. Among the selected indices with
$n\le c\log N$ for small $c>0$, all intervals end by $N$.
Consecutive selected scales grow by a factor at least $1+\delta$,
so retaining every sufficiently large fixed number of steps gives
$\gg\log N$ disjoint intervals. This proves the claimed prefix
mismatch count.

The comparison extends beyond linear factor complexity. For example
$\sigma(0)=001$, $\sigma(1)=1$ gives a fixed word in which the run
after zero number $j\ge1$ has $\nu_2(j)$ ones, by substitution.
For large $k$ choose any $\lceil k/4\rceil\le r\le\lfloor k/2\rfloor$
and place a complete run of $r$ ones bounded by zeros at any of
$\gg k$ offsets inside a length-$k$ window. Such runs occur
arbitrarily late. No other run of length at least $\lceil k/4\rceil$
can meet this window, since the corresponding zero indices are at
least $2^{\lceil k/4\rceil}$ apart. The run length and offset
distinguish $\gg k^2$ recurrent words.
