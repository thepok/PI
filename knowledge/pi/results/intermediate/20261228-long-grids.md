# Robust aligned rank through a constant fraction of a short window

**Label** — `proof sketch`. Use the zero-based digits and the conventions
of [branch grids](20261228-branch-grids.md). Fix a base $b$, memory
$k\ge1$, real codes $f$ on all $s=b^k$ contexts ending at the current
position, and integer rank cutoff $D\ge1$. Put $K=s^D$. Also fix
$g,r\ge k-1$ and $\ell=g+1+r$. Branching words on $[-g,r]$ agree
at negative indices and differ at zero. A code detects the pair if
its outputs differ somewhere at $0,\ldots,r$.

In an interval $I$ of length $X$, call a length $1\le m\le H$ bad
for a code if at some phase the complete aligned coded $m$-blocks
have affine dimension $\le D$ after at most $E$ deletions. Require
all contexts used by a block to fit in $I$. Use the following
hypothesis with large $R$ and fixed $\alpha>0$.

* There are $n\ge C(E+1)$ disjoint packets in $I$. Each has a core
  of length at least $R$ with at least $4H+k+\ell$ extra places
  on either side. Each raw core excludes every nonzero homogeneous
  linear recurrence of degree at most $\alpha R$ holding wherever
  it fits. Zero end coefficients are allowed. Take $H\le cR$.

Here $C$ is sufficiently large, $c$ sufficiently small, and all
implicit constants may depend on the fixed parameters including
$\alpha$. Then the following hold simultaneously.

1. There is a linear space $F\subset\mathbb R^s$ containing the
   constants and **no** nonconstant affine function of the digits.
   All bad lengths for **all** $f\notin F$ divide a single integer
   $L\le X^{O(1)}$. Such codes have positive dimension at every
   length through $H$ after any allowed deletions at any phase.
   In particular $\operatorname{codim}F\ge k$ and there are $k+1$
   affinely independent word labels with indicators outside $F$.
2. There is one branching pair with both words occurring together
   in $\gg n$ packets. For **all** detecting codes, every bad length
   divides that same $L$ or is a multiple of one of $O(1)$ integers
   $\gg R^{1/t}$, where $t=\max(1,s-k-1)$. For $k=1$, $g=r=0$ one may take
   $t=\lfloor\log_2 b\rfloor$. Dimension zero is excluded through
   $\min(H,c'R^{1/t})$ for a sufficiently small fixed $c'>0$.

Thus the first exception count is $\exp(O(\log X/\log\log X))$.
The branch costs at most an additional $O(HR^{-1/t})$. In either
statement all good lengths work for all phases and all deletions at
once. These bounds extend the length range and shorten the window,
with a weaker lcm constant than in the weighted small-range theorem.

## One long word tested at every smaller length

For each equality partition $P$ of the context alphabet, use the
canonical class stream $y^P$ with distinct integer labels. At every
length bad for any code of this partition choose one witness, preferring
dimension zero. Outside its $E$ exceptions the aligned blocks of
$y^P$ take at most $K$ distinct values. Indeed an affine space of
dimension $\le D$ projects injectively onto at most $D$ coordinates
and letterwise relabeling preserves equality.

Read the bad lengths of this partition in increasing order. Stop at
the first $M$ with a zero-dimensional witness or with
$$
      \log\operatorname{lcm}\{m\le M:m\text{ bad for }P\}
                       >400K\log X .
$$
Call $P$ selected if such $M$ exists. The lcm of all entries strictly
before stopping, including all entries for partitions never selected,
is at most $X^{O(1)}$ since there are finitely many partitions.
Use this as $L$. Its divisor bound follows by splitting primes at
$\sqrt{\log X}$. The small primes contribute $O(\sqrt{\log X}
\log\log X)$ to the logarithm of the divisor count, the remaining
exponents sum to $O(\log X/\log\log X)$.

We claim that for every selected partition, on all but $O_K(E+1)$
cores the class stream is periodic with primitive period $d\le M$,
taking at most $K$ possible values of $d$ among these cores. For a
zero-dimensional witness every core without an exceptional aligned
block meeting it repeats a single $M$-template, so the claim follows.

Otherwise fix a length-$M$ word $W$ of least period $>M/8$.
Count its starts having at least $2M+k$ extra positions on either
side inside $I$. They are spaced by more than $M/8$. For each
witness length $m\le M$, choose **one subword of $W$** of length
$m$ and least period $>m/8$. Such a word exists. Otherwise consecutive
$m$-windows extend periodically with periods $\le m/8$, and their
overlaps force one extension for all of $W$. Two periodic extensions
of periods $d,e$ agreeing on $d+e$ positions coincide, by propagation
with the product of their two difference operators.

Discard starts whose chosen subword meets any exceptional block at
this $m$. Each such block costs at most $25$ starts by spacing.
The remaining starts occupy at most $40K$ residue classes modulo $m$.
Indeed inside one template occurrences of the subword $V$ are spaced
by more than $m/8$. For crossings choose for each observed split
$j\in[1,m-1]$ one realizing pair $A,B$ of templates, with $j$
letters in $A$. Group splits into at most nine intervals of diameter
$\le m/8$. Within each group a split is first for its $B$ or last
for its $A$. Otherwise a split $j-d$ using the same $B$ gives
period $d$ on $V[j-d,m)$, and a split $j+e$ with the same $A$
gives period $e$ on $V[0,j+e)$. Their overlap forces one extension,
contradicting the period of $V$. This costs at most $2K$ splits
per group. The chosen shift from $W$ to $V$ is common to all starts.

If $W$ had $N>\max(50E,320K)$ starts, for every prime power
$q=p^a$ dividing the prefix lcm choose a witnessing multiple $m$.
At least $N/2$ starts occupy at most $40K$ classes modulo $q$.
Cauchy gives at least $N^2/(320K)$ ordered distinct coincidences.
Sum with weights $\log p$. Each ordered pair pays at most the
logarithm of its distance, hence at most $\log X$. This contradicts
the stopping threshold.

At scale $M$ there are at most $MK^2$ possible words away from
exceptions, by the offset and two templates. Starts touching exceptional
blocks cost at most $2EM$. Thus all interior length-$M$ words of
least period $>M/8$ together have $O_K((E+1)M)$ starts. Here $M$
is large since the lcm threshold tends to infinity. Any core without
a period $\le M/8$ has a length-$\lfloor M/2\rfloor$ subword of
least period $>M/8$ by the same overlap argument. Extending it
within the packet in at least $M/2$ ways gives that many starts
in the preceding count. Discard these $O_K(E+1)$ cores and those
meeting exceptional $M$-blocks. On each remaining core the primitive
period is determined by any complete aligned $M$-block, since
$M$ exceeds twice the period. Thus at most $K$ periods occur.

## One tuple of periods

Intersect the good cores for all selected partitions. By pigeonholing
there are $\gg n$ cores with a common tuple $(d_P)$ of primitive
periods. Choose $C$ large enough to retain more than $E$ such cores.
For each selected $P$ and every bad length $m\ge M_P$, at least
one such core is free of exceptional complete $m$-blocks for that
witness. It contains $K+1$ successive aligned blocks on the witnessing
phase. Two are equal. Since $m\ge d_P$, their distance gives
$$
                 d_P\mid j m \qquad(1\le j\le K).
$$

Take $F$ spanned by constants and all functions factoring through
any selected partition. On each common core every function in $F$
is a linear combination of at most $s$ periodic streams of periods
$\le H$. If a nonconstant affine digit function lay in $F$,
apply the product of those period differences to its output, killing
the constant too. This gives a nonzero raw annihilator of degree
$\le sH+k$ on the core, using the $k-1$ shifts for the context
and padding zero coefficients as needed. This contradicts the core
hypothesis. All codes outside $F$ therefore obey item 1 by the
stopping rule. If the labels whose indicators lie outside $F$ did
not affinely span, a nonconstant affine function vanishing on them
would lie in $F$ by its indicator expansion.

For the branching conclusion use only selected partitions with
$d_P\le a R^{1/t}$, with $a$ sufficiently small. A basis of their
span with constants uses at most $s-k-1$ nonconstant generators.
Their joint stream on each retained core thus has period $B\le
\max(1,a^tR)$. Suppose every branching pair of actual $\ell$-words
in the core is detected by some such partition. Then the preceding
$g$ digits and phase modulo $B$ determine the current digit at
all centers with the required past and future. Indeed the full
outputs through relative time $r$ agree for identical states.
There are at most $b^g B$ states and the evolution is deterministic
on these centers. Thus after at most this many centers the raw
digits have period at most this number through the remaining centers.
This gives an annihilator of degree at most $2b^gB+g+r$ by padding
the period difference past the transient and the ends, impossible.

For $k=1$, $g=r=0$, one may instead argue as follows. If these
partitions separate all observed digits, the raw digit on this core
is a polynomial in their class values. A basis of monomials on the
at most $b$ observed value tuples can be taken closed under divisors.
Indeed in graded lexicographic order keep independent evaluation
columns greedily. A discarded column is spanned by earlier columns,
so every multiple is also discarded. Interpolation gives full span.
A retained monomial uses at most $\lfloor\log_2 b\rfloor$ variables
since all square-free divisors survive. Each evaluated monomial
therefore has period at most $\max(1,a^tR)$ with this smaller $t$.
The product of at most $b$ period differences annihilates the digits,
again impossible.

Choose an escaping branching pair in each retained core, then keep
a common pair by pigeonholing. Any selected partition detecting it
has $d_P>aR^{1/t}$. For bad lengths beyond its stopping point use
the divisors $d_P/\gcd(d_P,j)$ for $1\le j\le K$. A dimension-zero
witness would itself be at or beyond the stopping point. This proves
item 2.

## High local Hankel rank for the same codes

One may enlarge $F$ so that **every** $f\notin F$ also has coded
Hankel rank $\gg R$ on $\gg n$ cores. Use the approximately square
Hankel matrix on all context ends internal to the core. Call a code
small there if its rank is below $\theta R$ with $\theta>0$ small.
Such an output has an annihilator of degree at most $\theta R$
on all these places by the [Hankel rank lemma](20261228-mask-bases.md#propagating-the-rank-through-the-masks).
Enlarge $F$ by all codes small on more than a $1-1/(2s)$ fraction
of the retained cores. A basis of at most $s$ old or new generators
still has a common core with annihilators of degree at most
$\max(H,\theta R)$ each. Their product, with a first difference
and the context shifts, rules out every nonconstant affine function
exactly as above. For individual word indicators one can alternatively
choose on **each** retained core an affine basis of labels outside
the original $F$ with all these ranks $\ge\theta R$, by adjoining
just that core's small codes. A common such basis occurs in $\gg n$
cores by pigeonholing.

## Applications to the digits of $\pi$

Use the arithmetic inputs with precisely the scope of the linked
notes. Constants below also depend on fixed window parameters.

* For large integer $h$, outside $O(h^2\log^2 h)$ dyadic bands
  $[P,2P)$, apply the result in **every** subinterval $I$ of
  width $W\ge P/h$, with
  $$
           H=\lfloor c_1 P/h\rfloor,\quad
           E=\lfloor Wh/P\rfloor,\quad R\asymp P/h .
  $$
  Indeed apply the [short digit window](20261228-mask-bases.md#a-short-digit-window)
  with parameter $Ah$ for a sufficiently large fixed $A$. Discard
  also $P<h^2$. Pack packets of three times the core length
  $R=\lceil 8P/(Ah)\rceil$, using the middle third. Their number
  is at least $C(E+1)$ for $A$ sufficiently large. Each start
  $i$ satisfies $i/(Ah)\le R\le i$, so one can take $\alpha=1/3$.
  Choose $c_1$ sufficiently small after $A$. The modified Anderson
  argument supplies the displayed exceptional count. The Darling
  alternative in that note gives $O(h^4\log^3(2h))$.
  At fixed $h$ the proportional-window result holds on all
  sufficiently late bands by the ordinary interval theorem there.
* Fix $0<\delta<\rho$. On **every** $[T,T^{1+\rho})$ take
  $H=\lfloor T^{1+\rho-\delta}\rfloor$,
  $R=\lfloor T^{1+\rho-\delta/2}\rfloor$, $E=\lfloor\kappa\log
  T\rfloor$ with small fixed $\kappa$. Use $\asymp_\delta\log T$
  disjoint packets $[P,16P)$ with $P$ increasing geometrically
  from $\lceil T^{1+\rho-\delta/4}\rceil$, cores $[2P,15P)$.
  Here the published irrationality estimate suffices. The
  [integer minors argument](20261228-aligned-rank.md#no-short-recurrence-on-the-later-part-of-each-interval)
  excludes raw recurrences through $R$, including zero end
  coefficients since only column dependence is used. Its
  logarithmic losses $O(R\log R)=o(P)$ leave $15>2\cdot7.104$.
  Under [Anderson's common-multiplier estimate](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier)
  increase $E$ to $\lfloor\kappa(\log T)^{3/2}/\log\log T\rfloor$
  by using the $24U$ packets with $N=\lfloor T^{1+\rho}\rfloor$,
  auxiliary parameter $T^{\delta/4}$, and the middle $8U$ digits
  as core. Both $U$ and the permitted multiplier exponent dominate
  $R\log R$ by a growing factor, so the same minors proof applies.

These are simultaneous statements within each chosen window. The
space and branch may vary with the window. No digit or target word
is prescribed, and the rank conclusions do not force a fourth pair.
