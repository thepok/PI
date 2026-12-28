# Congruences forced by a collision of unordered comparisons

**Label** — `proof sketch`, using the [two-term real-phase estimate](20261227-shifted-blocks.md#separation)
for a fixed integer base $b\ge2$. Number the fractional digits of
$\pi$ from zero. At each position compare two digits by recording
one common symbol for equality and otherwise the unordered pair,
as in [comparison counts](20261228-comparison-counts.md).

Fix $C>0$. For all sufficiently large $N$ take any $0\le n\le CN$
and offsets $0\le i<j\le CN$. Let $W(i,j)$ be the length-$N$
comparison of the words at starts $n+i,n+j$. Suppose two different
pairs give the **same** comparison. They must have four distinct
offsets. Write $D$ for the gcd of their pairwise differences.
For every $1\le m\le N/32$,
$$
 \text{at most two different complete aligned }m\text{-blocks}
                    \quad\Longrightarrow\quad m\mid D .          \tag{1}
$$
Count the blocks jointly over the four compared intervals, requiring
each counted block to be contained in one interval. Aligned starts
are multiples of $m$. In particular $D=1$ forces three aligned blocks
at **every** size from 2 through $\lfloor N/32\rfloor$ in this sample.

Now let $n,N\to\infty$. If only two digits
recur in a fixed base $b^m$, every sufficiently late collision obeys
$m\mid D$. Thus if a sequence of late collisions has no fixed
eventual divisor $m>1$ of its gcds, at least three digits recur
in **every** $b^m$ with $m\ge2$. This gives no conclusion at $m=1$.

There is also a dichotomy independent of any proposed pattern.
For $M\to\infty$, $M\le CN$ and $0\le i<j<M$, suppose the fraction
of lost comparisons (one minus the number of distinct comparisons
divided by $\binom M2$) is at least some fixed $\lambda>0$ along
a sequence with $n,N\to\infty$. Then **all but finitely many powers**
$b^m$ have at least three recurrent digits. In fact the lcm of all
exponents with just two recurrent digits is at most $1/\lambda$.
Take a finite set of such exponents with lcm $Q$. Eventually every
pair participating in a collision has lag divisible by $Q$, by (1).
The fraction of these pairs is at most $1/Q+o(1)$. Now vary the
finite set. This leaves the existence of such losses for $\pi$ open.

Under any of the [five power patterns](20261228-power-patterns.md)
the gcds must eventually be divisible by **each** positive integer.
In particular among offsets $0,\ldots,M-1$, $M\to\infty$, $M\le CN$,
the number of distinct comparisons must be
$(1-o(1))\binom M2$. Indeed for fixed $m$ only the pairs with lag
divisible by $m$ can participate in any collision, accounting for
at most $M^2/(2m)$ pairs. Now let $m$ grow after taking the limit.
The comparisons on a two-digit tail are exactly the binary Hamming
disagreement words. The arithmetic restriction concerns their exact
coincidences on late intervals, even when the smallest gap between
exceptional sites grows arbitrarily slowly.

## Proof

A comparison of two digits determines the sum of their two unit
vectors over $\mathbb F_2$. Pairs sharing an offset therefore force
identical words at distinct starts, impossible by two-term separation.
Let $I$ be the four distinct offsets. Their digit unit vectors sum
to zero at every row. Use a size $m$ as in the premise of (1). Call
the two templates $A,B$, adding a distinct unused one if needed.
Choose a digit indicator distinguishing them at some position.
Its values at position $d$ of the block starting at $mj$ are
$$
                  a_d+P_d e_j\quad\text{in }\mathbb F_2,
$$
where $e_j$ selects the template, $a$ is the indicator on $A$,
and $P\ne0$ is the difference of the two indicator strings.
Extend $e$ arbitrarily at untested blocks.

Let $t$ be the smallest residue of the offsets modulo $m$ and write
$i-t=mh_i+r_i$ with $0\le r_i<m$. There are $s\le4$ occupied residues
including zero. Put $F_r(j)=\sum_{i:r_i=r}e_{j+h_i}$ over $\mathbb F_2$,
and let $E$ denote forward shift in $j$. Group the comparison rows
into complete runs $mj-t+d$, $0\le d<m$, contained in
$[n+m,n+N-m)$. The number of consecutive $j$ is at least $N/m-4$.
Every digit they use lies in a complete tested block. For each $d$
the zero sum gives
$$
    \sum_r A_{d,r}(E)F_r(j)=c_d,\qquad
    A_{d,r}(z)=P_{(d+r)\bmod m} z^{\lfloor(d+r)/m\rfloor},
$$
where $c_d=\sum_{i\in I}a_{(d+r_i)\bmod m}$ is constant.

These $s$ columns are independent over $\mathbb F_2(z)$.
Put $z=X^{-m}$ for an indeterminate $X$. Column $r$ lists the
coefficients of $X^{-r}\sum_{d=0}^{m-1}P_d X^d$ in powers
$1,X,\ldots,X^{m-1}$ over $\mathbb F_2(X^{-m})$. The powers
$X^{-r}$ are independent by distinct exponents modulo $m$ after
clearing denominators, and multiplication by the nonzero polynomial
preserves independence. Choose a nonsingular $s$-row minor. Its
determinant $Q(z)$ has degree at most $s-1$ since column zero is
constant. Applying the adjugate loses at most $s-1$ rows on the
right and gives
$$
                       Q(E)F_r(j)=c'_r
$$
on at least $N/m-7$ consecutive indices, with constant right sides.

If a residue is a singleton, its $F_r$ is a translate of $e$.
This recurrence has degree at most three. At degree zero it gives
a constant. Otherwise the first nine consecutive states of length
$\deg Q$ contain a repetition since there are at most eight states.
The leading coefficient is one, so equality continues to the end
of the run. Hence two distinct starts have at least
$(N/m-7-8)m=N-15m$ agreeing digits, impossible by two-term
separation. Here and below all digit starts are $O_C(N)$.

If $s>1$ remains, it must be two groups of two. All $c_d$ vanish.
Now $Q$ is $1,z$ or $1+z$, so each $F_r$ is constant on at least
$N/m-8$ consecutive indices. The two streams of template labels
in that group therefore agree or are opposite throughout. Agreement
again contradicts separation. In the opposite case the two strings
starting at some distinct $i',j'$ have digit sums periodic with
period $m$ through $L\ge N-8m$ places. Comparing to periodic
continuation gives
$$
 \|(b^m-1)(b^{i'}+b^{j'})\pi\|\le 2 b^{m-L}.
$$
The two-term real-phase estimate gives a lower bound
$b^{-(2/32+1/8)N}$ for large $N$, using coefficients at most
$b^{N/32}$. This contradicts the display since $m\le N/32$.
Thus $s=1$, proving (1).

For fixed $m$ the conclusion also survives any bounded number of
unequal comparison positions and of aligned blocks outside a chosen
two-template menu. Indeed discard rows with a comparison error or
whose four tested digits meet an exceptional block. This removes
only a bounded number of rows. A remaining consecutive run has length
at least a fixed positive fraction of $N$, so (1) applies to that run
with an enlarged fixed $C$. Thus infinitely many such approximate
collisions violating divisibility would suffice as well.

## Limits of this input for each type

The controls here demonstrate compatibility of the patterns with
the arithmetic estimates. They do not establish sharpness of (1).
All five descriptions separately admit decimal controls satisfying
the [integer Subspace Theorem over the enlarged field](20261227-sparse-subspace.md)
and the [band inequalities (1)](20261227-distinct-differences.md#the-band-inequalities-and-exceptional-intervals).
One can even use the **same exceptional sites** for all five, with
all their positive differences distinct. The field assertion is
separate for each number, with any one fixed countable real
curve-period subfield $F$. No exponential identity is claimed.

Use the [restricted marker tree](20261228-power-cutoffs.md#retaining-the-extra-decimal-band-estimates)
with $0<c<1/2$, requiring $L(2P)\mid n$ instead of $L(2P)\mid n+1$
at the zero-based site $n$ in a tile of the band $[P,2P)$,
where $L(T)$ is the lcm through $\lfloor c\log T\rfloor$.
At each chosen site start a copy for each isolated pattern and
toggle $y$ for each switch pattern. Use integer part 3, initial
background zero and initial switch phase zero. The copies lie
entirely in their own tiles. Every fixed positive integer eventually
divides the sites, so all five descriptions apply.

For each history and each of the five decimal streams, a candidate
defines the digits on the whole tile $[t,t+V)$. Any two candidates
differ at the earlier site. The same separation
$(8/9)10^{-t-V}$ therefore holds for all binary-digit completions
of these strings. Run the [rational exclusions](20261227-distinct-differences.md#a-tree-of-marker-choices)
for all five streams before retaining two children. This costs at
most five candidates per tested $W,b$. Including the distinct-difference
exclusions still costs only $O(\sqrt V\log P+(\log P)^{9/2})$
among $P^{1-c+o(1)}$ candidates. Thus the original band proof applies
to each stream.

For each stream, every full tile reveals the child, and a partial
tile either reveals it or leaves both possible. With equal conditional
probabilities the [two prefix estimates](20261227-sparse-subspace.md#a-conditional-bound-on-a-finite-prefix)
are unchanged. Indeed the completed-tile mass bounds are identical
and the first differing binary digit still dominates the tail.
The tile lengths are unchanged as well. Hence the same summable
estimate (5) and almost-every-branch proof give the integer theorem
and transcendence over $F$ for each stream. Intersect the five
probability-one events.
