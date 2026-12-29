# Two-way decoding of Champernowne streams cannot give π

**Label** — proof sketch. Fix an input radix $q\ge2$ and an output
radix $b\ge2$. The input tape contains the ordinary base-$q$
representations of $1,2,3,\ldots$ concatenated without separators.
A deterministic finite-state machine starts at the left end. At
each step it reads one symbol, emits a finite string of base-$b$
digits, possibly empty, and moves left, right or stays put. The
tape is read-only with a left endmarker and the output is write-only.
We require infinitely many output digits. There is no bound on the delay between outputs
and no requirement to read the input in one direction.

Let $V$ be the output and $D$ the fractional base-$b$ digits of $\pi$.
For every fixed $C>0$, as $N\to\infty$,
$$
  \min_{0\le i,j\le CN}
       \operatorname{edit}(D[i,i+N),V[j,j+N))\longrightarrow\infty .
                                                                    \tag{1}
$$
Edits are individual insertions, deletions and substitutions.
In particular the prefix edit distance is $\omega(\log N)$.
These assertions are uniform for machines with fixed bounds on
state count and output burst length, since that is a finite family.

There is also a version with a fixed one-symbol separator before each integer.
Now the machine may recognize boundaries, test membership in a
regular language, copy or reverse records, omit entire records or
send them to finite strings of variable lengths. It need not reset.
Let $B_n$ count all digits emitted while scanning records of input
length at most $n$, including their separators. Then either $B_n$
is polynomially bounded or (1) holds, again with the prefix estimate.
In particular exponentially many emitting records suffice. The
polynomial exception is real in the method. A machine can select
just the strings $1\,0^r$ and emit $0^{2r}1$ on them, giving markers
at squares in one-based indexing. We do not exclude that type
of presentation for $\pi$ here.

For a concrete three-pair example, process the binary input by
$0\mapsto0,\ 1\mapsto10$. The output has **every** binary word
without $11$, including any prescribed isolated-marker string.
Indeed append a zero if necessary and parse the word into these
two tokens. The input contains every finite token sequence.
Even on the separated tape one can enumerate the language of all
binary words without $11$. Accept exactly the records $10w$ for
which $w$ has no $11$, emitting $w$ followed by a zero after a
checking pass. This includes words with leading zeros. Both streams have the
largest possible word counts for this three-pair rule. The exclusion
concerns $\pi$ itself and does not establish a fourth pair.

The [Champernowne translate](20261229-champernowne.md) used a
one-direction decoder with one output per input block and one of
two carry states. With arbitrary head motion and erasures there
need not be a known alignment or even comparable input and output
lengths. We first prove the obstruction on the raw tape and then
give the separate argument for extremely sparse regular selections.

## A finite summary and a block relation

We use [shift separation](20261227-shifted-blocks.md#separation)
for a bounded number of starts and bounded integer coefficients.
In particular, for all sufficiently large $L$, at pairwise disjoint
length-$L$ blocks of $D$ with starts $O(L)$, no nonzero linear
combination of the block integers with bounded integer coefficients
can vanish.
The corresponding combination of base powers is nonzero by
dominance. Use any $0<\alpha<1/(t+1)$ there for $t$ blocks.
All constants, including the number of blocks, can be
arbitrarily large but fixed. This is the arithmetic input on $\pi$.

Let $R$ be the number of states and $H$ a positive bound on digits
emitted per step. If a configuration (position and state) ever
repeats, determinism gives an ultimately periodic output. Bounded
edit distance on the windows in (1) would give a periodic segment
of $D$ of proportional length, contradicting shift separation by
comparing two disjoint long subblocks at a multiple of the period.
Otherwise every cell is visited at most $R$ times and the head
tends to infinity.

Summarize a finite tape interval by the first-exit table for
entrances at either end in each state. There are $2R$ entries,
giving the side and state on exit or a nonexit symbol. Ignore
emissions for this table. It composes on concatenating intervals,
by tracing successive local entrances until the outer exit or
a repeated entrance. These tables form a finite monoid, with the
empty word acting by immediate passage. Write $\phi(w)$ for the
table of a word $w$. When needed, refine a table by recording the
length of the emitted string until each successful exit. On an
interval of $J$ cells each such length is at most $RHJ$.

Consider the list of all $n$-digit records, called level $n$.
Split it into consecutive blocks $R_P$ indexed by the nonzero-leading
prefixes $P$ of a fixed length $J<n$. Each block contains the
records $Pu$ with the same list of $q^{n-J}$ suffixes $u$, in order.
A visit to a block runs from one entry to the next exit, possibly
through the same end. At most $2R$ visits to each block occur.

Consider visits to distinct $R_P$ at the same level with the same
entry side and state, and with identical length-refined tables
of their prefix pieces $P$ (or separator followed by $P$).
This grouping uses at most
$$
     F(J)=2R\big(1+2R(1+RH(J+1))\big)^{2R}                      \tag{2}
$$
classes. Within a class the path through the list of pieces
(prefix, suffix, prefix, suffix, …) has the same succession of
entrance ports. Suffix visits emit the same strings and prefix
visits emit strings of the same lengths, even with repeated
reversals or silent visits. Thus each whole visit produces a
block of one common length $L$, of integer value
$$
                    A_*+\sum_{s=1}^{2R}u_{P,s} A_s .              \tag{3}
$$
Here $A_*$ is the common contribution of suffix visits, $u_{P,s}$
is the integer emitted in one prefix visit through port $s$,
and $A_s$ sums the powers of $b$ at its successive placements.
Unused ports may be assigned zero. In particular
$0\le u_{P,s}\le b^{RH(J+1)}$.

Consequently $2R+2$ such visits give a nontrivial integer relation
of bounded height on the output block integers. The coefficient
rows $(1,u_{P,1},\ldots,u_{P,2R})$ are in a fixed finite set.
If $L\gg N$ and the visits lie inside the compared output window
in (1), they cannot all match disjoint unedited blocks of $D$.
If there are at most $E$ edits in a proposed alignment, discard
visits touching edit locations, at most $2E$ among disjoint
nonempty output blocks. The remaining blocks match at possibly
shifted starts, all $O(N)$. This proves (1) whenever we can find
more than $F(J)(2R+2+2E)$ distinct prefix blocks with visits inside
that window of length $\gg_J N$, for some fixed $J$ depending
on $E$ and the machine.

## The raw tape forces a positive output rate

For a cut before cell $i$, record the state on first reaching $i$
and the first-exit table of the prefix to its left including the
endmarker. These data update by a deterministic finite-state rule
when the next cell is adjoined. Indeed excursions to the left
return with states specified by the table. Include a sink for
failure to reach the next cell. The actual run reaches every cell.

The prefix data eventually lie in a closed strongly connected
component. In fact a fixed finite word sends every state of the
updating automaton to some closed component. To construct one,
while an initial state still ends outside such a component, append
a path taking its current image into one. The raw input contains
every word. Moreover each fixed word has positive frequency among
the first $M$ cells for all large $M$, by counting occurrences
inside the complete $(n-1)$-digit list if $M$ ends in level $n$.

At a cut $i$ after entry into the closed component choose a later
emission at a cell at least $i$. Choose $j>i$ beyond all positions
reached by the time of this emission. Whenever the prefix data
at another cut are the same and the word $[i,j)$ is repeated
there, at least one emission **inside that occurrence** takes
place before the first crossing of its right end. This follows
by tracing the path in the word with left excursions replaced
by the prefix table. From any state in the component append
a path to the chosen state and then this word. As before,
successively treating the finitely many starting states produces
one fixed word forcing an emission inside it from every state of
the component. Disjoint copies have positive lower density.
Therefore at least $\eta M$ digits have been emitted by the first
visit to cell $M$, for some $\eta>0$ and all large $M$.

Every digit in the output window in (1) consequently comes from
one of the first $O_C(N)$ input cells. Discarding cells before
$\epsilon N$ for small fixed $\epsilon$ loses at most
$RH(\epsilon N+1)$ digits. Only boundedly many levels remain
since $nq^n\asymp N$ there. Some level contributes $\gg N$ digits.
Each prefix block at this level contributes at most
$RHnq^{n-J}\ll Nq^{-J}$. At most two visits are clipped by the
window endpoints. The blocks all of whose remaining visits
contribute less than $cNq^{-J}$ each cost at most $2RcN$ digits
in total. Taking $c$ small and $J$ large enough leaves $\gg q^J$
distinct blocks with full visits of length $\gg_J N$. This beats
the polynomial (2) as required.

## The separated tape

Here is a version that handles deletion of even an exponentially
large fraction of the records. The same argument works if the
separator is absent. We may assume no configuration repeats.

### Counting emissions by regular languages

For a record $w$ consider its letters and separator marked in
one place, together with a state $s$ and a burst index $1\le r\le H$.
Accept this marking if the run visits that cell in state $s$ and
emits at least $r$ digits on that visit. The marking is a unique
description of one emitted digit since configurations never repeat.
We show the language of accepted marked records is regular.

For the marked cell it suffices to know its symbol, the table
of everything to the left including the initial endmarker, and
the table of returns from the infinite part to the right.
The latter records, for each state entering that part, whether
it ever comes back to the marked cell and in which state.
Tracing excursions with these data decides all visits to the cell.

For a prefix whose table including separator is $z$, let $T_l(z)$
be the table of the list obtained by attaching all length-$l$
suffixes to that prefix, repeating the prefix each time. Then
$$
 T_0(z)=z,\qquad
 T_{l+1}(z)=\prod_{a=0}^{q-1} T_l(z\phi(a)) .
$$
The vector over the finite monoid is eventually periodic. Hence
whole level tables are eventually periodic in $n$ too, by treating
the initial nonzero digit separately. Products of all previous
level tables are eventually periodic, by adjoining a phase to
a finite running product. The return table from all later levels
is also eventually periodic. After the initial transient the
sequence of future level tables depends only on the phase, and
a return occurs exactly if tracing this sequence of tables,
in either direction as required, gives a return after finitely
many crossings.

Within the level of $w$, the records preceding it are grouped by
the first differing digit $i$ in increasing order and then by
each smaller allowed digit $a$. The table of each group is
$T_{n-i}(z\phi(a))$, where $z$ is the prefix table before that
digit, with $i$ counted from one. The following records use larger
digits and decreasing $i$, so their groups can be prepended in the
same scan. The remaining-length classes for the eventually periodic
vector $T_l$ can be supplied as finite annotations checked from
right to left, then forgotten. Indeed a finite automaton can
guess the classes and check the final and consecutive values.
The pieces of $w$ strictly before and after the mark have
ordinary finite monoid products. This gives all the required
tables by finite automata and proves regularity.

Let $a_n$ count emissions on records of length $n$. By a
deterministic automaton on the marked alphabet,
$a_n=v^\top M^n u$ for a fixed nonnegative integer matrix,
absorbing the separator into the initial vector. If $B_n=\sum_{l\le n}a_l$
is not polynomially bounded, then for some $\lambda>1$ and integer
$d\ge0$,
$$
                      B_n\asymp n^d\lambda^n .
$$
Indeed expand $a_n$ by Jordan form. Among surviving terms take
largest modulus and then largest polynomial degree. The upper
bound follows by summation. The leading oscillatory sum cannot
be small on every member of a sufficiently long fixed block of
consecutive indices, by the invertible Vandermonde matrix of the
distinct leading phases. This gives the lower bound by nonnegativity.

For a fixed prefix $P$ of length $J$ the count on its block obeys
$$
             a_n(P)\ll (J+1)n^d\lambda^{n-J} .                  \tag{4}
$$
There are only $O(J+1)$ markings of the prefix including the
possibility of none. For each reached state of the deterministic
automaton the number of suffix completions is at most
$a_{n-J+c}$ by prepending a fixed path to that state of length
$c$ in record letters. The finitely many such $c$ are bounded
independently of $J$. This proves (4) with a uniform constant.

### Returning to time order

The head eventually leaves every finite set of levels forever.
At each entrance into a sufficiently high level the next level
and entry port are determined by the current port and level
modulo the eventual period of the tables. The sequence of these
finite data is eventually periodic and each cycle has positive
net level displacement, since the head tends to infinity.
Consequently at a visit to level $n$ all emissions through
level $n-O(1)$ have already occurred and no emission above
$n+O(1)$ has yet occurred. The output indices of that visit
are therefore comparable to $n^d\lambda^n$ up to bounded initial
effects.

Use the last half of the proposed output window. All its indices
are comparable to $N$, hence only a bounded number of levels can
contribute. Some one contributes $\gg N$. By (4) the contribution
per prefix block is $\ll (J+1)N\lambda^{-J}$. Discard the at most
two blocks with clipped visits, then those with all visits shorter
than $c N q^{-J}$ in output as before. At least
$\gg \lambda^J/(J+1)$ distinct blocks remain. This again exceeds
the required polynomial in $J$ for a sufficiently large fixed $J$.
It proves (1) in the separated case.

Finally, if prefix edit distance were at most $K\log M$ along
unbounded lengths $M$, follow a minimizing alignment across the
disjoint dyadic input-digit intervals $[A,2A)$ of $D$ with
$\sqrt M\le A\le M/2$. Some such interval receives $O_K(1)$
edits, its companion starts at most $A+K\log M$, and the two
lengths differ by $O_K(1)$. Adjust to equal lengths at a further
bounded cost, contradicting (1).
