# Two recurrent digits in every power of a fixed base

**Label** — `proof sketch`. This addresses the powers of one base
in [MathOverflow 484996](https://mathoverflow.net/questions/484996/is-there-an-irrational-number-which-in-every-base-has-only-2-digits-appear-infi).
It leaves the simultaneous question over all bases and the pair of
bases 3 and 4 open.

Fix an integer $b\ge2$ and an irrational $x$. Base-$b^m$ digits are
consecutive blocks of $m$ base-$b$ digits, aligned at zero-based
positions divisible by $m$. Exactly two digits recur in every base
$b^m$, $m\ge1$, if and only if the following description applies.
Discard a finite prefix without renumbering positions. Relabel the two
recurrent base-$b$ digits as bits $x_n$. Up to this choice of labels
there are two alternatives.

* **Switches.** Fix $e=0$ or $1$. Write $y_n=x_n\oplus(en\bmod 2)$,
  using addition modulo two. There are infinitely many switches
  $n$ with $y_n\ne y_{n-1}$. For each $m$ all sufficiently late
  switches are multiples of $m$.
* **Isolated copies.** Against a zero background place infinitely
  many copies of one pattern, either $1$, $11$ or $101$, of diameter
  $d=0,1,2$ respectively. For every $m\ge1$ the starting positions
  are eventually all in one residue $r_m\bmod m$. For $m>d$ require
  $0\le r_m<m-d$, so the copy never crosses a block boundary on a tail.

The exceptional positions in either description have gaps tending
to infinity, by taking $m$ arbitrarily large. All cases occur by using
positions $j!$ for large $j$. For every sufficiently large $k$ the
number of recurrent length-$k$ words is exactly $2k$ for switches
and $k+d+1$ for isolated copies.

## Reduction to one constant block at each size

Each aligned block size has two recurrent templates. At size two
either some coordinate is fixed, or both templates obey the same
internal rule $x_{n+1}=x_n\oplus e$.

In the first case relabel so the fixed coordinate is zero. In any
odd block size a template containing a one can start only on a
prescribed parity, since all ones have one parity on a tail.
If both templates contained a one, the alternating parities of
aligned starts would force eventual periodicity, impossible.
Hence there are arbitrarily long zero runs, giving a recurrent
all-zero template at every size. Late runs of ones have length one.

In the second case call violations of the internal rule switches.
They occur only at even positions on a tail. For any odd block size,
a template containing an internal switch prescribes the parity of
its start. The same argument gives arbitrarily long runs obeying the
rule. For $e=1$ such runs exhibit both alternating templates of every
odd length, since successive aligned starts flip parity. All switches
are therefore eventually multiples of each odd integer, so their
gaps tend to infinity. There are infinitely many switches by
irrationality. On successive long gaps the phase of alternation flips,
so both alternating templates also recur at each even size. This
gives the switch description.

For $e=0$, if both constant digits have arbitrarily long runs then
both constant templates recur at every size. This gives the switch
description directly. Otherwise choose zero to have the arbitrarily
long runs. In all remaining cases there is a recurrent all-zero
template at every size, and late runs of ones have bounded length.

## Classifying the ones

At each size $m$ all sufficiently late nonzero blocks have exactly
the same support $D_m\subseteq\{0,\ldots,m-1\}$. Thus the set of
residues of late ones is exactly $D_m$.

If the gaps between ones tend to infinity, every $D_m$ is a singleton,
which gives the first isolated pattern. Otherwise let $d$ be the
smallest positive distance recurring infinitely often between ones.
Every $m\le d$ has $|D_m|=1$, since two ones in such a template
would give a smaller recurring distance. Thus each $m\le d$ divides
$d$, forcing $d\le2$. At every $m>d$ we have $|D_m|\ge2$ since two
ones at distance $d$ occupy distinct residues.

* If $d=2$, all late ones have one parity and $D_3=\{0,2\}$,
  since adjacent ones cannot recur. Hence they come in copies of
  $101$. If triples of ones have a bounded span infinitely often,
  take the least recurring span $D$. Such a late triple has relative
  positions $0,a,D$ with $a$ even and $2\le a\le D-2$. It occupies
  three distinct residues modulo $D-1$, forcing $|D_{D-1}|\ge3$.
  The template would itself exhibit a triple of smaller span,
  impossible.
* If $d=1$, size two gives aligned copies of $11$. Let $R\ge2$ be
  the largest length of a maximal run of ones recurring infinitely
  often. For every $m\le R$ a run of length $R$ fills all residues,
  so $D_m$ is full. Thus every late maximal run has length divisible
  by every $m\le R$, forcing $R=2$. If distinct copies of $11$
  have bounded separation infinitely often, let $D\ge4$ be the
  least recurring distance between their starts. Every late triple
  of ones has span at least $D$, since each copy has exactly two
  ones and the starts are separated by at least $D$. But the relative
  positions $0,1,D,D+1$ occupy three distinct residues modulo $D-1$.
  Again $|D_{D-1}|\ge3$ is impossible.

In either case the copies are separated by gaps tending to infinity.
For $m>d$ every late nonzero block must contain a complete copy,
since it has at least two ones and meets at most one copy. Thus the
start residue is fixed and satisfies the stated inequality. Smaller
sizes already have singleton support.

## Converse and complexity

Switches eventually align at every fixed size and leave at most
the two clean templates. In the isolated case every sufficiently
late block of fixed size is zero or contains the prescribed pattern,
with only its single prescribed nonzero coordinate for sizes $m\le d$.
Irrationality excludes just one recurrent template. The examples at
factorial positions are irrational since the infinite switches or
copies have diverging gaps, incompatible with eventual periodicity.

A window of fixed length far enough out sees at most one switch or
one copy. Both switch orientations recur since switches are eventually
even and the bit $y$ flips each time. This gives two clean words and
two more per internal switch position. For isolated copies at length
$k\ge2d+1$ the nonzero words are $k-d$ complete placements and
$2d$ distinct clipped placements. In particular every two-sided limit
of increasingly late centered windows is periodic of period at most
two on each side outside a finite interval.
