# Two starts and an ordered comparison

Write $x_i=\{10^i x\}$ for irrational $x$. Sort
$x_i,x_{i+1},x_j$ as $A<B<C$ for $j\ge i+2$, and set
$$
 t(i,j)=(B-A)/(C-A),\qquad
 E=[0,1/89]\cup[89/1000,10/99]\cup[89/90,1].
$$

**Label** — `proof sketch`, conditional on the integer `experiment`
in [pi_tail_midpoint.py](../../../../workflows/experiments/pi_tail_midpoint.py). At least four decimal pairs recur in $x$ if and
only if for every cutoff $N$ and gap $G\ge2$ there are
$i\ge N$, $j\ge i+G$ with $t(i,j)\notin E$, and there are such
indices with $t(i,j)\notin1-E$. The witnesses may differ.

With only three recurrent pairs the eventual digits are two symbols
with one isolated, by the strongly connected recurrent graph.
Reflect if needed and relabel these digits 0 and 1, with 1 isolated.
This is a positive affine change after reflection, which itself
replaces $t$ by $1-t$. Strip the common initial digits of the three
tails. All lie in $[0,1/99]\cup[1/10,10/99]$ and both pieces occur.
If the upper piece contains two, then
$1-t\le(10/99-1/10)/(10/99-1/99)=1/90$. If the lower piece
contains two, then $t\le(1/99)/(1/10)=10/99$. Every nonzero
distance between tails is $10^{-r}$ times a number in
$[1/10-1/99,10/99]$ by stripping $r$ common digits. The ratio of
the endpoints is $89/100$. Thus in the lower case the numerator
distance has either one extra common digit, giving $t\ge89/1000$,
or at least two, giving $t\le1/89$.

For the converse assume all sufficiently late, sufficiently separated
tests lie in $E$. Use reflection for the other case. A recurrent
four-digit word $w$ gives closed enclosures for its shifts at offsets
$s=0,1,2,3$ with lower endpoint $10^s w\bmod10^4$ and width $10^s$,
in units of $10^{-4}$. For any two recurrent words, even identical
ones, any adjacent two offsets in the first and one offset in the
second must allow $E$. Choose occurrences arbitrarily far apart
in the required order. This also tests all triples of different
offsets in one word, since each includes an adjacent pair.

Sort the lower and upper endpoints separately to enclose $A,B,C$,
then bound $u=B-A$ and $v=C-B$ by interval subtraction. The
alternatives to allow are
$$
 88u\le v,\quad
 (911u\ge89v\ \text{and}\ 89u\le10v),\quad
 89v\le u.
$$
Test each inequality separately in the favorable direction. There
are 506 surviving words and 5,164 ordered word pairs allowing all
the indicated cross tests in both orders. Join their two-digit
prefixes by undirected edges. Every recurrent digit pair extends
to a recurrent four-digit word, so the recurrent pairs form a
clique. Of 876 cliques with four or more vertices, none gives a
strongly connected graph when each vertex $ab$ is read as an edge
$a\to b$. The recurrent graph is strongly connected since only
recurrent pairs remain after a cutoff. This proves the converse.

**Bounded gaps do not suffice.** In $\sum_{k\ge1}c_k10^{-k^2}$
alternate $c_k=1,2$. Five pairs recur. For each fixed $g=j-i\ge2$,
eventually at most one marker occurs in places $i+1,\ldots,i+g$.
With none, $t=9/(10^g-1)$. With one in the first place, $t$ tends
to zero. With one later it tends to $1/10$. Thus every finite list
of gaps eventually passes $E$.

## A falsifiable midpoint test for π

**Label** — `conjecture`. For $x=\pi$ and every $k\ge4$, put
$N=2^k$. There exist $N\le i<2N$ and $3N\le j<4N$ with
$$
 |x_i-x_{i+1}|>1/5,\qquad
 |x_i+x_{i+1}-2x_j|<k/N^2.
$$
The second bound uses ordinary absolute value. Even infinitely many
such scales would give $t\to1/2$ and force four pairs. They would
also force three recurrent digits, since on any two-digit tail the
same relabeling and common-prefix removal put two of three values
in one piece of $[0,1/90]\cup[1/10,1/9]$, so that
$\min(t,1-t)\le1/9$.

The missing signed information is cancellation against the specific
integer $\lfloor10^i\pi\rfloor+\lfloor10^{i+1}\pi\rfloor
-2\lfloor10^j\pi\rfloor$ at multiplier $11\cdot10^i-2\cdot10^j$.
For a control, place $(09)^k$ immediately after digit $2^k$ for
each $k\ge4$, with zeros elsewhere. Only $00,09,90$ recur.
For $i=N,j=3N$, the first two tails approach $1/11,10/11$ to
within $10^{-2k},10^{1-2k}$ respectively, and $x_j<10^{-N}$.
Thus nearest-integer distance would pass even here, at the lift 1
instead of 0.

**Label** — `experiment`. Run `python workflows/experiments/pi_tail_midpoint.py`
from the repository root with NumPy installed. All $4\le k\le20$ pass on the tracked
digits. At $k=20$ the starts $1,150,156$ and $3,371,947$ give
residual below $9160\cdot10^{-16}$. The script uses 16-place
truncations, allowing one final unit on the separation and two on
the residual. Failure to find a certified witness would require
finer bounds before concluding a counterexample. No infinite
statement is verified by this scan.
