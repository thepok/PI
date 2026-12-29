# Adaptive access to the index of a decimal digit

**Label** — `proof sketch`, using [index bits, polynomial
separation (2)](20261228-index-bits.md#polynomial-separation-at-distinct-late-starts).
Index the fractional digits of $\pi$ from zero. Give a finite acyclic
branching program the $m$ bits of $i$, numbered from the least significant.
Each internal node queries one bit and follows the corresponding edge.
Leaves output arbitrary real numbers. There is no prescribed order, width,
uniformity, or bound on the number of times a bit is read.

At a node $v$ querying bit $k$, count the distinct **lower** bits that
are in the intersection of the sets of labels queried before $v$
and after $v$, taking the union over paths on each side.
Call the count $b_v$.
Use all directed paths, even paths with inconsistent answers. Put
$$
             q_k=\sum_{v\text{ querying }k}2^{b_v}.
$$
If the output equals $d_i$ on $[0,2^m)$ with $O(m)$ errors, then
**for every fixed $B$, only $o(m)$ labels $k$ have $q_k\le B$**.
In particular, for a program with $O(m)$ nodes and $O(m)$ errors,
all but $o(m)$ labels have some query with more than $B$ such
lower bits, for every fixed $B$. Indeed for fixed $A$ the fraction
queried at more than $A$ nodes is $O(1/A)$, then let $A$ grow.
If the number of lower bits shared across each query is bounded,
the number of nodes plus errors is $\omega(m)$. This includes every
adaptive read-once program. Thus linear size already fails without
any preassigned partition, even allowing $O(\log N)$ errors on a
prefix of $N=2^m$ digits.

### A local inequality

Fix $1\le f\le w$. Choose any $f$ labels $S$ in $[j,j+w)$ and
put $L=2^j$. Fix the other bits of this interval to zero.
Allow an arbitrary starting position $0\le s\le C2^wL$ and compare
the program on inputs $P2^wL+aL+z$ to the decimal digit at $s+aL+z$,
where $0\le z<L$ and $0\le a<2^w$ ranges over the $2^f$ permitted
patterns. The fixed high prefix $0\le P<2^{m-j-w}$ is arbitrary.
Count as $E$ the number of patterns $a$ with at least one error. Uniformly as
soon as $j$ is sufficiently large in terms of $C,f,w$,
$$
                 \left(1+\sum_{k\in S} q_k\right)^2+E
                         \ \ge\ 2^f-\mathbf1_{s<L}.                  \tag{1}
$$
In particular if each $q_k$ is bounded, all but $O(f^2)$ of the
$2^f$ separated blocks must contain an error.

To see the density assertion use disjoint groups of $w$ consecutive
labels. If one group contains $f$ labels with $q_k\le B$, fix the
bit just above that group to one and all higher bits to zero,
so $P=1$ and $s=2^{j+w}$. Apart from the top group and a bounded initial
range, this costs at least $2^f-(1+fB)^2$ errors in
$[2^{j+w},2^{j+w+1})$. These intervals are disjoint. With $\le Km$
total errors, the upper limiting fraction of small labels is at most
$$
              (f-1)/w + Kw/(2^f-(1+fB)^2)
$$
when the denominator is positive. Take $w=f^2$, then send $f$ to
infinity.

### Compressing paths even with repeated queries

After the fixed bits are substituted, give the bottom $j$ bits
the product law assigning $z$ probability proportional to $10^{-z}$.
Keep the nodes labelled in $S$. At each kept node $v$ form the matrix
with rows the directed paths from the root to $v$ and columns the
paths from $v$ to a leaf. Its entry is the probability that all
**bottom** bit answers on the concatenated path hold, times the
leaf value. Ignore consistency of the kept bits in this matrix.
Conditioning on the bottom bits shared between the two sides
bounds its rank by $2^{b_v}$, since the other two sets of
bottom bits are then independent.

One can now erase all bottom queries from the paths, keeping
only the ordered lists of kept nodes and answers, and summing
the rows and columns with identical lists. The ending node $v$
of a row has no answer yet. Use a single terminal symbol for
all leaves. Write $r_v\le 2^{b_v}$ for the rank after this step.

In fact (1) holds with $\sum_{v\ {\rm kept}}r_v$ in place of
$\sum_{k\in S} q_k$. Choose a basis of row profiles at each kept node.
Extending a list by an answer at $v$ and a next kept node $v'$
acts linearly on profiles. It just selects the columns starting with
that answer and next node, giving the profile at $v'$.
Both sides sum exactly the same full paths since concatenation
through $v$ or through $v'$ partitions those paths by their retained
lists. The terminal choice similarly gives a scalar functional.
Use a dummy source with one initial profile, summing over all
paths with each given full list, and one scalar sink.
Evaluating with the actual
kept bits chooses the corresponding answer at every visit, also
when that bit is reread. The resulting path sum is exactly the
expected output, because each fixed input follows one full path.

Let $Q=\sum r_v$. In topological order these $2^f$ expected outputs
are polynomials over the rationals in at most $(Q+1)^2$ real scalar
parameters. Indeed the source has at most $Q+1$ entries, and the
$i$th basis state has at most $2(Q-i+1)$ entries to later states
or the sink. Absorb the common factor $\sum_{z<L}10^{-1-z}$ into
the source to get normalized decimal blocks. For bounded $Q,f$
there are only finitely many polynomial maps, regardless of how
many paths and bottom queries there were.

Drop the $a=0$ block if $s<L$, and drop all erroneous blocks.
If (1) failed, more outputs than parameters would remain. They
obey a nonzero integer polynomial relation by algebraic dependence,
from a finite list for fixed $f,w$. Their true starts are positive,
at least $L$ apart, and $O_{C,w}(L)$. Polynomial separation on
these actual blocks rules out the relation. This proves (1).

### A local limit of the parameter count

The exponent $1/2$ for the number of retained nodes cannot be
improved using only the absence of fixed polynomial identities on
the compressed vector. Take $f=w=2h$ and split the retained inputs
into $a,b$ of $h$ bits each. A full query tree reads $a$. Then
an arbitrary decision tree on the bottom bits $z$ selects either
zero output or a target $b'$ depending on $a,z$. In the second
case test $b=b'$. The equality tests share all common suffixes of
the targets, using at most $\sum_{i=1}^h2^i$ retained nodes.
The whole program is read-once and has $O(2^h)$ retained nodes.
Its bottom trees may be large.

Assign a separate infinite set of even $z$ to each pair $(a,b)$,
all sets disjoint. At the assigned positions freely choose between
zero and the indicated target for that $a$. Use zero elsewhere.
All the resulting strings avoid $11$. As $L$ grows the closure
of the normalized block vectors contains a product of $2^f$
infinite subsets of the real line, by truncating the independent
choices to $z<L$. A polynomial vanishing there is zero by repeated
univariate specialization.

The same bounds apply to computing the isolated-digit indicator
of a proposed three-pair tail, by recoding leaves and allowing
the finite initial exceptions. They leave unrestricted three-pair
tails and arbitrary repeated accesses with large shared sets open.
