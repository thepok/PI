# Shifted doubling families cannot support the seven-digit alternatives

**Label — proof sketch.** Assume three recurrent decimal pairs in
$\pi$, with the positions $A$ of the isolated digit having distinct
positive differences on a tail. In every seven-digit
entry for $\pi^2$ in [fixed phases](20261229-fixed-phases.md),
the presence of shifted doubling families as below forces a
quantitative lower bound on markers outside the families.

Fix integers $B\ge1$, $Q>3B+8400$. Let $S$ be an infinite set of
positive odd integers and choose arbitrary integer offsets
$|k_b|\le B$ for $b\in S$. Suppose $A$ contains, up to finitely many
exceptions, all positions
$$
             M(b,j)=Q2^j b+k_b, \qquad b\in S,\ j\ge0 .
$$
Write $R(Y)=|S\cap[1,Y]|$ and let $E(X)$ count the **additional**
markers through $X$ outside these families. If the square has
only seven recurrent digits, necessarily
$$
 E(QY+B)\ \ge\ \frac{3398}{4(3B+8400)}R(Y)-O(1).              \tag{1}
$$
In particular an exact union of such families, or even
$o(R(Y))$ extra markers through $QY+B$, is impossible. The bound
permits arbitrarily large fixed offsets, with no restriction on
additive relations among the odd seeds. It reaches beyond the
small-arc test in [marker dispersion](20261229-marker-dispersion.md),
which at frequency $1/Q$ controls widths only up to $8400/Q$.
The conclusion requires the stated formation of the markers.
It does not settle a seven-digit case with unrestricted Sidon tail.

## Counting at the seeds

Use the two-offset tests in fixed phases. In every remaining case
there is one test with labels $i\in\{l,l+d\}$ for $l\le2500$ and
another with $l\ge5900$, where $d\in\{1,2\}$ and all labels are at
most 8400. This is the finite input used in marker dispersion.
For each such test and every sufficiently late marker $n$, at least
one label has
$$
                  n+i=a+c,\qquad a,c\in A,\quad a,c<n .
$$
In particular one can select such a representation at every late
seed marker $n=M(b,0)$, $b\le Y$. A fixed marker $a$ and label $i$
occur in at most one such representation, since $n-c=a-i>0$
determines $n,c$ by distinct differences. Thus for each test the
number of seeds lost by discarding representations involving
additional markers, or a fixed initial segment, is at most
$2E(QY+B)+O(1)$. Finitely many missing seed markers cost $O(1)$.

For each of the $G$ retained seeds write
$a=M(r,h)$ and $c=M(s,j)$. Since $Q>3B+8400$, reduction modulo
$Q$ and then division by $Q$ give exact equalities
$$
             k_r+k_s=k_b+i,\qquad 2^h r+2^j s=b .             \tag{2}
$$
In particular $r,s<b$. The second identity cannot be a diagonal
because $b$ is odd. More importantly (2) gives the same
representation at every sufficiently large depth $u$,
$$
 M(b,u)+i=M(r,h+u)+M(s,j+u),
$$
with strictly earlier parents. These are actual marker positions
since only finitely many are missing.

Give each seed at most one slot for each of the two test labels.
No slot is used twice. Indeed, if the same parent seed $r$ occurs
twice at label $i$, raise the two representations separately to
make the parent markers equal to $M(r,v)$ at a common large depth
$v$. The positive difference $M(r,v)-i$ fixes the child and other
parent uniquely. The child marker then fixes both its seed $b$
and its depth by oddness and separation modulo $Q$. The two
occurrences must therefore come from the same selected row at the
same parent depth. They cannot be its two parent slots because
that would be the excluded diagonal. In particular even two
different powers of the same seed cannot supply one row.

## The incompatible means

There are $2R(Y)$ slots and $2G$ uses. Sum the first equation of
(2) over the retained seeds. The left side differs from
$2\sum_{b\le Y} k_b$ by at most $2B(R-G)$, and the sum of child
offsets differs from $\sum_{b\le Y} k_b$ by at most $B(R-G)$,
where the sums range over $S$. Filling the missing labels with
either test value now gives
$$
  \operatorname{dist}\left(\sum_{b\le Y}k_b,\,
            [lR,(l+d)R]\right)\le (3B+8400)(R-G).
$$
The two test intervals are separated by at least $3398R$. For
each test $R-G\le 2E(QY+B)+O(1)$, proving (1).
The key gain over counting individual positions is that a diagonal
can free a slot at a later doubling, while none is possible at
the odd seed and any double use of a seed slot lifts to an actual
violation of distinct differences.
