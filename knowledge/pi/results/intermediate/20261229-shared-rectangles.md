# Recurrent rectangles and simultaneous witnesses in the digits of π

**Label** — `proof sketch`. Write $P_i=x_ix_{i+1}$ for adjacent
pairs in a digit string. A rectangle at lag $s>0$ means that
two distinct left labels $A,A'$ link to two distinct right labels
$B,B'$ in all four combinations among $(P_i,P_{i+s})$. In a
**recurrent** rectangle every one of these links occurs infinitely often.

## Many lags sharing the same two continuations

Fix a base $b\ge2$ and $C>0$. In **every** window of $N$ fractional
digits of $\pi$ starting between 0 and $CN$, let $n$ be the least
positive length at which no two words starting at different positions
and fully contained in the window are equal. Write $F=N/n$.
Then $n=o(N)$ uniformly by [two-shift separation](20261227-shifted-blocks.md#separation)
applied at every fixed fractional length, so $F\to\infty$.

Fix $0<\epsilon<1$. For all sufficiently large $N$ there are
$\gg_{b,\epsilon}\log F$ pairwise nonconsecutive lags $2\le s<n$
at which **the same two choices on each side** give rectangles
inside this window. The sets of labels on the two sides can overlap.
These rectangles have the following stronger property.

* There is a common length $j<n$ and a family of $\gg_{b,\epsilon}F^{1-\epsilon}$
  distinct length-$j$ words in the pair alphabet. Each word occurs
  followed by $B$ and also followed by $B'$. Each of these pasts
  has $A$ at every selected distance $s$ back from the continuation.
  Thus the two links out of $A$ have many witnesses, with the
  same right positions usable simultaneously at all selected lags.
* For every selected $s$ there is a further length-$j$ past,
  also with both continuations, carrying $A'$ at that distance.
  These further pasts are distinct. The lags can be ordered so
  each such past agrees with the common family at all earlier
  selected distances. All the right-hand pairs can be made
  mutually disjoint. One need not have many witnesses
  for both links out of $A'$.

In particular the number of such lags tends to infinity in every
proportional window without any restriction on the eventual alphabet.
No fixed lag or prescribed label is asserted.

Take the first $N-n$ starts and form the tree of prefixes of their
length-$n$ pair words, all distinct. These use $n+1$ digits each.
Put $Q=b^2$ and $K_0=\binom Q2$. The total of the numbers of
children minus one at internal nodes is $N-n-1$. Each such
contribution is at most the number of unordered pairs of children.
By pigeonholing the depth and the two child labels, there are
$M\ge (N-n-1)/(nK_0)\gg_b F$ distinct length-$j$ pasts allowing
the same $B,B'$.

Discard the at most $Q$ constant pasts. Repeatedly choose a
coordinate other than distance 1 at which the surviving pasts
vary. Retain the most frequent label there, reserving one past
with a different label as a separate witness and dropping the
rest of its class and all other classes. After
$\lfloor\epsilon\log_Q M\rfloor$ rounds at least
$(M-Q)M^{-\epsilon}$ pasts survive. This procedure never runs
out of coordinates before then, since with more than $Q$ distinct
rows they cannot all agree outside the last coordinate. The
reserved witnesses are all distinct. Each agrees with the final
rows at every previously selected coordinate. Pigeonhole the
ordered pair of labels used for retention and reservation among
the $Q(Q-1)$ possibilities, obtaining the common $A,A'$.

Take one realization of each of the two extensions per chosen
past. All their right starts are distinct, since a start determines
both the past and the next pair. The two starts of any one past
cannot be adjacent, since equal overlapping pasts at distance one
would be constant. Among the reserved pasts, greedily keep one
and delete all those conflicting with its right pairs or having a
lag adjacent to its lag, repeating until exhausted. At most four
other pasts can conflict by pair overlap and at most two by lag
adjacency. The surviving reserved pasts still give
$\gg_{b,\epsilon}\log M$ coordinates. Discard the $O(\log M)$
final rows conflicting with their right pairs and thin the remaining
rows in the same way for pair overlap only. This retains
$\gg_{b,\epsilon} M^{1-\epsilon}$ common pasts and proves the result.

The [sparse comparison](20261227-distinct-differences.md)
has just three recurrent adjacent pairs although the two-shift
estimate holds. Every rectangle there must include some link
with a marker on each side. Each such link occurs at most once
at a given lag of at least two by distinct positive differences.
Thus even these simultaneous witnesses permit a fourth link of
multiplicity one and need not give any recurrent rectangle.

## All shapes and approximate periods

Now suppose there is **no recurrent rectangle** at any fixed
positive lag. This part works on any finite alphabet. Write $q$
for the number of recurrent pair labels. For any $n$ prescribed distinct offsets the number of recurrent
patterns of $P$ is at most
$$
                          1+K n,\qquad K=\binom q2.
$$
Indeed when one coordinate is added, two different old patterns
cannot both extend by the same two labels. An old coordinate on
which they differ would give the rectangle. The increase from
$a$ extensions is $a-1\le\binom a2$. This also shows that no
rectangle can appear between **any two fixed shapes of pairs**.
Choose a distinguishing pair coordinate on each side and project.
The positions cannot coincide, and negative lags just transpose.

For ordinary recurrent digit words, write $p(n)$ for their number
and $d_v^\pm$ for the two degrees at digit $v$ in the graph of
recurrent pairs. For $n\ge2$,
$$
 p(n+1)-p(n)\le\min\left(\sum_v\binom{d_v^+}2,
                                  \sum_v\binom{d_v^-}2\right).
$$
In fact $p(n)$ is **eventually exactly affine**. For each pair
of different possible next pair labels there is at most one
length-$n$ digit past allowing both, counting the common first
digit of the next pair as the end of the past. Existence persists
under shortening to a suffix. Thus the list of such pairs eventually
stabilizes. Two members of this list having different pasts keep
different pasts at all larger lengths. After one further stabilization
the partition by equal past is constant. Each part describes exactly
one branching past with its full set of extensions. The other degree
bound follows by reversal of recurrent words.

For the digits of $\pi$, [two-shift separation](20261227-shifted-blocks.md#separation)
therefore forces the **last start of a nonrecurrent length-$n$ word**
to be $\omega(n)$ under the no-rectangle assumption. Indeed for any
fixed $A>0$, all length-$n$ words on $[An,(A+K+2)n)$ are distinct
for large $n$, while at most $1+K(n-1)$ are recurrent. Thus at
least $2n-O(1)$ starts there carry nonrecurrent words.

Even if a **finite** set $S$ of lags has recurrent rectangles,
the recurrent count $p(n)$ is still eventually affine, with slope at
most
$$
      q^{|S|}\min\left(\sum_v\binom{d_v^+}2,\sum_v\binom{d_v^-}2\right).
$$
For each pair of next labels, any two pasts allowing both may
differ only at distances in $S$ in their pair labels. When $n$
exceeds every member of $S$, index the possible pasts also by their
labels at these distances. Now there is again at most one past
per index, and suffix shortening preserves the index. The same
stabilization applies, as does reversal. The argument for late
nonrecurrent words of $\pi$ then works with the enlarged linear
bound. Thus failure of eventual affine growth of the recurrent
count would even imply **infinitely many** recurrent rectangle lags.

Return to the case with no recurrent rectangle. There is a stronger metric conclusion. For **any** $n$-coordinate
shape of pairs, the largest number of recurrent patterns at mutual
Hamming distance at least $\delta n$ satisfies
$$
                   M\le 2+ 8 K^2/\delta,\qquad 0<\delta\le1.       \tag{1}
$$
Assume $K>0$, the constant case being immediate. Sample
$l=\lceil4K/\delta\rceil$ coordinates independently and uniformly
with replacement, projecting these $M$ patterns. Give each distinct
projection its multiplicity. Connect projections differing at one
coordinate by an edge of weight the smaller multiplicity.
Any subset of $h$ projections spans at most $K h$ edges. In each
connected component all coordinates used by edges occur in a spanning
tree, and each coordinate has at most $K$ edges by the rectangle
prohibition. Summing over the integer weight levels bounds the total
weight by $KM$.

Condition on all sampled coordinates except one. Each class of
$a$ originally distinct patterns agreeing there splits into sizes
$a_j$ at the remaining coordinate. Its contribution in this
direction is $\sum_{j<k}\min(a_j,a_k)\ge\sum_{j<k}a_j a_k/a$.
The expectation is at least $\delta(a-1)/2$ by separation.
There are at most $1+K(l-1)$ classes. Adding the $l$ directions
gives $KM\ge l\delta(M-1-K(l-1))/2$, proving (1).

For example every recurrent word of $n+R$ consecutive pairs, with
$R>2+8K^2/\delta$, has a shift $1\le s\le R$ with at most
$\delta n+R$ mismatches where the two copies overlap. Apply (1)
to its first $R+1$ length-$n$ subwords. The proof of (1) is finite.
If a collection of observed patterns breaks the bound using $q$
for the number of labels in the collection, the
rectangle already occurs at a difference of two of the sampled
offsets, using starts from the collection.

## An aperiodic decimal example with all 100 adjacent pairs

The [three-pair classification](20261229-fixed-rectangles.md) by sparse departures from a periodic
word does not persist. There is a uniformly recurrent decimal
example with **all 100 adjacent pairs**, no rectangle at any lag,
and $p(n)=50n$ for $n\ge2$.

Use the following circular list $w$ of $Q=50$ colors.

    05191708073716362725384618281547490645260929483935

The $2Q$ pairs $(w_i,w_{i+h})$, $h=1,2$, are all distinct.
For a finite check, at the five positions with any chosen color,
the next colors are the entire opposite half of the alphabet
and those two steps later are the entire same half, using the
split $0,\ldots,4$ and $5,\ldots,9$.

Partition the circle into $Q$ successive equal half-open intervals
colored by this list, and code an irrational rotation by
$1/Q<\theta<2/Q$. The adjacent pair identifies one of $2Q$
intervals of positive length less than $1/Q$. At a fixed lag a
rectangle would give two disjoint such intervals and two disjoint
translates intersecting in all four ways. Their total length is
less than one. Cut the circle outside them. On the line both
translates would have to bridge the gap between the first two
intervals, impossible.

The boundaries used for $n$ digits are the $Qn$ distinct points
$i/Q-j\theta$ with $0\le i<Q$ and $0\le j<n$. For $n\ge2$
each word determines a single interval, since it is an intersection
of translated short pair intervals, each of length less than half
the circle. This intersection, when nonempty, is connected by
cutting opposite any common point. Every boundary changes the
word since consecutive colors differ. Irrational rotation visits
each interval with bounded gaps by density and compactness.
Positive frequency of mismatches at every fixed shift follows
by taking an open subinterval on which the pair changes.

## Ordinary complexity can approach exponential arbitrarily slowly

Even keeping this **same recurrent language**, for any function
$g(n)\to\infty$ there is an example of ordinary complexity at
least $\exp(n/g(n))$ at all sufficiently large $n$. This construction
works for any non-eventually periodic recurrent word.

Use the graph of its length-$j$ words with length-$(j+1)$ words
as directed edges. Recurrence makes this graph strongly connected,
and nonperiodicity gives a branching vertex. Choose two closed
walks there starting with different edges, repeating to make their
lengths equal to $h_j$. Thus for every $n$ one can spell at least
$2^{\lfloor n/h_j\rfloor}$ different strings of $n$ newly appended
letters by concatenating walks, padding the end as necessary.
Choose increasing thresholds $N_j\ge2h_j$ so
$g(n)\ge2h_j/\log 2$ for all $n\ge N_j$.

Stage $j$ visits all vertices and spells all these strings for
$N_j\le n<N_{j+1}$, using connecting walks. To start the next
stage with its entire $(j+1)$-word present, end at its prefix of
length $j$ and append its last letter. Every fixed forbidden word
then occurs only finitely often,
and every prescribed recurrent word occurs at all sufficiently
large stages. This preserves the recurrent language and proves
the bound. In the rotation example the resulting ordinary entropy is still zero, since for each fixed
length all sufficiently late blocks are recurrent and there are
only linearly many such blocks.
