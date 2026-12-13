# A lower bound for the third most frequent decimal pair of π

Status: `proof sketch`, derived from [Yu's Ridout theorem, v1, Lemma 5.1](https://arxiv.org/html/2612.11441v1#S5.SS2).
Not formalized here. No claim of literature priority.

## Frequency bound

Among the first N decimal starting positions of π, the third-largest
two-digit word count grows faster than log N. More generally, for each
fixed base b ≥ 2 and length k ≥ 1, the (k+1)st-largest length-k count
divided by log N tends to infinity. Starts may overlap and words may
begin with zero. Even in each interval of starts [N, 2N) the (k+1)st
count tends to infinity. This does not identify a prescribed word or
prove that three individual digits recur; the leading words may change
with N.

## Periodic stretches are short

For a fixed set S of s allowed k-words, put an edge from one word to
another if the first word's (k−1)-suffix matches the second's prefix.
A path encodes a digit string whose successive k-words are its vertices.
Suppose no vertex has two outgoing edges within its own strongly connected
component. Then each cyclic component is a simple directed cycle.

This condition always holds when s ≤ k. Otherwise two internal edges
at some vertex would give two distinct first-return loops at that
vertex, beginning with different edges. Arbitrary concatenations give
uncountably many paths, and distinct paths encode distinct streams.
But each stream would have at most k distinct k-words, so the one-sided
Morse–Hedlund theorem would make every stream eventually periodic.
There are only countably many such streams.

With starts in [N,2N), define f(N) as the maximum of zero and L−p
over equal factors of length L whose starts in that window are p apart,
with 1 ≤ p ≤ s. Yu's Lemma 5.1 gives f(N) = o(N), uniformly over these
starts. Every run of M consecutive starts in S has a component segment
of length m ≥ M/s, because a walk cannot return to a component it has
left. If m > s, this segment follows a simple cycle of period p ≤ s.
Taking first digits of the vertices gives equal factors of length
m−p, so m ≤ 2p+f(N). If m ≤ s the same upper bound with s in place
of p holds trivially. Hence M ≤ s(2s+f(N)) =: K(N) = o(N).

Let E be the number of starts outside S in [N,2N). They cut the other
starts into at most E+1 runs, giving N−E ≤ (E+1)K(N). Thus E tends to
infinity. For s ≤ k, use p ≤ k and the same bound with s replaced by
k to make this uniform in S (empty S is trivial). Summing over
complete dyadic intervals in the first N starts gives an outside-S
count that is ω(log N), by averaging the diverging per-window bounds.
At each N choose S to be the k most frequent words. The outside count
is at most (b^k−k) times the next-largest count. The same choice within
each single window establishes the claimed local bound.

## Where the argument stops

If some component branches internally, choose first-return loops A
and B starting with different edges. The closed walks AB and BA
have equal length d. Their respective length-d digit blocks (the
first digits along the walks before the terminal vertex) differ:
both walks extend by the same starting vertex's k−1 leading digits,
and that extension lets one reconstruct every vertex of the walk.
Independent concatenation of the two blocks therefore gives a
positive-dimensional uniform self-similar measure on a base-b
grid, with every k-word in S. The [packing separator](../negative/20261213-ridout-decimal-separator.md#a-target-word-separator)
applies to this Ahlfors-regular measure after adding the integer
part 3; almost every point satisfies all the finite-prime Ridout
bounds and has no starts outside S.

In particular, choose the k+1 binary k-words with at most one 1.
The code blocks 0^k and 10^(k−1) (a 1 followed by k−1 zeros) stay
in this language. Hence Ridout alone cannot force an eventual
nonzero (k+2)nd count, when that rank exists. For k=2, a two-digit
alphabet can therefore supply three recurrent pairs without
supplying three recurrent digits. A prescribed block still needs
information selecting that block.
