# Four strict orders on three consecutive digits

**Label — proof sketch.** Let $w$ be a word of length $N\ge1$
on $b\ge2$ ordered letters. Let $L$ be the longest stretch of
period one or two. Write $V_i$ for the three consecutive letters
starting at $i$, ordered lexicographically. There exists $C_b$
such that for $N>C_b L$, each of the following orders occurs
at some $i<j<k$ in arithmetic progression with all three readings
inside the word.

| Order | Inequalities |
|---|---|
| $231$ | $V_k<V_i<V_j$ |
| $213$ | $V_j<V_i<V_k$ |
| $132$ | $V_i<V_k<V_j$ |
| $312$ | $V_j<V_k<V_i$ |

The progressions can differ between orders. Complementation
reverses all comparisons, so it suffices to prove 132 and 231.
No explicit $C_b$ or lower bound on the step is claimed.

In particular all four orders occur inside **every** sufficiently late
window $[N,2N)$ of $\pi$ in any fixed base $b$, and inside every
fixed positive proportional subwindow. More generally, if $N/L$
tends to infinity, subdivision gives $\gg_b N/L$ witnesses with
pairwise disjoint sets of letters, separately for each order.
For $\pi$ this applies also on $a+d\mathbb N_0$ when reading
$3d$ digits, by using base $b^d$. Indeed a period-two stretch of
length $L$ at grouped position $s$ gives
$$
       \|(b^{2d}-1)b^{a+ds}\pi\|\le (b^{2d}-1)b^{-d(L-2)},
$$
and [the one-term estimate](20261229-change-alternative.md#independent-bound-from-the-integer-subspace-theorem)
excludes $L$ proportional to unbounded $s$. These assertions
place no condition on the number of recurrent pairs.

For arbitrarily late occurrences of 132 and 312 without prescribed
windows, an irrational with only the constant-run bound $o(s)$ at start $s$
already suffices. Indeed if $132$ were missing on a tail, the
alternation argument below would bound all its period-two
nonconstant stretches. Each first occurrence considered there
has a finite discrepancy by irrationality. The finite result
would then contradict absence on $[N,2N)$ for large $N$.

## The finite bound for 132

### Removing alternating stretches

Suppose there is a sequence of counterexamples missing $132$ with
$N/L\to\infty$. Write $w_i$ for individual letters. Trim the last two sites while retaining the original readings.
Every run of two or more equal letters exiting downward from $c$
inside this trimmed word has no
earlier letter below $c$ before the run. Indeed otherwise take the
last such position $i$. Take $k$ of the same parity as $i$ among
the last two copies of $c$. If $u=1$ or $2$ copies remain at $k$,
the $u+1$ letters from the midpoint are all at least $c$. This
gives $132$ using at most three letters.

Consider seven consecutive letters $lHlHlHl$ at $p$ with $l<H$.
No earlier $i$ of the parity of $p$ has $V_i<lHl$. Otherwise take
the last such $i$. The midpoints of $i$ with $p,p+2,p+4$ are three
consecutive positions, all with readings at most $lHl$. In
particular all three letters are at most $l$. If $i=p-2$, this
includes $p+1$, impossible. Otherwise one of the first two
midpoints has the parity of $p$ and lies strictly between $i$ and
$p$. Its first two letters are at most $l$, so its reading is
below $lHl$, contradicting the choice of $i$.

Continue this alternation to its first discrepancy $q$, or to the
end. An upward discrepancy at an expected $H$ gives $132$ on
$q-3,q-2,q-1$. At an expected $l$ it gives $132$ on $q-4,q-3,q-2$.
A downward discrepancy gives a reading below $lHl$ on the parity
of $p$, at $q-1$ or $q$ respectively. Thus no new such alternation
on that parity can start after $q$. If some final reading is
undefined, there is no room for a later alternation anyway.

Remove the interval of the first such alternation through its
discrepancy for each $l,H$ and parity. Also remove the first
position below each letter $c$ when present, having already trimmed the
last two positions. These are $O_b(1)$ intervals of total length $O_b(L)$.
A longest remaining component has length $m\gg_b N$. On it no
$lHlHlHl$ occurs, and every run of length at least two with an
exit inside the component exits upward.

For every fixed $h$ there is $K(h)$ such that each $K(h)$
consecutive letters of these components contain an $h$-run.
Otherwise arbitrarily long exceptions give a uniformly recurrent
limit without such a run, as in
[reversing comparisons](20261229-six-tail-orders.md#reversing-comparisons-in-recurrent-words).
That argument also excludes $231$ in the limit, using the same
three-digit readings. If nonconstant, its greatest letter is
isolated by the upward-exit rule, which passes to limits on
finite factors. At any interior occurrence of this greatest
letter, the two neighboring readings are smaller, hence must
be equal. This forces another greatest letter two places later
and repeats the intervening letter. Such an alternating tail
is impossible.

### Choosing a common letter

Divide the component into $2^{b+1}$ consecutive blocks of nearly
equal lengths. Pass to a subsequence so that for each block and
each letter the longest run of that letter there stays bounded
or tends to infinity. In each block at least one tends to infinity
by the preceding paragraph. Label it by the least such letter.

Among the first $2^{b+1}-1$ blocks choose two nonadjacent ones
of the same label $A$ with all intervening labels at least $A$.
Indeed a list on $b$ labels with no such pair has length at most
$2^{b+1}-2$ by induction from the empty alphabet. Its least label
appears in at most two consecutive places, with a shorter-alphabet
list on each side.

Fix $h\ge2$ exceeding all lengths of smaller-letter runs across
this range of blocks, including the two chosen blocks. This is
possible by summing the fixed block bounds. Put
$K=K(h)\ge\max(4,h)$. Call a site high if its letter exceeds $A$.
Every interval of length at least $K$ without high sites ends in
at least $h$ copies of $A$ and is pure $A$ after its first $K$
sites. Indeed it has an $h$-run of $A$ in its first $K$ sites,
which can only exit upward.

In each chosen block take an $A$-run whose length tends to
infinity and continue to its first high exit. Both exits exist.
Even in the second block we have an extra block in reserve and
$L=o(m)$. The exit is at most $L$ places beyond that block, and
any overhang preceding it is pure $A$. Work from the start of
the first chosen block through the second exit, so the preceding
nonhigh interval observation continues to hold.

### Increasing gaps

Partition the high sites into successive groups, separating them
whenever at least $K$ nonhigh sites intervene. Denote the first
and last sites of group $n$ by $e_n,v_n$, and write
$$
                r_n=v_n-e_n,\qquad G_n=e_n-v_{n-1}-1,
$$
using a fictitious previous last site immediately before the range
for the initial gap. The two chosen exits are group starts $e_p,e_q$
with $G_p,G_q\to\infty$ and $e_q-e_p\gg_b m$. Indeed there is a
whole block in between and overhangs are $o(m)$. Every intervening
gap has $G_n\le K+L=o(m)$.

If $p\le n<q$ and $G_n\ge2K+2$, then
$$
                    G_{n+1}\ge G_n+r_n+2.                     \tag{1}
$$
Indeed $t=e_{n+1}-2$ starts with two copies of $A$ then a higher
letter. Each high $j$ of group $n$ excludes $t$ from
$$
                    [2j-e_n+3,\ 2j-v_{n-1}-1].
$$
Otherwise $2j-t$ starts with three letters at most $A$, giving
$132$. These intervals have $G_n-2$ sites and successive starts
differ by at most $2K$. They cover $[e_n+3,2v_n-v_{n-1}-1]$.
As $t\ge e_n+3$, we get $e_{n+1}\ge 2v_n-v_{n-1}+2$, proving (1).
It applies throughout from $p$ to $q-1$. In particular
$v_{n+1}-2v_n+v_{n-1}\ge2$.

### Three groups of the same color

Fix $D=2K$. Take $W$ large enough that any $b$-coloring of $W$
successive integers has a monochromatic three-term progression
of step at least $D$, by van der Waerden on every $D$th site.
Put $\epsilon=1/(20(W+2))$. For some $p\le n\le q-W$ we have
$$
                   G_{n+W}\le(1+\epsilon)G_n.
$$
Otherwise geometric growth every $W$ indices gives
$\sum_{j=p}^q G_j=O_W(G_q)$ by summing backward in geometric
groups. But $e_{j+1}-e_j=r_j+1+G_{j+1}\le2G_{j+1}$ by (1).
This contradicts $e_q-e_p\gg_b m$ since $G_q=o(m)$.
Write $F=G_n$. For $n\le j<n+W$ we have
$r_j\le\epsilon F$ and
$$
              F\le v_j-v_{j-1}=G_j+1+r_j\le G_{j+1}
                   \le(1+\epsilon)F .
$$

Choose a site $u_j\in[v_j-K,v_j]$ whose letter exceeds the
preceding letter $c_j$, with every letter on
$[v_{j-1}+1,u_j)$ at most $c_j$. For $r_j<K$ take $u_j=e_j$
and $c_j=A$. Otherwise the last $K$ sites through $v_j$ contain
an $h$-run of a letter $c_j\ge A$. Extend it right to its exit
$u_j$, which is upward and occurs at or before $v_j$ because the
letter just after $v_j$ is at most $A$. If a letter above $c_j$
appears in $[v_{j-1}+1,u_j)$, let $p'$ be the first. Then
$p'\ge e_j$ and $u_j-1-p'\ge h$. The reflection $2p'-(u_j-1)$
lies at or after $v_{j-1}+1$ since $r_j\le G_j$, and its first
two letters are at most $c_j$. The center $p'$ starts above $c_j$
and the endpoint $u_j-1$ starts with $c_j$ then a higher letter.
This is $132$, proving the claim.

Choose indices $a<b'<c$ in progression of step $d\ge D$ among
these groups with common color $C=c_a=c_{b'}=c_c$. Then
$$
            2d^2\le \Delta=v_c-2v_{b'}+v_a\le W\epsilon F
$$
by the second difference and spacing bounds. Therefore
$$
            i=2u_{b'}-(u_c-1)
              \in[v_a-\Delta-2K+1,\ v_a-\Delta+K+1]
              \subseteq [v_{a-1}+1,u_a-2]
$$
for large $F$. Both letters at $i,i+1$ are at most $C$.
The center $u_{b'}$ starts above $C$ and the endpoint $u_c-1$
starts with $C$ then a higher letter. This final $132$ proves
the result.

## The finite bound for 231

Suppose now that 231 is missing on three-letter readings and
$N/L\to\infty$ along counterexamples. Trim the last two sites
so all three-letter readings starting at retained sites exist.
Use $Y_i$ for these readings.

### Trimming exceptional factors

Fix letters $a<b$ and one parity. Reindex at the first occurrence
of $abababa$ on that parity, if any, and write $T=aba$. Then
$Y_{2r}\ge T$ for every remaining even start. Indeed if $k$ is
the first offending even position, then $k\ge6$. The starts
$0,2,4$ all read $T$. Pair them with endpoint $k$. The three
midpoints are consecutive positions strictly before $k$. They
include an even position followed by the next odd position.
The even reading is at least $T$, so either its leading letter
exceeds $a$ or the following letter is at least $b$. Thus at
least one midpoint reads above $T$, giving 231.

Consequently among any three consecutive positions from now on
some leading letter exceeds $a$. Let $r$ be the first even position
with $Y_r>T$, if one exists. Its leading letter is $a$, since
$Y_{r-2}=T$. There can be no later occurrence of $abababa$ starting
at an even position $q>r$. Otherwise pair $r$ with $q,q+2,q+4$.
These endpoints all read $T$, while one of the three consecutive
midpoints has leading letter greater than $a$. This gives 231
again. Thus all starts on this parity lie in one alternating
stretch of length at most $L$, allowing a bounded margin on the
right when no $r$ exists. Remove such a stretch for every pair
and parity.

There is at most one upward exit of a run of five or more
copies of each letter $c$ in the trimmed word. Indeed if $c^5$
exits upward at $s$, work up to the first later position $k$
below $c$ or to the end. Before $k$ there is no $ccc$ after $s$.
Such a run would be preceded by a string of higher letters.
Take the last $c$ before that string and an endpoint of matching
parity among the first two copies of the run. The midpoint is
higher and the endpoint starts $cc$, giving 231. If $k$ exists
and $k-s\le5$, reflect $k$ in $s$. Otherwise for finite $k$
choose $s-4$ or $s-5$ of its parity. That start reads $ccc$,
and the midpoint reads three letters at least $c$, one higher.
Thus $k$ cannot exist and there is no later $ccc$.

Remove those upward exit sites as well. A longest remaining
component still has length $\gg_b N$. It has no alternating
$abababa$ with $a<b$, and every run of at least five letters
with an exit inside the component exits downward.

### Choosing a run near other occurrences of its letter

Consider all sequences of words with these last two properties,
missing 231, whose length divided by their longest constant
run tends to infinity. These conditions on individual words
pass to factors. For each fixed $h$ every sufficiently long
factor must contain an $h$-run. Indeed a uniformly recurrent
limit without such a run would avoid both peaks by the same
reversal as for 132. An interior run of the greatest letter
of length at least two gives 132 by pairing its preceding
position with one of its last two copies of matching parity.
At an isolated greatest letter the neighboring readings must
agree, forcing $abababa$ with $a<b$ by repeating at the next
maximum two places later.

Pass to a subsequence so that the longest run of each letter
is bounded or tends to infinity. Choose a sequence minimizing
the size of the set $S$ of letters in the second category.
It is nonempty by the preceding paragraph. There is an integer
$C\ge1$ such that **every** factor of a word in the sequence,
of length greater than $C$ times its own longest constant run,
contains $c^5$ for every $c\in S$. Otherwise take factors with
unbounded ratio, missing $c^5$ for one fixed $c\in S$, then
pass to a subsequence as above. This contradicts minimality.

Fix $R=100(C+2)^2$. Choose a maximal constant run $[a,a+F)$
with $F\to\infty$ and all runs meeting $[a-RF,a+RF]$ of length
at most $2F$, this neighborhood lying inside the word. To do so,
start with a run of diverging length in the middle third. If a
run longer than twice the present length meets the neighborhood,
move to its start and repeat. The total distance traveled is
$O(R)$ times the global longest run by geometric growth, hence
negligible compared with the word length. The process terminates.
Write $c$ for the final run's letter, necessarily in $S$ for
sufficiently large words.

Every interval of letters at least $c$ inside the neighborhood
has length at most $(2C+2)F$. Indeed, remove its terminal run
of $c$ if present, of length at most $2F$. The rest has no $c^5$
since this would have a downward exit within the interval.
Use the factor bound with longest run at most $2F$.

### Doubling past the local bound

Find $c^5$ in $[a-(2C+3)F,a-2F)$ by the factor bound.
It has an exit to a lower letter at $s<a$. For any interval
$[u,v)$ of letters at least $c$ with $s<u$ we obtain another
such interval
$$
                       [2u-s+2,\ 2v-s-4)
$$
whenever the readings are available. Indeed if a site there
carried a lower letter, pair it with the start $s-1$ or $s-2$
of matching parity. The midpoint reads three letters at least
$c$, while the start reads one or two copies of $c$ followed by
a smaller letter. This gives 231.

Iterate from $[a,a+F)$ using this same $s$. After $t$ iterations
the length is $6+2^t(F-6)$ and the right endpoint is at most
$s+2^t(a+F-s)$. Take the first $2^t>4(C+1)$. Since
$2^t\le8(C+1)$ and $a+F-s\le(2C+4)F$, all intervals and their
readings stay inside the neighborhood. For $F\ge12$ the final
length exceeds $(2C+2)F$, a contradiction.

## Arbitrarily late 231 and 213 for any irrational

Suppose 231 is absent on a non-eventually periodic infinite
word after discarding a prefix. The same trimming argument
removes only a finite prefix. In particular at the first
alternation on a given parity the strict increase at $r$
must eventually occur, since the alternative is a periodic
tail. The uniform constant-run property from the argument
above applies to the remaining word. Let $c$ be the greatest
letter with unbounded runs and fix $h\ge5$ exceeding all
higher run lengths. Every sufficiently long maximal interval
of letters at least $c$ contains $c^5$ and ends with $c^5$
since this run can exit only downward. These intervals are
finite by nonperiodicity and have unbounded lengths.

For such an interval $[u,v)$ and the excluded right endpoint $s$
of an earlier such interval,
all letters in $[2u-s+2,2v-s-4)$ are at least $c$. Otherwise pair
the offending endpoint with $s-1$ or $s-2$ of its parity. The
midpoint reads three letters at least $c$ while the start reads
one or two $c$'s followed by a smaller letter. This gives 231.
Starting with two long intervals, iterate, taking $s=v_{n-1}$
and $[u,v)=[u_n,v_n)$ and passing to the maximal interval
containing the reflected one. Its right endpoint is beyond $v_n$,
so its start is too. For $L_n=v_n-u_n$ this gives
$$
 L_{n+1}\ge2L_n-6,\qquad
 u_{n+1}-u_n\le (u_n-u_{n-1})-L_{n-1}+2.
$$
The positive start differences must eventually become negative. Complementation gives 213.

## Two digits can fail

Put zeros at positions $6n$ for $n\ge1$ and also at $6n+2$
for positive square $n$. Put ones elsewhere. This aperiodic
example has bounded stretches of period one or two, since
positions $6n$ and $6n+4$ differ. Its two-letter readings
are $01<10<11$. In either peak order the endpoints would
have to be $01$ and $10$, one even and the other odd,
impossible on a progression. Complementation gives the
obstruction for the two valley orders.

Thus three letters are sharp under the general hypotheses.
The example says nothing about optimality for $\pi$. The
four orders on three-letter readings alone cannot even force three
recurrent digits. Relabeling the binary example in decimal
can avoid any given nonempty word by avoiding its first digit.
