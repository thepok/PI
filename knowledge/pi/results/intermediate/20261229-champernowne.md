# A strict word count for π and its Champernowne translate

**Label** — proof sketch. Put
$$
 C=0.1234567891011121314\ldots,\qquad X=\pi,\qquad Y=\pi+C .
$$
A joint length-$k$ label at $i$ consists of the two decimal words
starting there on $X,Y$. Leading zeros count. For each fixed $k\ge1$
the **$(10^k+1)$-st largest joint count** tends to infinity on every
$[N,(1+\delta)N)$ for fixed $\delta>0$. On prefixes of length $N$
it is $\omega(\log N)$. This remains true when starts are restricted
to any one residue class modulo $k$.

With unrestricted starts the threshold improves to **$10^k+k$**.
This is sharp simultaneously for every fixed $k$ under the
arithmetic property used here.

Hence the product of the two recurrent length-$k$ word counts is
**strictly greater** than $10^k$. For example, with just two recurrent
digits in either stream, the other has at least $5^k+1$ recurrent
$k$-words. In particular it has at least **six digits**, with sixth
largest count $\omega(\log N)$. The extra one requires an arithmetic
input on $\pi$. Normality of the shift alone allows five. Both
thresholds are sharp at $k=1$.

There is also a coverage consequence. Suppose either stream has
only two recurrent digits. Then either **every digit has positive
lower frequency in the other** or the first stream contains
every word on its two digits. If some output digit has lower frequency zero, the input words even
have simultaneous positive frequency bounds along a common
subsequence, for each fixed word. In particular if only three
adjacent pairs recur in $\pi$, each digit of $\pi+C$ has lower
frequency at least $9/20000$. This last assertion is combinatorial
and holds for any normal shift. No alphabet restriction on $\pi$
is established.

## From ten choices per place to a deterministic decoder

Fix $k$, put $b=10^k$ and group consecutive digits into base-$b$
letters on the requested alignment. Let $x_i,y_i,z_i$ be these
letters of $X,Y,C$ and $c_i\in\{0,1\}$ the carries, so
$$
                  y_i-x_i=z_i+c_{i+1}-b c_i .                    \tag{1}
$$
Consider a putative menu $M$ of at most $b$ joint labels $(x,y)$.
If some finite word on $C$ admits no reading with that menu and
arbitrary endpoint carries, every occurrence costs at least one
exception. Such a word occurs with positive frequency in each
proportional interval, also on the chosen alignment.

For clarity, the last fact and the usual normality here follow by
counting inside the decimal lists of all $n$-digit integers.
Each proportional interval at scale $N$ meets boundedly many
lists with $n10^n\asymp_\delta N$. Split the complete integers
there into groups with a fixed prefix of $\lfloor\sqrt n\rfloor$
digits and all suffixes, omitting at most two partial groups per
list. Prefixes and integer boundaries cost $o(N)$ starts for fixed
word length. To count on a specified alignment, split each list by
the residue of the integer modulo $k$, which fixes its starting
alignment. At an interior offset leaving at least $\sqrt n$ digits
after the word, the free trailing digits give each integer residue
its expected share up to relative error $O_k(10^{-\sqrt n})$.
The discarded final positions cost $o(N)$ too.

We may therefore suppose the whole full shift on $b$ letters is
readable with $M$. For every $r$ the map
$$
       M^r\ \longrightarrow\ \mathbb Z,\qquad
       ((x_i,y_i))\ \mapsto\ \sum_{i=1}^r (y_i-x_i)b^{r-i}
$$
is injective and $|M|=b$. Indeed if its range had size $D<b^r$,
then $m$ such blocks give at most $4D^m$ possible length-$mr$
input words on $C$, by telescoping (1) with just the two exterior
carries. This fails for large $m$.

Put $S=\{y-x:(x,y)\in M\}\subset[1-b,b-1]$. If it contains two
consecutive integers, its $b$ values are distinct modulo $b$.
Otherwise a difference of $b$ in $S$ would cancel against a
difference of one at the preceding position, violating two-block
injectivity. Thus $z_i,c_{i+1}$ uniquely determine $(x_i,y_i)$
and $c_i$ in (1). In the other case $S$ has no consecutive
integers, so its $b$ values are exactly
$1-b,3-b,\ldots,b-1$. They are all odd. Now $z_i$ alone determines
$c_{i+1}$ by parity, so $z_i,c_i$ determine $(x_i,y_i)$ and
$c_{i+1}$. In either case a **two-state deterministic transducer**
in one of the two directions recovers the digits of $\pi$ on
every clean aligned interval from those of $C$ and one end state.
Undefined transitions can be extended arbitrarily.

## Why such decoding fails for the actual π

Use [shift separation](20261227-shifted-blocks.md#separation)
with a bounded number of starts and bounded integer coefficients.
In particular, at distinct starts $\le C_0 L$ no nonzero linear
combination of a fixed number of length-$L$ decimal block integers
of $\pi$, with bounded integer coefficients, can vanish for large
$L$ when the starts have gaps at least $L$. Indeed the corresponding
combination of powers of ten is nonzero by dominance. This is
where the curve-period integer Subspace Theorem enters.

Suppose along a subsequence at most a fixed $E$ aligned labels on
$[N,(1+\delta)N)$ lie outside $M$. We can fix $M$ and the alignment
by finiteness. Some one list of $n$-digit integers contributes a
contiguous stretch of length $\gg_\delta N$. Fix a sufficiently
large integer $J>2k$ depending only on $k,\delta,E$. For each
$J$-digit prefix $P$ let $R_P$ be the stretch of Champernowne
formed by all $n$-digit integers with that prefix, in order.
Each has length $n10^{n-J}\asymp_{\delta,J}N$ and the given
stretch contains $\gg_\delta10^J$ complete such stretches for
all large $N$. Discard the at most $E$ affected by bad starts.

Group the remaining prefixes by their first and last $k$ digits
and the starting alignment of $R_P$ modulo $k$. Within a group,
trim both ends of each stretch inward to the nearest aligned
boundaries. The resulting length $L$ is common. In every copy
of $P$ single out the aligned core running from the first aligned
boundary at or after the start of $P$ to the last aligned boundary
at or before its end. These cores are intact even at the trims.
There are at most $k$ types of cores, indexed by the alignment
of each copy. **Outside the cores all input letters agree** across
the group, since the partial prefixes belong to the common guards
and the suffix strings run in the same order.

Refine by the two-state transfer function of each core type and
the entering state at the decoding end of the trimmed stretch.
This costs at most $2\cdot4^k$ classes. Since all grouping costs
are independent of $J$, we may retain $2k+2$ distinct prefixes
in one class. The entering states of corresponding cores agree
by induction in the decoding direction. Thus the length-$L$
integer of $\pi$ in the stretch for $P$ has the form
$$
             H_*+\sum_{a=1}^k\sum_{c=0}^1 u_{P,a,c} H_{a,c}.
$$
Here $H_*$ is the common contribution outside the cores,
$u_{P,a,c}<10^J$ is the output integer on a core of type $a$
with entering state $c$, and $H_{a,c}$ sums the corresponding
decimal place weights, independently of $P$. The coefficient rows
have $2k+1$ entries and range over a fixed finite set. So the
$2k+2$ block integers satisfy a nontrivial integer relation of
bounded height. Their starts are $O_{\delta,J}(L)$ with gaps at
least $L$, contradicting shift separation.

This proves divergence outside every menu of $b$ labels.
There are at most $b^2$ labels, so the claimed order statistic
diverges too. Sum the off-menu bounds on disjoint dyadic intervals
for the prefix assertion, with a single menu chosen on the prefix.

## Sharp excess for overlapping words

The preceding $10^k+1$ works even on one alignment. With **all**
starts the threshold improves to
$$
                             10^k+k.                              \tag{2}
$$
This has both the same proportional-interval divergence and
$\omega(\log N)$ prefix bound. The last control below shows sharpness
simultaneously for all $k$. We use only the case $k=1$ of the
decoder obstruction in this upgrade.

Fix $k\ge2$, $Q=10^k$, $t=k-1$. Otherwise there are arbitrarily
long proportional intervals with all joint $k$-words in one set
$W$ of size $F\le Q+t$. Indeed finitely many labels and bounded
count outside the proposed menu allow passage to a proportional
subinterval with no exceptions. Take $W$ of minimum cardinality
among all such sequences of intervals, allowing any fixed positive
proportion. Each of its words occurs at least $k$ places from
both ends eventually, since otherwise we can trim and pass to a
subsequence with fewer words.

Pass to a further subsequence with convergent empirical joint laws
of all lengths. Denote the limiting probabilities by $\mu_j$, the
one-symbol probabilities by $p=\mu_1$, and the entropies in nats
by $H_j$, with $H_0=0$. The laws are stationary by endpoint loss.
A joint word of length $j$ determines the corresponding shift word
up to the two exterior carries, so $H_j\ge j\log10-\log4$.
In fact $\max\mu_j\le 2/10^j$ since the right carry alone determines
that shift word modulo $10^j$. The increments of entropy are
nonincreasing by conditioning. Hence all are at least $\log10$.
In particular $F\ge Q$ and
$$
       H_1\le\log10+\log(F/Q)\le\log10+t/Q .
$$

Write $B$ for the indicator of $W$, viewed as a matrix at any
split $k=m+n$, $m,n>0$. Then
$$
        \| B-\sqrt Q\,\sqrt{\mu_m}\otimes\sqrt{\mu_n}\|_2^2
                         \le F-Q\le t,                           \tag{3}
$$
where the norm squares and sums all entries. Indeed the scalar
product of $B$ with the unit tensor is at least
$\exp(H_k-(H_m+H_n)/2)\ge\sqrt Q$ by weighted AM–GM applied to
$\sqrt{\mu_m(u)\mu_n(v)}/\mu_k(uv)$ on the positive mass entries.

### Finding ten joint symbols

In (3) take $m=1$. The sum of the squared distances of
$\sqrt{Q\mu_{k-1}(v)}\,\sqrt p$ to the lines spanned by the
columns of $B$ is at most $t$, counting a zero column as the zero
subspace. Thus some nonzero column, with support $A$, has unit
direction $a$ satisfying
$$
 1-\langle a,\sqrt p\rangle^2\le t/Q,\qquad
 p(A^c)\le t/Q,\qquad \|a-\sqrt p\|_2^2\le1.01t/Q.                \tag{4}
$$
The last inequality uses $t/Q\le1/100$.

We have $|A|=10$. To see this compare $B/\sqrt F$ and
$a^{\otimes k}$ via the square roots of $\mu_k$ and $p^{\otimes k}$.
For two probability vectors the squared distance of their square
roots is at most their relative entropy, by $-\log x\ge1-x$
applied to the square-root ratios. The first two squared distances
are therefore bounded respectively by
$\log F-H_k\le t/Q$ and $kH_1-H_k\le(k-1)t/Q$.
The last squared distance is at most $1.01kt/Q$ by (4) and
$1-x^k\le k(1-x)$ for $0\le x\le1$. Thus
$$
   \|B/\sqrt F-a^{\otimes k}\|_2^2
       \le(1+\sqrt{k-1}+\sqrt{1.01k})^2t/Q<0.12
$$
by direct substitution at $k=2$ and the bound $10k^2/10^k$ for
$k\ge3$. If $|A|\ne10$ the scalar product is at most
$\max((9/10)^{k/2},\sqrt{1.01}(10/11)^{k/2})<0.915$, impossible.

### Counting the words with a symbol outside $A$

Let $R_i$ count words of $W$ with their $i$-th symbol outside $A$.
By (3) and (4), $R_i\le4t$ for each $i$. Indeed on this restriction
the approximating tensor has norm at most $\sqrt{Qp(A^c)}$
by stationarity and its error has norm at most $\sqrt t$.

In fact $R_1,R_k\le t$. At split $1+(k-1)$ each row of $B$
containing $d$ ones has squared distance to the line of
$\sqrt{\mu_{k-1}}$ at least $d(1-d\max\mu_{k-1})$. Thus
$$
        t\ge R_1(1-R_1\max\mu_{k-1})
$$
and similarly for $R_k$. For $k\ge3$ use
$\max\mu_{k-1}\le2/10^{k-1}$. On $[k,4t]$ the quadratic with
this bound has minimum at an endpoint, both greater than $t$.
For $k=2$ use $\max p\le(1/\sqrt{10}+\sqrt{t/Q})^2<0.174$
from the orthogonal projection in (4), giving the same conclusion.

Let $M=|W\setminus A^k|$. Split after $m=\lfloor k/2\rfloor$
places with $n=k-m$. Let $u$ count the ones in rows whose first
$m$ letters contain an outside symbol, and $v=M-u$ the ones in
the other rows with an outside symbol in the final $n$ places.
Apply the row estimate to the first group and the column estimate
restricted to the remaining rows for the second group. The squared
norm of the restricted $\sqrt{\mu_m}$ is at least $1-mt/Q$.
By (3),
$$
    t\ge u(1-u\max\mu_n)+v\left(1-\frac{v\max\mu_m}{1-mt/Q}\right). \tag{5}
$$
We show $M<k$.

* For $k=2$ both $u,v\le1$, so $M=2$ violates (5) with
  $\max p<0.174$.
* For $k=3$, $R_2\le R_1R_3$ because both overlapping pairs
  of such a word occur also as a suffix and a prefix respectively
  of words in $W$, by the interior occurrences above. If $M\ge3$,
  then $1\le u=R_1\le2$ and $3-u\le v\le2u+2$.
  Here $\max p\le(1/\sqrt{10}+\sqrt{2/1000})^2<0.131$.
  At either endpoint for $v$ and each $u$ the lower bound
  $u(1-0.02u)+v(1-0.132v)$ exceeds two, a contradiction.
* For $k\ge4$ we have $u,v\le D=(4n-3)t$ by summing $R_i$
  with the sharper bounds at the two ends. With
  $\lambda=2.01/10^m$, (5) implies
  $t\ge M(1-\lambda\min(M,D))$. For $k\le M\le D$ use concavity
  and check both endpoints. At $M=k$ use $\lambda k^2<1$.
  At $M=D$ use $D=15,36$ for $k=4,5$ and
  $\lambda D<1/2$ for $k\ge6$ by $D<2k^2$. Both values exceed
  $t$, and the bound is increasing beyond $D$.

Finally some $A^k$ word occurs in the middle third of each long
interval, since the contrary would cover that stretch with fewer
than $k$ labels, inconsistent even with the normal shift.
Going forward from this word, the first outside symbol with room
for $k$ starts would create $k$ distinct exceptional words, one
for each possible position of the first outside symbol. Thus a
proportional stretch uses just the ten symbols $A$, contrary to
the decoder obstruction for $k=1$. This proves (2) on proportional
intervals. As before, choose one menu on the whole prefix and
sum the diverging off-menu counts over disjoint dyadic intervals
for the prefix bound.

## Forcing a binary word or a prescribed output digit

Take either stream as input and the other as output. The shift is
$C$ or $-C$, both normal by the count above and digit reflection.
Let $a,a+g$ be the input alphabet, $1\le g\le9$. For any prescribed
word $w$ of length $k$ on these symbols and any output digit $t$,
there is a word of length $2k$ on the shift such that inside it
either the input leaves its menu, or $w$ occurs, or $t$ occurs.

Read right to left, writing the input as $a+gx$, $x\in\{0,1\}$,
and the incoming carry as $c$. The shift digit $z$ gives the output
and new carry by dividing $a+gx+z+c$ by ten. From a known carry we
can force a desired bit $s$ if $t$ is avoided. Set
$z\equiv t-a-g(1-s)-c\pmod {10}$. This determines the next carry,
so $k$ steps can force $w$.

The first $k$ steps synchronize the carry or already force $w$.
If $a+g\le8$ take a zero for the last synchronizing step, and if
$a>0$ take a nine. These reset to zero or one respectively, whatever
the incoming bit and carry. For $g=9$ we have $a=0$. When $t$ is
0 or 9 taking $z=t$ similarly resets to 0 or 1 under avoidance.

It remains to consider $g=9$, $1\le t\le8$. Let $w_i$ be the bits
of $w$ in **reverse** reading order, i.e. rightmost first. Choose
a reference carry path $p_0=0$, $p_i=1-w_i$ for $1\le i\le k$.
For its transition at step $i$ use the following digit.
$$
\begin{array}{c|c}
  p_{i-1}\to p_i & z\\ \hline
  0\to1\text{ or }1\to0 & t\\
  0\to0 & t+1\ (t<8),\quad 0\ (t=8)\\
  1\to1 & t-1\ (t>1),\quad 9\ (t=1)
\end{array}
$$
By division of $9x+z+c$ by ten, every path avoiding $t$ which
meets the reference stays on it. If it stays opposite through a
step, its bit is $1-p_i$. Thus failure to end on the reference
already forces $w$. Now use the last $k$ steps from state $p_k$.

Consequently on any proportional interval of length $M$, writing
$E$ for the input exceptions, $T$ for the count of $t$ and $W$
for the count of $w$,
$$
            2W+2k(E+T)\ \ge\ (10^{-2k}-o(1))M .
$$
Each word witness starts at one of two offsets. For $g<9$ or
$t\in\{0,9\}$ a single reset suffices, giving
$W+(k+1)(E+T)\ge(10^{-k-1}-o(1))M$. The bounds hold for prefixes
as well. Here is the sharper count for three recurrent pairs.
For $g<9$ a specified reset and two forcing digits suffice for
the absent loop. Every such shift triple sufficiently far out
places $t$ in one of the first two positions, so its lower
frequency is at least $1/2000$.

For $g=9$, complement both digit streams and the shift if needed
so the absent loop is $11$ in input bits. This replaces each
carry by one minus itself and changes the target to its complement
when used. Any shift pair $0z$ with $0\le z\le8$ resets the carry
to zero. Indeed at the zero, bit zero resets it immediately.
If the bit there is one, the input bit at $z$ must be zero,
giving no incoming carry at the zero. Prepend the same two
digits forcing $11$ under avoidance of $t$ from known carry
zero. These nine four-digit words have combined frequency
$9/10000$, and each occurrence requires $t$ in one of its first
two positions. Each occurrence of $t$ can therefore be charged
at most twice, as claimed.

## Why five is the arithmetic threshold

There are irrational controls on digits $0,1$ for which the
Champernowne translate uses just $0,2,4,6,8$. At shift digit $z$
and incoming carry $c$, take the input bit equal to the parity of
$z+c$. The outgoing carry is one exactly when $z+c\ge9$.
This defines the infinite carries uniquely, since every digit
$z\le7$ resets them and such digits occur arbitrarily late.
Both input digits recur by normality, and the word forcing
argument even supplies every binary word. All five outputs occur,
for example at even $z$ with a following zero.

Allow also output digit 1. Now **each zero of $C$ permits either
input bit freely**, without altering a single carry, since
$0\le c+x\le2$. Within each list of $n$-digit integers, take
$r=\lfloor n/4\rfloor$ and allow freedom only at the centers of
the last $2r+1$ zeros of integers divisible by $10^{2r+1}$.
Ignore finitely many early lists. The sites have diverging gaps
but maximal gap $o(N)$ up to $N$, since in an $n$-digit list the
spacing is $n10^{2r+1}=o(n10^n)$, with the same order of bound
across a list boundary. Keep all other bits as before. By the
[prescribed-site argument](20261227-sparse-subspace.md#arbitrary-prescribed-sites)
one may choose the free bits retaining the integer Subspace Theorem
property there. Fixed bits between sites are harmless since they
cancel in branch differences, leaving all cylinder mass and
separation estimates unchanged. This control attains six by the
strict joint bound, applied to the control in place of $\pi$.
Moreover without edits there are only ten joint symbols, hence
at most $10^k$ joint words. An edit changes $(0,0)$ to $(1,1)$
surrounded by arbitrarily many $(0,0)$ symbols at late sites.
It adds at most $k$ recurrent joint words of length $k$, giving
equality in (2). No exponential identity is claimed for the control.
