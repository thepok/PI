# Few recurrent aligned blocks at prime sizes

**Label** — `proof sketch`. All logarithms are natural.
Write $\log^* L$ for the least number of iterated logarithms needed
to reach a value at most one. For a one-sided word $x$ on a finite
alphabet, let $K_m$ count the length-$m$ blocks occurring infinitely
often at zero-based positions divisible by $m$. For a base-$b$
expansion this counts recurrent digits in base $b^m$.

Fix a positive integer $K$. Suppose $K_p\le K$ for every sufficiently large prime $p$. Let $X$
be the two-sided shift with language the recurrent words of $x$.
Equivalently its elements are limits of windows centered farther
and farther out in $x$.

1. The set $P$ of periodic points of $X$ has between one and $K$
   elements, **counting phases**. Every invariant probability measure
   on $X$ is supported on $P$.
2. For every fixed word $v$ absent from $P$, the maximum number of
   its starts in an interval of length $L$ in any element of $X$ is
   $$
         O_{x,K,v}\left(\sum_{j=0}^{\log^* L}(K-|P|)^j\right).   \tag{1}
   $$
   Equivalently this holds in all sufficiently late length-$L$
   intervals of $x$, with a cutoff allowed to depend on $L$.
   The initial term of the sum is one. The order
   $\exp(\Theta(\log^* L))$ occurs already for $K=4$, even imposing
   the bound at every block size.

The immediate bound on recurrent length-$n$ word counts is $K^2 n$
when size $n$ is tested, by taking a pair of aligned templates and an
offset. Testing all large primes still gives a linear bound by using
the next prime. Linear complexity alone permits aperiodic minimal
systems, such as Sturmian shifts. The conclusions above constrain the
locations of defects from periodicity.

For a non-eventually periodic automatic word the final section gives
an explicit lower bound on $K_m$ using multiplicative orders.
No hypothesis on the recurrent menus of $\pi$ is established here.

## Counting starts by residue classes

Call a word $W$ of length $a$ bad if it has no period $\le a/2$.
Write $U_v(L)$ for the maximum number of starts of a fixed word $v$
in $L$ consecutive positions in any element of $X$. All residue
calculations refer to the original aligned coordinates of $x$.
For each fixed finite collection of sizes we can discard a prefix
so that all aligned templates and adjacent template pairs we use
occur infinitely often. Every recurrent interval with its marked
starts has an arbitrarily late copy to which these restrictions apply.

We use the following crossing argument. Suppose some copies of a
bad $W$ cross an aligned boundary between two templates of length
$m\ge a$. At each observed split $1\le k<a$ choose one realizing
pair $A,B$, with $k$ letters in $A$. In each of two intervals of
splits of diameter at most $a/2$, every split is either the first
using its $B$ or the last using its $A$. Otherwise a split $k-d$
using the same $B$ gives period $d$ on $W[k-d,a)$, and $k+e$ using
the same $A$ gives period $e$ on $W[0,k+e)$. Their periodic
continuations agree on the $d+e$ positions of the overlap, hence
everywhere. Indeed comparing positions $d$ apart there shows the
$e$-periodic continuation has period $d$ on a full set of residues
modulo $e$. This contradicts badness. Thus there are at most $4K_m$
crossing offsets. Including the possible start at offset zero, the
starts of a bad length-$a$ word occupy at most $4K_a+1$ eventual
residues modulo $a$.

Now fix an odd prime $a$ so large that all primes from $a$ on
have at most $K$ recurrent templates. Fix a bad $W$ of length $a$.
For a prime $n>a$, the indices of aligned $n$-blocks containing
starts of $W$ occupy at most $B=5K(4K+1)$ eventual residues modulo
$a$. In fact, for each $n$-template containing a full copy fix one
such offset $t$. An occurrence at block index $j$ puts $jn+t$ in
one of the $4K+1$ residues and $n$ is invertible modulo $a$.
For crossing copies apply the same restriction to each of the
at most $4K$ crossing offsets. There are at most $5K$ choices of
$t$ altogether.

We use two elementary prime estimates. With
$\vartheta(y)=\sum_{p\le y}\log p$, one has
$y/2\le\vartheta(y)\le3y$ for sufficiently large $y$.
Indeed $\log\binom{2m}{m}=2m\log2+O(\log m)$ dominates
$\vartheta(2m)-\vartheta(m)$ and is at most
$\sum_{p^j\le2m}\log p$, by the factorial valuations.
The terms $j\ge2$ contribute $O(\sqrt m\log^2 m)$.
The upper bound follows by summing on dyadic intervals up to the
next power of two. In particular there is a prime between $y$ and
$8y$ for large $y$.

For $L\ge a^2$, choose a prime $n$ between $L/(a-2)$ and
$8L/(a-2)$. Then $a<n\le16L/a$. An interval of $L$ positions meets
at most $a$ successive $n$-blocks. Thus
$U_W(L)\le B U_W(n)$. Iterating down to length below $a^2$ gives
$$
       U_W(L)\le B a^2 L^\theta,\qquad
       \theta=\frac{\log B}{\log(a/16)} .                       \tag{2}
$$
Choose $a$ large enough to have $\theta<1/6$.

## The periodic points

Each run of consecutive clean length-$a$ windows has a single
periodic continuation of period at most $a/2$. Indeed two neighboring
windows have periods $p,q\le a/2$ and overlap on at least $p+q$
positions. Their periodic continuations agree there. On $p$ consecutive
positions of the overlap, comparison with positions $q$ farther on
shows the $p$-periodic continuation is $q$-periodic as well. Hence
the two continuations agree everywhere.

There are finitely many bad words, so (2) for these words forces
arbitrarily long clean runs, giving a periodic point by compactness.
Conversely any finite list of distinct periodic points gives distinct
aligned templates at every sufficiently large prime length. Take
the prime large enough to distinguish their prefixes, and coprime
to their periods. In arbitrarily late sufficiently long copies of
each periodic word, aligned starts run through all phases. This proves
$1\le |P|\le K$.

Of the finitely many periodic continuations of clean runs, those
outside $P$ can occur on runs of only bounded length in $X$,
again by compactness. Between the bad starts, a fixed word absent
from $P$ can therefore occur only in those bounded runs or within
a bounded distance of a run end. This proves $U_v(L)=O_{x,K,v}(L^\theta)$
for every fixed $v$ absent from $P$. For an invariant probability
measure, the mass of each such cylinder is at most $U_v(L)/L$,
hence zero. The complement of $P$ is a countable union of these
cylinders.

## Larger sieve and sharper iteration

Put $H=\lceil(\log L)^2\rceil$, $D=K-|P|$, and fix a nonempty
word $v$ absent from $P$. For every sufficiently large prime $p\le H$
at least $|P|$ of the aligned templates belong to periodic points,
so no interior copy of $v$ occurs in them. Every other template
has at most $U_v(p)$ interior starts since it is a recurrent word.
There are at most $|v|-1$ crossing offsets in total. Thus in a
sufficiently late copy of a length-$L$ interval the starts occupy
at most
$$
             R=D U_v(H)+|v|-1
$$
residues modulo each such prime simultaneously.

If there were $R+1$ starts, each prime would divide the product
of their positive pair differences. This is the pigeonhole case of
[Gallagher's larger sieve](https://doi.org/10.4064/aa-18-1-77-81).
The logarithm of the product is at least $H/2-O_{x,K,v}(1)$,
whereas the upper bound is $O((R+1)^2\log L)=o(H)$ since
$R=O_{x,K,v}(H^{1/6})$. The case $R=0$ is immediate. We obtain
$$
      U_v(L)\le D U_v(\lceil(\log L)^2\rceil)+|v|-1              \tag{3}
$$
for large $L$. At most $\log^* L+O(1)$ iterations suffice to reach
a bounded length. To see this let $T_0=1$, $T_{j+1}=\exp(T_j)$.
For large $j$, the map sends lengths at most $T_j^3$ to lengths at
most $T_{j-1}^3$, since $9T_{j-1}^2+1\le T_{j-1}^3$.
Iterating (3) proves (1).

## A four-template example

Set $L_1=10$, $S_j=\sum_{i\le j}L_i$, $S_0=0$ and take
$$
        L_{j+1}=10 S_j\operatorname{lcm}(1,\ldots,S_j).
$$
Put ones at all finite subset sums of the $L_i$, including zero,
with zeros elsewhere. Write $F_j$ for the subset sums using only
the first $j$ terms, so $F_0=\{0\}$. This is a rank-one word up to
exchanging the symbols, with two copies at each step and a growing
spacer between them, in the terminology of
[Gao and Ziegler, §2, p. 5](https://arxiv.org/pdf/1806.11005#page=5).

Given $m$, choose $j$ with $S_{j-1}<m\le S_j$. The support consists
of translates of $F_j$ by sums of later terms. These translations are
multiples of $m$ and are mutually separated by at least $L_{j+1}$,
by domination of the largest differing term. Inside each copy,
$F_{j-1}$ fits in the first block and $L_j+F_{j-1}$ meets at most
two blocks. Thus at most three nonzero block templates and the zero
block suffice. This even holds before discarding a prefix.
For $m=L_j/2+1$ and $j\ge2$ all four templates recur. The second
copy begins two positions before a boundary, so its prefix has a
single one near the end of one block and its remainder first has
a one at position eight in the next. The first copy begins at zero.

For each fixed $j$, the gaps between consecutive copies of $F_j$
are at least $L_{j+1}-S_j$. This rules out any periodic point with
a one, by taking $j$ so that the gap exceeds its period. But $F_j$
recurs, giving $2^j$ ones in recurrent length-$S_j+1$ words.
Since $S_{j+1}\le\exp(O(S_j\log S_j))$, we have
$\log^* S_{j+1}\le\log^* S_j+2$ eventually. Monotonicity between
these scales gives the lower bound $\exp(\Omega(\log^* L))$.

## Automatic words

Let $x$ be non-eventually periodic and $q$-automatic. Let $m'$ be
the largest divisor of $m$ coprime to $q$. With order modulo one
taken to be one, we have
$$
      \operatorname{ord}_{m'}(q)\ll_{x,q}K_m\ll_{x,q}m.          \tag{4}
$$
Thus $K_p\gg_{x,q}\log p$ for primes $p\nmid q$. There are also
$\gg_q H/\log H$ primes $p\le H$ with order $\gg_q\sqrt H$.
Indeed the primes of order $\le c\sqrt H$ divide
$\prod_{r\le c\sqrt H}(q^r-1)$, whose logarithm is at most
$(c^2/2+o(1))H\log q$. Take $c$ small and use $\vartheta(H)\ge H/2$.

**Proof.** Some bad length-$m$ word recurs for each $m\ge2$.
Otherwise a whole tail is clean. For consecutive clean windows with
distinct periods $d,e\le m/2$ their overlap again has length at
least $d+e$. Equal periods require only $d$ common places. Either way
the tail would be periodic. Use a deterministic automaton with output
reading most significant digits first. Choose $\nu$ minimal with
$q^\nu\ge m$. The aligned blocks of length $q^\nu$ with positive
indices $j,j+1$ are determined by the two states reached after reading
$j,j+1$, since the remaining digits run over all $\nu$-digit suffixes.
There are only a bounded number of state pairs and $q^\nu<qm$
possible offsets. This bounds all recurrent length-$m$ words by
$O_{x,q}(m)$ and proves the upper bound. For some fixed offset and a
state pair occurring infinitely often the two blocks contain the
chosen bad word.

For each of the finitely many such recurrent state pairs, the
canonical base-$q$ strings representing its indices $j$ form an
infinite regular language. Indeed a finite automaton checks a pair
of padded strings for the successor relation by a common prefix,
one increment and a suffix of maximal digits paired with zeros.
Allow the extra leading digit in case of overflow and ignore leading
padding in computing states. Project away the second string and
remove the possible initial padding zero to obtain the assertion.
A loop on a sufficiently long accepting path gives
indices with strings $u v^s w$ for every $s\ge0$, with $v$ nonempty
and a nonzero leading digit retained. Their integer values are
$A q^{hs}+B$, $h=|v|$, for fixed rationals $A\ne0,B$, by geometric
summation. Fix one such family for each recurrent state pair.

The corresponding starts multiply these indices by $q^\nu$ and add
the fixed offset. Write $A=A_0/A_1$ with $A_0\ne0$, $A_1>0$
integers. Two such starts equal modulo $m'$ with exponents $s<t$
satisfy $m'\mid A_0(q^{h(t-s)}-1)$ by clearing the denominator
and cancelling the invertible power of $q$. Thus $t-s$ is a multiple
of the order of $q^h$ modulo $d=m'/\gcd(m',A_0)$. This order is at
least $\operatorname{ord}_{m'}(q)/(h|A_0|)$ since reduction modulo
$d$ maps at most $m'/d$ residues to each residue. Consequently at
least this many residues modulo $m'$, and hence modulo $m$, occur
infinitely often. Indeed any fixed residue class of $s$ modulo the
order supplies infinitely many starts and different classes have
disjoint residue sets. The crossing argument bounds the number by
$4K_m+1$. The finite list of families proves (4).

In particular $K_m\asymp_{x,q,S}m$ whenever the primes of $m$
belong to a fixed finite set $S$ of primes not dividing $q$.
For each $p\in S$, choose $t$ with $p^2\mid q^t-1$ and put
$c=v_p(q^t-1)$. The binomial expansion gives
$v_p(q^{tu}-1)=c+v_p(u)$ for $u\ge1$, including $p=2$ since $c\ge2$.
Thus for $p^j\mid m$ the order modulo $m$ is divisible by
$p^{\max(0,j-c)}$. Multiplication over the finitely many primes
gives the claimed linear lower bound.
