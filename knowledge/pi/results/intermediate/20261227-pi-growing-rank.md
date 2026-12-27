# Frequent words of growing length in late windows of π

**Label** — `proof sketch`. The arithmetic input is an external theorem. The deductions
below have no local Lean formalization. No priority claim is intended.

## Two bounds

Write $d_i$ for the fractional digits of $\pi$ in integer base $b\ge2$,
starting with $d_0$. Count overlapping length-$k$ words by their **starts**
in a half-open interval of integers $I$. A word may extend past the right
endpoint. Let $n_w(I)$ be its count and $r_j(I)$ the $j$-th largest count
among the $b^k$ words, including zeros. Take $k\ge1$ and put
$$
 F(y)=\frac{(\log y)^{5/4}}{(\log\log y)^{3/4}}
$$
for sufficiently large $y$. Logarithms are natural unless a base is shown.

**Rank.** Write $Y=N/b^k$ and $I=[\lceil\sqrt{Nb^k}\rceil,N)$. For all
sufficiently large $Y$,
$$
 r_{k+1}(I)\ \gg\ \frac{F(Y)}{bk}.
 \tag{1}
$$
The constant and the threshold for $Y$ are absolute. In particular, for
every fixed $0<\epsilon<1$ and all $1\le k\le(1-\epsilon)\log_{10}N$,
at least $k+1$ decimal words of length $k$ occur
$\gg_\epsilon F(N)/k$ times each among starts from
$\lceil N^{1-\epsilon/2}\rceil$ to $N-1$. The last assertion uses the
common-window choice in the proof below. Its lower bound tends to infinity
uniformly in this range of $k$.

**Clipped sum.** Let $Z=N/k$, $I'=[\lceil\sqrt{Nk}\rceil,N)$. For all
sufficiently large $Z$ there is an integer $B\gg F(Z)$ such that
$$
 \sum_{|w|=k}\min\{n_w(I'),B\}\ \ge\ (k+1)B .
 \tag{2}
$$
In fact, $I'$ contains $B$ disjoint intervals of starts, each exhibiting
at least $k+1$ different words. Thus for any $0\le m\le k$, deleting any
$m$ preferred words leaves at least $(k+1-m)B$ starts. This last assertion
even allows different preferred words in different intervals. Here $k$
can grow much faster than $\log_b N$. The words seen across intervals
need not coincide.

## Arithmetic input and period exclusion

Use Mick Darling, [*A Uniform Lower Bound for Digit Changes of π in Every
Integer Base*, v1, Theorem C, Proposition 3 and (8)](https://hexagonmath.org/pdf/2612.03143v1#page=6).
For one fixed base $b$, dyadic $h=2^a\ge32$ and common $\delta=1/h$,
mark a scale $j\ge0$, $P=2^j$, if there exist integers $u,q,c,i$ with
$$
 b^P\le q\le b^{3P},\qquad q=c b^i,\qquad
 i\ge0,\quad 1\le c\le q^{1/h},\qquad
 |\pi-u/q|\le q^{-1-2/h}.
 \tag{3}
$$
The written denominator need not be reduced. At most
$A_0(a+6)^3h^4$ scales are marked, with $A_0=100\cdot409600^2$.
Darling also marks some initial scales, so his bound covers this subset.
The uniformity is in the bound for each base individually.

[Darling, §§3–4](https://hexagonmath.org/pdf/2612.03143v1#page=4)
describes the basis-exchange modification of the interpolation proof in
[OpenAI's family 017](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/017.md).
The ordinary irrationality exponent $2$ alone does not provide (3)'s
exceptional-scale count. It is the partly smooth denominator bound that
is used here.

For an unmarked $j\ge a$ write $U=P/h$, an integer. **No block beginning
at $i\in[P,2P)$ of length $L\ge8U$ has period $1\le p\le U$.**
Indeed, keep the prefix through the first $i$ fractional digits and then
repeat the first $p$ digits of that block forever. The resulting rational
$u/q$ can be written with $q=b^i(b^p-1)$. It agrees to within
$b^{-i-L}$ of $\pi$, including the possibility of a terminating or
all-$(b-1)$ periodic tail. We have
$$
 b^P\le q\le b^{i+p}\le b^{3P},\qquad
 b^p-1\le b^{P/h}\le q^{1/h}.
$$
Also $(i+p)(1+2/h)\le i+U+4U+2U/h\le i+6U$.
This would give (3). This step is the only arithmetic input on $\pi$.

## Local diversity and exits

Suppose $k\le U$. Every interval of $12U$ consecutive starts contained
in the band $[P,2P)$ has at least $k+1$ distinct length-$k$ words.
Otherwise let $E$ be the set seen, with $|E|\le k$. View the sequence
as a walk on $k$-words, successive words overlapping in $k-1$ letters.
Among the first $k+1$ starts two words agree, and the same is true
among the last $k+1$. The intervening walk extends indefinitely to the
left by repeating the first loop and to the right by repeating the last.
Reading the first letters produces a two-sided sequence whose length-$k$
words all belong to $E$. It agrees with the original first letters on
at least $12U-2k\ge10U$ consecutive positions.

For this two-sided sequence the factor counts $p(t)$ are nondecreasing,
$p(0)=1$, $p(k)\le k$. Some $p(t)=p(t+1)$ with $0\le t<k$.
Each $t$-word has exactly one right extension and exactly one left
extension. For $t>0$ the successor is therefore a permutation on at most
$k$ states, giving period at most $k$ on the orbit in question. For $t=0$
the sequence is constant. Either conclusion contradicts period exclusion.

Pack each unmarked band with $\lfloor h/24\rfloor$ disjoint intervals
of $24U$ starts and split each in half. Both halves obey local diversity.
Let $E$ now be any **fixed** menu of $k$ words. If each first half contains
a start in $E$, there is an exit from $E$ within each packed interval,
since its second half contains a word outside $E$. The destination word of
the exit is a suffix of length $k-1$ of a word in $E$ followed by one
digit. Across all intervals there are at most $bk$ possible destinations.
The counted exit positions are distinct.

## Counting bands

More generally take any real $K\ge k$ and $X=N/K$ sufficiently large.
Put $J=\lfloor\log_2N\rfloor$ and $D=\lfloor(\log_2X)/2\rfloor-1$.
Use $j=J-D,\ldots,J-1$. All these bands lie inside
$[\lceil\sqrt{NK}\rceil,N)$ since
$2^{J-D}\ge N/(2\cdot2^D)\ge N/\sqrt X$.
Choose $h$ dyadic of order $c_0(D/(\log D)^3)^{1/4}$, rounding down,
with a sufficiently small absolute $c_0>0$. Then $a=\log_2 h=O(\log D)$,
$h\ge32$ eventually, and $A_0(a+6)^3h^4\le D/2$.
Also $P\ge K\sqrt X$, so $U=P/h\ge K$ for large $X$, in particular $j\ge a$.
At least $D/2$ bands are unmarked. The total number $B$ of packed
intervals satisfies
$$
 B\ge (D/2)\lfloor h/24\rfloor\gg D h\asymp F(X).
$$

For (2) choose $K=k$. In each packed interval select one start for
each of $k+1$ different words. Each word is selected at most $B$ times,
proving the clipped sum.

For (1) take any $K\ge b^k$ and let $E$ consist of the $k$ most frequent
words in $[\lceil\sqrt{NK}\rceil,N)$, breaking ties arbitrarily. Let
$r$ be the $(k+1)$-st count. If $r\ge F(X)/(bk)$ we are done. Otherwise
the total number of starts outside $E$ is bounded above by
$$
 b^k r\le K F(X)=o(K\sqrt X/h).
$$
This is less than $12U$ in every chosen band. All first halves thus
contain menu starts. The exit count gives $bk\,r\ge B\gg F(X)$,
as each possible destination occurs at most $r$ times. Taking $K=b^k$
yields (1). For the common decimal window take $K=N^{1-\epsilon}$,
so $X=N^\epsilon$ and $F(X)\asymp_\epsilon F(N)$.

## Limits of the argument

**The exit loss can occur.** Fix one dyadic $h\ge32$ and $D$ consecutive
dyadic bands with first $U\ge2k$. On these bands and the next, start
with the periodic decimal template $0^{k-1}1$. In each band put a digit
2 at each of the $h/2$ positions
$$
 P+(2i+1)U+e_i,\qquad 0\le i<h/2,\quad 0\le e_i<k,
$$
choosing the offsets so that the absolute marker positions cycle through
all residues modulo $k$, continuously across band boundaries. Within a band
successive gaps are between $2U-k+1$ and $2U+k-1$. Across the next
boundary the gap is $3U+e'-e$. From every start in this band there
is a marker within $4U$ ahead, followed by no marker for the next $U$
positions. This rules out every period $p\le U$ at length $8U$, exactly
the local restriction used above for this $h$.

Every length-$k$ word meeting a marker has only one. Its offset and the
surviving 1 (or its absence if overwritten) determine the marker's
absolute residue modulo $k$. Each occurrence of that word uses a
different marker of this residue. There are at most $k$ marker-free
words, hence the $(k+1)$-st count on the $D$ bands is at most
$\lceil Dh/(2k)\rceil$. Thus the $1/k$ loss cannot in general be
removed from this single-$h$ local restriction. This model need not
satisfy Darling's full arithmetic hypothesis.

**No fourth pair follows.** For a separate decimal control, concatenate
independent equiprobable blocks 11 and 12. Almost surely the only recurrent
pairs are 11, 12 and 21. For fixed $j$, $1\le h\le j$ dyadic, and fixed
start and period as in the exclusion, condition on the digits through
the first period. The rest of the first $8U$ digits is forced by
periodicity, including at least $\lfloor7U/2\rfloor$ independent random
digits. For large $j$, $U\ge2^j/j$. The union bound over all such
$h$, starts and periods is at most
$j\,2^{2j}\,2^{-\lfloor 7\cdot2^j/(2j)\rfloor}$, summable in $j$.
Almost surely all sufficiently late bands obey this local exclusion
for every dyadic $h\le j$. The bands selected in the counting argument
satisfy $j\ge D$ and $h\le D$ eventually. Thus this control satisfies
both decimal bounds while omitting every late 7. Neither a specified
digit nor a fourth recurring pair nor V1 is proved.

## Reproducible checks

Run `python workflows/experiments/pi_growing_rank_audit.py` from the repository root. Its finite checks have label `experiment`.
They test the local walk argument, integer inequalities, clipped-sum
and exit counting, and a finite marker model. They do not verify
Darling's theorem, the infinite estimates or a property of the digits of π.
