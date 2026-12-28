# Copies from an edited prefix of π

**Label** — proof sketch, using [rank on unions of intervals](20261227-interval-rank.md)
and hence the cited integer Subspace Theorem for curve periods. This uses
only its fixed-parameter conclusion. There is no quantitative estimate on
the rate of divergence.

Let $x$ be the fractional digits of $\pi$ in any fixed integer base
$b\ge2$, starting at zero. Fix $t\ge1$ and $D\ge1$. Let $1\le R=o(N)$
be integral. Edit $x[0,N)$ to a word $y$ at unit cost $E$, allowing
insertions, deletions and substitutions. Parse $y$ into $J$ phrases.
Allow literals of one letter and the following real identities on a
phrase of length $m$ starting at $u$.
$$
 y_{u+n}=\sum_{s\in S}a_s y_{s+n}+\lambda w_n+v_n
                    \qquad(0\le n<m).                             \tag{1}
$$

* The sources are length-$m$ intervals in **the edited text** $y$.
  Initially require $s<u$, with overlap allowed. The set $S$ fits in
  at most $t$ intervals of $R$ consecutive starts. Thus even arbitrary
  real filters on $t$ such groups of sources are allowed.
* The vector $w$ is a fragment from a dictionary whose union
  of length-$l$ factors has size at most $Dl$ for each $l\ge1$.
  Each phrase may use its own dictionary. The term is optional.
* The additive correction $v$ has Hankel rank at most $R$, meaning
  every rectangular matrix $(v_{a+i+j})_{0\le i<I,0\le j<J'}$ fitting
  in it has rank at most $R$. This includes every sequence satisfying
  a linear recurrence of order at most $R$. All real coefficients and
  corrections can vary independently across phrases.

Then uniformly
$$
                     E+J=\omega(\log(N/R)).                         \tag{2}
$$
In particular for $R\le N^{1-\delta}$ with fixed $\delta>0$ the cost
is superlogarithmic in $N$. Even after $O(\log N)$ edits this applies
to ordinary LZ77 phrase counts and binary straight-line grammar size.
A copy followed by a letter splits into two phrases. For a grammar,
expand a nonterminal only at its first occurrence in a left-to-right
traversal. All later occurrences copy already completed text by
acyclicity. The number of leaves is at most one plus the number of
expanded binary productions.

**Bidirectional references.** Allow any $s\ne u$, even with cycles.
If $E+J=O(\Lambda)$ for $\Lambda=\log(N/R)$, then for every fixed
$A\ge1$ almost every position in logarithmic measure needs a
source much farther out. Precisely, writing $S(j)$ for the source
starts of the phrase containing $j$ and $\max\varnothing=0$,
$$
  \sum_{\substack{R\le j<|y|\\ \max S(j)\le A(j+1)}}\frac1{j+1}
                             =o(\Lambda).                          \tag{3}
$$
This implies (2) immediately for backward references and even
for any fixed multiplicative lookahead. It leaves unrestricted
bidirectional phrase counts open.

It also gives a weighted bound. Put
$d_u=\log\max(1,(\max S+1)/(u+1))$ on each phrase. For every fixed
nonnegative $\Phi$ with $\Phi(d)/d\to\infty$,
$$
                 E+J+\sum_u\Phi(d_u)=\omega(\Lambda).
$$
Indeed if $E+J=O(\Lambda)$, positions with $\max S(j)>A(j+1)$
have total weight $(1+o(1))\Lambda$ by (3). Each contributing
phrase has $d_u>\log A$ and accounts for weight at most $1+d_u$.
Let $A$ grow after taking the limit.

## A long piece with all its sources intact

Suppose (3) fails. Mark inserted or substituted letters of $y$ and
the next letter after each deletion if present. At most $E$ marks
suffice. Every unmarked interval maps by translation to identical
contiguous text in $x$, with the mapping strictly increasing across
all unmarked letters.

For some fixed small $\epsilon,\rho>0$, along a subsequence
$\gg\Lambda$ dyadic bands $[P,2P)$ in $y$ with
$R(N/R)^\epsilon\le P\le N/4$ each contain at least $\rho P$
positions counted in (3). Indeed the discarded ends have weight
at most $\epsilon\Lambda+O(1)$ and each band has bounded weight.
Here $E+R=o(P)$ uniformly. On all but a small fraction of these
bands the number of marks and phrase cuts is bounded by a fixed
constant, by disjointness. Thus there is an unmarked piece of one
phrase of length at least $2cP$ for a fixed $c>0$, with all its
sources starting at most $2AP$. To see this, choose a piece
containing $\gg P$ of the counted positions.

Also require that $[cP/2,(2A+3)P]$ has only a bounded number of
marks. This discards another small fraction by bounded overlap,
choosing the bound after fixing $c,A$. Take a surviving band and
use only the last half of the piece, so all source positions are
in this enlarged interval. Indeed $n\ge cP/2$ and $n<2P$ there.

Group $S$ into at most $t$ clusters of diameter below $R$. For each
cluster discard those $n$ for which its whole translated hull
$[\min s+n,\max s+n]$ contains a mark. Each mark removes at most
one interval of at most $R$ offsets per cluster. There remain a
bounded number of pieces of total length $\gg P$, since $R=o(P)$.
Take one of length $M\gg P$. Throughout this piece (1) now holds
on actual digits of $x$ at starts $O(P)$. Each source cluster
still has diameter below $R$, since its consecutive translated
hulls form one unmarked interval. The target start remains distinct
from every source start, even for overlapping references.

## The rank contradiction

Write $F$ for the forward shift. Moving all digit terms to the
left on the last piece gives
$$
             (B(F)x)_j=\lambda w'_j+v'_j\qquad (0\le j<M),
$$
where $B$ has the target monomial with coefficient one and source
monomials with the negative coefficients, so $B\ne0$. Take
$l=\lfloor M/(D+2)\rfloor$. Among the $M-l+1>Dl$ starts in $w'$
two length-$l$ factors agree, say at $a<a+d$. If the dictionary
term is absent use $a=0,d=1$. Subtraction gives
$$
             (F^a(1-F^d)B(F)x)_j=v'_{a+j}-v'_{a+d+j}
                               \qquad (0\le j<l).
$$
The right side has Hankel rank at most $2R$ by restriction and
subadditivity. Its matrix on $2R+1$ columns and $l-2R$ rows has
a nonzero right kernel vector, defining a polynomial $Q$ of degree
at most $2R$. Thus the nonzero polynomial
$X^a(1-X^d)B(X)Q(X)$ gives an exact dependence on $l-2R\gg P$
consecutive rows of $x$. Its support fits in $2(t+1)$ intervals
of total size $O_t(R)=o(P)$ inside $[0,O(P)]$. This contradicts
the [full column rank assertion](20261227-interval-rank.md) at scale
$P$. In particular no restriction on the heights of the real
coefficients is needed. The result concerns compression and gives
no prescribed digit or word.

## A quantitative obstacle

An estimate for **two powers** with a growing height ratio would give
explicit information even for ordinary copies. Compare
[Anderson's determinant for a common multiplier, pp. 5–8](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits.pdf#page=5)
and the [extension to varying cofactors](20261228-mask-bases.md).
A length-$L$ match at $i>j$ gives
$\|(b^i-b^j)\pi\|< b^{-L}$. Writing
$b^i-b^j=b^j(b^{i-j}-1)$ in the varying-cofactor bound pays
essentially $i-j$ places. For $L$ much smaller than $i-j$ the cost matters.

**Label** — `conjecture`. For fixed $b$ and every sufficiently large
integer $h$, at most $O_b(h^2\log^2 h)$ dyadic $P\ge h$ admit
$$
       P\le i<2P,\quad i/h\le j<i,\qquad
       \|(b^i-b^j)\pi\|<b^{-i/h}.                                \tag{4}
$$
This conjecture is unnecessary for (2) or (3). For ordinary unedited
copies it would yield $\gg (\log N)^{3/2}/\log\log N$ phrases.
Indeed choose $h$ dyadic of order $c\sqrt{\log N}/\log\log N$ with
$c$ small enough. On $\gg\log N$ good bands between $\sqrt N$ and
$N/2$, no word of length $8P/h$ starting in $[P,3P/2)$ has an
earlier occurrence. Advance both starts by $4P/h$ to meet the
lower cutoff on $j$ and apply (4) to the remaining suffix.
Each such band therefore needs $\gg h$ phrase boundaries.

**Label** — `proof sketch` for the following obstruction.
Put $B=b^i$, $C=b^j$, $z=C/B$ and take $p,q$
nearest to $(B-C)\pi,C\pi$ respectively. For an integer $a$ put
$\zeta=2\mathrm i a\pi+\log(1+t)$ and use the local coordinates
$$
 X=2\mathrm i a(p+q)/B+\log(1+t)+u+zv,\qquad
 W=2\mathrm i a q/C+\log(1+t)+v .
$$
Then $X-\zeta-z(W-\zeta)$ equals $u$ plus a constant of modulus
$2|a|\|(B-C)\pi\|/B$. The upper estimate can thus exploit the
small error. But the derivative in $v$ also hits $X$. With columns
$BX,CW$ and rows extracting $v$ (divided by $C$) and $t$, one gets
$$
               \begin{pmatrix}1&1\\B&C\end{pmatrix}.
$$
Counting the two distinct coordinate labels as in an ordinary
derivative expansion would require divisibility by $BC/C=B$.
The determinant is $C-B$, divisible only by $C$ among powers
of $b$. Charging the $X$ part of the $v$ row to the $W$ label
instead gives the same label to independent vectors $(1,1)$ and
$(0,1)$. In the coordinates $BX-CW,CW$ the same loss appears
in the logarithm coefficient $B-C$.

This refutes the proposed **termwise** divisibility rule. It leaves
open cancellation in full minors. A proof of (4) would need separate
control of that cancellation or a different arithmetic argument.
