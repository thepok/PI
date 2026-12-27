# Positions inside frequent words and fourth pairs at short lags

**Label** — `proof sketch`, under Anderson's Theorem 4 as used in the
[frequent-word estimate](20261227-frequent-words.md). Keep its notation
for the base-$b$ digits of $\pi$. Thus $k\ge2$, $X=N/k$,
$G=G(X)=(\log X)^{3/2}/\log\log X$, and
$$
 I=[\lceil\sqrt{Nk}\rceil,N),\qquad
 I_0=[\lceil\sqrt{Nk}\rceil,N-2k].
$$
Write $e(r)$ for the total count outside the three most frequent
lag-$r$ pairs with both endpoints in $I$. Let $P_m(k)$ count the
length-$k$ words occurring at least $m$ times with starts in $I_0$.
Put
$$
 A=\{1\le r<k:e(r)\ge m\},\qquad h=|A|.
$$
Each lag in $A$ has fourth pair count at least $m/(b^2-3)$.

Fix $0<\epsilon<1$. For sufficiently large $X$ and
$1\le m\le c_\epsilon G$ the following holds, with positive
constants independent of the base. Assume $h<k-1$, since otherwise
every short lag already qualifies.

## The position bound

There are digits $a\ne c$ and a set $P\subseteq[1,k)\setminus A$
with
$$
 |P|\ll_\epsilon h/G+kX^{-1+\epsilon}.
 \tag{1}
$$
In **every** counted word only $a,c$ appear. The set $S$ of positions
of $c$ satisfies
$$
 (S-S)\cap\mathbb N_{>0}\subseteq A\cup P,
 \qquad |S|\le 1+h+|P| .
 \tag{2}
$$
The same conclusion holds for **all** length-$k$ blocks in $I$ after
changing at most $(k+1)m$ digits. In particular at least one digit
has frequency in $I$ at least
$$
 1-\frac{h+1}{k}
    -O_\epsilon\left(\frac{h}{kG}+X^{-1+\epsilon}\right).
$$

If $h<c'_\epsilon G$ then **$P$ is empty**, even if $k$ is much
larger than $G$. At every lag outside $A$ the same three pairs
$aa,ac,ca$ occur on $\gg_\epsilon G$ disjoint intervals, all three
in each interval. The witnessing intervals may depend on the lag. For example, three positions of $c$ in a single
counted word force $u,v,u+v\in A$ from the two successive gaps.
For any sum-free $A$ in this regime,
$$
 P_m(k)\le 1+k+\sum_{r\in A}(k-r).
$$
More generally, with $Q=A\cup P$, choosing the two extreme positions
of $c$ yields
$$
 P_m(k)\le1+k+\sum_{r\in Q}(k-r)2^{|Q\cap(r-Q)|}.
$$
These conclusions concern positions inside actual words. They do
not determine $a,c$ or give four recurrent pairs at any fixed lag.

## Why an extra lag forces many fourth pairs

Use the [common-multiplier packing](20261227-common-multiplier.md)
at endpoint $N$ and parameter $X^\epsilon$. It gives
$B\asymp_\epsilon G$ disjoint intervals of $24U$ digits inside $I$
with no internal block of length $8U$ having period at most $8k$.
Indeed $K\ge8N/X^\epsilon\ge8k$, $U\ge20K$ and, with
$U_*$ the minimum of these $U$,
$$
 U_*\gg_\epsilon N X^{-\epsilon/2}/\sqrt{\log X}
            \gg_\epsilon kX^{1-\epsilon}.
$$
Take $m\le B/100$. By the
[three-edge menu proof](20261227-frequent-words.md#proof-of-1)
all unmarked lags use the same alphabet $a,c$ on their menus.
Outside $A$, let $P$ consist of the lags with two loops and one
crossing. Orient $I$ in the common direction where $c$ forces $c$
on these menus. The other unmarked lags have menu $aa,ac,ca$.
Either choice of $c$ is possible if all unmarked menus have two loops.

Suppose $P$ is nonempty. We prove two estimates:
$$
 h\ge B/2-1,\qquad
 |P|\ge 10k^2/U_*\quad\Longrightarrow\quad h\ge (B/2-1)|P|.
 \tag{3}
$$
For the first use $R=\{\min P\}$, for the second $R=P$.
Write $p=|R|$, $g=\gcd R$. In the chosen orientation let
$u_n=\mathbf1_{d_n=c}$. For each $s\in R$ there are fewer than $m$
drops $u_n>u_{n+s}$ in $I$. In any residue class modulo $g$ a
drop across a distance at least $L$ costs at least $p/4$ of these
drops with both endpoints between its endpoints in that class.
For the singleton take $L=g$, by following the progression.
In the second case use the
[distant increase lemma](20261227-strict-comparisons.md#a-distant-increase-costs-many-increasing-edges)
on $1-u$ to take $L=2\lceil4\max R/p\rceil\max R\le10k^2/p$.
Thus $L\le U_*$ in both cases.

In each class delete the earliest right endpoint of such a distant
drop, continuing on the part strictly to its right. These disjoint
charges give at most $4m$ deletions. Call classes with a deletion
exceptional. In every remaining piece the first 1, if present,
forces all positions at least $L$ later in that piece to be 1.

Reserve the last packed interval in the chosen direction. Discard
packed intervals containing a deletion or a digit outside $a,c$,
losing at most $4m+2m$ more. Indeed every outside digit is incident
to an off-menu edge at any one fixed unmarked lag. In each remaining
interval choose a disagreement of $u$ at lag $g$ within its central
$8U$ digits. Otherwise that block has period $g$. Its earlier
endpoint is within $L+g\le2U_*$ of the first 1 in the corresponding
piece, since the two positions are in one piece. The central margins
therefore put that first 1 inside the same packed interval.
Thus each piece serves at most one interval. Exceptional classes have
at most $8m$ pieces in total. This leaves at least $B/2$ distinct
nonexceptional residue classes with a 1 before the reserved interval.

On the central $8U$ of the reserved interval every position in all
these classes carries digit $c$. Their nonzero differences modulo $g$
cover at least $B/2-1$ residues by subtraction of a fixed class.
Every lag $r<k$ in those residues has at least
$\lfloor(8U-k)/g\rfloor\ge m$ pairs $cc$ there, since
$U_*/k\gg G$. For the singleton take just the representatives
$1\le r<g=\min P$. In the second case take all the indicated lags,
none in $P$ since $g$ divides its elements. They must be in $A$,
since the remaining menus omit $cc$. In the second case every residue
supplies at least $\lfloor(k-1)/g\rfloor\ge|P|$ lags.
This proves (3) and hence (1).

## Deductions

An outside digit in a counted word would force $m$ off-menu edges
at any fixed unmarked lag by comparing forward from that position.
A pair of $c$'s at a fixed distance outside $A\cup P$ similarly
forces $m$ off-menu edges. This proves (2). For the edit assertion,
change every outside digit and one endpoint of every forbidden $cc$
to $a$, costing at most $2m+(k-1)m$. Count the $c$'s in disjoint
length-$k$ blocks plus one remainder to get the frequency bound,
using $G/X\ll_\epsilon X^{-1+\epsilon}$.

For $r\notin A\cup P$, at least $B-m$ packed intervals respect the
menu $aa,ac,ca$ internally at $r$. Each displays all three pairs.
Missing $aa$ forces period $2r$. Missing one crossing would leave
only $a$ outside an initial or final $r$ positions, also impossible.
Finally in a counted word with extreme $c$'s at distance $r$, each
interior $c$ must be at distance in $Q\cap(r-Q)$ from the first.
This gives the two displayed counts.
