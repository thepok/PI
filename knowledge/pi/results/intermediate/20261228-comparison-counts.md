# Many distinct comparisons after erasing direction

**Label** — `proof sketch`. Use only the first-repeat bound in
[digit codes](20261227-digit-codes.md#finite-lifts-and-edits).
The counting argument below works for any stream with that bound.

Fix $C>0$. For any $0\le n\le CN$ compare length-$N$ decimal words
of $\pi$ at starts $n+i,n+j$, $0\le i<j<M$. At each position record
one common symbol for equality, otherwise the **unordered** pair of
different digits. Write $W(i,j)$ for this word of comparisons.

* For $M\to\infty$, $M\le N/8$, there are
  $\gg M\min(M,N/M)^{1/4}$ distinct comparison words.
* If $N\ge M^{3/2}$, even after restricting **both** offsets to any given
  $B\subseteq[0,M)$ of size $\ge M^{255/256}$, there are
  $\gg M^{17/16}$ distinct comparison words.
* If $N\ge M^{45/16}$, the second conclusion holds using **one bit**
  per comparison. A single partition of the ten digits into two classes
  works simultaneously for **every** such $B$, recording only whether
  the two digits lie in different classes. It can be taken from the
  15 nonzero linear combinations modulo two of the four binary bits
  of a digit. The choice may depend on $n,N,M$.

The estimates as stated use the external first-repeat theorem.
For $0\le n\le N/64$ the three counts follow already from the
[published irrationality measure](20261227-ternary-order.md#how-much-arithmetic-input-is-needed),
as shown at the end. In the second and third cases one can take a single class with the same first
$\lfloor(\log_{10}M)/256\rfloor$ digits. Hence for any fixed
$0<\kappa<1/256$ all pairs counted there qualify for the
[relative-gap rotation](20261228-lag-panels.md#rotating-a-gap)
with offset scale $M$ and starting scale $n=N$. This counts the
distinct words **before** the pair-dependent shifts. At least
$\gg M^{1/16}$ lag values each support $\gg M^{1/16}$ distinct words,
by choosing one witnessing pair per word and using at most $M$ per lag.

With $n\to\infty$, on any two-digit tail the words are just Hamming
disagreement masks.
Thus too few distinct such masks infinitely often would force at least
three recurrent digits, hence at least four recurrent adjacent pairs.
These are separation estimates for actual comparisons and give no
increase in the ordinary one-stream factor count by themselves.

## Passing to a cyclic orbit

Encode digit $a$ by its unit vector $e_a$ over $\mathbb F_2$.
A comparison is exactly vector addition, including the zero symbol.
If there is no collision between different unordered pairs, the
first two assertions follow at once. The binary assertion is treated
separately below. Otherwise adding the two equalities
gives a vector recurrence over $\mathbb F_2$ on $N$ successive rows.
After cancelling repeated starts and removing an initial shift $s<M$,
it has order $1\le r<M$ and both end coefficients one.

Extend the digits in vector form from $n+s$ by this recurrence,
matching through $n+s+N+r-1$. The extension $w$ is purely periodic
by invertibility on its finite state space. Its least period $T$
is at least $N/2$ for large $N$, since otherwise two starts at
$n+s,n+s+T$ would repeat a word of length $\lfloor N/2\rfloor$.
Let $f$ be the monic polynomial of least degree annihilating $w$
under forward shift. Every annihilator is a multiple of $f$ by
division. In $R=\mathbb F_2[X]/(f)$ the class $x$ of $X$ is a unit
of order $T$.

Every equality of original comparisons implies
$x^i+x^j=x^u+x^v$ in $R$ for the corresponding offsets. Indeed,
read the equality from row $s$ through row $s+r-1$, which uses only
matched digits. The resulting combination of shifts of the extension
vanishes on its first $r$ rows, hence everywhere. It suffices to
lower-bound $|Y+Y|$ for $Y=\{x^i:i\in B\}$, discarding the one zero sum.
Use $B=[0,M)$ in the first assertion.

We use the elementary Plünnecke bound, with $jY$ denoting a sum of
$j$ copies. Let $D\subseteq Y$ minimize $k=|D+Y|/|D|$ over
nonempty subsets. Then $|D+jY|\le k^j|D|$. Indeed add the translates
$D+c$ making up $D+F$ one at a time. If $D'+c$ is the part already
covered, adding $D+c+Y$ to the corresponding union contributes at most
$|D+Y|-|D'+Y|\le k(|D|-|D'|)$. Thus $|D+F+Y|\le k|D+F|$.
In particular $|4Y|\le K^4|Y|$ for $K=|Y+Y|/|Y|$.

## Removing small periods

A divisor $h$ of $f$ has period $\tau$ if $x$ has order $\tau$
modulo $h$. In the first assertion set $m=\lfloor M/4\rfloor$.
If $\tau\le m$, the set $\{x^i(1+x^\tau):0\le i<M-\tau\}$
is contained in $2Y$ and reduces to zero modulo $h$. It has size
$\gg\min(M,T/\tau)$, since the orbit of $1+x^d$ has period
$\ge T/(2d)$ for every positive $d$. Indeed its period $p$ implies
$f\mid (X^d+1)(X^p+1)$, whence $T\mid 2\operatorname{lcm}(d,p)$
by squaring $X^{\operatorname{lcm}(d,p)}+1$.
For $D\subseteq Y$ as in the growth rule at least
$\tau |D|/(2M)$ residues modulo $h$ occur. Adding the set above to
representatives gives
$$
 K^2\gg\min(\tau,T/M).                                      \tag{1}
$$
Suppose $K^4<c_0\min(M,N/M)$ with $c_0$ sufficiently small. Then
every divisor period through $m$ is $\le L=O(K^2)$ and $L^2\le m$.

In the second assertion put $\delta=|B|/M\ge M^{-1/256}$ and
$m=\lfloor\delta M/8\rfloor$. Suppose $|2Y|\le M^{17/16}$,
so $K\le M^{1/16}/\delta$. For $\tau\le m$, consider successive gaps
of $B$ within each residue class modulo $\tau$. There are at least
$|B|-\tau$ gaps in total and their sum is at most $M\tau$. Hence
$\gg\delta M$ of them are at most $4\tau/\delta$. These have at
most $4/\delta$ possible lengths. Choose one such multiple $d$ of
$\tau$ with $|B\cap(B-d)|\gg\delta^2 M$. Use $x^i(1+x^d)$ for these
offsets. Their orbit has period at least $T\delta/(8\tau)$,
so there are $\gg\delta^2 M\min(1,T\delta/(\tau M))$ distinct
values reducing to zero by the maximum multiplicity in $[0,M)$.
The same representative argument gives
$K^2\gg\min(\delta^2\tau,\delta^3 T/M)$. Since $T\gg M^{3/2}$,
the latter term is $\gg M^{1/2-3/256}$ and cannot be the minimum.
Thus $\tau\ll K^2/\delta^2$.
Take $L=O(K^2/\delta^2)=O(M^{9/64})$, again $L^2\le m$.

In either case discard from $f$ the full primary powers of all
irreducible factors having period $\le m$. The discarded product has
period $\le L$. Indeed the period at each higher power at most doubles
by squaring, and periods of coprime products are least common multiples.
Starting from period one, neither procedure can first exceed $L$
without producing a divisor period in $(L,m]$. In the remaining
quotient modulo $g$ we have order $T'\ge T/L$. Every binomial
$x^a+x^b$ for distinct $a,b\in[0,m)$ is now a unit since none of
the remaining irreducibles divides it.

## A ratio count and a missing exponent

For $A\subseteq[0,m)$ let $S\subseteq\mathbb Z/T'\mathbb Z$ consist
of $k$ for which
$$
 x^k(x^a+x^b)=x^c+x^e\pmod g
 \quad(a,b,c,e\in A,\ a\ne b,\ c\ne e).
$$
If every such four offsets allow $H$ common translations into $B$,
then $|S|\le |2Y|^2/H$, provided those translations span fewer than
$T'$ consecutive steps. In fact each ratio has $H$ distinct ordered
representatives modulo $g$ in $2Y\times 2Y$, by invertibility of its
denominator. They cannot represent a different ratio.

First take $A=[0,m)$, $H=M-m$, using nonnegative translations.
Then $|S|\le 2K^2 M<T'$ by the smallness assumption on $K^4$.
Since $0\in S$, some $k-1\in S$ has $k\notin S$.
Choose $a,b,c,e$ for $k-1$. The $m^2$ sums
$$
 (x^a+x^b)(x^i+x^{k+j})
 =x^{a+i}+x^{b+i}+x^{c+1+j}+x^{e+1+j}\pmod g,
 \qquad i,j\in A,
$$
are distinct by $k\notin S$ and invertibility. The right sides are
images of $4Y$. Thus $m^2\le K^4 M$, a contradiction for small $c_0$.

For the second assertion take $1\le q\le\lceil4/\delta\rceil$
such that $F=B\cap(B-q)$ has size $\gg\delta^2 M$.
Partition $[0,M)$ into intervals of length $\lceil4/\delta\rceil$
and a final remainder. There are at most $|B|/2$ pieces, so at least
$|B|/2$ pairs in $B$ share a piece. Pigeonhole their differences.

There is $A\subseteq[0,m)$ of size at least $M^{5/6}$ such that
every ordered four offsets, repetitions allowed, have at least
$M^{5/6}$ common translations into $F$. To see this take 20 independent
uniform translations in $[-M,M]$, retaining offsets sent into $F$
by all of them. The expected number retained is
$\gg M\delta^{41}\gg M^{215/256}$. The expected number of surviving
bad quadruples is at most $M^4(M^{-1/6})^{20}=M^{2/3}$.
Delete one offset per surviving bad quadruple in a suitable outcome.

Now $|S|\le M^{17/8-5/6}<T'/q$ for large $M$ since $T'/q\gg M^{3/2-9/64-1/256}$. The multiples of $q$
cannot all be in $S$, so take $k-q\in S$, $k\notin S$ and a
representation $a,b,c,e$ for $k-q$. Let $J\subseteq[-M,M]$ be
the common translations of these four offsets into $F$.
For some $u$ the set $I=J\cap(u+A)$ has size $\gg M^{2/3}$ by
averaging over at most $4M$ translations. As before all
$$
 (x^a+x^b)(x^i+x^{k+j})
 =x^{a+i}+x^{b+i}+x^{c+q+j}+x^{e+q+j}\pmod g,
 \qquad i,j\in I,
$$
are distinct. Indeed cancel $x^u$ in any collision to use $k\notin S$.
The right sides again come from $4Y$, giving
$M^{4/3}\ll K^4 M\le M^{1+4(1/16+1/256)}$, impossible.

## A single binary partition

Use the four-bit binary labels of the ten digits, which are distinct.
If some bit already gives all distinct comparisons
on the full offset set, we are done. Otherwise each of the four bit
streams admits the recurrence extension above, possibly from different
starts. Align all extensions starting at $n+M$, where all agree with
the actual bit streams for at least $N-M$ positions. Their
vector $w$ has a common recurrence of order at most $4M$ by taking
the product of the four polynomials. Again its period $T$ is at least
$N/2$ by the first-repeat bound at length $\lfloor N/4\rfloor$.

For a uniformly random **nonzero** linear functional $b$ over $\mathbb F_2$,
let $T_b$ be the period of $b(w)$. For every prime $p\mid T$,
the vector extension differs somewhere from its shift by $T/p$.
With probability $8/15$ the functional detects this difference,
so $T_b\mid T$ but $T_b\nmid T/p$. Thus the full power of $p$ in $T$
occurs in $T_b$ with probability at least $8/15$. Consequently
$\mathbb E\log T_b\ge(8/15)\log T$. Choose $b$ with $T_b\ge T^{8/15}$.
Its values on the ten labels specify the partition before $B$ is chosen.

Every equality of its finite comparison words gives a ring equality
as before, reading $4M$ rows starting at offset $M$. The second
argument uses only $T_b\gg M^{3/2}$, which follows from $N\ge M^{45/16}$.
Changing the absolute constants in the small-period count suffices.

## The earlier window without the first-repeat input

For $n\le N/64$, first assume $M\le N/128$. It suffices in the
argument to have $T\ge N/64$ in place of $N/2$, with constants
adjusted. Indeed the only uses are $T\gg N$ and $T>M$.
If $T<N/64$, the recurrence extension or the aligned four-bit
extension gives equal words of length $\lfloor N/4\rfloor$ at
starts $j,j+T$, with $j\le n+M$. Thus
$$
     \|10^j(10^T-1)\pi\|\le10^{-\lfloor N/4\rfloor},\qquad
                   10^j(10^T-1)\le 10^{5N/128}.
$$
This contradicts the classical bound since $6.104\cdot5/128<1/4$,
with bounded multipliers excluded by irrationality. The last two
claims already have $M\le N/128$ eventually. For the first with
$N/128<M\le N/8$, restrict to the first $\lfloor M/16\rfloor$
offsets, which changes the bound only by an absolute factor.
