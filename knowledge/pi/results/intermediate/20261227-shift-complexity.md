# Word complexity under nine- and ten-shift misses

**Label** — `proof sketch`. Let $D$ consist of fractional decimals
with adjacent digit sums at most nine, $U=\bigcup_{h=1}^9(\pm hD)$
modulo one, and $p_x(n)$ count all distinct length-$n$ decimal blocks
of an irrational $x$. Suppose every sum of $q$ shifts of $x$ starting
after $N_0$ with pairwise start distances at least $G\ge1$ belongs
modulo one to $U$. Then, with $\varphi=(1+\sqrt5)/2$,

$$
 q=9\implies p_x(n)=O_{G,N_0}(n^{26}\varphi^n),\qquad
 q=10\implies p_x(n)=O_{G,N_0}(n^{24}).
$$

The nine-shift exponential rate is sharp. A binary-valued decimal
containing all finite no-11 words and avoiding 11 has Fibonacci
complexity, and nine shifts always sum into $D$. An example with a persistent ten-shift miss is the
[coefficient-six control](20261227-sparse-shifts.md#a-control-with-coefficient-six).
No complexity lower bound for $\pi$ follows here. A lower bound above
the nine-shift exponential rate would already exclude a three-pair
tail directly by counting its words.

## Finite words and colors

Put $y=x/2520$, $Tz=10z\bmod1$. Choose one occurrence after $N_0$
per length-$n$ word occurring there in $y$, retaining a constant fraction by taking
the largest residue class of starts modulo $\lceil G\rceil+1$.
For any ordered $q$ distinct retained words $w_i$, viewed as decimal
fractions padded by zeros, put
$$
 S_u=\sum_{i=1}^{q-1}T^u w_i+T^{u-1}w_q.
$$
At least one of the 54 colors
$$
 A=\pm2520/h,\qquad c=1000j/h\bmod1,\qquad 0\le j<h\le9
$$
passes every test
$$
 \operatorname{dist}_{\mathbb R/\mathbb Z}
 (A S_u+10^{u-4}c,D)\le\epsilon=10^{-5},
 \qquad 4\le u\le n-10. \tag{1}
$$
Indeed, for the actual tails $2520 S_1\in U$, since staggering
preserves the prescribed spacing. Thus $A S_1+j/h\in D$ modulo
one for some choice. Apply $T^{u-1}$, using $TD\subset D$. Truncation
costs at most $25200\cdot10^{-10}$. There are
$2\sum_{h=1}^9 h/\gcd(h,1000)=54$ colors.

Let $M_q(r,n)$ be the largest size of a family of length-$n$ words
satisfying (1) for every ordered distinct tuple, with colors restricted
to a fixed palette of at most $r$ colors, maximizing over palettes.
In particular $M_q(0,n)\le q-1$. Dropping a common number $s$ of
initial places in all slots shifts the tests by $s$ and replaces $c$
by $10^sc\bmod1$, which stays in the color list.

## Counting by suffixes

Use the tree of $Bw\bmod1$, for $B=1$ or a signed $2520/h$,
reading its $n$ digits from right to left. At depth $d$ a node
specifies the last $d$ digits, viewed as a fraction. Each child
prepends a digit. Each leaf represents at most 2520 original words.
Test nodes only at $9\le d\le n-8$. A node fixes a suffix of the
**original** word of length $l=d$ for $B=1$, and $l=d-3$ otherwise.
Indeed $10^d\mid B(p-p')$ for original integer words $p,p'$ at the
node, and the 2- and 5-adic valuations of $B$ are at most three.
At most 1000 nodes give any such suffix, since it has at most
1000 extensions to $d$ digits, each determining a node.

Below, each bad node has one of a bounded number of labels at its
depth. For any ordered $q$ distinct original suffixes represented
by bad nodes of one label, we may extend each to a word at its node,
so that only a common subpalette of at most $r'$ colors can still
pass (1). Thus the number of bad nodes at depth $d$ is
$O(M_q(r',l))$. Indeed the extensions are distinct, and the tests
on the suffixes alone are inherited by the shift rule above.

Assign each leaf to the deepest bad node on its path, or to the root
if there is none. If every good tested node has at most one child,
each group has bounded size. If instead good nodes have at most two
children and whenever two occur one has only one child, the group at
depth $d$ has size $O(\varphi^{n-d})$ by the Fibonacci recurrence.
To see this, prune to the assigned leaves. Strict descendants in this pruned tree
are good at tested levels. The initial split and the bounded number
of untested levels cost only constant factors.

## Two choices and their tails

First use $B=1$, declaring every tested branching node bad. Its
label records the next nine digits after $b=n-d$ and two available
five-digit blocks $R,S$ ending at $b$ with different last digits.
Use the same label across all slots. Replacing the suffix after $b$
by those nine digits followed by zeros, of value $z$, costs at most
$25200\cdot10^{-9}$ in (1) at $u=b-4,\ldots,b-1$. Thus a color
failing at tolerance $\delta=10^{-4}$ in this model fails (1)
regardless of the remaining digits.

For a multiplier $A$ the first $q-1$ slots at $u=b-4$ after
multiplication take the two values
$A((R\bmod10^4)+z)/10^4$ and its analogue for $S$ modulo one.
The last slot takes two values mapping to these by $T$. Since
$10\nmid R-S$ and the valuations of $A$ are at most three, the
two first-slot values are distinct, merging under $T$ in at most
four steps. Just before merger their difference is $a/10$ with
$1\le a\le9$.

Use this first with $A=2520$ and the full palette. At that time the
model value $Y=2520 S_u$ has two possible tails $TY$ at distance
at least $1/10$ by varying the last slot. Choose one at distance
at least $1/20$ from zero. Varying one other slot gives two points
differing by $a/10$, at distance at least $1/110$ modulo $1/11$.
Choose one at distance at least $1/300$ from the elevenths. It is
also at distance at least $1/200$ from the tenths.

Opposite colors $(A,c),(-A,-c)$ cannot both pass this model test.
Indeed if $v,-v$ are within $\delta$ of $D$, then $v$ is within
$\delta$ of a tenth or an eleventh. Away from the tenths the digit
$a$ is stable and the hull for $D$ is $[a/10,(a+1)/11]$, by
alternating $9-a,a$ after $a$. The reflected hull begins at
$(a+1)/11$. But $hv=\pm Y$ modulo one for the color value $v$,
and $9\delta<1/300$. Thus $r'=27$ works for either $q$, giving
$$
 M_q(54,n)\ll 1+\sum_{d=9}^{n-8}M_q(27,d). \tag{2}
$$

For ten shifts use the same raw tree with any remaining palette,
padding to size $r$ if necessary.
For each color use its own pre-merger time above and put
$g=\gcd(a,10)$. With the last slot fixed the ten counts of the
second choice among the first nine slots give a whole class of
first digits modulo $g$, including one at least $10-g$. The tail
$t$ is fixed. If all choices passed within $\delta$, then
$$
 t\in[-10\delta,g/11+10\delta]\pmod1. \tag{3}
$$
Indeed outside the boundary neighborhood the first digit is stable
and the largest tail after digit $a'$ is $(10-a')/11$.
The two last-slot choices give tails at distance at least $g/10$,
greater than the arc length. Thus each color fails for one of the
same twenty choices of count and last slot. A common choice removes
at least $\lceil r/20\rceil$ colors from a palette of size $r$.
This gives the recurrence in (2) with $54,27$ replaced by
$r,r-\lceil r/20\rceil$. From 27 it takes four steps to 19 and
nineteen more to zero. Each summation costs one degree, proving
$M_{10}(54,n)=O((n+1)^{24})$.

## The nine-shift Fibonacci bound

For any nonempty palette choose one color $(A,c)$ and use $B=A$.
At a tested node use time $u=n-d-1$. The first eight multiplied
terms can be any children and the last any grandchild. Truncate
the common node value to its first nine digits, at cost at most
$9\cdot10^{-9}$. Declare the node bad if some selection fails that
color at tolerance $\delta$. Its label records those nine digits
and the selected child digits and grandchild digit pair. This
eliminates the chosen color uniformly for that label, so $r'=r-1$.

At a good node take two children differing by $a/10$ modulo one.
For $g=\gcd(a,10)>1$, the nine counts among eight slots still cover
a whole residue class. Formula (3) again gives a contradiction.
For $g=1$ the first digits cover nine values, including one at least
eight. The two tails therefore lie in
$[-10\delta,2/11+10\delta]$, an arc shorter than $2/10$. The
children must be neighbors and there can be at most two.

Order them so the second adds $1/10$ modulo one. In this real arc
the tail for a grandchild of the second child is the other tail plus
$1/10$, hence exceeds $1/11+10\delta$. The test point’s first digit cannot be
nine. Increasing the count of second choices adds one to the first
digit cyclically, so the count-zero digit must be zero. Two distinct
grandchildren mapping to that second child would change it,
impossible. The Fibonacci bound on good nodes applies, giving
$$
 M_9(r,n)\ll\varphi^n+
 \sum_{d=9}^{n-8} M_9(r-1,d-3)\varphi^{n-d}.
$$
For $r=1$ the geometric sum gives $O(\varphi^n)$, then induction
gives $O((n+1)^{r-1}\varphi^n)$. Apply (2), where summing an
exponential times a polynomial preserves its degree.

Finally multiplying a length-$n$ cylinder by 2520 hits at most 2520
half-open cells at that depth by grid alignment. Restoring the
discarded starts gives both bounds for $x$.

## Topological weak mixing under a ten-shift miss

**Label** — `proof sketch`. Use the sets $D,U$, decimal map $T$, and
the ten-shift hypothesis of the word-complexity argument. Let $X$
be the one-sided subshift of digit sequences all of whose prefixes
occur arbitrarily late in the decimal expansion of $x$. Write
$\sigma$ for the left shift and $\rho(z)=\sum_{j\ge1}z_j10^{-j}$
for the real value of a sequence, allowing both spellings at endpoints.

Then $X$ contains no infinite closed shift-invariant subsystem $Z$
with the **simultaneous hitting property**. This property says that
for any finite list of pairs $(P_i,Q_i)$ of nonempty relatively
open subsets of $Z$, there is one $t\ge0$ such that
$P_i\cap\sigma^{-t}Q_i\ne\varnothing$ for every $i$.

This hitting property is equivalent to topological weak mixing, meaning that
$\sigma\times\sigma$ is topologically transitive on $Z^2$.
Indeed rectangles form a basis, so weak mixing is the two-pair
case. To combine two pairs choose $s$ with
$P_1\cap\sigma^{-s}P_2$ and $Q_1\cap\sigma^{-s}Q_2$ both nonempty
by the two-pair case. A hitting time for these two intersections
as source and target works for both original pairs, by commuting
the shifts. Repetition combines any finite list.

### Fixing the colors

For any ten points $z_i\in X$, even with repetitions, put
$w_i=\rho(z_i)/2520$. Define on the circle
$$
 S_u=\sum_{i=1}^9 T^u w_i+T^{u-1}w_{10}.
$$
Then $2520 S_1\in U$. Indeed approximate the ten points by actual
digit tails, one at a time with spacings at least $G+1$ beyond
the cutoff. Staggering the first nine starts by one preserves the
required spacing. Pass to the limit by continuity on the circle
and closedness of $U$. As in the word-complexity proof some color
$(A,c)$ among its 54 satisfies
$$
 A S_u+10^{u-4}c\in D\pmod1\qquad(u\ge4).
$$
For each fixed color these are closed conditions on the tuple.

Suppose such an infinite $Z$ exists. Choose $m\ge17$ so that
more than $2\cdot2520\cdot10^{16}$ distinct length-$m$ cylinders
meet $Z$, possible since prefix counts are unbounded on an infinite
set. Choose an integer $K>9m\,10^{19}$. On $Z^K$ fix a color for
every ordered selection of ten distinct coordinates, requiring
the displayed conditions for each selection. As the assignments
vary the resulting finitely many closed sets cover $Z^K$. One has
nonempty interior, since a finite intersection of dense open sets
is dense. Take a nonempty open rectangle $\prod_i P_i$ there.

### A synchronized split

Use simultaneous hitting on every pair consisting of a $P_i$
and one of the chosen cylinders. At the common time $t$ each
coordinate can independently reach every one of those cylinders,
with its initial point in $P_i$. The lifted values
$$
 T^t(\rho(z_i)/2520),\qquad z_i\in P_i ,
$$
have more than $10^{16}$ canonical length-$m$ prefixes per
coordinate. Indeed multiplying a half-open grid cell by 2520
meets at most 2520 cells of that depth modulo one. Each such
cell can account for at most two symbolic prefixes, its own and
the preceding one at its left endpoint, including wraparound.
Here $2520T^t(\rho(z_i)/2520)=\rho(\sigma^t z_i)$ modulo one.

In each coordinate two lifted prefixes therefore agree on the first
seven and last nine digits but differ somewhere. At their rightmost
difference $b$ record the two five-digit blocks ending at $b$,
ordered by the last digit, and the nine common digits following
$b$. Including $b$, there are at most $m\,10^{19}$ labels.
Ten coordinates share a label. Their color was fixed on the whole
rectangle, so after shifting by $t$ the color $(A,10^tc\bmod1)$
must pass every choice from these ten pairs. The split in
[the ten-shift argument](#two-choices-and-their-tails) occurs at
$8\le b\le m-9$. The same truncation error bound applies to these
infinite expansions since the nine following digits are fixed.
One of the twenty choices rules out the common color, a contradiction.

The conclusion excludes weakly mixing minimal components of more
than one point. It does not show that every minimal component is
periodic or that $X$ contains a periodic point. A separate
[return-time argument](20261227-minimal-supports.md) forces every
ergodic invariant measure to have minimal support.
