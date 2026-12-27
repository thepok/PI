# Four shifts detect a fourth recurrent decimal pair

**Label** — `proof sketch`, conditional on the integer `experiment`
in [pi_four_shift_audit.cpp](../../../../workflows/experiments/pi_four_shift_audit.cpp).
The script is self-contained C++17.

Let $T(x)=10x\bmod1$. A fixed target works for $q$ if it contains
a sum modulo one of exactly $q$ shifts $T^{n_i}x$ for every
prescribed cutoff and minimum spacing between starts. Let $D_q$
consist of the fractional decimals with digits in $[0,q]$ and
adjacent digit sums at most $q$. For $1\le q\le4$ put
$$
 V_q=\bigcup_{h=1}^9\bigcup_{b=0}^{9-h}
        \left(\pm(qb/9+hD_q)\right)\bmod1.
$$

**Claim.** An irrational $x$ has at least four recurrent decimal
pairs if and only if some fixed open **six-digit cell** disjoint
from $V_4$ works for **four shifts of $x$ itself**. There are
749,052 eligible cells. Two important members are
$$
 (0.008179,0.008180),\qquad (0.991820,0.991821).
$$

Both parameters are optimal for this type of test. For each
$q<4$ some irrational with at least four recurrent pairs misses
every fixed open interval disjoint from $V_q$ in the sense above.
At $q=4$ one cannot replace six by five. The target must be
allowed to depend on the input. No one open interval disjoint
from $V_4$ works for every irrational with four or more recurrent
pairs.

The statement concerns the original number. The
[nine-shift test](20261227-nine-shifts.md) sees the class up to
translation by $j/9$. No qualifying arbitrarily late four-shift
hit is proved for $\pi$.

## The exact forbidden cells

An irrational with at most three recurrent pairs eventually uses
two digits, with one isolated. Indeed the graph of recurrent pairs
is strongly connected and cannot be a directed cycle. Three edges
therefore allow only two vertices, their crossing edges and one
loop. Reflecting if needed, the loop digit is $b$ and the other
is $b+h$. All sufficiently late shifts lie in $b/9+hD_1$.
By the [row construction](20261227-nine-sums.md#carry-calculation),
the sumset of $q$ copies of $D_1$ is $D_q$. Thus all sufficiently
late sums are in $V_q$, even with repetitions.

Conversely every open interval meeting $V_q$ works on some
irrational with only three recurrent pairs. For its specified
alphabet use a binary expansion with no 11 containing every such
word infinitely often, then substitute $b,b+h$ and reflect if
needed. The rows of any decomposition can be approximated
independently by arbitrarily late and separated shifts. Thus
disjointness from $V_q$ is necessary for an open target that
excludes the entire three-pair class.

For $q=4$ let $P$ be a power of ten and index the open cells by
$i\bmod P$. For each legal prefix of integer value $v$ and length
$\log_{10}P$ let $d$ be its last digit. The largest legal tail
at this scale is $(40-9d)/99$, obtained by alternating $4-d,d$.
With $z=4bP+9hv$, mark all indices
$$
  \lfloor z/9\rfloor\le i,\qquad 99i<11z+h(40-9d),
$$
and their reflections $P-1-i$, reducing modulo $P$. This tests
the open cells meeting the hull of the image. It is exact because
the legal tails include all $j/10$ for $0\le j\le4-d$ and the
maximum, so the gaps between these scaled choices are at most
$h/10<1$. Neither an endpoint-only contact nor an internal grid
boundary creates an extra open-cell hit.

## Restricting the recurrent words

Take $P=10^6$. Exactly 250,948 cells are marked. Assume at least
four recurrent pairs but no fixed unmarked cell works. Finiteness
gives common cutoff and spacing thresholds after which all actual
sums land in marked cells. These sums are irrational.

Let $W$ denote the recurrent six-digit words, viewed as integers
with leading zeros allowed. Write $C(s)$ if one of $s,s+1,s+2,s+3$
modulo $P$ is marked. For any $a,b,c,d\in W$ we have
$$
                       C(a+b+c+d). \tag{1}
$$
This includes repeated words, since one can choose four separate
late occurrences respecting the spacing. The scaled sum lies
strictly between $a+b+c+d$ and $a+b+c+d+4$ before reduction.
Call two words compatible if (1) holds using both with every
positive multiplicity totaling four.

Join words by overlap in five digits. After the last transient
word, the digit sequence gives a walk visiting each member of $W$
infinitely often. Thus $W$ lies in one strongly connected component,
its two-digit prefixes include at least four distinct pairs, and
some vertex has two outgoing edges within $W$. Otherwise the walk
would eventually be periodic.

The following eliminations preserve every member of $W$ and
every ordered pair from $W\times W$.

1. Keep the 409,624 words $a$ with $C(4a)$. Require compatibility
   on each overlap edge. Repeatedly remove vertices lacking a
   predecessor or successor, leaving 21,726 vertices.
2. Start a symmetric relation $R$ with all compatible pairs.
   For an anchor $i$, take its strongly connected component
   on vertices $a$ with $R(i,a)$. Keep the row $(i,a)$ only
   for members $a$ of this component, and only if it has at
   least four two-digit prefixes and an internal branch. Keep
   a pair only when both orders survive. Repeat three times.
3. For each remaining pair $(i,j)$, use vertices $a$ related to
   both and satisfying $C(i+j+a+u)$ for $u=i,j,a$. Also require
   $C(i+j+a+b)$ on an edge $a\to b$. Keep the pair if $i,j$
   lie in one component passing the same prefix and branch
   tests. Repeat this simultaneous update twice.

If the anchors are recurrent, all vertices in $W$ and all
overlap edges within $W$ are eligible by (1), which proves the
preservation assertion. A missing anchor itself always fails.

| Anchors | Pass | Nonempty rows | Ordered pairs |
|---|---:|---:|---:|
| One | 1 | 1,324 | 115,584 |
| One | 2 | 928 | 41,728 |
| One | 3 | 924 | 41,712 |
| Two | 1 | 344 | 1,064 |
| Two | 2 | 12 | 144 |

Exactly twelve words remain possible. They alternate between
4 and 5, with at most one equal adjacent pair in each six-digit
word.

## The final open endpoint

The late digits are 4 and 5. Both doubles 44 and 55 recur because
we assumed four recurrent pairs. Define the position of a double
as the position of its first digit. Consecutive doubles are at
least five positions apart.

Take any cutoff and spacing. Far enough beyond the cutoff, choose
a pair of successive doubles realizing the least gap $g$ in the
remaining tail. By reflection arrange that the second double is
44. For the four shifted rows place the indicated doubles at these
positions, counting the first fractional digit as position one.

| Row | Double | Position | Ideal tail with no later double |
|---|---|---:|---|
| 1 | 55 | 1 | $0.554545\ldots$ |
| 2 | 44 | 2 | $0.544545\ldots$ |
| 3, 4 | 44 | 5 | $0.454544545\ldots$ |

The five-position bound forces the stated initial digits. If the
first chosen double is 55, use it for row 1 and take the other
three doubles arbitrarily later. If it is 44, use it for row 2
and choose for row 1 a much later 55 followed next by 44. There
are infinitely many such changes since both types recur. Fill the
two remaining rows later still. This gives the prescribed spacing.

The ideal column sums are 18, 19, 16, 20, 16 and then 18 forever,
so the ideal sum is exactly $2.008180$. A placed double at position
$p$ followed at gap $d$ by another double changes the ideal digits
first at $p+d+1$. The change is negative for a following 44,
positive for a following 55. Its absolute value lies between
$\frac89 10^{-(p+d+1)}$ and $\frac{10}9 10^{-(p+d+1)}$, since all
digits are 4 or 5.

The row using the least gap has a negative change. If it is row 1,
the three other errors together have size at most
$\frac{10}9(10^{-1}+2\cdot10^{-4})10^{-(g+2)}$, too small to
offset it. If it is row 2, row 1 also has negative change and
the two errors from position five are again too small. The total
absolute error is less than $10^{-6}$ because $g\ge5$.
Thus the actual sum hits the unmarked cell 008179, or 991820
before reflection. These two cells have both been excluded after
the common thresholds, a contradiction.

## Why fewer shifts fail

In the controls below use $M=\{10j^2:j\ge1\}$ and
$Y=\sum_{m\in M}10^{-m}$. These expansions are irrational by the
unbounded gaps between repeated departures from a constant digit.
Each shifted marker sum equals the first remaining contribution
plus a strictly positive error tending uniformly to zero as the
cutoff increases. On a subsequence each first remaining position
is constant or tends to infinity, with $10^{-\infty}=0$.
Consequently any sequence of late sums has a subsequence tending
to its limit strictly from the indicated side. If the limit is
an accumulation point of $V_q$ on that side, the sequence cannot
have been in a fixed open interval disjoint from $V_q$.

* For one shift take markers alternating between 1 and 2 at $M$,
  with zeros elsewhere. Five pairs recur. Limits are $0$ and
  $h10^{-i}$ for $h=1,2$ and $i\ge1$, approached from the right.
  Each has right accumulation in $V_1$ by appending an isolated
  digit far out.
* For two shifts take $x=1/9-5Y$. It has blocks 06 among 1s, hence
  pairs 11, 10, 06, 61. The limits approached from the left are
  $2/9-5(10^{-i}+10^{-j})$ modulo one. If the finite positions
  are distinct or at least one is infinite, this equals
  $2\cdot3/9+5(1/9-10^{-i}-10^{-j})$ modulo one. The parenthesis
  belongs to $D_2$ with an eventual tail of ones. Decrease one
  late digit for left accumulation. For equal finite positions
  use $2/9-10^{1-i}$ with loop 1 and isolated digit 0, replacing
  $10^{1-i}$ by zero for $i=1$. Increase a late zero of this
  subtracted decimal for left accumulation.
* For three shifts take $x=2/3+6Y$. It has blocks 72 among 6s,
  giving 66, 67, 72, 26. Every three shifts sum modulo one into
  $6D_3\subset V_3$.

## Why five decimal places fail at four shifts

Start with digit 4 and alternate between 4 and 5 except for a
double at each position $10j^2$. The even spacings make successive
doubles alternate between 44 and 55. Thus all four pairs recur and
the expansion is irrational. Every shift limit is alternating
with at most one double.

For $P=10^5$ or $10^6$ the alternating values starting with
$4+a$, $a=0,1$, are $(5+a)/11$. A double at position $k$ changes
the value by $(-1)^{k+a}10^{-k}/11$. To locate four-term limits
at scale $P$ multiply by $11P$ and add four entries from
$$
 (5+a)P,\qquad (5+a)P+(-1)^{k+a}P10^{-k},
 \qquad 1\le k\le\log_{10}P .
$$
Doubles beyond the inspected positions contribute at most $0.4$
in total on this scale. For an integer total $s$ it therefore
suffices to check cell indices $\lfloor s/11\rfloor$ and
$\lfloor(s-1)/11\rfloor$ modulo $P$, including both sides at
a boundary. At depth five all are marked. Hence no fixed
unmarked cell can receive arbitrarily late sums, by taking a
convergent subsequence of each row. This excludes every shorter
depth too, by finiteness of subdivisions and irrationality of
actual sums. At depth six the only unmarked possibilities are
008179 and 991820, both at limiting boundaries in this test.

## Why the target depends on the input

At $P=10^4$ the longest run of unmarked cells is at most ten.
Thus every open interval disjoint from $V_4$ has length at most
$12/P$, allowing partial cells at both ends.

Take the one-shift control above and translate separately by $b/9$
for $b=0,1,2$. Each control has five recurrent pairs. For each
$b$ all four-term limits at scale $P$ are within distance two
modulo $P$ of an integer
$$
 \lfloor4bP/9\rfloor+u_1+u_2+u_3+u_4,\qquad
 u_i\in\{0\}\cup\{d10^j:d=1,2,\ 0\le j\le3\}.
$$
Truncating small terms costs at most $4\cdot0.2$ and rounding the
translation costs less than one. If one interval worked for all
three, the closure would contain a limit from each. The integer
part of any point of that scaled interval would be within 15 of
the displayed set for all three $b$. The script checks that these
three enlarged sets have empty intersection.
