# Four off-diagonal representations or a fourth pair in the square

**Label** — proof sketch with an exact finite check. Suppose just
three adjacent pairs recur in decimal $\pi$. Let $a$ be its loop
digit, $a+h$ the isolated digit, and $A$ the positions of that
marker in any fixed eventual tail. Use one-based fractional indices.
Put
$$
 J(X)=|A\cap[1,X]|,\qquad
 r_t=\#\{u<v:\ u,v\in A,\ u+v=t\},\qquad
 W(X)=\sum_{t\le X:\ r_t\ge4}\sqrt{\log_{10} r_t}.
$$
Let $P(X)$ be the fourth largest of the 100 ordered pair counts
in the first $X$ fractional digits of $\pi^2$. Then
$$
                         P(X)+W(2X)\gg J(X).                     \tag{1}
$$
In particular, at most **three** off-diagonal representations per
late sum force a fourth pair in the square with count $\gg J(X)$.
The four qualifying pairs may vary with $X$.
If both streams have three recurrent pairs, at least
$\gg J(X)/\sqrt{\log(2+J(X))}$ different sums through $2X$
have four off-diagonal representations.

There is also a local statement. If both streams have three
recurrent pairs, then for every sufficiently late $m\in A$
some $r_t\ge4$ satisfies
$$
          \min(|t-m|,|t-m/2|)\le C+2\log_{10}r_t .              \tag{2}
$$
The constants can depend on the input cutoff and the actual
marker set. With three pairs in both streams there are
$\omega(\log X)$ different such sums through $X$, by the
[proportional-interval property](20261229-reciprocal-markers.md#on-which-scales-must-the-reciprocal-contribute).
Indeed for each fixed $k$ every sufficiently late dyadic band
contains $k$ markers separated by at least $1/(2k+1)$ times
its length, by using alternate subintervals.
Their two possible neighborhoods in (2) have radii $O(\log X)$
and stay in a bounded enlargement of the band. One sum can serve
at most two such markers per band.

The [square decoder](20261229-square-decoder.md) forced three
representations allowing diagonals. The stronger multiplicity
nine in [frequent sums](20261229-frequent-sums.md) uses additional
matches of the alphabets. Here the backgrounds and gaps are
unrestricted, with no sparsity, spacing or multiplicity assumption.

## Getting the two local patterns

Fix the cutoff $L$ so
$$
        \pi=u+h\sum_{m\in A}10^{-m},\qquad
        u=10^{-L}(\lfloor 10^L\pi\rfloor+a/9).
$$
Call a finite set simple if its sums of two **different** elements
are all distinct. We use a marker $n$ preceded by $L$ empty
positions. At $n$ write
$$
 U_i=\mathbf1_A(n+i)\quad(i\ge0),\qquad
 D_i=\mathbf1_{2\cdot A}(n+i)\quad(i\ge1).
$$
Here $2\cdot A$ means doubled positions. For all sufficiently late
$n$, failure of simplicity of either
$$
    \{0\le i\le150:U_i=1\},\qquad \{1\le i\le150:D_i=1\}
$$
gives $r_t\ge4$ within a constant of $n$ or $n/2$, respectively.
Indeed ignore patterns occurring only finitely often and fix one
earlier disjoint copy of each other pattern, recording parity for
the second. The actual marker positions are two translates of the
same set, using offsets divided by two for the second pattern.
Two distinct pairs with the same sum use four different elements.
For each pair one can assign its elements to the two copies in
either order, giving four distinct off-diagonal representations
of one sum. Its offset from the specified center is fixed.

## The local square equation

Suppose the next 160 digits of $\pi^2$ after $n$ follow either
a two-letter rule with one letter isolated, or a repetition of
a three-letter word. In the first case extend the reading by
background letters, writing its value as
$y_0+d\sum_{i\ge1}V_i10^{-i}$ with $y_0=p/9$, $p$ the output
background, $d$ the signed output jump, and no adjacent ones in
$V$. In the second case use $y_0=q/999$ and $d=V_i=0$.

Let $R_i$ count unordered pairs of different markers strictly
below $n$ summing to $n+i$, and $B_i$ the diagonal with the same
cut. Thus $B_i=D_i$ for $i\le150$ at late $n$. Put
$\theta=2\pi h$. Squaring
$\pi-h10^{-n}\sum_{i\ge0}U_i10^{-i}$ gives, for some integer $z$,
$$
 y_0-j/81+z-\theta
 =\sum_{i\ge1}(\theta U_i-dV_i+h^2(2R_i+B_i))10^{-i}
       + O(10^{-160}+100\cdot10^{-n}).                         \tag{3}
$$
The error is bounded by the displayed sum since $|h|\le9$.
Indeed the earlier constant and linear terms after shifting by
$n$ places have phase $j/81$, with $j\equiv a^2\pmod9$ by the
preceding gap. Earlier quadratic terms through $n$ are integral.
The derivative term uses the actual $\pi$.

Suppose
$$
                 \sum_{i\ge1}10^{-i}(R_i-3)_+\le10^{-160}.      \tag{4}
$$
Replace $R_i$ by $\min(R_i,3)$, incurring at most
$162\cdot10^{-160}$. The check below rules out (3) with both
simple patterns. Thus either a pattern already gives the claimed
sum, or some $R_i\ge4$ has
$R_i-3>10^{-160}10^{i/2}$ by geometric summation. Then
$i\le320+2\log_{10}r_{n+i}$.

## Integer certificate

Compile the [accompanying check](../../../../workflows/experiments/pi_square_four.cpp)
with assertions enabled and pipe in the integer certified by the
Machin enclosure of the square decoder. Run from the repository root.

```sh
g++ -std=c++17 -O3 -UNDEBUG workflows/experiments/pi_square_four.cpp -o four
python -B -c "from workflows.experiments.pi_square_decoder import C; print(C)" | ./four
```

The phase $y_0-j/81$ modulo one is $t/81$ with
$t\bmod9\in\{0,2,5,8\}$ for isolated outputs, or $t/2997$ for
period three. Test every such residue with both parities of $n$
and all nonzero signed jumps of magnitude at most nine.

Start with $Z_0=y_0-j/81+z-\theta$ and update
$$
 Z_i=10Z_{i-1}-\theta U_i+dV_i-h^2(2r+B_i),\qquad 0\le r\le3.
$$
Only the levels $0\le i\le150$ are needed. By the remaining
tails in (3) after clipping and for sufficiently large $n$,
$$
 -\frac{10}{99}(\theta_-+d_+)-10^{-6}
 \le Z_i\le
 \frac{10}{99}(\theta_++d_-)
       +h^2\left(\frac69+\frac{1000}{9999}\right)+10^{-6}.
$$
Here $x_\pm=\max(\pm x,0)$. The diagonal offsets have one parity
and spacing at least four. The program tests simplicity by keeping
the sums of all pairs of distinct chosen offsets.

For reproducibility, the fractional part is recomputed at level
$i$ modulo one from
$$
        10^i(y_0-j/81)-\sum_{0\le l\le i}10^{i-l}\theta U_l .
$$
Each shifted $\pi$ uses ten fractional places at scale $M=10^{10}$.
Thus the computed residue $f/M$ satisfies
$Z_i=m+f/M+\epsilon_i$ for some integer $m$ and
$|\epsilon_i|\le(1+18\cdot151)/M<3\cdot10^{-7}$, even at a
wrap. For the next residue $g/M$ the change of integer part
apart from $10m$ and the integral terms is the nearest integer to
$(10f-g-U_{i+1}\widehat\theta)/M$, where
$\widehat\theta=2h\lfloor M\pi\rfloor$. The accumulated error
here is below $10^{-5}$. The bound test uses $0.001$ margins to
cover all rounding. All signed integer intermediates have
absolute value below $10^{15}$. The first empty level is reported
as the largest level attempted. The two runs give

| Output | Cases | Visited nodes | Maximum first empty level |
|---|---:|---:|---:|
| Period three | 107892 | 13192103 | 40 |
| Isolated letter | 23328 | 1681046490 | 139 |

## Passing to every marker and counting

For each late $m\in A$, find such an $n$ in $[m-H,m]$ for fixed
$H$, unless $r_t\ge4$ already occurs within a constant of $m$.
Indeed take $T>6(L+1)$ fixed earlier markers up to $D$. Without
such a multiplicity, translating the markers in $[m-H,m]$ by
these fixed ones gives
$$
        T|A\cap[m-H,m]|\le3(H+D+1).
$$
For $H$ large enough this forces $L$ consecutive vacancies, so
take the first marker following them. All pairs counted here are
off-diagonal with the two sets disjoint. Thus if (2) fails there
must be a 160-digit block near $m$ admitting neither output rule.

A word using at most three different pairs is a walk in a directed
graph with at most three edges. Inside each strongly connected
component it follows a constant, an alternating or three-cycle
word, or a two-digit rule with an isolated letter. At most three
edges go between components. Consequently in a fixed graph walk
only $O(1)$ starts of 160-digit subwords can violate both output
rules. If only three pairs recur in the square, its eventual
tail stays in a single component, proving the local claim (2).

Keep just the three most frequent edges through $X$. Removing
the other $O(P(X))$ edges leaves $O(1+P(X))$ walks. Thus
$O(1+P(X))$ starts of 160-digit words through $X$ fail both rules,
also counting words meeting removed edges. Each such start can
serve only $O_H(1)$ markers. Ignore markers in the final 160
positions.

For (2), only $t\le2X$ are needed since $r_t\le t$ and
$m\le X$. Each $t$ covers a bounded number of intervals of length
$O(\log r_t)$ around $t$ or $2t$. Merge overlapping or touching
intervals and intersect with $[1,X]$. Their disjoint components
$I$ satisfy $\sum_I\sqrt{|I|}\ll W(2X)$. In each such component
with $q$ markers the pair count gives
$$
               \binom q2\le 6|I|+(q/2) E_I,
$$
where $E_I$ counts the $r_t\ge4$ sites in
$[2\min I,2\max I]$. Indeed all other sums have at most three
pairs and a given sum uses disjoint pairs. Hence
$q\ll \sqrt{|I|}+E_I$. The doubled intervals are disjoint, so
summing proves (1), absorbing a fixed additive cost as $J(X)$
tends to infinity. Finally $r_t\le J(X)$ for $t\le2X$, which
gives the unweighted count stated above.
