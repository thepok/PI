# Ten and eleven actual shifts of sparse decimals

**Label** — `proof sketch`. Write $T(x)=10x\bmod1$, let $D$ consist
of decimals with adjacent digit sums at most nine, and put
$U=\bigcup_{h=1}^9(\pm hD\bmod1)$. Consider $x=c\sum_j10^{-m_j}$ with integer positions $m_j$ increasing
and $m_{j+1}-m_j\to\infty$.

* For $c=1$, every cutoff and minimum spacing admit ten distinct
  shifts with actual sum modulo one outside $U$.
* For $c=6$ and $m_j=10\cdot2^j$, **every** sum of ten distinct
  shifts belongs to $U$, at every depth. This uses distinct starts.
* For **every** fixed digit coefficient $1\le |c|\le9$, eleven
  distinct shifts suffice to escape $U$ after every cutoff and with
  arbitrarily prescribed minimum spacing.

Thus eleven is the least uniform count in this class. For the
coefficient-six control, at most nine unit-marker rows always sum
into $D$ since each contributes at most one to any adjacent pair.

These inputs are irrational since the isolated nonzero digits have
unbounded gaps. Since $U$ is closed, an irrational sum outside it lies
in an open decimal cell disjoint from $U$. The cell may depend on the
cutoff. This distinction matters for the
[thirteen-shift result](20261227-thirteen-shifts.md), where the **same**
cell must work after every cutoff. For a general irrational input,
the [complexity bound](20261227-shift-complexity.md) restricts how
often new words can appear if ten terms always fail.

### Escaping with eleven shifts, or ten for unit markers

Take $c>0$ by symmetry. For a selected family of starts let $X$
be the real sum of the fractional unit-marker tails, so the sum of
interest is $y=cX\bmod1$. Choose ten sufficiently late markers,
each with preceding and following gaps greater than 50. For $c$
from 1 through 9 take respectively
$$
 w=19,19,55,37,19,64,55,73,55.
$$
Write $w=10a+b$ so $a+b=10$. Subtract nine from the first $a$
positions and ten from the other $b$ positions to obtain ten starts.
Make the starts exceed the cutoff and have spacing at least 50 and
at least the prescribed minimum. These ten tails sum to
$w10^{-10}$ plus a strictly positive error less than $10^{-50}$.

For $c=1$ the eleventh shift is optional. When using it, choose
a position $L>100$ where the existing ten tails have one 1 and
no other contribution within 40 positions. Such positions exist
arbitrarily far out. Indeed, once the markers have gaps exceeding
the span of the ten fixed starts by more than 100, their contributions
form separate clusters, each a translate of the same ten positions
spaced at least 50 apart. Align the first remaining marker of the
eleventh shift at $L+1$ for $c=3$ and at $L$ otherwise, by choosing
a much later marker with both gaps exceeding $L+100$ and subtracting
the designated position. This respects the prescribed spacing.
Thus $X$ contains an isolated 11 for $c=3$ and an isolated 2
for $c=6$. In all cases $0<cX<1$ and
$y\in(n,n+1)/P$ with $P=10^{20}$ and $n=cw10^{10}$.

If $y\in U$, one of $(y+r)/h,(1-y+r)/h$ must be in $D$, with
$1\le h\le9$ and $0\le r<h$. Here is an integer check of the
possible first twenty digits. Division gives the exact output
prefix because the open interval between two consecutive integers
contains no multiple of $h$.

**Label** — `experiment`. Run [pi_sparse_shifts.py](../../../../workflows/experiments/pi_sparse_shifts.py) with Python 3.

| $c$ | Possible signed multipliers |
|---|---|
| 1 | $3,9,-9$ |
| 2 | $6,9,-9$ |
| 3 | $4,5,8,-9$ |
| 6 | $-3$ with $r=0$ |
| 4, 5, 7, 8, 9 | none |

With all starts fixed, far enough out each original marker contributes
one cluster of $q$ copies of the digit $c$ to $y$, with $q=10$ or
11. Clusters are separated by gaps tending to infinity. This is the
actual tail, since the indicated positions are distinct and no carry
comes from the right.

For $h=9$ and $c=1,2,3$, or $h=3$ and $c=1$, the division remainder
increases by $qc\bmod h$ across each cluster. For the reflected
input, digits are complemented and the increment is $-qc\bmod h$.
The remainder stays fixed on intervening runs of zeros or nines.
For $h=9$ all residue classes occur there when $c=1,2$ and every
third class when $c=3$, so some run has remainder at least 6.
Two digits of that run give two equal quotient digits at least
six, impossible. For $h=3$, remainder 2 gives the forbidden 66.
For $c=2,h=6$ the check leaves only $r=0,3$. The candidates are
$X/3$ and $X/3+1/2$. The same remainder argument on $X$ excludes
both, since adding $1/2$ does not change the tail after the first
digit.

For $c=3$ division by 4 or 8 at a sufficiently late isolated unit
marker of $X$ gives the finite digit block 75 or 375 respectively.
Both are illegal. The isolated 11 forced earlier gives 66 in $3X/5$.
Here $r/h$ has at most three fractional digits and these local
computations are exact: multiplication by $3/h$ is a decimal shift
of an integer product, and the gaps clear the surrounding digits.
For $c=6$ the last candidate is $1/3-2X$. The isolated 2 in $X$
changes a local 333 to 329, which is illegal. Indeed at the next
two places the zeros in $X$ ensure that no borrow from farther
right enters the triple. This excludes every case.

### A control with coefficient six

More generally take any infinite marker support with successive gaps
tending to infinity whose nonzero ordered differences have unique
representations and are separated from one another and from zero by
at least ten. The support $m_j=10\cdot2^j$ works, since the smaller
index of a positive difference of powers of two is recovered from
its 2-adic valuation.

For ten distinct starts $n_i$ form the real sum of the **unit**
marker tails
$$
 X=\sum_{i=1}^{10}\sum_{m_j>n_i}10^{-(m_j-n_i)}.
$$
The desired sum is $6X\bmod1$. If its raw unit columns have all
adjacent sums at most nine then $X\in D$. Otherwise some pair of
columns $t,t+1$ has total ten, since each row contributes at most
one marker there. Write $a,10-a$ for their multiplicities.

For each row let $s_i$ be the marker producing that contribution,
so $n_i=s_i-t-e_i$ for $e_i\in\{0,1\}$. Every other contribution
in that row is in column $t+e_i+(m_j-s_i)$. For a fixed nonzero
difference, both $m_j$ and $s_i$ are determined. Distinct starts
allow at most one row per $e_i$ with this same $s_i$. Thus all
other occupied pairs are isolated copies of $01,10$ or $11$, with
pair origins separated from one another and from $t$ by at least
ten positions. This includes pairs clipped at the left endpoint.
If $a=0$ or $10$, the single carry just creates an isolated one,
so $X\bmod1\in D$.

For $1\le a\le9$ put $Y=X/100$ to leave two leading zeros. Group each
occupied pair with the zero immediately before it, treating any
digit clipped at the left endpoint as zero. It suffices to show
$6Y\bmod1\in U$ since $T(U)\subset U$.
The distinguished triple has integer value $w=9a+10$, and ordinary
triples have values $1,10,11$. The following table gives one decimal
in $D$ whose indicated multiple equals $6Y\bmod1$.

| $a$ | Decimal | Multiplier | Distinguished triple | Ordinary triples |
|---|---|---:|---|---|
| $1,2,7,8,9$ | $1/3+Y$ | $6$ | 352, 361, 406, 415, 424 | 334, 343, 344 |
| $3$ | $3Y$ | $2$ | 111 | 003, 030, 033 |
| $4,5,6$ | $1/3-2Y$ | $-3$ | 241, 223, 205 | 331, 313, 311 |

These are simply $333+w$, $3w$ or $333-2w$. They require no carry
or borrow between triples. Every triple is legal internally and
against the surrounding 3s or zeros. This proves membership for
the actual infinite sums. The same example works after adding any
terminating decimal to the input, once the cutoff passes its last
digit.

### Compatibility with the arithmetic estimates

For a stronger control use the [tree of marker choices](20261227-distinct-differences.md#a-tree-of-marker-choices).
Restrict the markers to one residue class modulo ten and use the
digit six in place of one, including in the completion test. Each
middle third still offers $\gg V$ candidates before $o(V)$ exclusions.
The diameter of all completions at $t$ is at most $(2/3)10^{-t}$
and different choices are separated by at least
$(16/3)10^{-t-V}$. Thus the rational exclusion and band argument
still work. With integer part 3, the same lower separation also
suffices for the [integer Subspace Theorem construction](20261227-sparse-subspace.md)
under its stated input, by the same polynomial sublevel estimates.
Successive gaps diverge and all nonzero ordered differences are
distinct multiples of ten. These inputs retain only the recurrent
pairs 00, 06, 60 and every ten distinct shifts still sum into $U$.

### Nonzero periodic backgrounds of period one or two

For $x=\rho+c\sum_j10^{-m_j}$ with the same diverging gaps, suppose
the decimal tail of $\rho$ is eventually periodic of period dividing
two and is not eventually zero under the canonical expansion.
For every $1\le |c|\le9$ and either $q=10$ or $11$, there are
$q$ actual shifts escaping $U$ after every cutoff and with any
prescribed minimum spacing. This uses the second finite check.
By symmetry take $c>0$. Along an infinite subsequence of markers
we have $T^{m_j}\rho=t/99$ for some fixed $1\le t\le98$.
Aligning a marker at place $\ell\ge1$ then gives a limiting shift
of $c10^{-\ell}$ plus $t/99$ for even $\ell$ and $10t/99$ for odd
$\ell$, modulo one. Shifts deep inside gaps yield either background
alone. All $q$ choices can be realized independently as limits of
arbitrarily late and widely spaced shifts.

Let $w$ have six-digit spelling $000abd$. Use $a,b,d$ markers
at places four, five and six respectively.
For each $b\le j\le q-a-d$ this gives the limiting sum
$$
 \frac{(q+9j)t}{99}+\frac{cw}{10^6}\pmod1 ,
$$
by padding with background shifts so there are $j$ odd choices.
An integer check finds a sum outside $U$ for each of the
$2\cdot98\cdot9$ cases using just $1\le w\le226$. Because $U$ is closed,
the same holds for sufficiently close actual sums.

**Label** — `experiment`. The second test in the same script checks these backgrounds.

The test enumerates every inverse branch. For a rational input
the remainder and previous digit determine all later digits, so
revisiting a state suffices. This argument leaves longer background
periods open.
