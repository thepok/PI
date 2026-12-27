# Additive rectangles in the five-adic sieve

**Label** — `proof sketch`, using the
[integer Subspace Theorem for curve periods](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)
at the coefficient $\pi$. The [five-adic sieve](20261227-five-adic-sieve.md)
bounds the number of hits by counting possible low residues. We obtain
a strict exponential saving over that count, both for its original
test and for a version adapted to three recurrent pairs.

Let $M=5^n$, $K=\lfloor B^n\rfloor$. For $1\le k\le K$ put
$$
 b_k=\lfloor Mk\pi\rfloor\bmod M.
$$
Count a hit if for some $a,d\in\{0,\ldots,9\}$, $a\ne d$, and some
allowed binary word $\epsilon$,
$$
 b_k\equiv a(10^n-1)/9+(d-a)\sum_{j=0}^{n-1}\epsilon_j10^j\pmod M .
$$
Use the following counts.

* $H_n$ with $B=9/4$, all binary words allowed, as in the original sieve.
* $H_n^*$ with $B=5/2$, all binary words allowed.
* $J_n$ with $B=5/2$, forbidding consecutive ones.

Put $s=\log_5 B$, $\beta=s/(2\log_{10}5)$, $\varphi=(1+\sqrt5)/2$. For the choices in this table
the bound is
$$
 \limsup_n\frac{\log_\lambda(1+\text{hit count})}{n}
 \le s-\frac{(r-1/2)s-\beta\log_\lambda L}{r^2}.
 \tag{1}
$$

| Count | $\lambda$ | $r$ | $L$ | Prior low-residue exponent $s$ | New upper bound |
|---|---:|---:|---:|---:|---:|
| $H_n$ | 2 | 8 | 510 | $0.50385927\ldots$ | $0.49546691$ |
| $H_n^*$ | 2 | 8 | 510 | $0.56932344\ldots$ | $0.55984070$ |
| $J_n$ | $\varphi$ | 6 | 20.2 | $0.56932344\ldots$ | $0.55300368$ |

In particular $J_n\le1.305^n$ eventually. More generally (1) holds
uniformly for residues of $\lfloor M(Qk\pi+\theta)\rfloor$ with
arbitrary real $\theta$ and $Q$ any positive integer at most
$\exp(Cn)$ supported on a fixed finite set of primes, for fixed $C$.
This permits moving decimal starts and arbitrary translates of the
multiplier interval. The bound still permits the entire family of hits
forced by a three-pair tail.

## Two arithmetic restrictions

Fix the alphabet and orientation $a,d$, write $c=d-a$, and fix
$t=\lceil(s+\delta)n\rceil$ with $\delta>0$ sufficiently small that
$$
 s+\delta<\log_{10}5,\qquad
 (s+\delta)/2<\log_{10}(5/B).
 \tag{2}
$$
Choose one representing word for each hit in this alphabet.
Put $m=t+\lceil\beta n\rceil$. For small enough $\delta$ and
large $n$ we have $m<n$, since $s+\beta<1$ in both cases.
We only need the labels on $[t,m)$, even though we are testing
a congruence modulo $5^n$.

**Low coordinates.** If the first $t$ bits, in increasing order of
$j$, give equal coordinatewise sums for two pairs of hits, the
corresponding sums of multipliers are equal. Indeed for their
signed difference $k_*$ the floor combination $P$ is divisible
by $5^t$, and $|M k_*\pi-P|<2$. If $k_*\ne0$, apply the integer
theorem to $(Mk_*,P)$ with the forms $X,\pi X-Y$ at infinity
and coordinate forms at 2 and 5. Their product is
$O(K5^{-t})$, exponentially small in $n$, at height $\exp(O(n))$.
Along any infinite sequence $P/(Mk_*)\to\pi$, contradicting the
resulting fixed rational dependence. This also proves injectivity
on the first $t$ bits by canceling a shared hit.

Since $k_*=0$, the same floor combination has modulus less than
two and is divisible by $5^t$, hence is zero. It follows that
the sums of the words agree coordinatewise **through bit $m-1$**. Otherwise
at the least differing bit $j\le n-2$ the valuation at 5 of the
difference of the represented sums is $j+v_5(c)<n$, since the
nonzero bit difference has modulus one or two.

**High coordinates with one low block fixed.** Split the first $t$
bits into two consecutive blocks of lengths differing by at most
one. Fix either block. Among these hits the high word on
$[t,m)$ determines the other low block.

Indeed suppose two different hits agree below $m$ except on a block of
length $h\le\lceil t/2\rceil$ starting at $j$. For integers
$$
 Z=M(k-k'),\quad W=c10^j D,\quad 0<|D|<10^h,\quad P\in 5^m\mathbb Z
$$
we have $|\pi Z-W-P|<1$, by subtracting the floors and absorbing all digits at
positions $m$ and higher into $P$. Apply the
integer theorem to $(Z,W,P)$ with archimedean forms
$Z,W,\pi Z-W-P$ and the same finite-place coordinates. The
product is $O(K10^h/5^m)$. Indeed the factors $M,10^j$
in $Z,W$ cancel and $P$ supplies $5^{-m}$. The exponent
in base ten divided by $n$ is at most
$$
 \log_{10}B+(s+\delta)/2-(s+\delta+\beta)\log_{10}5+o(1)
 =-\delta(\log_{10}5-1/2)+o(1)<0.
$$
Also
$|W/Z|\le9\cdot10^t/M=o(1)$ and $P/Z\to\pi$. A fixed rational
dependence along a subsequence would thus have zero coefficients
on $Z,P$ by irrationality, and then zero coefficient on $W$
because $W\ne0$. This proves the claimed determination.

In the uniform version $\theta$ cancels in each difference and
the first coordinate in each application is multiplied by $Q$.
Include the fixed primes of $Q$ among the finite places. Its
archimedean factor cancels by the product formula, the heights
remain $\exp(O_C(n))$, and the ratio arguments still apply.

## Counting rectangles

Make a bipartite graph on the two low blocks, joining the blocks
of each hit. Use all individually allowed blocks as vertices,
ignoring the join constraint. Each edge has one high word as
label. For $E$ edges and vertex counts $N_1,N_2$, the number of
ordered complete $r$-by-$r$ grids, allowing repeated vertices,
is at least
$$
 E^{r^2}/(N_1N_2)^{r^2-r}.
$$
Indeed average the $r$th power of the common neighbor count over
ordered row lists and apply Jensen's inequality, then use Jensen
again on the column degrees. Here $N_1N_2=O(\lambda^t)$.

On each grid every bit of its high labels has zero mixed
differences, by the first arithmetic restriction applied to
each rectangle. A zero-one matrix with this property is constant
along each row or constant along each column. Two distinct rows
would differ by a nonzero constant and must both be constant,
forcing all the rows to be constant.

In the unrestricted case each bit therefore gives at most
$2^{r+1}-2$ possibilities, counting each constant matrix once. For the other case we claim that the
number of possible high arrays is $O(20.2^{m-t})$ when $r=6$. Use
states $0,\ldots,6$, counting the ones in the six-vector
specifying a bit matrix, with constants assigned 0 or 6. Adjacent
matrices have disjoint ones by the word condition. Two nonzero
nonconstant neighbors must therefore use the same direction.
From a fixed matrix in state $i$ there is one choice for state
zero and $\binom{6-i}{j}$ choices for state $j>0$, doubled only
when $i=0$ and $j<6$. For the matrix $A$ of these counts,
$$
 w=(1150,376,239,156,106,76,57)^t,
$$
$$
 Aw=(23221,7586,4818,3151,2141,1526,1150)^t\le20.2w.
$$
This gives the claim by iteration.

In either case, after fixing the array of high labels, the first
row vertex determines every column vertex by the second arithmetic
restriction. One column then determines every row vertex. Thus
there are at most $O(\lambda^{t/2}L^{m-t})$ ordered grids.
Comparing bounds and letting $\delta$ decrease to zero proves
(1), since there are only finitely many alphabet choices.

## The missing signed estimate

For general real $x$ define $J_n(x)$ by replacing $\pi$ in the
test above. The condition
$$
 \liminf_n J_n(\pi)/n<\log_{10}(5/4)
 \tag{3}
$$
is a `conjecture`. It would imply at least four recurrent adjacent
pairs for every fixed positive integral multiple $m\pi$. If $x$
is irrational and $mx$ has at most three recurrent pairs, its digits after
some cutoff $r$ would be two symbols with one isolated, by the
strongly connected recurrent graph and irrationality. Then each
$$
 k=m2^n10^j,\qquad r\le j\le n\log_{10}(5/4)-\log_{10}m
$$
would be a hit. Indeed the last $n$ decimal digits of
$\lfloor10^{n+j}mx\rfloor$ give a permitted word and reduction
modulo $5^n$ removes the preceding digits. This refutes (3) on
every three-pair control, including the sparse control satisfying
the integer Subspace Theorem. By contrast for Lebesgue-almost
every $x$, $J_n(x)=0$ eventually. The probability of any hit is
at most $90F_{n+2}2^{-n}$ by a union bound, with $F_1=F_2=1$.
The [curve-period input](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)
controls the rectangular relations among the hit classes. It
does not exclude the specific classes reached by the diagonal
multipliers.

The same threshold for $H_n^*$ implies at least three recurrent
digits for every such multiple. This version still holds for
Lebesgue-almost every $x$ because the expected count is at most
$45\cdot2^n K/M\le45$. Apply Markov's inequality along $n=2^j$
at each positive rational threshold for $H_n^*/n$ and sum in $j$.

## Exact finite counts

**Label** — `experiment`. The standard Python script
[pi_sieve_rectangles.py](../../../../workflows/experiments/pi_sieve_rectangles.py) gives the following values for $J_n(\pi)$.

| $n$ | Counts in order |
|---|---|
| 2–9 | 6, 15, 26, 19, 22, 26, 20, 16 |
| 10–17 | 9, 7, 7, 10, 8, 6, 4, 1 |
| 18–25 | 0, 1, 1, 1, 1, 0, 1, 1 |
| 26–36 | all zero |

The zero at 18 does not persist. At 19 the hit is $k=28812523$.
Level 36 tests the range through $211758236813575$. No infinite
bound follows from the sample.

To check the search, take a reduced rational $p/q$ approximating
$\pi$ and an integer $\Delta\ge MK|q\pi-p|$. For each admissible
residue $b$ any corresponding hit must satisfy
$$
 qb-\Delta\le M j\le q(b+1)+\Delta,\qquad
 j=kp-q\lfloor k\pi\rfloor.
$$
In particular $qb$ lies in $[-q-\Delta,\Delta]$ modulo $M$.
Split each admissible word into two halves. For each digit
difference $c$ sort the values $qcL\bmod M$ of the low binary
half $L$ written in decimal. Loop over the high half and the
background digit $a$, translate the modular interval accordingly,
and find all possible low halves by binary search. Reject a join
between two ones. Enumerate all remaining $j$ and all $k$ in
range congruent to $jp^{-1}\bmod q$, then check each floor exactly
using alternating Machin bounds. The choice of $p/q$ affects only
runtime. Direct enumeration independently checks levels 2 through 10.
