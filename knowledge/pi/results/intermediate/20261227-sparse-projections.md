# Sparse projections of overlapping windows

**Labels** — `proof sketch`, `conjecture` and `experiment`. The only
asymptotic input requested of $\pi$ below is open. It concerns a
single matrix built from Hamming distances, with no digit labels in
its entries. Its consequence includes ordered occurrences on every
short offset shape. A missing word of any fixed length forces an
exponential obstruction whose order can be attained by an avoider
with uniform projections on every smaller set of coordinates.

## A conjecture

For $k\ge3$ take $r=\lfloor k/\log k\rfloor$, $N=10^r$ and the $N$ length-$k$
windows starting at $N,\ldots,2N-1$ of the fractional decimals,
indexed from zero. For rows $x,y$ and their Hamming distance $d(x,y)$
form the real matrix
$$
 G_{xy}=10^r\frac{\binom{k-d(x,y)}r}{\binom{k}r},\qquad
 A=\min_{\sum a_x=1}a^\top G a,\qquad
 C=N^{-2}\sum_{x,y}G_{xy}.
$$
Repeated rows retain their indices. The coefficients in $A$ may
have either sign. **Conjecture for $\pi$** — at arbitrarily large
$k$ one has
$$
                         A\le e^{\sqrt k}.                    \tag{1}
$$
It suffices that $C$ satisfy this bound. Even $A$ can be replaced
by the reciprocal of the mean fraction of attained assignments on
a uniform $r$-set of positions. All logarithms are natural.

**Consequence.** Fix $c>0,\ \beta\ge0$ with $c+\beta<1/2$. At
each sufficiently large successful scale at least $Ne^{-\sqrt k}/2$
distinct windows have the following property simultaneously.
For every $1\le m\le c\log k/\log\log k$, every increasing list
of $m$ offsets between $0$ and $k/2$ beginning at 0, every
assignment of decimal digits there, and every residue class
modulo any $q\le k^\beta$, the window contains at least
$k^{1-c-\beta-o(1)}$ pairwise disjoint translated copies of that
assignment with starts in that class. In particular this gives V1.
If $C$ satisfies the bound, the fraction of good rows tends to one along the successful scales.

## Why the distance test sees any prescribed word

Use the finite probability space of a uniform $r$-set $S$ of the
$k$ positions, colored independently with uniform digits $u$.
Set $f_x(S,u)=10^r1_{\{x|_S=u\}}$. Then $\mathbb E f_x=1$ and
$G_{xy}=\mathbb E f_x f_y$. Thus $A-1$ is the squared distance
from the constant 1 to the affine span of the $f_x$ in $L^2$.
If their union of supports has probability $P$, Cauchy gives
$$
                 1\le P^{-1}\le A\le C .
$$
In particular allowing negative weights does not invalidate
the test. For a finite distance matrix, $A=1/(\mathbf1^\top
G^\dagger\mathbf1)$ using the pseudoinverse. Every null vector
of $G$ sums to zero by the means of the $f_x$.

Fix $L$ disjoint ordered lists of $m$ positions each and prescribe
a word on each, possibly different. A colored mask forces a match
on a list when it contains all its positions with the right digits.
Under independent sampling of positions with probability $p=r/k$,
the number of forced lists is binomial with mean
$\mu=L(p/10)^m$. Conditioning on size $r$ costs at most $k+1$
because $r$ is a mode. Thus the union of supports of **all** rows
matching fewer than $\mu/2$ lists has probability at most
$$
                   B=(k+1)e^{-\mu/8}.                        \tag{2}
$$
Indeed such a mask cannot force more matches than a row extending
it, and the binomial lower tail gives (2). For no match at all,
the bound improves to $(k+1)e^{-\mu}$.

For any family of tests sum the bounds (2) to get $B_*$.
The bad rows together cover at most $B_*$. Each other distinct
row covers $10^{-r}$, giving at least $10^r(P-B_*)$ distinct
good rows. Further, for uniform row weights the bad fraction is
at most $\sqrt{CB_*}$ by integrating $N^{-1}\sum_x f_x$ over
the union of bad supports.

For each shape, word and residue class in the consequence, take
the permitted translates fitting inside a row. There are
$\gg k^{1-\beta}$, and choosing one rules out at most $m^2$
intersecting translates, including itself. Use a fixed greedy
disjoint subfamily, with starts relative to the window. All
relative residue classes cover the absolute ones as well.
Uniformly $\mu\ge k^{1-\beta-c-o(1)}$. The number of tests is
at most $\exp(O((\log k)^2))$, so $B_*=o(e^{-\sqrt k})$.
This proves the consequence. In particular for any fixed $m$
an entirely absent word forces
$$
          \log A\ \ge\ \lfloor k/m\rfloor(p/10)^m-\log(k+1).
                                                               \tag{3}
$$
Every eventually word-avoiding replacement fails (1).

## Calibration and sharpness

For independent uniform decimal digits, windows at any two distinct
starts agree on $r$ specified coordinates with probability $10^{-r}$,
including overlapping windows.
The equality edges join sites at one fixed positive distance and
form a forest. Thus $\mathbb EC=1+(10^r-1)/N<2$. Markov's inequality
and summability give (1) almost surely for all large scales.

The affine condition permits extreme bias. Pick a sufficiently sparse
subsequence of scales $k_i$ with $N_{i+1}>4N_i$. In an otherwise
zero stream insert independent uniform digits only at $N_i$ through
$N_i+\lceil N_i e^{-\sqrt{k_i}/2}\rceil+k_i-1$. Use equal weights
on the first $\lceil N_i e^{-\sqrt{k_i}/2}\rceil$ windows there
and zero elsewhere. The same calculation gives expected energy
at most $1+e^{\sqrt{k_i}/2}$, so (1) holds almost surely along
the subsequence. This stream has nonzero digits of density zero.
Its unweighted $C$ on those scales is at least $(1-o(1))10^r$
from repeated zero windows. The [adjacent moment test](20261227-adjacent-moments.md)
also has bounded effective rank on every late proportional window.
Conversely inserting one copy of each successive finite word in
otherwise zero digits sufficiently far apart to have $O(\log n)$
nonzero digits by position $n$ gives V1 while failing (1).
Indeed at most $1+O(k\log(3N))$ distinct rows appear, hence
$P\le (1+O(k\log(3N)))10^{-r}$.

For sharpness of (3) fix $m\ge2$. Generate independent uniform
colors $c_i\in\{0,\ldots,4\}$ and independent fair bits $b_i$ on
the integer line. Wherever the color word $0^{m-1}1$ occurs,
reset its final bit to make the parity of that block odd.
These blocks are disjoint. Emit $2c_i+b_i$. This excludes
$0^{m-1}2$, yet all projections on fewer than $m$ sites are
uniform, including nonconsecutive ones.

For a fixed $S$, conditional on its colors the bits on $S$ are
uniform subject only to parity at the $M(S)$ color markers fully
inside $S$. Partial blocks retain every marginal uniformly even
after averaging over the other colors. Thus for independent rows
the collision probability on $S$, times $10^r$, is
$\mathbb E_c 2^{M(S)}$. Average over $S$. Expanding $2^{M(S)}$
as a sum over subsets of markers, a specified $j$ disjoint
markers cost at most $(p/5)^{mj}$ by sampling without replacement,
and overlapping markers are impossible. Hence
$$
                   \mathbb E C\le e^{k(p/5)^m}
                            +2(k+m)10^r/N.
$$
Here rows less than $k+m$ apart were bounded trivially, since
all others use independent inputs. Another Markov and summability
argument gives almost surely
$\log A\le\log C=O_m(kp^m)$. Together with (3) this matches the
order for each fixed forbidden length.

## Finite experiment

Run [the integer checks](../../../../workflows/experiments/pi_sparse_projections.py)
with Python and NumPy from the repository root.

    python workflows/experiments/pi_sparse_projections.py

At the exact horizons of (1), the unweighted upper bounds $C$ for
$\pi$ at $k=6,12,14$ were $1.996$, $2.001734$, $2.001182$
respectively, rounded. The controls excluding 37 or 002 also
passed these three finite tests, though (3) forces them to fail
eventually. The sparse control already gives $C>950$ at all three.
At each of these horizons its rows contain at most one nonzero
digit, hence $A\ge10^r/(1+r)$ by the projection support bound.

Use all $N=4699995$ length-six windows in the tracked 4,700,000
fractional digits and $r=3$. This illustrates the finite bounds
at a larger row count than the conjecture. The ordered distance
histogram $H_i$ counts all row pairs at distance $i$, including
the diagonal. It gives
$$
  C=\frac{441893991206000}{441799060000500}.
$$
This number alone certifies **38151 occurrences of each pair**.
Indeed fix a pair and slots starting at offsets 0, 2 and 4.
Let $a_j$ be the fraction of rows matching that pair in slot $j$.
Conditionally on $S$, test $N^{-1}\sum_x f_x-1$ against the
functions $100\,1_{\{\text{pair matches}\}}-1$ on the slots
contained in $S$. They are orthogonal with squared norm 99 and
the inner products are $100a_j-1$. Each slot is included with
probability $1/5$. Bessel and averaging give
$C-1\ge\sum_j(100a_j-1)^2/(5\cdot99)$.
The actual count is at least $N\sum_j a_j/3$, giving the claim.
The histogram bound below does not require the pair or triple
labels as input either.

The seven histogram entries give stronger bounds. Write
$$
 B_j=\sum_i H_i [z^j]\,(1+9z)^{k-i}(1-z)^i,\qquad
 Q_j=9^j\sum_{s,t=0}^{J-1}\binom{\max(0,m-|s-t|)}j,
 \quad J=k-m+1.
$$
Every length-$m$ word occurs at least
$$
               \frac{JN-\sum_{j=1}^m\sqrt{B_j Q_j}}{J10^m}
$$
times. Indeed $B_j$ is the sum, over decimal characters nontrivial
on exactly $j$ coordinates, of the squared moduli of their row
sums. This follows by summing the nine nontrivial characters at a
digit difference, giving 9 at equality and $-1$ otherwise. Expand
$10^m$ times the word indicator in characters on each slot and
sum over all $J$ slots. At weight $j$ the squared coefficient norm
is at most $Q_j$ by counting characters supported in both members
of each slot pair. Apply Cauchy at each weight. A physical hit
contributes at most $J$ times.

| Stream | Each pair from $C$ | Each pair from $H$ | Each triple from $H$ |
|---|---:|---:|---:|
| $\pi$ | 38151 | 43573 | 353 |
| Uniform control | 38178 | 43462 | 393 |
| Uniform stationary marginals, transition 37 forbidden | 0 | 0 | 0 |
| Parity control, 002 forbidden | 21324 | 43480 | 0 |
| Ones at $4j^2$ only | 0 | 0 | 0 |

These are integer lower bounds, with 0 meaning inconclusive.
The script computes $H$ by triangular inversion of the counts
of matching projections at each size and checks against direct
enumeration on short prefixes. The finite certificates use no
estimates for the unseen tail. No arithmetic bound establishing
(1) for $\pi$ is known here.
