# Fifteen recurrent pairs for a full circle of differences

**Label** — `proof sketch`, conditional on the finite integer test below.
Let $F$ be the set of limit points of the decimal tails of a real number
along starts tending to infinity. If $F-F$ covers the circle, there are
at least **15** recurrent adjacent pairs. Equality is possible on four
digits. For π the [two-tail test](20261227-simultaneous-tails.md#two-arithmetic-tests)
would imply the premise. The [asymptotic bound](20261227-difference-rigidity.md)
addresses longer words.

## Lower bound

Use the graph with recurrent digits as vertices and recurrent pairs
as edges. Each row and column of its adjacency matrix is nonempty.
Every element of $F$ has a representative in $[0,1]$ given by an
infinite path, by passing to a subsequence of digit strings. Write
$S_r$ for the integers given by all length-$r$ path words. Then
$$
          (S_r-S_r)+\{0,-1\}=\mathbb Z/10^r\mathbb Z
                  \quad\text{modulo }10^r.                         \tag{1}
$$
Indeed, test the midpoint of each cell of length $10^{-r}$. After
scaling by $10^r$, the suffix difference belongs to $[-1,1]$, so the
integer prefix difference equals one of the two neighboring integers
modulo $10^r$. This includes endpoint aliases.

In particular $2|S_r|^2\ge10^r$, forcing at least four digits.
If there are at most 14 edges, enlarge to exactly 14 on these same
vertices. For the enlarged matrix $A$ put $L(A)=\max_i(A^{26}\mathbf1)_i$.
We need $L(A)\ge10^{13}$ since $|S_{26t+1}|\le10L(A)^t$.
Order the vertices by decreasing row sum, breaking ties by increasing
digit. For each profile of row sums also test $L(B)\ge10^{13}$,
where $B$ has each row filled from the left. Indeed $B^j\mathbf1$
is nonincreasing down the column, so
$A^j\mathbf1\le B^j\mathbf1$ by induction.

**Label** — `experiment`. The [C++20 test](../../../../workflows/experiments/pi_fifteen_pairs.cpp) enumerates
all positive decreasing (ties allowed) profiles summing to 14 on
4 through 10 vertices, retaining those passing the $B$ bound.
It enumerates the corresponding matrices, rejecting empty columns
and checking the $A$ bound. It tries every assignment of distinct
decimal digits in the stated tie order, normalizing the least digit
to zero since translating the digits preserves prefix differences.
For each assignment it checks (1) at lengths 1 through 4 by marking
all residue differences and testing for two consecutive unmarked
residues. From the repository root build with
`g++ -std=c++20 -O3 workflows/experiments/pi_fifteen_pairs.cpp -o pairs`
and run the resulting executable. Here are the first failure counts.

| Digits | Profiles kept | Matrices tried | Matrices kept | 1 | 2 | 3 | 4 | Survive |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 22 | 22 | 720 | 6646 | 2646 | 68 | 0 |
| 5 | 10 | 134625 | 2225 | 0 | 7128753 | 2744291 | 316 | 0 |
| 6 | 7 | 7881300 | 354 | 0 | 2318009 | 1114229 | 2 | 0 |
| 7 through 10 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

## Sharpness

Take all pairs on $\{0,2,6,9\}$ except $29$. A single decimal can
realize every finite path infinitely often by listing the paths with
repetition, separated by a zero. Thus $F$ contains all infinite path
values. Represent every $t\in[0,1]$ as a difference using the table
below, which chooses the leading digits $x,y$ and leaves
$u=10t-x+y$ to represent at the next step.

| $10t$ | $[0,1]$ | $[1,2]$ | $[2,4]$ | $[4,5]$ | $[5,7]$ | $[7,8]$ | $[8,10]$ |
|---|---|---|---|---|---|---|---|
| $xy$ | 00 | 20 | 96 | 62 | 60 | 92 | 90 |

Either choice works at a shared endpoint. Apply the same rule to
$|u|\le1$, swapping sides for $u<0$. For zero always use 00.
The second digit of every listed pair is different from 9. In 20
the residual is nonpositive, and in 62 or 92 it is nonnegative.
Thus a 2 on either side is always followed on that side by a digit
different from 9. The residual after $r$ steps contributes at most
$10^{-r}$, proving coverage even on the real interval $[-1,1]$.
