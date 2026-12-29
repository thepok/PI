# Exact ranks and interpolation with sums of frequencies

**Label — proof sketch.** Let $u_n$ be the fractional digits of
$\pi$ or $1/\pi$ in a fixed base, indexed from zero. Fix $s$,
positive degrees $p_1,\ldots,p_s$, $C,\epsilon>0$ and a bound
on the number of intervals in each of $I,J_1,\ldots,J_s$, sets of
integer positions in $[0,CN]$. The sets may vary and need not be
disjoint. Take nonzero frequencies $\lambda_a$, $1\le a\le s$,
in the **distinct slopes** case of the [exponential recurrence
argument](20261229-frequency-recurrences.md). Thus at one place they have pairwise distinct absolute
values. We allow all the moving powers there, including distinct integer powers
of a nonzero $z$ that is not a root of unity, where $z$ is
transcendental or of degree at most $D_N=o(N/\log N)$.
In particular any fixed irrational rotation is allowed. All ranks,
recurrence coefficients and interpolation coefficients are over
$\mathbb C$. At a finite place use the ordinary extended absolute
value with $|p|_v=p^{-1}$ over the rational prime $p$.

For starts $n\in I$ form rows
$$
     v_n=\left(\lambda_a^n
           (u_{n+j})_{j\in J_a}^{\otimes p_a}\right)_{a=1}^s,
               \qquad M=\sum_a p_a |J_a| .
$$
For all sufficiently large $N$ we have

* linear independence of **all rows** when $|I|\le M-\epsilon N$,
* linear independence of **all columns** when $|I|\ge M+\epsilon N$
  and all $p_a=1$,
* rank at least $\min(|I|,M)-o(N)$ uniformly.

For $p_a=1$ this gives both sides of the rectangular rank threshold
with unequal widths and separated intervals. In particular with $s$
modulations $\lambda_a^n u_n$, the least order of a **single common
constant-coefficient recurrence** through the first $N$ terms
of all these streams is
$$
                       (s/(s+1)+o(1))N .
$$
Indeed at candidate order $t$ take $I=[0,t)$ and every
$J_a=[0,N-t)$. The row at $t$ lies in the span of the earlier
rows above the threshold with fixed proportional slack, and the
$t+1$ rows are independent below it with such slack. This tests
the recurrence on indices $n+j$ after dividing its equation for
the $a$th stream by $\lambda_a^j$.

A nonlinear example takes a fixed number of distinct exponents in
$E\subset\mathbb Z$, a nonzero $z$ in the moving powers result
and the rows
$$
                x_n=(z^{en}u_{n+j})_{e\in E, j\in J}.
$$
For any fixed $p\ge1$, **arbitrary labels** on these rows are
interpolated by a homogeneous polynomial of degree $p$ when
$$
                   |I|\le p|pE|\,|J|-\epsilon N ,
$$
where $pE$ is the set of sums of exactly $p$ exponents with
repetition. Indeed the tensor power contains the displayed $v_n$
with frequencies $z^a$, $a\in pE$, and every degree $p$.
Here $|pE|$ can equal $\binom{|E|+p-1}{p}$ by taking powers of
$p+1$ as exponents. This can exceed the direct tensor bound
based on $|E|$ by an arbitrarily large fixed factor. No
optimality is asserted for the degree-$p$ threshold when $p>1$.

## Near-full rank by separated row groups

For an unweighted block of rows $B$ and one offset set $J$, the
unweighted degree-$p$ tensor matrix has rank at least
$\min(|B|,p|J|)-o(N)$ by
[interval rank](20261227-interval-rank.md#all-rows-for-polynomial-interpolation).
The same proof works without a constant coordinate. Its first
linear independence step is the full row rank of the raw digit matrix
by transposition. An independent family stays independent at every
positive tensor degree by applying powers of the dual functionals.
These facts replace contraction against the first coordinate in the
linked proof. The result holds uniformly for bounded unions of
intervals. For $1/\pi$ the same arithmetic rank input applies.

Use a place with normalized log-absolute-value slopes in increasing
order separated by $\Delta$, where $\Delta N/\log N\to\infty$.
For the transcendental moving base, first specialize to two, since
rank can only decrease. Fix a small $\delta>0$. Assign to the
frequencies successive blocks of the ordered set $I$ separated by
at least $\lceil\delta N\rceil$ skipped rows. Each block has size
at most $p_a|J_a|$, and their total size can be taken at least
$\min(|I|,M)-s\lceil\delta N\rceil$. Fill to capacity in order,
stopping when rows run out. Empty blocks may be ignored.

On each block take a nonsingular minor with its own columns, of
order the block length less $o(N)$, using the unweighted result.
Combine them into one square minor of size $m$. As in the
distinct slopes argument, multiply the columns of group $a$ by
$c_a$ and divide each of its assigned rows by $c_a\lambda_a^n$.
Choose $c_a$ so the lines $\log|c_a|_v+n\log|\lambda_a|_v$
cross their immediate neighbors halfway between assigned blocks
at rounded integer positions. This is possible by taking successive
ratios of integer powers of frequencies. On each block its own
line exceeds every other by $\gg\delta N\Delta$.

The scaled matrix is $D+F$ with $D$ the direct sum of the raw
integer minors and $F$ of entrywise size
$\ll\exp(-c\delta N\Delta)$ at this place. The nonzero integer
$\det D$ has local absolute value at least $\exp(-O(m\log N))$
by the real size bound, also at finite places. If the combined
minor loses rank $r$, expanding $\det((D+F)-F)$ by columns needs
at least $r$ columns from $F$ in every surviving term. This gives
$r\ll m\log N/(\delta N\Delta)=o(N)$. Let $\delta$ decrease
after $N$ tends to infinity to obtain the third assertion.

## Removing the last rank loss

Take $H=\lfloor c_0 N\rfloor$ with $c_0$ sufficiently small in
terms of the slack, degrees and interval count. Enlarge a set by
adding $[0,H]$ to it, and shrink a set by retaining just the points
whose translates through $H$ remain in the set. Both operations
preserve the bound on interval count and change the size by at
most $H$ times that bound.

In the wide case enlarge $I$ and shrink every $J_a$. This keeps
a positive proportional slack. Any relation on the original rows
with coefficients $b_n$ gives $H+1$ relations on the new rows,
using the translates of $b$ by $k=0,\ldots,H$. Indeed in group
$a$ this only multiplies an old relation by $\lambda_a^k$ and
adds $k$ to each of the offsets in the monomial. These translates
are independent by their earliest nonzero terms. This contradicts
the $o(N)$ rank loss.

In the tall linear case shrink $I$ and enlarge each $J_a$. Shift
a proposed column relation forward by $k$ in the row index.
Its coefficients in group $a$ are translated by $k$ and multiplied
by $\lambda_a^k$. In any nonzero group the translates are
independent, giving the same contradiction.

## Combining digits, powers and convolutions

More generally each frequency group may use **its own** finite
list of fixed polynomially bounded integer streams $d_{a,l}$ to
which [joint ranks](20261228-joint-ranks.md) applies, with its own
offset set $J_{a,l}$ for each stream. In the definition of $v_n$
take the degree-$p_a$ tensor of the concatenation of all those
windows and replace $M$ by
$$
                       \sum_a p_a\sum_l |J_{a,l}| .
$$
No arithmetic independence is needed **between** different frequency
groups. Within a group the represented values together with one
must be rationally independent in the curve-period field as in the
linked statement. The joint tensor result applies on each assigned
row block by the same homogeneous argument. Polynomial growth keeps
the determinant cost $O(m\log N)$, and translating all offsets
preserves the two exact-rank arguments.

For instance take the digit streams of the $r$ numbers
$\pi,\pi^2,\ldots,\pi^r$, or the coefficients of the first $r$
positive powers of the digit series of $\pi$. For each of these
$r$ streams keep all $s$ modulations. The least order of a single
homogeneous recurrence through $N$ terms on the resulting $rs$
streams is $(rs/(rs+1)+o(1))N$ by the same row test.

## Sharpness when different places are needed

The exact ranks also apply to fixed frequencies
$$
                 \lambda_a=\rho_a z^{e_a},
$$
where $\rho_a$ are nonzero algebraic numbers, $z$ is transcendental
and $e_a$ are integers, **allowing ties**. It suffices that within
each group of tied exponents the $\rho_a$ have pairwise distinct
absolute values at some one place, which may depend on the group.
For example
$$
             1,\quad(3+4\mathrm i)/5,\quad
             z,\quad z(5+12\mathrm i)/13
$$
work. The first pair separates only over five and the second only
over thirteen. Thus no one place separates both, and not all ratios
are transcendental.

Assign successive blocks of the ordered set $I$ to groups in
increasing order of exponent, with capacity the sum of the
individual capacities $p_a|J_a|$ in that group. Use the already
proved near-full rank bound within each block for $\rho_a$, giving
a nonsingular minor with loss $o(N)$. The combined determinant
is a Laurent polynomial in $z$. Its highest possible exponent
matches each group to its assigned rows by the strict rearrangement
inequality between different groups. The coefficient is up to sign
the product of those nonsingular determinants. It cannot vanish
at transcendental $z$. This proves the near-full rank bound, and
the two translation arguments then apply unchanged. In particular
the least order for (1) of the exponential recurrence argument with
$d=0$ is $(1/(s+1)+o(1))N$ for these additional frequencies too.

## Joint control for ranks and prime factors

Even together, these rank conclusions and the two moving-form
tests allow a number with any prescribed finite decimal prefix and
only **two** symbols thereafter. This statement takes the
[sparse Subspace Theorem construction](20261227-sparse-subspace.md)
and the [GLn moving-form input](20261229-prefix-radicals.md#inputs)
as hypotheses. It concerns the general digit tests above, without
extra identities specific to $\pi$.

Indeed use $F=\mathbb Q(\pi)$ and take the allowed sites to be
the squares. Their maximal gap through $L$ is $O(\sqrt L)$, so
choose one $x=3+\sum_{j\ge0}b_j10^{-j-1}$ with property $P(x)$
there, with bits supported on a subset of the squares. For
$0\le A<10^m$ integral and digits $0\le a<c\le9$ put
$$
     y=3+10^{-m}\big(A+a/9+(c-a)(x-3)\big).
$$
The first $m$ fractional digits give $A$ padded with zeros, then
the digits are $a+(c-a)b_j$. There is no ambiguity since $y$ is
irrational. At most $O(\sqrt L)$ of the next $L$ digits differ
from $a$. Both letters can avoid any one specified digit. Thus
even matching an arbitrarily long initial segment of $\pi$ is
compatible with the eventual absence of any chosen nonempty word.
With $m=0$ the word can be absent throughout.

The field $F(y)=F(x)$ is unchanged. For $y$ and $1/y$ the same
integer Subspace Theorem supplies the input to
[joint rank](20261228-joint-ranks.md) and hence the frequency
argument, retaining its frequency hypotheses. Even the combined
digit streams for $y,1/y,\pi,1/\pi$ are eligible in one group,
since their represented values and one are rationally independent
by transcendence of $x$ over $F$ and of $\pi$ over $\mathbb Q$.
For each of $y,1/y$ the two-coordinate forms in
[prefix radicals (3)](20261229-prefix-radicals.md#inputs) and
[suffix primes (2)](20261229-suffix-primes.md#the-common-pair-and-its-height)
are also available. The rest of the respective arguments gives
the edited prefix bounds and private primes of distinct long
suffixes, with constants allowed to depend on the numbers.
No Anderson-based degree estimate is transferred here.

## Exact finite checks

The [Python experiment](../../../../workflows/experiments/pi_frequency_lift.py)
uses Machin intervals and nonzero minors modulo $1\,000\,003$.
For the decimal digits of $\pi$ and $1/\pi$, and the base-nine
and base-two digits of $\pi$ read as decimal symbols, it gives
the following identical least common recurrence orders with
frequencies $1,2,\ldots,2^{s-1}$ taken in powers of two.

| Digits | $s=1$ | $s=2$ | $s=3$ | $s=4$ |
|---:|---:|---:|---:|---:|
| 96 | 48 | 64 | 72 | 77 |
| 144 | 72 | 96 | 108 | 116 |
| 240 | 120 | 160 | 180 | 192 |

At $t=\lceil sN/(s+1)\rceil$ the first $t$ rows have full column
rank at width $N-t$, and full row rank at width $N-t+1$.
This proves attainability at order $t$ and excludes any shorter
recurrence on each sample.

For $E=\{0,1,3\}$, $z=2$, $p=2$ and five consecutive offsets,
the first 90 starts give 90 columns after merging identical
monomials by exponent sum and unordered offset pair. Their ranks
are respectively **90, 90, 90, 86**. For the binary control the
five-symbol words 10001, 01000 and 00010 occur eight, seven and
seven times. Each fixed word spans at most six dimensions from
the six exponent sums. This forces a loss of at least four, and
the modular minor certifies equality. The base-nine control has
full rank despite omitting 9. The finite examples test the rank
calculation only and are separate from the existence argument above.
