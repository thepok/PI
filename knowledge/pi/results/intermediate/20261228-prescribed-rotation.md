# An exclusion with one prescribed rotation, including rotation by π

**Label** — `proof sketch`, using the externally checked
[integer Subspace Theorem for curve periods](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)
in its stated form. No local formalization is claimed.

Fix **any** irrational $\alpha$ of finite irrationality exponent,
in particular [the choice $\alpha=\pi$](https://arxiv.org/abs/1912.06345).
On the circle there is an explicit dense $G_\delta$
set of second slopes $\beta$ with $1,\alpha,\beta$ rationally
independent having the following property. This set has Lebesgue
measure zero. A [different family](20261228-fibonacci-rotations.md)
excludes early repeats at all sufficiently large lengths for a fixed
first slope.

No irrational real curve period, hence no nonconstant rational
affine image of $\pi$, has a base-$b$ digit tail of the form
$$
     d_n=F(n\alpha+u,n\beta+v),\qquad n=0,1,\ldots,               \tag{1}
$$
where $F$ is any digit-valued table on a finite rectangular grid
of the two circles. Phases and cuts are arbitrary. In particular
this excludes exact decimal binary affine images with ones at
the symmetric difference of two rotation visit sets. One rotation
can use $\pi$ itself.

At the scales $A$ below, in **any** $6A$ consecutive digits
starting before $CA$ for fixed $C$, the number of discrepancies
tends to infinity, uniformly in the phases and tables with bounded
numbers of cuts. For the XOR of the two interval indicators
$[0,1/3)$ the comparison words themselves have quadratic recurrent
complexity. On those same scales, comparing any $2A$ consecutive
letters with their translates by **any** $1\le h\le CA$ costs
$\gg A^{1/3}$ mismatches. Thus an ordinary two-block coincidence
on these windows cannot replace the four-term relation used here.

## The second slopes

Take any sufficiently large odd convergent denominator $A$ of
$\alpha$, numerator $p$. Infinitely many are odd since consecutive
denominators are coprime. Let $s$ be the largest power of two at
most $A^{1/3}$. Take the unique integer $A<B<2A$ with
$Bp\equiv s\bmod A$. Thus $(A,B)=1$.
For any integer $t\in[\sqrt A,2\sqrt A]$ coprime to $sB$, take
$0<q<B$ with $Aq\equiv t\bmod B$. Require
$$
                 |\beta-q/B|< B^{-2}                            \tag{2}
$$
at infinitely many of these scales. This is a countable intersection
of open tail unions. Each scale costs $O(A^{-3/2})$ in total length
and these bounds are summable. The cross errors satisfy
$$
 B\alpha\equiv s/A+O(1/A),\qquad
 A\beta\equiv t/B+O(1/A)\pmod 1,                                \tag{3}
$$
while $\|A\alpha\|,\|B\beta\|\ll1/A$.
In particular a fixed relation $a\alpha+b\beta+c=0$ in integers
forces $b=0$ after multiplying by $A$, and then $a=c=0$.

To check density take $r=A^{-1}\bmod B$. The centers in (2) are
$\{tr/B\}$. By the two congruences, or by reducing the numerator
modulo both $A$ and $B$,
$$
        s r/B+p/A- s/(AB)\in\mathbb Z .
$$
The corresponding identity for $q$ is
$sq/B+tp/A-st/(AB)\in\mathbb Z$.
Fix a nonzero Fourier index $k$. Take $\tau\ge1$ with
$\|j\alpha\|\gg j^{-\tau}$ and $\xi>0$ with $\xi\tau<1/12$.
For $l\le A^\xi$,
$$
 \|k l s r/B\|\ge\|k l\alpha\|-O_k(l A^{-5/3})
            \gg_k A^{-\xi\tau}.
$$
Thus the exponential sum of frequency $k$ over $t$ divisible by
$l$ is $O_k(A^{1/3+\xi\tau})$ by the geometric series. For larger
$l$ use $O(1+A^{1/2-\xi})$. Inclusion-exclusion over divisors of
$sB$ proves cancellation since there are $A^{o(1)}$ divisors, while
the number of admissible $t$ is $A^{1/2-o(1)}$ by the same
inclusion-exclusion and $\varphi(m)/m\ge1/\tau_0(m)$ with
$\tau_0$ the divisor count. The centers therefore equidistribute,
so every tail union of the open intervals in (2) is dense.

## Why mixed differences are sparse

Write $a_n,c_n$ for the two individual grid labels. In any window
of $O(A)$ starts all but $O(1)$ indices satisfy
$$
 a_n=a_{n+A},\quad a_{n+B}=a_{n+B+A},\qquad
 c_n=c_{n+B},\quad c_{n+A}=c_{n+A+B}.
$$
Indeed the orbit segments, absorbing the window start into the
phases, lie within $O(1/A)$ of the respective rational grids
$p/A$ and $q/B$. Each grid runs through all residues in its period,
and the two displacements are $O(1/A)$.

Outside those exceptions the mixed difference
$d_n-d_{n+A}-d_{n+B}+d_{n+A+B}$ vanishes unless both
$a_n\ne a_{n+B}$ and $c_n\ne c_{n+A}$. By (3) this puts the orbit
in one of boundedly many rectangles of widths $O(s/A)$ and
$O(t/B)$ around the grid corners. Each receives $O(1)$ visits.

Here is a useful stronger bound. In any $O(A)$ consecutive starts,
a rectangle with both side lengths $\le z\le1$ receives
$$
                 O\big((Az/s+1)(sz+1)\big)                      \tag{4}
$$
visits. Absorb the start into the phases and take $0\le n\ll A$.
For $k=np\bmod A$, the congruence
$M=sq/B+tp/A-st/(AB)\in\mathbb Z$ gives
$$
 \{nq/B\}\equiv
 \frac{(tk A^{-1}\bmod s)}s-\frac{tk}{As}
                        +\frac{nt}{AB}\pmod1 .
$$
Indeed $AM\equiv tp\bmod s$, and $np-k$ is divisible by $A$.
The inverse in this display is modulo $s$. In a group of $s$
consecutive $k$ the first terms give the whole $1/s$ grid since
$(t,s)=1$. The last two terms vary by $O(t/A)=O(1/s)$.
Each $k$ arises $O(1)$ times. The first coordinate restricts
$k$ to $O(Az/s+1)$ groups and each allows $O(sz+1)$ visits
by the second coordinate. The same proof for unequal side lengths
$z_1,z_2$ gives $O((Az_1/s+1)(sz_2+1))$, proving the corner
assertion since $st\ll A$.

## The arithmetic step

If the asserted discrepancy stayed bounded on an infinite
subsequence, the four-term relation would hold on a run
of $L\gg A$ consecutive starts of the actual digits, beginning
at $i=O(A)$. Indeed apply it on the first $A$ starts, with all
four places inside the comparison window. Each changed digit
spoils at most four relations. Summing the digit expansion for
the period $x$ from these starts gives
$$
          \|b^i(b^A-1)(b^B-1)x\|\le4 b^{-L}.
$$
Use the integer Subspace Theorem cited above in dimension five
on the nearest integer and the four powers of $b$. At infinity
replace the first coordinate by the indicated approximation
error, keeping the other four. At primes dividing $b$ use all
coordinate forms. The products on the powers cancel, so the
total is at most $4b^{-L}$, a fixed negative power of the
height $b^{O(A)}$. The coefficient $x$ is in the real
curve-period field, which contains $\pi=4\int_0^1dt/(1+t^2)$
and its rational affine transforms.

A fixed nonzero rational relation must then hold along a
subsequence. The exponents in increasing order are
$i,i+A,i+B,i+A+B$ and all gaps tend to infinity. In fact bounded
$B-A$ on a subsequence would contradict irrationality of $\alpha$
by (3). Divide the relation by the largest power. The limiting
ratio of the nearest integer to this power is the irrational $x$.
This kills its coefficient and the leading coefficient. Repeating
on the remaining powers gives a contradiction.

## The binary example

Take $F$ to be XOR of membership in $I=[0,1/3)$ in each coordinate.
There are $O(l^2)$ length-$l$ words by the grid of translated
endpoints. To see the reverse bound, vary both phases in
$(0,1/100)$. A positive fraction of $0\le n<l$ have
$\{-n\alpha\}\in(0,1/100)$ and $\{n\beta\}\in(1/2,2/3)$
by joint equidistribution. At these positions the output bit
detects just whether the first phase crosses the corresponding
threshold. There are linearly many distinct thresholds, and
likewise with the roles interchanged. Every open product of
the resulting phase intervals is visited infinitely often by
the actual orbit, giving $\gg l^2$ recurrent words.

For the quantitative two-block assertion put
$z=\max(\|h\alpha\|,\|h\beta\|)$. We first show $z\gg s/A$ for
$1\le h\le CA$. Use the two integral rows
$$
     (A,p,(Aq-t)/B),\qquad (B,(Bp-s)/A,q)
$$
and a third $(h,m,n)$ where $m,n$ are nearest to $h\alpha,h\beta$.
After subtracting multiples $\alpha,\beta$ of the first column
from the other columns, the first two rows have errors respectively
$O(1/A),\, t/B+O(1/A)$ and $s/A+O(1/A),\,O(1/A)$ in absolute
value. If $z=o(s/A)$ along a subsequence, the determinant is
$O_C(st/A)=o(1)$ and therefore zero. The first two rows have
minors $-s,t$ in columns $12,13$. Since $(s,t)=1$, the third
row is an **integral** combination of them by Cramer's rule.
But rescaling the two error columns by $A/s,B/t$ gives an
invertible limiting two-by-two matrix in the first two rows
and a vanishing third row. Both coefficients must tend to zero,
impossible for $h>0$.

If $z\to0$, in any $2A$ consecutive starts the bit of the
coordinate with displacement $z$ changes $\gg Az$ times by
the full rational grid and its $O(1/A)$ error. Both bits change
at once only in boundedly many rectangles of widths at most $z$.
By (4) this costs $o(Az)$ since $s\to\infty$ and $Az\gg s$.
For $z$ bounded away from zero the proportion of disagreements
is bounded below. Indeed the orbit is equidistributed with
vanishing rectangle discrepancy, uniformly under translation by
the phases, as follows by approximation with a fixed fine mesh.
The disagreement set is a bounded union of rectangles. Its area
is $p+q-2pq$, where $p,q\in[0,2/3]$ are the respective one-bit
change probabilities and $\max(p,q)=2\min(z,1/3)$. This proves
the stated uniform lower bound by subsequences.

This construction does not exclude unrestricted binary images
or even all pairs of independent rotation slopes. The special
simultaneous approximation in (2) is essential to the proof.
