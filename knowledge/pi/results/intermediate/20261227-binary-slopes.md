# The slopes of exact binary rays

**Label** — `proof sketch`. Let $K$ be the decimal Cantor set on
$0,1$ in the [affine diagonal count](20261227-affine-diagonal.md).
The [uniform height bound](20261227-exact-images.md) counts exact
images with multiplicities. Here we retain only their slopes.
For irrational $x$ put
$$
 \mathcal S(x)=\{r\in\mathbb Q_{>0}:rx+b\in K
                         \text{ for some }b\in\mathbb Q\}.
$$
These are exactly the distinct slopes $u/v$ of the primitive triples
contributing to the limiting coefficient. The following restriction
allows every slope to choose its rational intercept independently.

Write $D$ for the integers with finite decimal expansions using the
signed digits $-1,0,1$, and $D_+=D\cap(0,\infty)$. Put
$D_* = \bigcup_{j\ge0}10^{-j}D_+$.

* A finite set $F$ of positive rational slopes is contained in
  $\mathcal S(x)$ for some irrational $x$ **if and only if** there is
  a single $c\in\mathbb Q_{>0}$ with $cF\subset D_+$.
* Consequently $\mathcal S(\pi)$ contains no four-term arithmetic
  progression and meets any progression of $M$ distinct numbers in
  $O(M^{\log_{10}3})$ slopes. This is sharp with one fixed control
  satisfying the arithmetic input to the diagonal count.
* Among all exponents $j\in\mathbb Z$ for which **some** rational
  translate of $2^j\pi$ has at most two recurrent decimal digits,
  the only possibilities are the empty set or a consecutive run of
  length one, two or five. All four cases occur over irrational inputs.
* A quantitative version below bounds exceptional multiples of $\pi$
  with individually chosen periodic translations on each sufficiently
  large window, using the common multiplier input.

None of these assertions excludes the first exact ray for $\pi$.

## One common signed expansion test

Suppose $y_i=r_i x+b_i\in K$ for a finite nonempty family of slopes.
Write $Tz=10z\bmod1$. Choose integers $a_i,c_i>0$ with
$a_i r_i=c_i r_1$. The vectors with coordinates
$$
                   a_i T^n y_i-c_i T^n y_1
$$
take only finitely many values. They are bounded and their residues
modulo one are the rational orbits of $a_i b_i-c_i b_1$. Call this
vector the state at $n$.

There are two distinct blocks of the same length in the first
stream with the same pair of initial and final states. Indeed the
number of distinct blocks of length $L$ is unbounded as $L$ grows,
since bounded complexity would give eventual unique right
continuation and periodicity. At the two starts, let $P_i$ be the
integer difference of the corresponding length-$L$ blocks of stream
$i$. Each $P_i$ belongs to $D$. The block identity, using both
endpoint states, gives $a_i P_i=c_i P_1$. Hence all $P_i$ are
nonzero and $|P_i|/r_i$ is common. This extends the two-stream
argument in the [triadic translates note](20261227-triadic-translates.md).

Conversely, if $cF\subset D_+$, take an irrational $z$ with binary
digits supported at positive multiples of $L$, where $L$ exceeds
the largest occupied exponent among the signed expansions of $cF$.
For $x=cz$ the expansions of $rx=(cr)z$ are formed from nonoverlapping
copies of those signed blocks. At each position corresponding to a
negative coefficient, add one periodically, whether or not a marker
occurred. This adds a rational number and leaves digits in $0,1$.
Thus every $r\in F$ gives an exact ray.

This finite test is decidable. Scale $F$ to a vector $a$ of positive
integers with greatest common divisor one. Any further scalar sending
all entries to integers is integral by Bézout. Read the digits of
such a scalar from right to left. At each digit $d\in\{0,\ldots,9\}$,
update the carries by
$$
        C_i'=(C_i+a_i d-e_i)/10,\qquad e_i\in\{-1,0,1\},
$$
using the unique allowed residue or rejecting the step. The box
$0\le C_i\le a_i$ is preserved by integrality. The test is existence
of a path from zero to zero with some positive input digit, allowing
trailing input zeros to clear the carries.

## Restrictions and one sharp control

No four-term nonconstant progression lies in $D$. Divide its common
difference by its maximal power of ten, removing the same lower
digits from all four terms first. This works since signed digits are
distinct modulo ten. The resulting four residues would form a
nonconstant progression in $\{-1,0,1\}$ modulo ten. A difference of
order two is impossible there, and every larger order is at least
five.

For the counting assertion the signed digit set has the following
local covering bound, also valid after rescaling. In an interval of
length $L$, a subset with mutual distances at least $s$ has
$O(1+(L/s)^{\log_{10}3})$ points. For $D$ rescale the finite list
into
$$
             E=K-K=\bigg\{\sum_{j\ge1}e_j10^{-j}:e_j\in\{-1,0,1\}\bigg\}.
$$
For $0<s<L\le1$ start at decimal mesh between $L$ and $10L$.
Only boundedly many prefixes meet the interval, since prefix centers
are distinct mesh points and the tails extend by at most one ninth
of the mesh. Subdivide by three children at each step down to mesh
at most $s$. This proves the bound, with the other ranges immediate.
Apply it to the common scaling of a finite progression subset to get
the claimed exponent. The same count, with an absolute constant
factor, bounds slopes allowing any pair of recurring digits. Indeed
an eventual tail on $a,a+g$ places the slope divided by $g$ in
$\mathcal S(x)$, since $\mathcal S(x)$ is invariant under multiplication
and division by ten. This invariance follows by deleting or adding
a leading binary digit.

In fact there is an irrational $z$ of irrationality exponent two with
$$
                            \mathcal S(z)=D_* .                 \tag{1}
$$
Use a decimal supported on a sequence of marker sites $t_j$ with
gaps tending to infinity and $t_j$ eventually divisible by each fixed
positive integer. The sites may be chosen so the longest missing run
up to $N$ is $o(N)$. For instance on $[2^k,2^{k+1})$ use the
multiples of the largest factorial below $2^{k/2}$, ignoring finitely
many early bands. The [prescribed support result](20261227-sparse-subspace.md)
then supplies such a $z$ even with the integer Subspace Theorem
property there, conditional on its cited input. Subtract the integer
part and shift the site indices by one to match its convention.
Relabel just the occupied sites as $t_j$. They are infinite and
retain both required properties. For any one signed expansion of
length $L$, all sufficiently late markers lie at multiples of $L$.
The periodic correction above, ignoring finitely many early terms
by a rational translation, proves $D_*\subseteq\mathcal S(z)$.

To prove the reverse inclusion let $r z+b\in K$. By scaling with
a power of ten and adjusting the rational intercept we may write
$r=a/s$ in lowest terms with $s$ coprime to ten. Fix a common multiple
$P$ of the order of ten modulo $s$ and the eventual period of
$10^n b\bmod1$, taking order one for $s=1$. In each sufficiently
late gap choose $n$ a multiple of $P$ between $t_j$ and $t_{j+1}$
with $t_{j+1}-n\to\infty$. Then $\{10^n z\}\to0$, and
$\lfloor10^n z\rfloor\equiv j+C\pmod s$ with fixed $C$, since
each late marker contributes one modulo $s$. Thus the closed set
$K$ modulo one contains a translated uniform grid of $s$ points.
Its width $1/9$ forces $s=1$.

Choose $L$ with $a10^{-L}<1/9$. At $n=t_j-L$ the fractional part
of $10^n z$ tends to $10^{-L}$. Take $n'=n-P_j$, where $P_j$
are growing multiples of $P$ less than half the preceding gap.
Then the fractional part of $10^{n'}z$ tends to zero and the
intercept phase agrees. Comparing simultaneous subsequential limits of
$T^n(az+b)$ and $T^{n'}(az+b)$ gives $a10^{-L}\in K-K$, with no
integer wrap since both points lie in $[0,1/9]$. Its signed expansion
terminates by position $L$, since after multiplication by $10^L$
the remaining tail has absolute value at most $1/9$ and is integral.
Thus $a\in D_+$, proving (1). In particular all feasible finite
families are realized by rational rescalings of this one control,
since $\mathcal S(cz)=\mathcal S(z)/c$ for $c>0$ rational.

In $[1,10^L]$ the control has at least $(3^L-1)/2$ exact integer
slopes, using all positive signed words of length $L$. This sharpness
uses the freedom to choose different rational intercepts. For a common
translation the [rotation spacing bound](20261227-rotation-spacing.md)
has the smaller exponent $\log_{10}2$.

## Dyadic exponents with arbitrary rational translations

For a nonzero rational $r$ write $\chi(r)=v_2(r)-v_5(r)$. Every
nonzero signed decimal integer has $\chi=0$, since after stripping
trailing zeros its last digit is $\pm1$. Thus if $\mathcal S(x)$ is
nonempty all its elements have one common $\chi$ value $c$.

A rational translate of $2^j x$ can have a two-letter tail of gap
$g\in\{1,\ldots,9\}$ if and only if $2^j/g\in\mathcal S(x)$.
For the reverse direction multiply a binary member of $K$ by $g$.
Necessarily $j=c+\chi(g)$. Up to powers of ten the resulting
possibilities are
$$
\begin{array}{c|c|c}
g& j-c& (2^j/g)/2^c\ \text{up to powers of ten}\\\hline
5,1,2,4,8&-1,0,1,2,3&1\\
3,6&0,1&1/3\\
7&0&1/7\\
9&0&1/9 .
\end{array}
$$
Hence if the first row is available, all five positions occur.
Otherwise the possible nonempty sets are $\{c,c+1\}$ or $\{c\}$.
In particular a single two-letter rational translate at $|j|\ge5$
would force three recurrent digits for **every** rational translate
of $x$ itself.

For the control (1), the choices $x=z,3z,7z$ give respectively
five, two and one positions, using $\mathcal S(mz)=\mathcal S(z)/m$.
A noninteger fraction in lowest terms with denominator coprime to
ten is outside $D_*$, as are integers $3,7$. For the empty case
almost every real suffices by countability and the nullity of $K$.

## Moving exceptional multipliers of π

Use the [common multiplier bands](20261227-common-multiplier.md)
under Anderson's Theorem 4. Fix $0<\beta<1$, put
$I=[\lceil N^{(1+\beta)/2}\rceil,N)$ and
$G=(\log N)^{3/2}/\log\log N$. For all sufficiently large $N$ take
$$
 1\le A,C,M\le 10^{N^\beta},\qquad 1\le P\le N^\beta,
 \qquad x_j=\theta+j A\pi/C+b_j
$$
where $\theta$ is real and each $10^i b_j\bmod1$ has period
dividing $P$ from the beginning of $I$ onward. Call $1\le j\le M$
exceptional if the third largest digit count on $I$ for $x_j$ is
below $c_\beta G$ for sufficiently small $c_\beta>0$. The translations
$b_j$ can be chosen independently. The number of exceptional indices
is $O_\beta(M^{\log_{10}3})$.

The cited argument gives $\gg_\beta G$ disjoint intervals of $24U$
starts in $I$, with $K_0/N^\beta\to\infty$ and $U\ge20K_0$, such that
$\|a10^i\pi\|>10^{-6U}$ for every start there and $1\le a\le10^{K_0}$.
Here $K_0$ is the exponent cutoff $K$ in the linked proof with
$X=N^{1-\beta}$. On one packed interval call an index clean if all
its digits belong to its two most common digits on $I$.
Each exceptional index is clean on at least half the intervals,
since at most $8c_\beta G$ positions are outside its menu.
Write $d=\log_{10}3$.

Use just two starts $i=i_0$ and $i'=i_0+P$ on each packed interval.
For every clean index,
$$
 \operatorname{dist}(\phi+j\delta,g E+\mathbb Z)\le 10^{-8U},\qquad
 \delta=10^i(10^P-1)A\pi/C,\quad \phi=10^i(10^P-1)\theta ,
$$
for some $1\le g\le9$. Choose relatively prime $p,q$ with $1\le q\le M$,
$|q\delta-p|\le1/M$ by Dirichlet approximation, reducing if necessary.
Write $s=|q\delta-p|$. Since $q(10^P-1)A\le 10^{3N^\beta}$ the band
inequality gives $s>10^{-6U}/C>10^{-7U}$.

For fixed $g$ each clean $j$ places $\phi+jp/q$ within $2/q$ of
$gE$ modulo one. Only $O(q^d)$ residues modulo $q$ qualify by covering
at mesh $1/q$. Within a single residue the test points, after removing
integer translations, form part of a progression of spacing $s$ in an
interval of length at most $(M/q)s\le1/q$. Only boundedly many integer
translates of $gE$ need be considered. The local covering estimate with
errors smaller than $s/10$ permits $O((M/q)^d)$ clean indices there.
Multiply and sum over the nine gaps. Double counting the packed intervals
using the clean proportion gives the claim.

## Four-term progressions on one finite window

For $\theta=0$ retain the same exponential range. For each exceptional
index choose one witnessing translation and its two most frequent digits,
of gap $g_j$. Then the set of slopes $j/g_j$ contains **no nonconstant
four-term arithmetic progression** for sufficiently small $c_\beta$.
Indeed any four chosen streams are clean simultaneously on at least one
packed interval, since each spoils at most $8c_\beta G$ intervals.
Here cleanliness means membership in the chosen alphabet throughout
the interval, even if only one member occurs.

In the next two sections use $D$ for an integer multiplier.
Write $i_0$ for the beginning of that interval, $a_j$ for the lower digit,
$w_j=\{10^{i_0}x_j\}$, $D=2520$, $m_j=Dj/g_j$. Put
$$
 Z_{j,s}=\frac{\{10^s w_j\}-a_j/9}{g_j},\qquad
 t_s=\{10^{i_0+s} A\pi/(DC)\}.
$$
Throughout the clean interval $Z_{j,s+1}=10 Z_{j,s}-e_{j,s}$ with
$e_{j,s}\in\{0,1\}$. Hence modulo one $Z_{j,s}$ equals
$$
 m_jt_s + 10^s
 (10^{i_0}b_j-\lfloor 10^{i_0}x_j\rfloor-a_j/9)/g_j.
$$
The parenthesis has denominator dividing $10^P-1$. Thus the second term
modulo one has period $R=378P$ once $s\ge3$. Indeed $10^3$ clears all
factors two and five in $g_j$. The sum $\sum_{k=0}^{377}10^{kP}$ is
divisible by nine and seven, using $10\equiv1$ modulo nine and the order
six modulo seven. The same holds for any multiple of this period.
Here $K_0/N^\beta\to\infty$ by its formula in the common multiplier proof,
so $R=o(K_0)$.

Take $s=3,s'=3+R$. Then $W_j=Z_{j,s'}-Z_{j,s}$ is congruent to
$m_j(t_{s'}-t_s)$ modulo one. Each $W_j$ has a signed expansion through
$8U$ places, with remainder at most $10^{-8U}$ in modulus, by the
digit recurrence. In particular $|W_j|\le1/9+10^{-8U}$. If the four
$m_j$ formed a progression, each second difference of the $W_j$ would be
integral of modulus below one, hence zero. Its signed digit coefficients
are bounded by four, so all vanish through $8U-1$ places. A first nonzero
term there would exceed all later digit terms by at least
$(5/9)10^{-8U+1}$, more than the $4\cdot10^{-8U}$ remainder.
Thus the four signed digits at each of those places form a progression
in $\{-1,0,1\}$ and must coincide. But distinct $m_j,m_k$ give
$$
 |W_j-W_k|\ge\|(m_j-m_k)(t_{s'}-t_s)\|
 >10^{-6U}/(DC)>10^{-7U}
$$
by the band bound with $|m_j-m_k|A(10^R-1)\le10^{K_0}$.
This contradicts coincidence through $8U-1$ places.

## A simultaneous signed expansion in the polynomial range

Still with $\theta=0$, assume $PM^2\le N^\beta$. On one packed interval
the entire family of clean slopes $j/g_j$ admits one common positive
rational scaling into the signed set $D_+$ defined above. In the notation above
take $s=3+kR$ for $0\le k\le (4DM)^2$, so $s=o(K_0)$ uniformly.
Put $L=8U$. Two distinct choices $s,s'$ have $(t_s,t_{s+L})$ and
$(t_{s'},t_{s'+L})$ in the same square of the regular $4DM$ by $4DM$
partition. Therefore
$$
 Z_{j,s'}-Z_{j,s}=m_j(t_{s'}-t_s)
$$
as real numbers, and similarly with both offsets advanced by $L$.
Indeed the differences are congruent, one smaller than $1/4$ in
modulus by the grid and the other smaller than $1/4$ by the remaining
clean digits. Subtract the endpoint identities after multiplying
the first one by $10^L$. This yields signed word differences
$$
 m_j\big(10^L(t_{s'}-t_s)-(t_{s'+L}-t_{s+L})\big).
$$
The common parenthesis is integral and nonzero. Its vanishing would
imply $|t_{s'}-t_s|<10^{-L}$, impossible by the band bound with
$A(10^{|s'-s|}-1)$ and denominator $DC$. Taking absolute values proves
the assertion.

Consequently any fixed number of exceptional indices pass the exact finite
signed test together if $c_\beta$ is small enough for that number. In
particular, among dyadic indices $j=2^u\le M$, all exceptional exponents
lie within one run of five consecutive integers. Apply the test to each
pair to see that $u-\chi(g_j)$ is common, then use
$-1\le\chi(g_j)\le3$. This is containment, with no assertion that missing
positions are exceptional on a finite window.
