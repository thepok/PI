# Nine representations or all four edges in a two-digit square

**Label** — proof sketch with an exact finite check using the Subspace Theorem and, for the stronger rate, Anderson inputs in [square gaps](20261229-square-gaps.md). Number decimal
digits from one. Suppose just three adjacent pairs recur in $\pi$.
Let $a$ be the loop digit and $a+h$ the isolated digit, with marker
positions $A$ after a fixed cutoff. Write $J(X)=|A\cap[1,X]|$.
For a sum $s$ count **unordered pairs of distinct** members of $A$,
writing this count as $r_s$. Put $D_s=\mathbf1_{s\in 2\cdot A}$
for the separate diagonal indicator.

Suppose $\pi^2$ has two recurrent digits, $p<p+d$. If on unbounded
scales
$$
 J(X)=O(H^2/\log H),\qquad H=\lfloor\log_2 X\rfloor,             \tag{1}
$$
then at least one of the following holds.

* All four possible ordered pairs recur in $\pi^2$.
* On every sufficiently large scale in (1), there are $\omega(H)$
  different sums $s\le X$ with $r_s\ge9$. More precisely these
  are witnessed at widely separated markers $n$, with
  $n<s\le n+240000+\lceil\log_{10}(J(n)+1)\rceil$, using only
  summands **strictly below $n$**.

Under Anderson the same result holds for
$J(X)\le c H^{5/2}/\log^2 H$ with sufficiently small $c$, replacing
$\omega(H)$ by $\gg H^{3/2}/\log H$.
No restriction on rectangular lags or divergence of gaps is imposed
in either stream. Compare [two intervals](20261229-two-intervals.md)
and [square decoder](20261229-square-decoder.md).

Here is a second exclusion without the logarithmic sparsity hypothesis.
Assume the following matches of the background and gaps.
$$
 \begin{array}{c|c}
 a & p\\ \hline
 0,9&0\\
 3,6&1,4,7
 \end{array}
 \qquad
 (|h|,d)\in\{(1,2),(2,8),(5,5)\}.                              \tag{2}
$$
If $r_s\le8$ eventually, then **all four ordered pairs recur in
the square**. There is no condition on $J(X)$, on the spacing of
the markers, or on which output digit is more frequent. The conclusion
applies after deleting any fixed initial segment of the markers.
The proof of this second result uses elementary Fourier estimates
in addition to the signed digit test below.

## A local obstruction from actual digits of π

Assume (2) and the two eventual digits in the square. A sufficiently
isolated late marker $n$ of $\pi$ forces either one of the sums above
or **both** doubles $pp,(p+d)(p+d)$ in the next 240000 places of
$\pi^2$. Sufficient isolation means both neighboring gaps exceed a
fixed constant depending only on the chosen prefix. This is a local
statement, without (1) or a global bound on $r_s$.

Write $\pi=u+h\sum_{a'\in A}10^{-a'}$ with
$u=10^{-L}(\lfloor10^L\pi\rfloor+a/9)$ and $L$ the cutoff. Let
$R_i$ count unordered distinct-summand pairs strictly below $n$
at $n+i$, and $E_i$ the corresponding diagonal. Let $b_i$ be
the indicator of the higher digit in $\pi^2$ at $n+i$. Set
$e=0$ for $|h|=1,2$, and $e=1$ for $|h|=5$, so $d=2h^2/10^e$.
By the [marker expansion](20261229-sidon-square.md#looking-from-a-marker),
if the preceding gap exceeds $L$ and the next gap is $g$,
$$
 p/9+d\sum_{i\ge1} b_i10^{-i}
 \equiv p_n/9+2h\pi
       +2h^2\sum_{i\ge1}(R_i+E_i/2)10^{-i}
       +O(10^{-n}+10^{-g})\pmod1.                             \tag{3}
$$
Here $p_n=0$ in the terminating case, and
$p_n\in\{1,4,7\}$ in the other case. Indeed $u^2$ gives the square
of a unit modulo nine in the numerator, and the linear terms
through previous markers have denominator dividing three.
In particular $3\mid p_n-p$.

Suppose $R_i\le8$ through
$K=240000+\lceil\log_{10}(J(n)+1)\rceil$. With $b_0=0$ put
$z_i=b_{i-e}+8-R_i$ there. These are decimal digits.
After dividing (3) by $2h^2$, keeping the resulting rational
ambiguity, and adding $8/9$, one gets
$$
 \sum_{i=1}^{K}z_i10^{-i}
  =\pi/h+c+8/9+\tfrac12\sum_{i\ge1}E_i10^{-i}+\eta,
       \qquad c\in(6h^2)^{-1}\mathbb Z,\quad |\eta|<10^{-239990}.
                                                                    \tag{4}
$$
Indeed $R_i\le J(n)$ always, so the discarded tails are bounded
by $(J(n)+9)10^{-K}/9$. Choose the isolation constant large enough.
After $j\ge3$ shifts the rational term $10^jc$ has fractional part
$r/9$ with $r=0,3,6$, fixed thereafter.

For each signed $h$ and residue $r$ the finite check below gives,
in each parity of the shift $j\ge3$, occurrences in
$\pi/h+(8+r)/9$ of both patterns
$$
             99A99B,\qquad 00A00B,\qquad A\le8,\ B\le3,        \tag{5}
$$
beginning at $j+1$. The first 239987 certified digits remain
unchanged even with the error in (4).

Choose $j+1\equiv n\pmod2$ for each pattern. The diagonal adds
a 5 at position $i+1$ for each $E_i=1$. Hence among the six
displayed positions only the second, fourth and sixth can receive
a 5. The second and fourth cannot both receive one, since this
would require adjacent markers at $(n+j+1)/2$ and $(n+j+3)/2$.
The third digit is at most 8 and the sixth is at most 8 even
after its possible addition. Neither transmits a carry from the
right. Thus one of the two indicated doubles survives in the
digits $z_i$. This also works for the terminating left side of
(4), since the certification with error leaves the underlying
number strictly inside the tested cells. The digit 9 in $z_i$
forces $b_{i-e}=1$, and the digit 0 forces $b_{i-e}=0$. This
proves the local obstruction.

## Many isolated markers under (1)

The [two-scale marker result](20261229-two-scale-markers.md) and
[square gaps](20261229-square-gaps.md) give (2) on these scales.
For clarity, $3\mid a$ follows from the sparse letter result for
an interior loop prime to three. If $g=|h|$ is 3 or 6, every
selected change after a long gap starts an isolated letter, and
hence the first bit following the leading 1 of $W_i$ in the
square-gaps proof is zero. Its finite test for $g=3,6$ requires
that bit to be one. The endpoint case $g=9$ was also excluded
there. This uses the square-gaps selection for the full range in
(1), including Anderson's variant.

Use that selection again and retain one input marker $m$ per tile
with a long preceding gap. These are the changes of that proof
shifted one place to the right. Their number is $\asymp qH$,
where $q$ is any sufficiently large fixed dyadic integer, or of
order $\sqrt H/\log H$ under Anderson. For any fixed isolation
constant $C$, at least half the sites have next gap $>C$ on all
sufficiently large scales, with $q$ taken sufficiently large or
$c$ sufficiently small depending on $C$. Here $C$ can be made
absolute apart from increasing the initial cutoff for the preceding
gap. Indeed the error of (3) only needs $n$ and the next gap to
exceed a fixed absolute constant.

Otherwise some gap $j\in[2,C]$ is the next gap at a positive fixed
fraction of the sites. Apply the simultaneous isolated-sum count of
square gaps to these. For a surviving pair of sites $m,n$ the phase
is $p/9$ and the mixed term, at shift $s-16$, $s=m+n$, is
$2h^2 10^{-16} W_m W_n+o(1)$, where now
$W_i=\sum_{a'\in A,\ a'\ge i}10^{i-a'}$.
Indeed the initial phase is zero or one of $1,4,7$ divided by nine
by the marker expansion at the sum. Its repeated initial digit
must be $p$, since $3\nmid d$. This expansion uses only the
exclusions of square gaps. There are no markers near the sum,
and the only contributing marker pairs there are the two orders
of the mixed tails, shifting from changes to starts as above.

For these sites
$$
  W_mW_n=1+\lambda10^{-j},\qquad 2\le\lambda<2.1 .
$$
Indeed $W_i-1$ lies between $10^{-j}$ and
$(100/99)10^{-j}$. Since all the output digits are $p,p+d$,
subtracting $p/9$ and dividing by $d$ gives a decimal in zeros
and ones. Its limiting value must, by compactness, be
$10^{e-16}(1+\lambda 10^{-j})$ for some $2\le\lambda\le2.1$,
which is impossible by the first nonzero digit after the leading
one. There is no wrap, since $p\le7$. Thus the local obstruction
applies at $\gg qH$ sites separated by a growing power of $X$.
If either double fails to recur this gives the claimed distinct
sums. Let $q$ grow after taking the lower limit in the integer
Subspace Theorem version.

## Repeated sums inside a gap force half-indices

Assume now (2), just three recurring pairs in the square and
$r_s\le8$ eventually, without (1). By (4) and (5) every late
marker has another marker at distance $\le C$ for a fixed $C$.
The elementary pair count gives $J(X)=O(\sqrt X)$.

Call a gap between consecutive markers matched if the phase from
$u^2$ and the linear terms through the left marker, after shifting
well inside the gap, is $p/9$. Every gap of sufficient length is
matched for $a=0,9$. For $a=3,6$, writing $u=v/(3\cdot10^L)$,
the phase numerator is
$v^2+6hv\cdot\#\{\text{markers through the left endpoint}\}$
modulo nine.

For $s$ inside a matched gap and sufficiently far from both ends,
$$
              r_s\ge2\quad\Longrightarrow\quad D_{s-1}=1.      \tag{6}
$$
To see this take the shift $w=s-4$ and expand $10^w\pi^2$.
Its fractional part equals $p/9+d\sum_{i\ge1}b'_i10^{-i}$
with $b'_i$ the output marker bits for the higher digit from this
shift. Its expansion modulo one is the linear phase plus
$$
      2h^2\sum_{i\ge1}(r_{w+i}+D_{w+i}/2)10^{-i}
$$
up to an arbitrarily small error from later linear terms.
Divide by $2h^2$ and advance three shifts. Since $2h^2\mid10^3$,
the integer ambiguity disappears. Thus
$$
 D_{s-1}/2 + \sum_{i\ge1}(r_{s-1+i}+D_{s-1+i}/2)10^{-i}
  \equiv \sum_{i\ge1} b'_{3-e+i}10^{-i}+\eta' \pmod1,
           \qquad |\eta'|<10^{-3}.                           \tag{7}
$$
If $D_{s-1}=0$ and $r_s\ge2$, the left side belongs to
$[0.2,8.5/9]$, the binary tail on the right to $[0,1/9]$.
This proves (6). Fix a distance $R$ from the endpoints sufficient
for (7), allowing also the original prefix cutoff.

## A quadratic count rules out arbitrarily long matched gaps

Suppose there are arbitrarily long matched gaps. Passing to a
subsequence, write $n$ for their left markers. Every such $n$
has $n-h_0\in A$ with a common $1\le h_0\le C$, since its next
gap is long. For any prescribed integer $M$ choose $M$ different
earlier left markers $v$ on this subsequence, with
$v-h_0>R+10C$. For a further $n$ with sufficiently long matched
gap, each sum
$$
                    s=n+v-h_0=(n-h_0)+v=n+(v-h_0)
$$
has two representations by distinct summands. These are different
for $n$ sufficiently large. By (6) all $M$ positions $(s-1)/2$
are markers.

Let $I$ be the real interval of $x$ for which $2x$ lies at
distance at least $R+2C$ inside that gap. The $M$ new markers lie
in $I$, which therefore contains $P\ge M$ markers. Remove those
within $2C+2$ of either endpoint of $I$, losing $O(C)$ markers.
Among the remaining markers some nonzero signed shift $t$ with
$|t|\le C$ gives a common mate $x+t\in A$ for at least
$(P-O(C))/(2C)$ of them. Retain the same residue modulo $2C+1$
to separate these $x$'s by more than $2C$. For every two retained
positions $x<y$ the sum
$$
                    x+(y+t)=(x+t)+y
$$
is repeated with distinct summands, well inside the matched gap.
Thus $(x+y+t-1)/2\in A\cap I$ by (6). Any sum here occurs for
at most eight such pairs $x<y$, since $r_{x+y}\le8$. This gives
$P\gg_C P^2$ for large $P$, contradicting arbitrary $M$.

Since $J(X)=O(\sqrt X)$, some gaps are arbitrarily long. This
excludes the terminating case. Otherwise all long
gaps are unmatched. Outside $O(J(X)+1)$ indices through $X$,
formula (7) holds with an extra $1/3$ or $2/3$ on the right,
since the two unequal phase numerators differ by a nonzero
multiple of three modulo nine and $3\nmid 10^3/(2h^2)$.
We may discard $D_{s-1}=1$ and $D_s=1$ at the same cost.
If $r_s\le2$, the left side is then at most $0.2+8.5/90<1/3-10^{-3}$,
impossible. Thus $r_s\ge3$ at all remaining positions.

## Unmatched gaps contradict the Fourier energy

In fact at these positions the left side in (7) lies between
$r_s/10$ and $r_s/10+8.5/90$. The right side differs by less than
$10^{-3}$ from either $[1/3,4/9]$ or $[2/3,7/9]$.
Thus $r_s\in\{3,4\}$ in the first case and $r_s\in\{6,7\}$ in
the second. The phase stays the same throughout the interior of
a gap. Outside $O(\sqrt X)$ positions through $X$ we have both
$$
      c_s=2r_s+D_s\ge6, \qquad |c_s-c_{s-1}|\le2 .
$$
Here $c_s$ counts all ordered representations. It is uniformly
bounded, and the same exceptional set estimate holds after adding
the immediate neighbors of the exceptions.

For $0<\rho<1$ put
$P(z)=\sum_{a'\in A}\rho^{a'}z^{a'}$ and
$S=\sum_{a'\in A}\rho^{2a'}$. As $\rho\uparrow1$,
$$
          S^2=\sum_s c_s\rho^{2s}\ge \frac{6-o(1)}{1-\rho^2}.
$$
Indeed any set of counting function $O(\sqrt X)$ has weight
$O((1-\rho^2)^{-1/2})$ by summation by parts. With probability
measure on the unit circle, Cauchy and the absence of adjacent
markers give
$$
 \int |1-z|^2 |P(z)|^4\ge
 \tfrac12\left(\int |1-z|^2 |P(z)|^2\right)^2=2S^2.
$$
But by Parseval the left side equals
$$
 \sum_{s\ge1}\rho^{2s-2}|\rho c_s-c_{s-1}|^2
       \le \frac{4+o(1)}{1-\rho^2},
$$
using the adjacent bound and the negligible exceptional weight.
This contradicts the preceding lower bound. Thus the matched and
unmatched alternatives both fail if one double is nonrecurrent.

## Exact finite check of (5)

Run `python workflows/experiments/pi_nine_representations.py`
with assertions enabled in Python 3.10 or later. This uses the
same Machin formula as the earlier square checks. The binary split
returns the alternating arctangent sum on $[l,r)$ after multiplication
by $(-1)^l q^{2r-1}$. The first omitted term costs less than one
unit of $1/S$ for either series, by $5^3>10^2$ and $239>10^2$.
Thus the combined errors including the two final floors cost less
than 40 units. We also include the error allowance in (4).

The check is relevant to the actual derivative $2h\pi$ at arbitrarily
late input markers. For generic replacement numbers (5) can fail,
for example for $x=3+10^{-10}+10^{-100}+10^{-1000}+\cdots$
and $h=1,r=0$, since adding $8/9$ gives fractional digits 8 and
isolated 9s. The proof does not rule out three pairs in $\pi$ alone.
