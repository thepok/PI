# Four arbitrary offsets in every base

**Label** — `proof sketch`. In the notation of the [occurrence-stream
note](20261227-occurrence-streams.md), $H_S$ affinely spans $\mathbb R^4$ for every fixed shape $S$
of size four in every integer base $b\ge2$ and every rational vector
subspace $U\subset\mathbb R$ containing $\mathbb Q$ but excluding
$\pi$. This is a result for the **ordinary** classes
$[X_{S,w}]$, so it also gives the fixed transcendence conclusion with
order zero.

Put $B=b-1$. Recall that projecting nonzero words onto a smaller shape
contains all its nonzero words. Here is a useful stronger consequence.
If two nonempty subshapes are translates of one another by $r\ne0$, their
tuples on $H_S$ cannot determine one another even in one direction.
Indeed, a deterministic map, extended arbitrarily to the whole finite
tuple space, would have pushforward matrix $P$ satisfying
$P Z=b^r Z$ for the source marginal vector $Z$. This vector is nonzero
by projection to any one digit. Two powers of $P$ agree because there
are only finitely many maps. This is impossible for the multiplier
$b^r$ on a rational vector space. In particular any two coordinates
admit two supported words agreeing in the first and differing in the
second, in either order.

Suppose the affine span is deficient. Write the gaps as $h,k,l$
and the coordinates as $X,Y,Z,W$ in increasing order. By the
three-offset result every triple spans, so the support has affine
dimension three with a primitive integer normal $(a,c,d,e)$, all
entries nonzero. The weighted normal identity is
$$
 a+c b^h+d b^{h+k}+e b^{h+k+l}=0.
 \tag{1}
$$

## A bound for the normal

For four affinely independent supported points take the three
difference rows from one of them. Their signed maximal minors are a
nonzero integer multiple of the primitive normal. Each has modulus
at most $2B^3$. Indeed the corresponding determinant on four points
of a three-cube is separately affine in the points, so it suffices to
check vertices. Scale to the unit cube and reflect the starting
vertex to zero. A $3\times3$ binary determinant has modulus at most
two, since all three positive terms in the determinant expansion can
equal one only if all entries are one, and likewise for the negative
terms.

For $b\ge3$ the support has at least five points. Fix a digit with
nonzero one-letter class and replace each coordinate by its indicator
for this digit. The resulting binary points must affinely span
$\mathbb R^4$. Otherwise a rational normal with integer entries of
modulus at most two exists by the same minor bound, using independent
difference rows and one more column than their rank. In rank zero
take a coordinate normal. Weighting by the original classes gives
(1) for this new normal, since its four indicator marginals are the
same nonzero class scaled by the four powers of $b$. Reduction at the
lowest occupied power forces the first nonzero coefficient to be
divisible by $b$, a contradiction.

We now improve the coefficient bound to $B^3$ for $b\ge3$. If one
entry had larger modulus, drop its coordinate. This projection is
injective on the hyperplane. Every nonzero tetrahedral determinant
in the projected support is a multiple of that entry, so all have
the same modulus, strictly above $B^3$. Express a fifth point in
barycentric coordinates relative to four independent ones. By
Cramer's rule its coefficients are in $\{0,1,-1\}$ and sum to one.
As it is distinct, they must be $1,1,-1,0$ in some order. We have
a parallelogram and a point off its plane.

But a parallelogram in a cube of side $B$, with edge vectors $u,v$,
center $m$ and any further point $w$ in the cube, satisfies
$$
 |\det(u,v,w-m)|\le B^3 .
$$
Indeed each row $(s,t,r)$ of $(u,v,w-m)/B$ obeys
$|s|+|t|\le1$ and $|r|\le1-(|s|+|t|)/2$, by considering the four
vertices $m\pm u/2\pm v/2$. Such rows lie in the convex hull of
$(0,0,\pm1),(\pm1,0,\pm1/2),(0,\pm1,\pm1/2)$, with independent
signs. Use weights $1-|s|-|t|,|s|,|t|$ on the three types and
interpolate the last coordinate. Any three listed rows have
determinant of modulus at most one by expansion in the last column.
The determinant with the center equals that from a corner since the
center differs by a linear combination of the edge vectors. This
contradicts the strict lower bound.

## Reducing the gaps

The two parts $a+cb^h$ and $d+eb^l$ of (1) cannot both vanish.
Otherwise the support satisfies
$$
 \alpha(b^h X-Y)-\beta(b^l Z-W)=\text{constant}
$$
for coprime nonzero integers $\alpha,\beta$. Taking two points with
fixed $X$ and different $Y$ gives $|\beta|\le B$ by divisibility,
and similarly $|\alpha|\le B$. If $l>h$, then at fixed $X$ a change
of $Z$ would cost at least $b^l-B>B^2$ on the right pair, while
$|\alpha\Delta Y|\le B^2$. Thus $X$ determines $Z$, impossible.
Interchange pairs for $h>l$. For $h=l$ both pair encodings are
injective, so one pair determines its translate, again impossible.

For $b\ge3$ equation (1) and the coefficient bound give
$$
 b^h\le B^3,\qquad
 b^k\le B^3(1+b^{-h}),\qquad
 b^l\le B^3(1+b^{-k}+b^{-h-k}).
$$
Each bound is below $b^3$, hence $h,k,l\le2$. For $b=2$ replace
$B^3$ by the original bound $2$ in these three inequalities.
All gaps are then one, a progression already covered.

## The remaining shapes

If $h=l$, the shape is a parallelogram. For the split $(X,Y),(Z,W)$,
neither pair's linear form is injective on the digit square, since
otherwise the other pair would determine its translate. Thus each
coefficient is at most $B$ times its partner in modulus. Repeat with
$(X,Z),(Y,W)$. This gives $|c|,|d|\le B|e|$ and $|a|\le B^2|e|$.
Writing $j=h+k$, equation (1) gives for $j\ge3$
$$
 1\le B(b^{-h}+b^{-j})+B^2b^{-h-j}
 \le 1-\frac{b^3-(b-1)(2b-1)}{b^4}<1,
$$
since $(b-1)(2b-1)<2b^2\le b^3$. For $j=2$ it is a progression.

If $h\ne l$, the four possibilities can be written as an arithmetic
progression $(0,r,2r)$ and one extra offset $t$, after translation.
The pairs $(r,t)$ are $(1,4),(2,5),(2,-1),(1,-2)$. Normalize the
extra coefficient to $1$, calling the others $A,F,C$ in progression
order. Put $x=b^r$. Dividing (1) by the power at the first progression
position allows negative relative offsets and gives
$$
 A+Fx+Cx^2+b^t=0.
$$
Neither end pair of the progression determines the other. Subtract
the equations at two points agreeing on the first two progression
coordinates and differing in the last, then repeat in reverse. This
gives $1/B\le |A|,|C|\le B$ and reduced denominators at most $B$.
Two words agreeing in the first coordinate and differing in the
middle one yield $|F|\le B(1+|C|)$.

* For $(1,4)$ or $(2,5)$ we have
  $b^{t-2r}\le B+Bb/x+B/x^2$. The right side is at most
  $2B+B/b^2<b^2$ in the first case and $B+B/b+B/b^4<b$ in the second.
* For $(2,-1)$ we get
  $b^{-1}\ge |C|(x^2-Bx)-Bx-B\ge b^3/B-B>b$.

For $(1,-2)$ the original coordinates $X,Y,Z,W$ have offsets
$(0,2,3,4)$. Here $b^2\mid a$ by (1). Put
$$
 C_0=\gcd(a,c),\quad E_0=\gcd(a,e),\qquad
 u=\gcd(a,d,e),\quad v=\gcd(a,c,d).
$$
The reduced denominators of $A=c/a$ and $C=e/a$ give
$C_0,E_0\ge |a|/B$. On subtracting the hyperplane equation between
any two supported words, every $Y$ difference is divisible by $u$
and every $W$ difference by $v$, by primitivity.

The two consecutive pairs $(Y,Z)$ and $(Z,W)$ have the same nonzero
marginal support. Apply the non-determination argument to this
two-coordinate shape itself. Take two words of its support agreeing on
the first digit with nonzero second difference $m$. Lifting them
as $(Y,Z)$ gives $E_0\mid d m$, so $E_0/u\mid m$. Lifting them as
$(Z,W)$ gives $v\mid m$. Since $\gcd(E_0,v)=1$ by primitivity,
$|m|\ge E_0v/u$. Similarly take two pairs with nonzero first
difference $n$ and common second digit. Lifting as $(Z,W)$ gives
$C_0\mid d n$, and as $(Y,Z)$ gives $u\mid n$. Thus
$|n|\ge C_0u/v$ since $\gcd(C_0,u)=1$. This contradicts
$$
 B^2\ge |mn|\ge C_0E_0\ge a^2/B^2\ge b^4/B^2>B^2.
$$

This proves the four-offset assertion. The independent $11/12$
control from the occurrence-stream note still applies. No particular
word or fourth recurrent pair is forced by the span argument.

## A signed obstruction for seven binary offsets

**Label** — `proof sketch`. The ordinary quotient argument cannot
give full affine span for every fixed shape using just the shift and
projection identities. The following example is realizable by an
irrational replacement constant and a rational vector subspace.
It makes no assertion about the digit streams of $\pi$ or about the
specific comparison fields in the complexity statements.

### The array

Use $S=(0,1,8,9,10,12,14)$ and binary words with coordinates in that
order. Give the following words weights $z_w$, each bitwise complement
the opposite weight, and all other words weight zero.

| Word | Weight |
|---|---:|
| 0101000 | −7253 |
| 1111000 | −21759 |
| 0010100 | −41988 |
| 1101100 | −10920 |
| 0100010 | −16299 |
| 1110010 | −765 |
| 1001010 | −23556 |
| 1100110 | −8532 |

Every supported word satisfies
$$
 2w_1-w_2-2w_3-3w_4-2w_5-3w_6+w_7=-4.
$$
The weights sum to zero. Write $M(T)$ for the sum of weights of
words having ones on the subset $T$ of the actual offsets. The table
below lists every nonempty normalized shape $R$ occurring more than
once within $S$, the possible starting offsets $u$, and the common
value $2^{-u}M(R+u)$, computed by summing the displayed weights.

| $R$ | Starts $u$ | Common value |
|---|---|---:|
| 0 | 0,1,8,9,10,12,14 | 8 |
| 0,1 | 0,8,9 | 12 |
| 0,2 | 8,10,12 | 20 |
| 0,4 | 8,10 | 68 |
| 0,8 | 0,1 | 1028 |
| 0,9 | 0,1 | 2052 |
| 0,2,4 | 8,10 | $7253/256$ |
| 0,8,9 | 0,1 | −5460 |

To check completeness, two translates at distance $r>0$ require
the earlier subset to lie in $S\cap(S-r)$. The only intersections
with at least two elements occur for $r=1,2,4,8,9$, giving respectively
$\{0,8,9\},\{8,10,12\},\{8,10\},\{0,1\},\{0,1\}$. The one-digit
entry is nonzero and the moment identities imply the required
marginal identities for arbitrary zero and one assignments by
inclusion-exclusion.

## A signed obstruction for six ternary offsets

Use $b=3$, $S=(0,1,7,8,10,12)$ and $c=(6,-2,-9,-6,10,-1)$.
For the following words write $t_i=w_i-1$ with $1\le i\le6$.

~~~text
000002 010000 221001 100102 110100 200202
210200 011011 102010 222012 020112
~~~

Each has $c\cdot t=0$, as does its digitwise complement $2-w$.
Thus $c\cdot w=-2$ throughout. Construct an eleven-column matrix
by evaluating the following eleven functions on the displayed words.
Take first $t_1,\ldots,t_5$, then
$$
 t_k^r t_l^{3-r}-3^{s_k-s_i}t_i^r t_j^{3-r}
$$
for $(i,j,k,l)=(1,2,3,4),(4,5,5,6),(1,3,2,4)$ in that order,
with $r=1,2$ in each case. Its determinant is 1 modulo 5.
Solve over the rationals for right side
$(1,3,3^7,3^8,3^{10},0,\ldots,0)^t$. Assign half each solution
coefficient to the corresponding word and the opposite weight to
its complement. All unlisted weights are zero.

The total weight vanishes. The six first moments are $3^{s_i}$,
the last following from $c\cdot t=0$ and $\sum c_i3^{s_i}=0$.
Even total degrees vanish by complementation. The repeated distances
are precisely 1, 2 and 7, with the three pair comparisons above.
No triple repeats by translation. The basis $1,t,t^2$ of functions
on one ternary digit therefore gives all translated marginal
identities, including the ones for specified digits.

## Realization by actual word-avoiding inputs

Here is a common realization for either array. Write $a=8$ in binary
and $a=1$ in ternary. Thus the first digit moment of the signed
weights is $a$ at offset zero, and $a b^u$ at offset $u$.
Use the finite list of all patterns $P=(R,w)$ where $R$ is a
nonempty subset of $S$ translated to start at zero and $w$ assigns
**nonzero** digits to its positions. Put
$$
 Y_P=\sum_{i\ge0}b^{-i-1}\prod_{j\in R}\mathbf1_{d_{i+j}=w_j}.
$$

One can make all $Y_P$ algebraically independent over $\mathbb Q$.
Number the $m$ patterns from zero, in increasing order of size.
For pattern $P_j$ place optional copies of its nonzero digits at
starts $32(j+m l)$, $l\ge0$. Use zeros everywhere else. Whether to
activate each copy is a free bit $\epsilon_{j,l}$. A hit of any
pattern in the list can only use digits from one copy, since every
diameter is at most 14. Consequently
$$
 Y_{P_i}=\sum_j A_{ij} u_j,\qquad
 u_j=\sum_{l\ge0}\epsilon_{j,l} b^{-32(j+ml)} .
$$
Here $A_{ij}$ sums $b^{-h-1}$ over shifts $h\ge0$ placing $P_i$
inside $P_j$ with matching labels. This matrix is upper triangular
with diagonal $1/b$. Each $u_j$ ranges over an uncountable Cantor
set, so choose it transcendental over the countable field generated
by all earlier choices. The invertible rational matrix gives the
claimed independence. The input even omits a run of eight ones.

For each pattern put $\lambda_P=b^{-u}M(P+u)/a$, where $P+u$
is any placement in $S$ and $M$ sums the signed weights agreeing at
those positions. The marginal identities give well-definedness.
The input number $x$ is the linear combination of the singleton $Y_P$
with coefficients the corresponding nonzero digits. By the first
moment identity this combination of the $\lambda_P$ equals one.
Hence the $Y_P-\lambda_P x$ span a codimension-one rational space
in the span of the $Y_P$, complementary to $x$. A basis together
with $x$ remains algebraically independent by invertible linear
change of variables. Let $U$ be the field of real numbers algebraic
over the field generated by these differences. Then $x\notin U$.

Translating the pattern by $u$ multiplies the class by $b^u$
modulo $U$. The empty pattern has class zero. Expand an indicator
of digit zero as one minus the sum of the nonzero indicators.
The marginal identities then give $[X_{S,w}]=z_w[x]/a$ for every
word, where $z_w$ is its assigned weight. The ordinary support
thus lies in a proper hyperplane even over a relatively algebraically
closed subfield. The field constructed here depends on the example.

**Label** — `experiment`. Run `python workflows/experiments/pi_shape_certificate.py`
with assertions enabled to check the binary array and the ternary
matrix certificate. Neither example applies to the specific comparison
field for $\pi$ or to the [weighted reconstruction](20261227-weighted-streams.md).
