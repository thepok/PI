# Simultaneous approximation of the squared digit jumps

**J2** — `conjecture`. Write $d_n$ for decimal fractional digits,
indexed from zero, and $x_i=\{10^i x\}$. Combine the pair masks into
one real number
$$
 Y_i=\sum_{n\ge0}(d_{i+n}-d_{i+n+1})^2\,10^{-n-1}.
$$
Thus $Y_0=\sum_{a,b}(a-b)^2X_{ab}$ in the
[occurrence-stream notation](20261227-occurrence-streams.md), and
$Y_i\equiv10^iY_0\pmod1$. Values need not be less than one.
For $x=\pi$ the proposed estimate is that for each $\epsilon>0$,
all sufficiently large $i$ and every integer $1\le m\le10^i$,
$$
 \max(\|m x_i\|,\|mY_i\|)> m^{-1/2}10^{-\epsilon i}. \tag{1}
$$
Here $\|\cdot\|$ denotes distance to the nearest integer.
**Any fixed exponent $1/2\le\sigma<1$ in place of $1/2$ suffices for
the implications below**. The exponent $1/2$
is sharp for (1) by putting $10^i+1$ multiples in
$\lfloor10^{i/2}\rfloor^2$ equal squares. A smaller exponent fails
for sufficiently small $\epsilon$.

## What is missing for π

**Label** — `proof sketch`. For comparison, the
[curve-period Subspace Theorem](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)
used in the [weighted-stream argument](20261227-weighted-streams.md)
gives the one-coordinate estimate $\|m x_i\|>m^{-1}10^{-\epsilon i}$
for $\pi$. It gives (1) for any two real curve periods $x,y$ with
$1,x,y$ rationally independent, replacing $Y_i$ by $10^i y$.
Indeed, take $q=m10^i$, nearest integers $p,r$ to $qx,qy$, and
the forms $q,qx-p,qy-r$ at infinity with coordinate forms at 2 and 5.
A violation bounds the product by $m(m^{-1/2}10^{-\epsilon i})^2$.
Since height is $O_{x,y}(10^{2i})$, an infinite sequence would give
a fixed rational dependence on division by $q$ and passage to the
limit. The one-coordinate argument omits $r$.

There is no assertion that $Y_0$ for $\pi$ is a curve period. In
fact even the independence of $1,\pi,Y_0$ would already exclude a
three-pair tail. The comparison explains what an improvement on the
known exponent would have to control. The complexity and disjointness
results for selected individual masks give no such simultaneous bound.

## A signed test at short ranges of multipliers

**Label** — `proof sketch`. Assume (1), allowing the weaker exponent
$\sigma<1$. For every fixed $\eta>0$ put $M=\lfloor10^{\eta i}\rfloor$.
The $M$ points $m(x_i,Y_i)$ modulo one, $1\le m\le M$, become
equidistributed in the two-dimensional torus as $i\to\infty$.
In particular a proportion tending to $1/1500$ satisfy
$$
 \|9m x_i\|<1/1000,\qquad
 \{9mY_i\}\in(1/3,2/3). \tag{2}
$$

In fact (1) gives a rate for every axis-parallel box. Set
$$
 t=\min(\eta,1)/4,\qquad
 \lambda=\frac{t(1-\sigma)}{2(1+\sigma)},\qquad
 H=\lfloor10^{\lambda i}\rfloor .
$$
For all nonzero integer frequencies $(a,b)$ of sup norm at most
$H$, one has eventually $\|a x_i+bY_i\|>10^{-2ti}$.
Otherwise put $Q=\lfloor10^{ti}\rfloor$. For $b\ne0$, choose by
pigeonhole $1\le l\le Q$ with $\|l x_i\|\le1/Q$. At $m=|b|l$
both norms in (1) are $O(H/Q+Q10^{-2ti})=O(10^{-(t-\lambda)i})$.
For $b=0$ interchange the coordinates. This contradicts (1) with
$\epsilon=t(1-\sigma)/4$, since $m\le10^{(t+\lambda)i}\le10^i$
and $t-\lambda-\sigma(t+\lambda)=2\epsilon$.

The geometric sum bound gives normalized exponential sums of size
$O(10^{-(\eta-2t)i})$ throughout this frequency range. To estimate a
box, expand or shrink its intervals by $H^{-1/2}$ at each end on the
circle, saturating at the full or empty interval if necessary. Convolve
each resulting indicator with a product of two Fejér kernels of order
$H$. The normalized one-dimensional kernel
$H^{-1}(\sin(\pi H y)/\sin(\pi y))^2$ has mass $O(H^{-1/2})$
outside $\|y\|\le H^{-1/2}$ by integrating $1/(4H\|y\|^2)$.
The convolutions therefore bound the box indicator above and below
up to $O(H^{-1/2})$. Their integrals differ from its area by the same
order, and their Fourier coefficients have modulus at most one with
at most $4H^2$ frequencies. Thus the absolute error in box proportion
is $O(H^{-1/2}+H^2 10^{-(\eta-2t)i})=O(H^{-1/2})$. This also
applies to (2) by splitting the inverse image under multiplication
by nine into a bounded number of boxes.

In particular, for any fixed nonzero integer frequency $(a,b)$ and
any $\gamma>0$, eventually $\|a x_i+bY_i\|>10^{-\gamma i}$ by
taking $2t<\gamma$.

For an irrational with at most three recurrent pairs the eventual
graph has two digits $a,a+h$ with a loop only at $a$, by the
[pair classification](20261227-lag-two.md). The gap $h$ may be
negative. Every late squared jump is $h(d_n+d_{n+1}-2a)$.
Consequently
$$
 9Y_i\equiv 99h x_i\pmod1
$$
on the tail. The first condition in (2) forces
$\|9mY_i\|<.099$ there, excluding the second condition.
Also the minimum over $m\le M$ of the larger of the two norms
$\|9m x_i\|,\|9mY_i\|$ is at most $99/M$, by pigeonholing the
first coordinate. This explains the two diagnostics below. For the qualitative
four-pair implication alone, it would therefore suffice to have (1)
on an unbounded sequence of $i$ for **one** $\epsilon<1-\sigma$.
Use $M=\lfloor10^i/9\rfloor$ and the multiple $9m\le10^i$ just
obtained. The upper bound $99/M$ eventually falls below the proposed
lower bound $10^{-(\sigma+\epsilon)i}$.

### A quantitative consequence for literal pairs

For every $\delta>0$, all sufficiently late intervals of starts
$[i,i+\lceil\delta i\rceil)$ have at least four distinct pairs under
(1). In fact the fourth-largest pair count on $[0,N)$ is
$\omega(\log N)$.

To see this, on any walk of at least four edges with at most three
distinct decimal pairs the squared jump agrees with some rational
affine form $\alpha d_n+\beta d_{n+1}+\lambda$. Interpolate if
the pairs are affinely independent. Three distinct collinear pairs
are impossible. Vertical or horizontal lines allow at most two
different pairs along such a walk. Otherwise the line describes an
injective real affine map, and a repeated edge forces the whole
finite walk to lie on a cycle by injectivity. Real affine maps have
periods at most two, by applying monotonicity to the square.

On infinitely many violating intervals one affine form would
therefore recur by finiteness of the possible pair sets.
Summing on a length-$L$ interval gives
$$
 Y_i=(\alpha+10\beta)x_i-\beta d_i+\lambda/9+O(10^{-L}).
$$
After clearing denominators this contradicts the preceding
fixed-frequency lower bound with $0<\gamma<\delta$.
Divide every late dyadic interval into any fixed number $B$ of
equal parts up to rounding. Each part supplies a pair outside
any chosen menu of three pairs. Apply this to the three largest
counts up to $N$ and divide the remaining total among 97 pairs.
As $B$ is arbitrary this proves the growth assertion.

## A model in which (1) holds

**Label** — `proof sketch`. In an independent identically distributed
decimal with at least two allowed digits of positive probability,
almost surely (1) holds. In fact one can replace $10^{-\epsilon i}$
by $i^{-C}$ for some fixed $C$. This includes independent fair
digits 4 and 5, so the proposed test need not give a third digit.

For $Z=(x_0,Y_0)$ condition on the first digit $a$. The resulting
law is supported on a bounded set. Given any further $r$ digits with
last digit $b$, the conditional law is a translate of $10^{-r}$
times the law for first digit $b$, by splitting both defining sums.
The support for each $a$ contains a noncollinear triple. For another
allowed digit $b$, the three continuations $a^\infty,ab^\infty,
aba^\infty$ give differences from the first point
$$
 ((b-a)/90,(b-a)^2/10),\qquad
 ((b-a)/100,11(b-a)^2/100).
$$
These remain support points even if a constant endpoint expansion
is ambiguous, by taking limits along the digit coding.

It follows that the conditional probability of the $\rho$-neighborhood
of any line is $O(\rho^s)$ for some $s>0$ uniformly in the initial
digit and the line. Indeed one of the triple stays at distance at
least a fixed $\tau>0$ from the line, by compactness of directions and
positive minimum width of each triangle. A fixed depth $r_0$ makes
the cylinder through that point have diameter below $\tau/2$. This
removes at least a fixed mass $p>0$ whenever $\rho<\tau/2$.
On the other cylinders repeat with width $10^{r_0}\rho$ until this
condition fails. The surviving mass is at most $(1-p)$ raised to
the number of steps. One may use the sup norm throughout.

Fix a dyadic denominator group $B\le m<2B$. A violation with loss
$v$ in place of $10^{-\epsilon i}$ puts the point within
$vB^{-3/2}$ of a rational point with denominator $m$. The law at
index $i$ is the law of $Z$. Condition on cylinders of scale
$10^{-r}\asymp B^{-3/2}$ chosen so their diameters are at most
$B^{-3/2}/100$. For $v<1/100$ all such rational centers near one
cylinder lie on one line. Indeed three noncollinear rational centers
have absolute augmented determinant at least $1/(8B^3)$ by clearing
the three denominators, whereas diameter $\le3B^{-3/2}/100$
bounds it by $2(3/100)^2 B^{-3}$. After rescaling, the conditional
line bound gives probability $O(v^s)$ for the whole group.
There are $O(i)$ groups up to $10^i$. Choose $v=i^{-C}$ with
$Cs>2$ and sum over $i$ to conclude by Borel–Cantelli.

Conversely even the four-pair property with high frequencies can
fail (1). For independent fair blocks 10 and 12 every jump has
magnitude one, so $Y_i=1/9$ always. All of $10,01,12,21$ have
positive frequency almost surely, but the box (2) is empty and
pigeonhole with multiples of nine contradicts (1). This separates
the joint premise from an equivalent encoding of the four-pair problem.

## Finite calibration

**Label** — `experiment`. Run
`python workflows/experiments/pi_joint_jump_audit.py` with NumPy.
Take $M=10^6$ and the 46 starts $i=100000j$ for $1\le j\le46$.
Write $R$ for the minimum of the larger of the two norms above.
The control digits use the parity of the stored digits at the
corresponding positions, either adding it to 4, or fixing the even
positions to 1 and using the parity to choose the odd digits.

| Input | Range of box counts | Total in (2) | Starts with $R>99/M$ |
|---|---:|---:|---:|
| π | 650 to 713 | 30,704 | 46 |
| 4 or 5 | 0 to 806 | 17,651 | 9 |
| 11 or 12 | 0 | 0 | 0 |
| 10 or 12 | 0 | 0 | 0 |

Use the first 18 terms of each series with common denominator
$10^{18}$. After multiplication by $9m$ the two missing tails cost
at most $9m$ and $81m$ integer units respectively, before reduction
modulo one. Splitting each numerator into two base-$10^9$ digits
keeps the modular products in signed 64-bit range. The lower and
upper counts agreed, and all comparisons with $99/M$ were resolved.
These checks do not establish (1), (2) at arbitrarily late starts
or four recurrent pairs of $\pi$.
