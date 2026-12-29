# A factor of 2.05 for short-window complexity

**Label** — proof sketch. In [short complexity](20261228-short-complexity.md),
replace $2.004$ by $2.05$ in (1), including its extension to high
differences. Thus even after identifying words up to arbitrary invertible
affine changes, in any fixed base the digits of $\pi$ satisfy
$$
 p_I(n)\ge 2.05n-O(\eta n+1+n^2/M)
$$
for $0<\eta<1/10$, large $h$, $I$ any interval of $M$ starts in $[P,2P)$ and $P/h\le n\le P/8$,
outside the same $O(h^2\eta^{-3}\log^2(h/\eta))$ dyadic bands as there.
The same bound holds after deleting any $D$ of the $M$ starts
with an extra loss of $3nD/M$. This improves the
[2.025 bound with deletions](20261229-weighted-returns.md)
using the same [varying-cofactor estimate](20261228-mask-bases.md#exceptional-scales-with-independent-cofactors).
The new part is a weighted count of gaps between runs of short returns.
The final section also allows a different unrestricted real filter
and recurrence at each start, for fixed $\eta$.
This gives no fourth pair or improvement to the change count.

## A weighted count of first returns

Keep all notation and estimates through **Local first returns** in
[short complexity](20261228-short-complexity.md#local-first-returns).
In particular $z_t=d_t/s-2$, with $d_t$ the first return capped at
$3s$, and $B=M/s+s$. We may take $s\ge2$. Only the three match
properties there are needed, including filling of equal-lag matches.
Write
$$
 g(z)=\begin{cases}
 1+(1-2|z|)/(1+z)&|z|<1/2,\\
 0&\text{otherwise}.
 \end{cases}
$$
Then $\sum_t g(z_t)\le M+O(B)$. Indeed take all runs with lag
$(2+z)s$ in this open central range, whether first returns or not.
They are disjoint, number $O(M/s+1)$, and each has length at most
$s(1+z)+1$. Between successive runs with parameters $z,w$ there
are at least $s(1-|z|-|w|)-1$ places by (3) or filling. Assign
$s(1/2-|z|)$ to the neighboring run with parameter $z$ on each
side, with total error $O(B)$ for rounding and the two ends.
This pays for $g-1$ on all central runs.

Use the weight
$$
                 W(z)=z+.08g(z)-.13 .
$$
We show $\sum W(z_t)\ge-O(B)$, so $\sum z_t\ge .05M-O(B)$,
which gives the claim by telescoping. For the deletion statement
sum the original capped distances over surviving starts only.
The loss is at most $3sD$. Within each surviving class the sum
is at most $M+3s$ since deleting intermediate occurrences can
only increase the gaps.
All decimals in the proof denote exact rationals.

For $z\ge0$, $W(z)\ge U(z)>0$, where
$$
 U(z)=\begin{cases}
 \min(.025+.82z,.37)&0\le z\le.5,\\
 z-.13&z>.5 .
 \end{cases}
$$
Indeed on $[0,.5)$ the linear bound follows from
$.18z^2-.055z+.005>0$. Also $U(z)\le z+.03$.
A short run with $z=x-1$, $0\le x<1$, consists entirely of
first returns. Its length is at most $sx+1$, so its loss in
weight is at most $s f(x)+O(1)$ where
$$
 f(x)=\begin{cases}
 x(1.13-x)&x\le.5,\\
 \max(0,x(.89-x)+.08)&x>.5 .
 \end{cases}
$$

Consider successive short runs with parameters $x\le y$,
interchanging sides if needed. Put $v=1+x-y$. The gap has length
at least $sv-1$, all its $z_t$ nonnegative. Let $z$ be their minimum.
The gap weight is at least
$$
 s\{v U(z)+H_z((x-z)_+)+H_z((y-z)_+)\}-O(1),
 \qquad H_z(q)=\int_0^q\min(.84-t,.87-U(z))\,dt.                                      \tag{A}
$$
To see this, at integer distance $u$ inside the gap from the
$x$ endpoint, (3) gives $z_t\ge x-u/s$. Thus the first
$L=\max(0,\lceil s(x-z)\rceil-1)$ positions lie strictly before the
first minimizer and have $z_t>z$. Use the analogous positions
after the last minimizer at the other end. The two sets are disjoint.
On the left, index the $L$ positions by their distance $j=1,\ldots,L$
from the first minimizer, taking the **nearest** $L$ such positions
instead of the initial $L$ if necessary. All still have $z_t>z$.
When $L>0$, the minimizer is uncapped. By (3) an uncapped
neighbor at distance $j$ has $z_t\ge z+1-j/s$, hence weight
at least $U(z)+.84-j/s$. A capped neighbor has weight $.87$.
Summing these lower bounds, using the smaller one at each
position, gives the integral in (A) with bounded rounding
error on each side.

For an empty gap $sv\le1$,
$x\le v$ and $1-y\le v$, so the two half-losses below cost $O(1)$.

The elementary inequality needed to finish is
$$
 v U(z)+H_z((x-z)_+)+H_z((y-z)_+)\ge (f(x)+f(y))/2 .                \tag{B}
$$
It pays for half of each neighboring short run. Sum over gaps.
The two end runs and $O(1)$ errors per run or gap cost $O(B)$.
The outside gaps only help.

## Verification of (B) with the cap at $3s$

Write $U=U(z)$. For $z\ge.695$ the base term $vU$ suffices,
since $f(x)\le1.13x$ and $f(y)\le1.13(1-y)$. For $z\le.695$
use $f(t)\le f_0(t)=t(1.13-t)$ throughout. We bound separately
$$
 X(t)=Ut+H_z((t-z)_+)-f_0(t)/2,\qquad
 Y(t)=U(1-t)+H_z((t-z)_+)-f_0(t)/2
$$
at $t=x,y$ respectively. Both are convex on $[0,1]$. Indeed on
the right of $z$ the derivative of $H_z$ is initially constant
or has slope $-1$, and the derivative jump at $z$ is positive.
The right derivative of $X$ at $z$ is positive, so its minimum
is at $t_*=\min(z,.565-U)$. Also $Y$ decreases up to $z$.

The right derivative of $Y$ at $z$ equals
$$
 d=\min(.84,.87-U)-U-.565+z.
$$
This is nonnegative through $.39$ and always at least $-.13$
in the range under consideration, by the three affine pieces
of $U$. When negative, $U-.03>.13$, so $Y$ has second
derivative one for at least $.13$ to the right of $z$. Thus
$Y(t)\ge Y(z)-.13^2/2=Y(z)-.00845$.

For $z\le.54/1.82$ we have $t_*=z$ and
$$
 X(t_*)+Y(z)=z^2-.31z+.025>0.
$$
Beyond this point the sum is
$$
 -.5(.565-U)^2+(1-z)U-.565z+.5z^2.
$$
It is concave on the affine branches with slope $.82$ and $1$.
On the constant branch it decreases up to $.5$. Checking the
endpoints $.54/1.82,.39,.345/.82,.5,.695$ gives positivity
everywhere and a lower bound $.0084875$ on $[.39,.695]$,
attained at $.5$. This covers the possible loss and proves (B).

## Independent real filters at every start

Fix $0<\eta<1/10$, $m=\lfloor\eta n/100\rfloor$. Except for
$O_\eta(h^2\log^2 h)$ bands, in the same range of $I,n$ one can
select at least $2.05n-O(\eta n+1+n^2/M)$ starts whose following
outputs are **pairwise distinct for all choices simultaneously**.
For each start $i$ independently take any real polynomial $P_i$
of degree at most $m$ with $P_i(0)\ne0$, and any real sequence $y_i$
satisfying a homogeneous recurrence of degree at most $m$ with
nonzero end coefficients. Write $E$ for forward shift and $u$
for the raw digit stream. The output is
$$
       ((P_i(E)u)_{i+j}+y_i(j))_{0\le j<n}.
$$
One may take the recurrence sequences bi-infinite by extension.
The nonzero constant prevents moving a word's starting index
by choosing a pure delay. Affine relabelings are included when
$m\ge1$. With fixed proportional scales the stronger
[interval rank](20261227-interval-rank.md) already excludes
collisions between any two starts, by annihilating the two
added sequences and using the union of the two column intervals.

Here is the quantitative proof. Discard small bands to take
$\eta n\ge100$. Put $e=\lceil\eta n\rceil$, $l=n-m$, $s=l-e$.
For any $0\le D\le3n$, at starts in $[P,2P+n]$ the raw stream
admits no nonzero polynomial relation of degree at most
$D+16m$ valid at $D+e-14m$ consecutive positions. Indeed take
$2D+e+2m\le7n$ digits and use the
[short-window rank bound](20261228-mask-bases.md#a-short-digit-window)
at $\epsilon=\eta/100$, $h'=\lceil10h/\eta\rceil$, marking
the bands $P,2P$. Padding the degree at the upper end is allowed.

Define a relaxed match at starts $i,i+d\in I$, $d>0$, by
$$
 (A(E)u)_{i+j}-(B(E)u)_{i+d+j}=R(j)\qquad (0\le j<l)
$$
for coprime real polynomials of degree at most $2m$ with nonzero
constant coefficients and a recurrence sequence of order at most
$6m$ with nonzero end coefficients. Use one fixed normalization,
say $A(0)=1$. Three facts give exactly the return geometry above.

* Every match has $d\ge s$. In fact the same relation at distance
  $d\le3n$ cannot hold for $d+e$ positions. Annihilate the residual
  to obtain a nonzero polynomial of degree at most $d+8m$ valid
  for at least $d+e-6m$ positions.
* For different matching distances $d,d'$ at starts $i,i'$ one has
  $|i-i'|+|d-d'|\ge s$. Otherwise eliminate the common source on
  the overlap by cross multiplying with the source polynomials,
  losing at most $2m$ positions. Annihilate both residuals,
  losing at most $12m$ more. This gives a relation at the earlier
  aligned target of degree at most $D+16m$, $D=|d-d'|$,
  on at least $D+e-14m$ positions. It is nonzero since the
  constant coefficients do not vanish.
* At equal distances with $|i-i'|<s$ the same argument with $D=0$
  forces the two fractions to coincide. Coprimality and normalization
  make the polynomials identical. The adjusted recurrence sequences
  agree on more than $e$ places, hence everywhere since their
  difference satisfies a recurrence of order at most $12m$ with
  nonzero ends. Thus the matches merge, filling every intervening
  start. Runs at $d\le3n$ have length at most $d-s+1$ by the
  first point.

Finally select a maximal set of starts with mutually disjoint sets
of possible outputs. Assign every other start to a selected start
with which it has a possible output in common. Any two starts
assigned to the same center, including the center itself, are a
relaxed match. Indeed eliminate the center from the two equalities,
losing at most $m$ places and getting polynomials of degree at most
$2m$ and a residual of recurrence order at most $4m$. The center
can use different filters in the two equalities. Divide the new
polynomials by their gcd. The new residual, defined directly from
the reduced polynomials, is annihilated by the old annihilator
times that gcd, of degree at most $6m$ with nonzero ends.
Indeed the identity before division is available for $l$ places,
more than enough to give this recurrence wherever it fits on the
reduced residual of length $l$. Normalize and extend as above.

Use the first relaxed return at each position, again capped at $3s$.
The sum of these distances is at most $(M+3s)$ times the number
of centers, by telescoping in each assigned class. The weighted
lower bound just proved applies to the relaxed returns, without
requiring transitivity. More explicitly this gives at least
$$
          2.05(n-m-e)-O(1+n^2/M)
$$
centers. This proves the claimed packing.
