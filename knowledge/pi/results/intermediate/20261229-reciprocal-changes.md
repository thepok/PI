# Changes of either sign in π and its reciprocal

**Label** — proof sketch, using the integer Subspace Theorem as in
[reused coefficients](20261229-reused-coefficients.md). Fix a base
$b\ge2$ and let $D(z,X)$ count adjacent digit changes through fractional
position $X$ in $z$, so $D(z,X)=\#\{1\le i<X:d_i(z)\ne d_{i+1}(z)\}$
with digits counted from one. Then
$$
 \frac{\max(D(\pi,X),D(1/\pi,X))}{(\log X)^2/\log\log X}
                       \longrightarrow\infty.                  \tag{1}
$$
This concerns changes even on runs of interior digits and allows either
sign in both streams. The [extreme digit product](20261229-reciprocal-markers.md)
can give stronger conclusions under alphabet restrictions. We do not
prove the linear change-count product or select either stream in (1).

## Uniform form

Fix $0<\theta<1$ and $(1+\theta)/2<\rho<1$. Set
$P=\lfloor X^\theta\rfloor$, $W=\lfloor X^\rho\rfloor$,
$H=\lfloor\log_2 X\rfloor$, $L=\lceil\log_2 H\rceil$.
Take all nonsingular rational fractional linear maps $\phi$ written
with four integer coefficients of absolute value at most $b^P$.
For $z=\phi(\pi)$ call an interval of $2W$ consecutive integer
starts in $[\lceil\sqrt X\rceil,X/2)$ good if
$$
 \forall\,1\le m\le b^P,\ m\in\mathbb Z\quad
 \exists\,i\text{ in the interval}:\quad
                   \|m b^i z\|\ge 1/(b+1).
$$
Group the maps by pole, counting an affine map's pole as infinity.
For each fixed $C>0$ and all sufficiently large $X$, **all but at
most one pole** have at least $CH^2/L$ disjoint intervals good
simultaneously for all the maps at that pole. The intervals may
depend on the pole, and the exceptional pole may depend on $X$.
Taking $m=b-1$ gives (1), since two equal
digits at $i+1,i+2$ would give norm at most $(b-1)/b^2$.
For every lag $1\le p\le P$ use $m=b^p-1$. At the corresponding
witness $i$, two simultaneous lag-$p$ equalities at $i+1,i+2$
are impossible, as two tails with the same first two digits differ
by at most $b^{-2}$. Keeping every second interval makes these
possible starting positions disjoint across intervals.
In particular along any scales on which $D(\pi,X)=O(H^2/L)$,
**all nonaffine maps** in the stated height range have
$\omega(H^2/L)$ disjoint good intervals, uniformly over the maps.

## A single signed series for each map

Suppose two poles fail. Choose one representative map at each,
with values $x,y$. For each representative value $z$ separately
use the grid intervals starting at multiples of $W$. Their members
good for the entire pole number at most $2CH^2/L$ by splitting into
two disjoint families. For every other member choose one failing
map of that pole with witness $m$. Its value is $(a'z+c')/d'$
with integers of size $b^{O(P)}$ and $a'd'\ne0$, by composing with
the inverse representative. Put $M_z$ equal to the product of all
these $m|a'|$.
Then
$$
 \log_b M_z=O(PX/W)=o(W).
$$
On the first half of each bad member $\|b^i M_z z\|\le b^{-W+o(W)}$.
Indeed consecutive signed errors for the witness differ by
multiplication by $b$ since both norms are strictly below $1/(b+1)$.
Apply this for $W$ steps, then multiply by $d'M_z/(ma')$, an integer
of size $b^{o(W)}$ which clears the rational translation modulo one.

Write $u_i$ for the signed nearest-integer error of $b^iM_z z$.
With $c_i=b u_{i-1}-u_i\in\mathbb Z$ we have
$$
 M_z z=z_0+\sum_{i\ge1}c_i b^{-i},\qquad
 U_i(z)=\sum_{j\ge0}c_{i+j}b^{-j}=b u_{i-1}.
$$
Here $z_0$ is an integer, $|c_i|\le(b+1)/2$ and
$1/2\le |U_i(z)|\le b/2$ at each site $c_i\ne0$.
In $[3W,X/3]$ all sites of either stream together are covered by
$F=O(CH^2/L)$ intervals of length $W$ from the good first halves
shifted by one. Indeed on a bad first half the tiny norm forces
$c_{i+1}=0$.

For any fixed $\rho<\sigma<1$, in every band $(N,2N]$ with
$X^\sigma\le N\le X/16$ both streams have a site in every subinterval of any
fixed positive relative length in the band, uniformly in the choices above.
For otherwise the error formula gives
$\|QZ\|\le b^{-\delta n}$ for some fixed $\delta>0$,
$Q=b^n$, $n\asymp N$ and $Z=M_z z=(a\pi+c)/(d\pi+e)$,
with integral coefficients of size $b^{o(n)}$.
The finite irrationality exponent of $\pi$ gives
$|d\pi+e|=b^{o(n)}$, so the nearest integer $p$ to $QZ$ satisfies
$|p|\le b^{n+o(n)}$. Put
$$
 T=aQ-dp,\qquad V=ep-cQ .
$$
Then $T=Q(ae-dc)/(d\pi+e)+O(b^{-\delta n+o(n)})$
has absolute value at least $b^{n-o(n)}$, whereas
$|\pi T-V|\le b^{-\delta n+o(n)}$. In (1) of reused coefficients
take the finite primes dividing $b$. The only possible nonsmooth
label needed besides one is the prime-to-$b$ part of $|p|$,
charged once across both forms,
and the small factors are $a,c,d,e$. Thus the cost times
$|\pi-V/T|$ is at most $b^{-\delta n+o(n)}$, a contradiction.

## Large and small sites

Take a sufficiently large **fixed** dyadic $h$ to be chosen after
$C,\sigma$. Use all the dyadic bands above. Write $D_N=N/H^4$
and cut each band into $h$ equal tiles. In each tile choose a site
$n$ of the union preceded by a gap $>D_N$ in the union.
Also choose one site of each separate stream with that preceding
gap in its own stream. Indeed the first and last thirds have sites,
while intervals of length $W$ covering the sites enlarged on the
right by $D_N$ have total length $O(F(W+D_N))=o(N/h)$.

Color the chosen union sites in four colors.

* Pure $x$ if no $y$ site occurs in $[n,n+D_N/16]$, and pure $y$
  symmetrically.
* Otherwise use the sign of $U_n(x)U_n(y)$. Both tails are nonzero.
  For either stream the absolute tail is at least $b^{-D_N/16}/2$
  by its first site at or after $n$.

Retain a most frequent color. Pair its tiles at two scales $N>J$
with $J\le N/H^6$. There are $\gg_\sigma h^2 H^2$ pairs since
the nearby scales cost only $O(h^2 HL)$. Take the large union site
$n$ and in the small tile take $m$ as follows. In the pure $x$
case use the separate $y$ site, and symmetrically for pure $y$.
In the mixed case take the selected union site of that same color.

Put $s=n+m$ and $R_J=J/(2H^4)$. Exclude pairs for which some union
sites $v,w$ satisfy either condition
$$
 v-n\in[J/H^5,4J],\qquad
 v,w<n,\quad |v+w-s|\le R_J .                                  \tag{2}
$$
These cost $O(hL F)$ pairs in all, as verified below. Choose $h$
large enough that at least one pair survives.

## The exact reciprocal obstruction

Write $rxy+u x+v y+w=0$ by elimination with integral coefficients
of size $b^{O(P)}$ and $r\ne0$ since the poles differ.
Multiply by $M_xM_y$ and substitute the two signed series. The
resulting constant and linear coefficients are integers of size
$b^{o(W)}$ and the coefficient on the product of the series is $r$.
This uses the finite exponent bound above also for $z_0$.

In the radius-$R_J$ window at $s$ there are no linear terms.
A contributing pair sum has a site $n+q$ with $0\le q<J/H^5$
by (2). In the pure $x$ case this must be an $x$ site, since
$4J<D_N/16$. The other site in $y$ must be at least $m$ by its
preceding gap. In the mixed case either order is possible, and
the union gap before $m$ gives the same conclusion. Thus all
terms on the left of $s$ in the window vanish, and all mixed terms
with nonnegative offsets of sum at most $R_J$ occur.

Multiply by $b^{s-W}$ and reduce modulo one. Earlier coefficients
through $s-W$ give integers. The result is
$$
 0\equiv b^{-W}\left(rB+O(b^{-R_J/2})\right)\pmod1,
$$
where in the pure $x$ case $B=U_n(x)U_m(y)$, symmetrically for pure
$y$, and in the mixed case
$$
 B=U_n(x)U_m(y)+U_n(y)U_m(x).
$$
The truncation bound follows by geometric summation since at offset
$j>R_J$ there are $O(X+j)$ terms, each bounded by $b^{o(W)}$,
and $W+\log X=o(R_J)$. In the mixed case the two terms have
the same sign by the color choice. Since at least one coordinate
at $n$ has magnitude at least $1/2$, in all cases
$|B|\ge b^{-D_J/16}/4$. Also $|B|\le b^2$. The representative
therefore has absolute value strictly between zero and one,
the required contradiction.

## Counting exclusions with long clusters

For the first test of (2) each covering interval can be near at
most one selected $n$ by the union gap before the later such $n$.
Since $W=o(J/H^5)$ it costs $O(L)$ small scales, hence $O(hL)$
pairs. For the second test, the gap before $n$ implies both sites
are above $N/H^4$ and below $2N$. Replace them by left endpoints
of their covering intervals, and enlarge the radius to
$0.6J/H^4$.

Here are details of the [two-scale covering count](20261229-change-alternative.md#a-covering-count-for-groups-of-adjacent-scales)
with this enlargement. Group dyadic indices into successive blocks
of length $L$. Fix a large block with extreme scales $N_-,N_+$
and let $S$ be the covering endpoints in $[N_-/(2H^4),2N_+]$.
The sum of $|S|$ over large blocks is $O(F)$ by bounded overlap.
For each small block $I$ of extreme scales $J_-,J_+$ set
$\delta_I=J_-/(100H^4)$, $R_I=8J_+$. In any finite set $A$
join consecutive points at gaps $\le R_I$ and call a component
wide if its diameter is at least $\delta_I$. Its wide components
are covered by $K_I(A)$ intervals of length $\delta_I$ with
$\sum_I K_I(A)\ll|A|$, by (C) in the linked count.

For any two specified intervals of this length containing the two
endpoints, only $O(1)$ candidate pairs are possible in these two
blocks. Indeed two candidate sums differ by at most
$2\delta_I+1.2J_*/H^4$ with $J_*$ the larger small scale, forcing
the same $n$ by the union gap. All compatible $m$ lie this close
to the largest one and have scales at least half its scale.
Their own preceding gaps are in one common set and give the bound.

When both endpoints are wide in $S$, the cost is therefore
$O(\min((hL)^2,K_I(S)^2))\ll hL K_I(S)$. Otherwise fix $n$
and call the narrow endpoint $v$, the other $w$. The distance
between $w$ and $n-v$ is in $[J_-/2,4J_+]$, so $w$ lies in the
wide cover for $A=S\cup(n-S)$. For each of its intervals the
compatible $v$ differ by at most $4J_++\delta_I<R_I$, hence
lie in one narrow component of $S$. The interval-pair bound
applies again. Sum over $I$ for this $A$ and then over the
$O(hL)$ choices of $n$ in the large block. Both cases together
cost $O(hL|S|)$, proving the claimed bound after summation.
