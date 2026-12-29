# Six adjacent pairs suffice for the stronger stacked rank

**Label** — `proof sketch`. Use the windows and hypotheses of
[near-square](20261228-near-square.md)
with fixed base $b$, $T\ge(1+\tau)r$, $n=T+r-1$.
Write $e_{uv}$ for the adjacent-pair indicators on the $n$ starts
and $\rho_{uv}$ for the ranks of their $T$ by $r$ Hankel matrices.
Stack the blocks $[H_{uv}\mid u H_{uv}\mid v H_{uv}]$ vertically.

Call a digit heavy when the sum of ranks on incident pairs (a loop
counted once) is at least $n$. Let $J$ consist of all ordered
pairs between heavy digits, including their loops. If the stack has
rank below $3r$, then for **every** set $S$ of at most six pairs, or of seven pairs with at most one loop,
$$
       \sum_{uv\in J\setminus S}\rho_{uv}\ \ge\ (T-r)/2-o(n).
$$
Here the loss means any fixed small multiple of $n$, with onset and
exceptional-band constant depending on that multiple. Thus in any fixed
base either the full stacked rank holds or at least **seven** different
adjacent pairs have rank $\gg_{b,\tau}T$ each. A window with just three
to six pairs has full stacked rank. The prior proof gives this in binary
and when at most two digits are heavy. The result here allows arbitrarily
many digits and in particular the three-digit off-diagonal triangle.
In fact failure forces total rank at least
$$
             \tfrac32 n+\tfrac38(T-r)-o(n).
$$
There are at least three heavy digits. For exactly three take $S$
to contain their six nonloop edges and one loop. Summing the three
inequalities bounds the total loop weight below by $3(T-r)/4-o(n)$. Doubling total rank pays for all heavy incidences
and those loops again. Four heavy digits already cost $2n$.
This does not force four recurrent pairs. No assertion about digits
of any other number is needed.

## A finite edge calculation

Use the field $\mathbb Q(X,Y)$, $L_e=Yv-Xu$ for $e=(u,v)$,
and vertex columns $D_e=X\delta_u-Y\delta_v$. For any graph in either family of sets $S$ above, on the solution space
$$
             \sum D_e z_e=0,\qquad \sum D_eL_e z_e=0
$$
the two functionals $\sum u z_e$ and $\sum u L_e z_e$ are dependent.

Indeed a vertex incident to at most two edges, counting a loop once,
forces those entries to vanish since their $L_e$ are distinct.
Repeat pruning. A nonzero solution needs at least four edges, since
minimum incidence three requires at least two vertices and on two
vertices all four edges are needed. If a surviving vertex has incidence
three, its three entries have at most one degree of freedom. Projection
to them is injective for at most six edges, since at most three
other edges remain. For seven edges, failure of injectivity would
require the remaining four edges to support a nonzero solution.
They must form all four edges on two vertices, including two loops,
excluded by hypothesis. This proves nullity at most one in this case.

If minimum incidence is at least four, there are at most three vertices,
since the incidence sum is at most 14. Two vertices cannot suffice.
On three vertices there can be at most one loop in the cases left.
Write $w_{uv}=z_{uv}+z_{vu}$, zero extending $z$ outside $S$.
At each vertex the two identities imply
$$
              \sum_v(v-u)w_{uv}=0.
$$
Indeed, in the second identity use the first to replace the two
terms involving the fixed digit $u$. The three off-diagonal weights
have at most one degree of freedom, since any two vertex equations
are independent on the complete three-vertex graph. The possible
loop is determined by $\sum z_e=0$. Both functionals factor through
these weights. For $j=1,2$ the first vertex identity gives
$$
              (X+Y)\sum u^j z_e=Y\sum_{u,v}u^j w_{uv},
$$
and multiplying the second by the vertex digit and summing gives
$2\sum uL_e z_e=(Y-X)\sum u^2z_e$. This proves dependence.

The calculation has a seven-edge obstruction. On
$00,01,02,10,11,12,20$ the six vertex rows have rank at most five,
since summing the second family gives a combination of the first.
At $X=2,Y=1$ the seven rows
$D_0,D_1,D_2,D_0 L,D_1 L,u,uL$ have determinant $-8$ in that edge
order. Thus the last two functionals are independent modulo the
vertex rows over the rational function field. This is a limit of
the calculation, with no assertion of an actual deficient digit
matrix.

## Applying the calculation to the actual digits

Use the homogeneous shift convention from the linked note, $X$ a
forward step and $Y$ no step, each consuming one position. The
arithmetic input is precisely that the raw first-digit string $U$
on the $n$ starts has no nonzero homogeneous annihilator of degree
below $(1/2-\epsilon)n$. Assume failure of stacked rank. The initial
kernel reduction in the linked note gives forms $G,H$ of degrees
$r-1,r-2$, with $H\ne0$, such that
$$
                    (G+L_e H)e_e=0\quad\text{for all }e.
$$
Every mask is deficient by the full-label argument there. Indeed if
any assigned form is identically zero, $G=-L_fH$ and multiplying
$H$ by the fixed product of the other $L_e-L_f$ kills all masks
except possibly $f$, hence kills $U-u_f\mathbf1$. One more
factor $X-Y$ gives the forbidden raw annihilator.

The nonheavy-vertex argument of the linked note gives a fixed nonzero
form $C$ of degree $O_b(1)$ with $CH e_e=0$ for every $e\notin J$.
Indeed the minimal mask annihilator $P_e$ divides $G+L_eH$ by the
gcd lemma. At a nonheavy endpoint the vertex identity gives
$P_e\mid XY(X-Y)\operatorname{lcm}_{f\ne e}P_f$, since the relevant
total incident degree is below $n$. Now
$\gcd(P_e,P_f)\mid (L_e-L_f)H$, so the assertion follows by taking
$C=XY(X-Y)\prod_{e<f}(L_e-L_f)$ for any fixed ordering.

Take $Q=C\prod_{e\in J\setminus S}P_e$, of degree
$B+O_b(1)$ where $B=\sum_{e\in J\setminus S}\rho_e$.
Suppose $r+B+O_b(1)<(1/2-\epsilon)n$.
Set $z_e=QH e_e$, zero outside $S$. The actual vertex identity
$\sum D_e e_e=0$ gives the first equation above, and $L_e z_e=-QG e_e$
gives the second. The edge calculation implies a fixed polynomial
relation on the two functionals. More precisely some homogeneous
$A,B'$ of degrees $j,j-1$, not both zero, satisfy
$$
              \sum_e u(A+B'L_e)z_e=0 .
$$
This follows by expressing that row as a combination of the two
vertex row families over $\mathbb Q(X/Y)$ after setting $Y=1$,
clearing denominators and homogenizing, including the multipliers of
the vertex rows. All degrees cost $O_b(1)$ since there are finitely
many graphs. Thus these are valid shift identities with bounded
additional truncation.

Consequently $Q(AH-B'G)$ annihilates $U$. If its form vanishes
identically, $B'\ne0$ and $H(A+B'L_e)$ kills each mask. At most
one of the linear-in-$L_e$ factors vanishes as a form, so multiplying
$H$ by the fixed nonzero factors again gives a forbidden raw
annihilator after removing a possible constant. This proves the bound.
