# Varying cofactors and bases of adjacent pairs

**Label** — `proof sketch`, using [Anderson, v1, Lemma 3 and the
determinant proof of Theorem 4, pp. 5–8](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits.pdf#page=5).
We change the denominator accounting in that proof. The estimate below depends on Lemma 3 and on the determinant
estimates with the modifications detailed here. Anderson's stated
Theorem 4 takes one common multiplier. [Darling, v1, Theorem C and
Proposition 3](https://hexagonmath.org/pdf/2612.03143v1#page=2) allow
different cofactors with a scale count of order $h^4\log^3(2h)$.
The argument below gives $O(h^2\log^2(2h))$. No local Lean proof or
priority claim is intended.

## A rank budget for occurrence streams

Fix the base $b\ge2$, word length $k\ge1$ and $\tau>0$. Index the
fractional digits of $\pi$ from zero. For any large integer $h$,
apart from $O_{b,k,\tau}(h^2\log^2 h)$ dyadic bands $[2^j,2^{j+1})$,
$j\ge0$, take **any start** $i$ in the band and any positive integers
$T,r$ with
$$
          i/h\le n=T+r-1\le i,\qquad T\ge(k+\tau)r .
$$
For each length-$k$ word $w$, let $\rho_w$ be the real rank of
$$
 H_w=\big(\mathbf1_{\text{word at } i+u+v\text{ is }w}\big)
              _{0\le u<T,\ 0\le v<r}.
$$
One can choose $r$ affine bases of $\mathbb R^k$ from actual words,
using each $w$ in **at most $\rho_w$ bases**. For $k=2$ these are
$r$ noncollinear triples of pair labels. Thus total rank is at least
$3r$ even if no individual pair mask has full column rank. A walk
using just three labels would require full rank for each one.
An occurrence count does not replace rank in this conclusion.

For $k\ge2$ the same conclusion holds under the weaker condition
$T\ge(\max(k-1,5/4)+\tau)r$. In particular adjacent pairs require
only $T\ge 5r/4+5$ in **every** fixed base. Already at
$T\ge(1+\tau)r$ either the pair packing holds or some two digits
$a\ne c$ exhibit **all four** labels $aa,ac,ca,cc$, each with
rank at least $3(T-r)-15$ and strictly below $r$.

For any prescribed exceptional fraction on the first $J$ bands one can take
$h\asymp\sqrt J/\log J$ with sufficiently small constant.
The same result on proportional windows $i\le Cn$, for all large
$n$, follows independently from [interval rank](20261227-interval-rank.md).
The varying-cofactor argument supplies the shorter windows.

## Exceptional scales with independent cofactors

Let $x$ be nonzero real with $\exp(\gamma x)\in\mathbb Q(\mathrm i)$
for some nonzero $\gamma\in\mathbb Z[\mathrm i]$. Take any integer $b\ge2$,
$0\le\delta\le1$ and large $h$. Call a written denominator exceptional
if for integers $e\ge0,c\ge1,p$,
$$
 q=c b^e\ge2,\qquad c\le q^\delta,\qquad
 |x-p/q|\le q^{-\nu},\qquad \nu=1+\delta+1/h .
$$
Uniformly in $b,\delta$, only $O(h^2\log^2 h)$ dyadic $P\ge1$
have an exceptional denominator with $P\le\log_b q\le 4P$.
Cofactors need neither be equal nor prime to $b$.

Here are the changes to Anderson's argument, keeping its notation
locally. Set $d=h$ in the parameters, including
$\epsilon=1/(100h)$ and $m=\lceil100\epsilon^{-2}\log(1/\epsilon)\rceil$.
Take $m$ exceptional denominators with
$\log q_1\ge U_d$ and $\log q_{j+1}\ge R_d\log q_j$.
Use $w_j=\lceil\log q_j\rceil$ for $1\le j\le m$.
The same separation and minimum weight requirements for Lemma 3
hold, since $U_d$ dominates $R\max(w_0,v_0)$ and $R_d=10R$.
All the numerators are nonzero for large $h$ since $x\ne0$.
The centres, jet rank, counts (7), truncations and analytic bound
(9) work unchanged with this $\nu$. Indeed
$|p_j/q_j-x|\le\exp(\nu-\nu w_j)$ and $\nu\le3$.

Write $q_j=c_j b^{e_j}$, and $e(u)=\sum e_j u_j$ for a multi-index.
In the lower bound scale columns by $q^\alpha$ and divide rows by
$q^\beta$, with the same lcm and Gaussian denominator factors as in
the paper. Each nonzero term after row decomposition carries the
integer factor $b^{\sum(e(r)-e(\beta))}$. The labels still satisfy
$r\ge\beta$ entrywise, hence
$$
 (e(r)-e(\beta))\log b
 \ge (1-\delta)\sum_j(r_j-\beta_j)\log q_j
 \ge (1-\delta)\big(w\cdot(r-\beta)-H/w_*\big).
$$
Here $H$ is the auxiliary degree and $w_*=\min_{j\ge1} w_j$.
The first inequality uses $c_j\le q_j^\delta$ separately. By (7)
the sum of $w\cdot r$ is at least $M H A_0(1-\eta)$ in every
surviving term, with $M$ the row count. The sum of $w\cdot\beta$
is independent of the term. Thus a common power of $b$ divides
the entire scaled minor. Undoing the scalings adds at least
$\sum_{\rm rows} w\cdot\beta-MH/w_*$ in the row logarithms from
$q^\beta$, and costs at most $MH$ from $q^\alpha$.

Set $A'=A_0(1-\eta)$, $\nu_0=1+1/h$ and keep the **same**
normalized row sum $Z_H=\sum_{\rm rows} w\cdot\beta/(MH)\le\theta$
on both sides. For fixed tuple and large admissible $H$, the
replacement for (8) is
$$
 \frac{\log|\Delta|}{MH}\ge
 (1-\delta)A'+\delta Z_H-1-o_{h\to\infty}(\epsilon^2).
$$
The rounding loss is at most $2/w_*$. The remaining errors are
controlled by (6) and the cutoff. In the first case of the analytic
bound (9), sum $-\nu w\cdot(r-\beta)$ before estimating the row
weights. In its other case the bound from repeated small indices
is unchanged. Hence
$$
 \frac{\log|\Delta|}{MH}\le
 \max\{-2,-(\nu_0+\delta)(A'-Z_H)\}
 +o_{h\to\infty}(\epsilon^2)+o_{H\to\infty}(1).
$$
In the second term of this maximum, subtracting cancels $\delta$
exactly. Before errors the gap is at least
$$
 A'-1+\nu_0(A'-\theta)=92\epsilon^2+O(\epsilon^3)
$$
by (5). Against $-2$ the gap is at least one. Choose $h$ large
first, then let $H$ grow at the fixed tuple. This excludes the tuple.

Greedy selection covers the exceptional $\log q\ge U_d$ by fewer
than $m$ intervals $[a,R_d a)$. Each meets the indicated height
ranges for $O(1+\log R_d)$ dyadic $P$. The initial range costs
$O(1+\log U_d)$ bands since $\log b\ge\log2$. This gives the claim.

At $\delta=1$ the same argument gives
$O(h^3\log^2 h)$ distinct reduced rationals of denominator $q\ge2$
within $q^{-2-1/h}$ of $x$. Indeed for $q\ge2^{2h}$ two such values
in denominator order satisfy $q'\ge q^{1+1/h}/2\ge q^{1+1/(2h)}$
by ordinary fraction separation. This costs $O(h)$ values per
dyadic band of $\log_2 q$. Below $2^{2h}$ each dyadic denominator
interval $[Q,2Q)$ contributes $O(1)$ by spacing $1/(4Q^2)$.
For $x=\pi$ the resulting order is smaller than the $O(h^5\log^3(2h))$ in [Darling, §5](https://hexagonmath.org/pdf/2612.03143v1#page=6). There is no bound here for the final denominator.

## A short digit window

Fix $0<\epsilon<1/10$ separately from the interpolation parameters.
Use $x=\pi,\gamma=2\mathrm i$ in the preceding result. Outside $O_\epsilon(h^2\log^2 h)$
dyadic bands, every start $i$ in the band and every $i/h\le n\le i$
satisfy
$$
  \|c b^i\pi\|> b^{-n/2-\epsilon n/4}
              \qquad(1\le c\le b^{n/2},\ c\in\mathbb Z).       \tag{1}
$$
In fact cover $[1/h,1]$ by intervals $[u,(1+\epsilon/10)u]$
starting at $u=1/h$ in geometric progression. Set
$v=(1+\epsilon/10)u/2$, $\delta=v/(1+v)$ and
$h'=\lceil A_\epsilon/u\rceil$, with $A_\epsilon$ sufficiently large.
If $n/i$ lies in this interval then $q=c b^i$ satisfies
$c\le q^\delta$ and
$$
 (\delta+1/h')\log_b q\le vi+2i/h'\le n/2+\epsilon n/4 .
$$
For $P\le i<2P$ one has $P\le\log_b q\le4P$.
A failure therefore marks the band at parameters $\delta,h'$.
Sum the geometric costs over $u$. Discard the first
$O_\epsilon(1+\log h)$ bands if needed to ensure $n$ sufficiently large.

Independently, [Darling, Theorem C and Proposition 3](https://hexagonmath.org/pdf/2612.03143v1#page=6)
give (1) with $O_\epsilon(h^4\log^3(2h))$ exceptional bands.
Round each $h'$ up to a power of two and use
$\log_b q\le i+n/2\le3i/2<3P$. The same geometric summation applies.
All rank conclusions below then have this alternative loss.

The $n$ raw digits from $i$ admit no nonzero linear recurrence
of degree at most $(1/2-\epsilon)n$ holding wherever it fits.
Indeed let $a=\lfloor(1/2-\epsilon/2)n\rfloor$. If there were
such a recurrence, the $n-a+1$ by $a$ digit Hankel matrix would
have rank at most $(1/2-\epsilon)n$ by translating the relation.
With $M=\lceil(2ba)^{10/\epsilon}\rceil$, pigeonhole
$\{0,\ldots,M\}^a$ by its images on independent rows. The number
of images is at most $(baM+1)^{(1/2-\epsilon)n}<(M+1)^a$.
As in the [integer relation argument](20261227-common-multiplier.md#affine-span-and-word-counts),
divide the resulting nonzero annihilator by all factors $X-b$,
retaining these row equalities and coefficient bound $M$.
This gives an integer $c$ with
$$
       1\le c\le aM b^a,\qquad \|c b^i\pi\|\le aM b^{-(n-a+1)},
$$
contradicting (1) for large $n$. On proportional windows the same
nonexistence follows at once from the ordinary interval theorem.

## Propagating the rank through the masks

For a string $z$ of length $N$, call a binary homogeneous form
$P=\sum_{j=0}^d p_j X^j Y^{d-j}$ an annihilator if
$\sum_j p_j z_{u+j}=0$ at $0\le u<N-d$. This allows zero end
coefficients. The annihilators in degree $d$ form a vector space
$\mathcal A_d(z)$ preserved by multiplication into higher degrees.
Use the following two facts.

* A mask of rank $\rho_w<r$ has a nonzero annihilator $P_w$ of
  degree $\rho_w$ on its $n$ places, and none of smaller degree. Indeed
  $f(d)=d+1-\dim\mathcal A_d$ is the rank of the corresponding
  $(n-d)$ by $(d+1)$ matrix. Thus $f(d)=f(n-1-d)$ by transposition.
  From the first nonzero space onward $f$ is nonincreasing, since
  multiplying a nonzero space by $X$ and $Y$ increases its joint
  dimension by at least one, as seen by distinct leading monomials.
  Now $f(r-1)=\rho_w<r$ and $n-1-\rho_w\ge r-1$, giving
  $f(\rho_w)\le\rho_w$. A smaller degree $d$ would give
  $\rho_w=f(r-1)\le f(d)\le d$, impossible.
* If two annihilators of a length-$N$ string have lcm of degree at
  most $N$, their gcd annihilates it. The degree-$(N-1)$ multiples
  of either annihilator pair to zero with $z$. The sum of these
  two spaces is the space of multiples of the gcd, by dimension
  counting since the intersection consists of multiples of the lcm.
  Apply the coefficient pairing again.

Let $\mathcal F\subset\mathbb R^k$ be an affine flat of dimension
$a<k$ containing all labels with full rank, allowing the empty flat
of dimension $-1$. Put $l=k-a$ and $R=\sum_{w\notin\mathcal F}\rho_w$.
We claim
$$
    R\ \ge\ \min\big(n-k,\ l((1/2-\epsilon)n-O_{b,k}(1))\big).    \tag{2}
$$
Suppose $R<n-k$. Ignore all labels on $\mathcal F$ and any further
set $S$ of up to $l-1$ exterior labels. The ignored labels lie
on some affine hyperplane. For each possible subset of ignored
labels fix one such equation, with nonzero linear part represented
by a form $A_S$ of degree $k-1$ in the digit shifts.
On the $n$ starts its left side, including the constant term,
is a linear combination of the remaining masks. Thus
$$
       B_S=(X-Y) A_S
           \operatorname{lcm}_{w\notin\mathcal F,\ w\notin S}P_w
$$
annihilates the $n+k-1$ raw digits. The factor $X-Y$ kills the
constant. The lcm of any two $B_S$ has degree at most $R+2k-1$
and hence at most $n+k-1$. Taking gcds successively therefore gives
a raw annihilator $B=\gcd_S B_S$.

For each irreducible factor, its minimum exponent over the displayed
mask lcms is the $l$-th largest among the exterior $P_w$, padding
with zeros. This follows by ignoring the $l-1$ largest. Counting
with degrees gives $\deg B\le R/l+O_{b,k}(1)$, since the finite
menu of possible hyperplane forms and the constant factor cost
bounded total degree. Restricting to the first $n$ digits now
proves (2). In particular when $k=2$ and $s\le2$ labels have full
column rank, taking their affine hull shows that all other ranks
sum to at least $\min(1,(3-s)/2)n-O(\epsilon n+1)$.

## Packing the bases

Choose $\epsilon$ small enough in terms of $\tau,k$. Then (2)
implies $R\ge(k-a)r$ because $n+1\ge(k+1+\tau)r$.
This inequality holds for **every** flat. If $f$ full labels are
outside the flat, enlarge it by those labels, increasing dimension
by at most $f$, and add their $fr$ to the lower bound. If the
enlargement fills the space then $f\ge k-a$ already.

For the stronger threshold at $k\ge2$, the preceding argument
still works for every nonempty flat since $n+1\ge(k+\tau)r$.
For the empty flat with a full label, enlarge to that point and
add $r$. Suppose all labels are deficient. We show for every fixed
$\eta>0$, with $\epsilon$ sufficiently small in terms of $\eta$,
$$
                     R=\sum_w\rho_w\ge(4/3-\eta)n .
$$
This suffices since
$\max(k-1,5/4)+1\ge3(k+1)/4$ for $k\ge2$.

Suppose otherwise. By (2) outside each point,
$\rho_w\le R-(1-2\epsilon)n+O_{b,k}(1)$ for every label.
Regard words as directed edges from prefix to suffix of length
$k-1$. Call a vertex heavy if the ranks incident to it, counting
a loop only once, sum to at least $n$. There is at most one heavy
vertex. Otherwise two such sums total at least $2n$, but at most
$R+2\max_w\rho_w<2n$ since at most one edge in each direction
joins two given vertices.

At any other vertex $v$ the pair of incoming and outgoing counts
gives the identity on the first $n-1$ starts
$$
     \sum_{w\text{ incident to }v} L_{vw} e_w=0,\qquad
 L_{vw}=Y\mathbf1_{\rm suffix=v}-X\mathbf1_{\rm prefix=v},
$$
where $e_w$ is the mask string, $Y$ denotes no shift and $X$ one
forward shift. For each incident $w$, multiply by the lcm of
the other incident annihilators. Thus $L_{vw}$ times that lcm
annihilates $e_w$. Its lcm with $P_w$ has degree at most $n$,
by the incident rank bound. Their gcd also annihilates $e_w$,
so minimality of $\deg P_w=\rho_w$ implies
$$
  P_w\mid L_{vw}\operatorname{lcm}_{u\ne w\text{ incident to }v}P_u .
$$

Write $Q=\operatorname{lcm}_w P_w$. Every edge meets a nonheavy
vertex except possibly the single loop at the heavy vertex. Denote
its annihilator by $P_*$ or take $P_*=1$ if absent. For each
irreducible factor, its largest exponent among the $P_w$ is at
most the second largest plus its exponent in $XY(X-Y)P_*$.
Indeed apply the divisibility at an edge attaining the maximum
unless that edge is the exceptional loop. Counting degrees gives
$2\deg Q\le R+\deg P_*+3$, so $\deg Q\le(5/6+2\epsilon)n$
for large $n$. Return to the empty-flat proof of (2). The bound
on pairwise lcm degrees is now $\deg Q+2k-1$ in place of
$R+2k-1$. It is below $n+k-1$, giving a raw annihilator of
degree at most $R/(k+1)+O_{b,k}(1)$, strictly below
$(1/2-\epsilon)n$. This contradiction proves the claim.

### If the pair rank inequalities fail near a square

Take $k=2$ and $T\ge(1+\tau)r$. Every nonempty-flat inequality
continues to hold by (2). If any label has full rank the empty-flat
inequality follows too. Suppose all are deficient and $R<3r$.
Necessarily $\deg Q>n-2$, since otherwise the same empty-flat gcd
argument gives a raw annihilator of degree at most $R/3+O_b(1)$,
impossible for $\epsilon$ sufficiently small in terms of $\tau$.

There are exactly two heavy vertices $a,c$. Indeed the sum of
incident ranks over vertices is at most $2R<6r<3n$, and with
fewer than two heavy vertices the preceding divisibility argument
would give $2\deg Q\le R+r+3<4r+3$, insufficient. Call
$aa,ac,ca,cc$ internal and write $F$ for the sum of all exterior
ranks. Every exterior edge meets a nonheavy vertex, where **all**
incident edges are exterior. Thus the exterior lcm has degree at
most $(F+3)/2$ by the same divisibility.

Fix one internal edge $e$. Combine the two heavy vertex identities
to eliminate $e$, multiplying each by the coefficient of $e$
in the other and subtracting. The resulting coefficients $C_f$
at the other three internal edges are nonzero forms of degree two.
Indeed the four column vectors
$(Y-X,0),(-X,Y),(Y,-X),(0,Y-X)$ are pairwise independent over
the rational function field. If
$$
                 R-\rho_e-F/2+4\le n ,
$$
then for each internal $f\ne e$ the form
$C_f\operatorname{lcm}_{u\ne e,f}P_u$ annihilates $e_f$ and
its lcm with $P_f$ has degree at most $n$, using the exterior
bound. Hence $P_f$ divides that form. Counting largest and
second-largest exponents once more with possible exceptional
factor $P_e XY(X-Y)\prod_f C_f$ (product over the three other
internal edges) yields $2\deg Q\le R+\rho_e+9<4r+9$, impossible.

Thus each internal $\rho_e$ is at most $R-n-F/2+4$. Subtract
the other three bounds from the internal sum $R-F$ to obtain
$$
  \rho_e\ge 3n-2R+F/2-12\ \ge\ 3(T-r)+F/2-15 .
$$
Also $R-F\le4(R-n-F/2+4)$ implies $4n+F\le3R+16\le9r+13$.
Hence $4T\le5r+17$ in the failure case.
Using $\tau=1/4$ here gives the stated additive margin.
No individual label is specified in advance.

### From the flat inequalities to actual bases

Take $\rho_w$ copies of the vector $\widehat w=(1,w)$, in total
$m\ge D=(k+1)r$ copies. Assign to each copy the subspace
$$
 \operatorname{span}\{\widehat w\otimes e_j:1\le j\le r\}
                  \ \oplus\ \mathbb R^{m-D}
$$
in a common space of dimension $m$. Every nonempty group of copies
with affine hull of dimension $a$ has size at most
$m-(k-a)r=(a+1)r+m-D$, the dimension of its sum of subspaces.
Thus there are independent representatives. For completeness, if
a proper nonempty group attains equality, solve that group first
and apply induction in the quotient by its sum for the rest.
If all proper inequalities are strict, choose any nonzero vector
in one subspace and quotient by its line. The one-space case is
immediate. Expanding the nonzero determinant of representatives
allows each to be taken among the displayed generators and the
standard basis of the extra summand. In each slot $j$ this yields
an affine basis, as claimed.

The labels can vary, and the proof does not force a fourth
recurrent pair. The three-pair sparse examples show why the rank
budget alone would not select one. The stronger varying-cofactor
cover is a separate arithmetic conclusion. No assertion about
that cover for those examples is needed here.
