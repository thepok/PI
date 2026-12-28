# Near-square pair bases and a uniform aspect ratio for long words

**Label** — `proof sketch`. Use all notation, arithmetic inputs and
window restrictions from [mask bases](20261228-mask-bases.md). For
$k=2$ the packing conclusion holds whenever $T\ge(1+\tau)r$, for
every fixed $\tau>0$ and every fixed base. On proportional windows this
uses only the interval-rank input. The digit-specific step is the
exclusion of a raw annihilator of degree $r+O_b(1)$ on the first $n$
digits, available by taking $\epsilon$ sufficiently small in terms of
$\tau$, since $n+1=T+r$. For all fixed $k\ge2$ the final section gives the uniform sufficient
condition $T\ge3r+k$. The minimum window size still depends on $b,k$.
The result gives no prescribed digit or word.

## An affine family of annihilators

The nonempty-flat inequalities and the case of at least one full
label follow as in the linked proof. Suppose all masks are deficient
and $R=\sum_{uv}\rho_{uv}<3r$. Take their minimal homogeneous
annihilators $P_{uv}$ over the reals of degree $\rho_{uv}$, with
$P_{uv}=1$ for an absent pair. In degree $d=r-1$ choose homogeneous
forms $G,A,B$, not all zero, such that
$$
                   P_{uv}\mid G+uA+vB
$$
for every digit pair $uv$. Indeed the condition for one pair costs
at most $\rho_{uv}$ linear equations, by the dimension of the space
of multiples. The number of unknowns is $3r>R$.

Write $e_{uv}$ for the mask on the $n$ starts. Use $U,V$ for the
first and second digit strings, and $U^2,V^2,UV$ for entrywise
products. As in the linked argument, $X$ shifts one step and $Y$
keeps the start, each reducing the available string length by one.
In particular $XU=YV$ and $XU^2=YV^2$. Multiples of annihilators
act by zero, hence summing the relations over all pairs gives
$$
              G\mathbf1+A U+B V=0 .
$$
Apply $Y(X-Y)$ to obtain a raw annihilator $(X-Y)(YA+XB)$.
By the degree bound this polynomial must vanish identically, so
$A=-XH$, $B=YH$ with $H$ homogeneous of degree $d-1$. If both are
zero then $G$ annihilates every mask, hence $U$, impossible.
This also settles $d=0$. Thus $H\ne0$ and
$$
                 P_{uv}\mid G+(vY-uX)H.                     \tag{1}
$$

Now sum the same relations with weights $u$ and $v$, respectively.
$$
 G U+YH(UV)-XH U^2=0,\qquad
 G V+YH V^2-XH(UV)=0 .
$$
Multiply the first by $X$ and the second by $Y$ and add. The mixed
product cancels. The two shift identities above give
$$
                  X(2G U+(Y-X)H U^2)=0.                    \tag{2}
$$

## The quadratic term reduces to two digits

Call a digit heavy if the ranks of the incident pair masks sum to
at least $n$, counting its loop once. There are at most two heavy
digits, since the total of these sums is at most $2R<6r<3n$ for
large $n$. Choose two distinct digits $a,c$ containing every heavy
digit and call a pair exterior if either endpoint is outside them.

For each exterior pair $e$ choose a nonheavy endpoint. The vertex
identity and minimality argument of the linked proof give
$$
          P_e\mid XY(X-Y)\operatorname{lcm}_{f\ne e}P_f .
$$
On the other hand, with $L_{uv}=vY-uX$, (1) gives
$\gcd(P_e,P_f)\mid (L_e-L_f)H$ whenever $e\ne f$. All these
differences are nonzero. Taking exponents of irreducibles thus gives
$$
   P_e\mid CH\quad(e\text{ exterior}),\qquad
   C=XY(X-Y)\prod_{\{e,f\}:e\ne f}(L_e-L_f),
$$
using any fixed order for the differences. Indeed the gcd of $P_e$
with the lcm of the other $P_f$ is the lcm of those pairwise gcds.
The coefficient cost $\deg C$ depends only on $b$.

The string $U^2-(a+c)U+ac\mathbf1$ is a linear combination of
exterior masks. Thus multiplying (2) by $C$ gives a raw annihilator
$$
                   XC\big(2G+(Y-X)(a+c)H\big),
$$
since $Y-X$ kills constants. Its degree is $r+O_b(1)$. Consequently
$2G=(a+c)(X-Y)H$. For each of the four internal pairs the linear form
$$
                  (a+c)(X-Y)+2(vY-uX)
$$
is nonzero, since $u,v\in\{a,c\}$ and $a\ne c$. By (1) the
product of these four forms times $CH$ annihilates all masks and
therefore the raw string $U$. This nonzero polynomial again has
degree $r+O_b(1)$, a contradiction. The flat inequalities now give
the bases by the independent representatives argument.


## A stronger independence statement

Stack the matrices $[H_{uv}\mid u H_{uv}\mid v H_{uv}]$
vertically, over all ordered digit pairs. The resulting matrix has
full column rank $3r$ in base two. In any fixed base, failure of
full column rank requires **all** masks to be deficient and at least
three heavy digits. In particular failure forces $R\ge3n/2$.

Indeed a kernel vector supplies the forms $G,A,B$ directly. Each
assigned form annihilates its own mask. If a pair $e$ has full
rank then its assigned form is identically zero, so (1) with equality
to zero on the right gives $G=-L_eH$. All other masks are then
annihilated by $H$ times the product of the linear forms $L_f-L_e$
over $f\ne e$. The first digit string minus the first digit of $e$
is a linear combination of these other masks, giving a forbidden raw
annihilator after multiplying by $X-Y$. If all are deficient, each
$P_{uv}$ divides the assigned form by the gcd lemma and minimality,
since $\rho_{uv}+r-1\le n$. The preceding proof from (1) works
whenever at most two digits are heavy, without any further use of
$R<3r$. In binary there are only two digits.

## Shorter matrices for lengths three and four

The same packing holds for $k=3,4$ whenever
$$
          T\ge (\alpha_k-1+\tau)r,\qquad
          \alpha_3=8/3,\quad\alpha_4=3 .
$$
The proportional-window version uses just the interval-rank input.
The only digit-specific step below is the exclusion of raw annihilators
of degree at most $(1/2-\epsilon)n$ for sufficiently small fixed
$\epsilon>0$. This gives no prescribed digit or word.

## A maximal violating affine flat

For a flat $F$ of dimension $a$ let $R$ be the sum of ranks outside it.
Allow $F=\varnothing$, $a=-1$. If packing fails, choose a flat of
maximum dimension violating $R\ge(k-a)r$, using the independent
representatives proof in the linked note. For every collection of
exterior labels in a flat together with $F$ of dimension at most $a+j$,
their total rank is strictly less than $jr$ (when $j>0$). Indeed
enlarge $F$ to include them and subtract the lower bound for the
remaining complement. This works also when the enlargement fills the
ambient space. In particular every exterior label is deficient.

Write $P_w$ for the minimal homogeneous annihilator of each exterior
mask, $Q$ for their lcm. Then necessarily
$$
                         \deg Q>n-k.                         \tag{1}
$$
Otherwise use the proof of (2) in the linked note, replacing the bound
$R+2k-1$ on pairwise lcm degrees by $\deg Q+2k-1$.
It produces a raw annihilator of degree at most
$R/(k-a)+O_{b,k}(1)<r+O_{b,k}(1)$, impossible. In particular
$k-a\ge\alpha_k$ by $R\ge\deg Q$ and $n+1\ge(\alpha_k+\tau)r$,
for sufficiently large $n$. All constant margins below likewise follow
uniformly from the fixed proportional slack, even when $r$ is bounded.

View labels as directed edges with vertices the words of length $k-1$.
At any vertex the total incident exterior weight is below $4r$, because
incident words are on two affine lines and adjoining these lines raises
dimension by at most four. Here weight means rank with a loop counted
once. Call the vertex heavy if this weight is at least $n$. Mark all
heavy vertices and all endpoints of ignored edges (labels on $F$).
Call an exterior edge internal if both endpoints are marked. The other
exterior edges meet an unmarked vertex at which all incident labels are
among these other edges. Thus their lcm $Q_0$ has
$$
                  2\deg Q_0\le W+3,                         \tag{2}
$$
where $W$ is their total weight. Indeed at the unmarked vertex the
divisibility argument of the linked note bounds the largest exponent
of each irreducible in this family by the second largest plus its
exponent in $XY(X-Y)$. Consequently
$$
                  \deg Q\le R-W/2+3/2.                      \tag{3}
$$

## Empty and point flats

Here $a\le0$ by (1), since $k-a>\alpha_k$ is necessary.
For the empty flat there are at most two heavy vertices.
Indeed among three vertices there are at most four directed nonloop
edges. Every vertex has at most one bidirectional neighbor, since it
then alternates two symbols and its neighbor is the opposite phase.
Thus three heavy vertices would give $3n\le R+4r<(k+5)r$, impossible.
Among at most two marked vertices there are at most two internal edges,
and their incidence columns over $\mathbb R(X,Y)$ are independent.
Two loops at distinct constant vertices cannot be joined for $k\ge3$.
A loop and a nonloop have independent columns, as do opposite edges
by the determinant $X^2-Y^2$.

Combine the marked vertex identities by minors to isolate each internal
edge $f$, using forms of degree at most two in the resulting identity.
Its nonzero coefficient times $Q_0$ annihilates its mask. The lcm
of this form with $P_f$ has degree at most
$$
       2+(W+3)/2+\rho_f\le (R+r)/2+7/2<n.
$$
The gcd lemma and minimality give $P_f$ dividing the form. It follows
that $\deg Q\le\deg Q_0+4<n-k$, a contradiction.

For a point flat at $k=4$ there is at most one heavy vertex,
since two have combined incident weight at most $R+2r<6r$.
If there is no ignored word this leaves at most one internal loop.
Otherwise the three or fewer marked vertices lie in a proper
affine flat $U$ of dimension at most two in $\mathbb R^3$. The
four-vectors whose prefix and suffix both lie in $U$ form an affine
flat of dimension at most $\dim U$. Otherwise every right extension
of every member of $U$ has suffix in $U$, and iterating three times
would fill $\mathbb R^3$. This flat contains both the ignored word
and all internal edges. By maximality the internal exterior weight
is below $2r$. In both cases $2\deg Q\le R+2r+3<2(n-k)$ for large
$n$, again a contradiction.

Finally for a point flat at $k=3$, $R<3r$. Apply (2) of the linked
note outside the line joining the ignored point to any exterior
word to obtain $\max\rho_w\le R-(1-2\epsilon)n+O_b(1)$ over
exterior words. There is at most one heavy vertex since two would
require $2n\le R+2r<5r$. Including the ignored endpoints gives at
most three marked vertices, carrying at most four nonloops and three
loops. If there is an ignored word this leaves at most six internal
edges. If absent there is at most one. Therefore
$$
     2\deg Q\le R+6\max\rho_w+3
       \le 7R-6(1-2\epsilon)n+O_b(1)<2n-O_b(1)
$$
with a growing margin, since $21/(8/3)<8$. This finishes the proof.



## A sufficient aspect ratio independent of word length

For every fixed $k\ge2$ the packing holds as soon as $T\ge3r+k$.
Indeed $n-k\ge4r-1$ and the raw degree bound excludes every
nonzero annihilator of degree $r+O_{b,k}(1)$ for large $n$.

Choose a maximal violating flat $F$ as above. Write $a=\dim F$,
$l=k-a$ and $R<lr$ for the exterior rank sum. Every family of
exterior labels spanning at most $j$ extra affine dimensions together
with $F$ has weight below $jr$ when $j>0$, by maximality. Thus every
exterior mask has a homogeneous annihilator $P_w$ of degree
$\rho_w<r$.

## Localizing the incidence identities

Put vertices at all words of length $k-1$, with an undirected edge for
each ignored label (one on $F$) between its prefix and suffix. Include
isolated vertices. For a connected component $C$ let $U_C$ be the
linear span of the augmented ignored labels $(1,w)$ in it, of
dimension $d_C$, possibly zero. The augmented vertices in $C$ span
dimension at most $d_C+1$. Indeed the differences between adjacent
vertices are images of the incident ignored labels by the fixed linear
map subtracting prefix from suffix. Connect every vertex to a fixed
one by a path.

All augmented labels with prefix in $C$ span dimension at most
$d_C+2$, since the last coordinate is free. This span contains $U_C$.
The same is true with suffix in $C$. Thus adjoining *all* incident
labels to $F$ increases dimension by at most four, even for an
isolated vertex. The total weight of incident exterior labels is
therefore below $4r$.

Factor each $P_w$ into homogeneous irreducibles over the reals.
The length-$n$ mask decomposes as $e_w=\sum_p e_{w,p}$ where
$p^{v_p(P_w)}$ annihilates $e_{w,p}$. Use zero for a missing factor.
Indeed on length-$N$ strings the kernel of an annihilator of degree
$d\le N$ has dimension $d$, by independence of its $N-d$ translates.
The kernels for coprime factors of total degree at most $N$ sum
directly by the gcd lemma and induction, and the dimensions add.

Write
$$
 D_{vw}=Y\mathbf1_{\operatorname{suffix}(w)=v}
        -X\mathbf1_{\operatorname{prefix}(w)=v}.
$$
For each vertex $v$, $\sum_wD_{vw}e_w=0$. Consider any homogeneous
degree-$k$ combination of these identities with coefficients
$C_w=\sum_v f_vD_{vw}$ zero on every ignored label. Then for
each $p$ separately
$$
             \sum_{w\notin F}C_w e_{w,p}=0.                  \tag{3}
$$
Indeed first sum only over $v$ in a single component. The ignored
coefficients still vanish since both endpoints are in the same
component. Among the incident exterior labels the total degree
of all annihilators is at most $4r-1\le n-k$. On the length-$n-k$
output the groups for distinct $p$ are therefore in direct sum,
each killed by the largest corresponding power. This proves (3)
after summing components. No degree bound on the global lcm is used.

## Eliminating factors of low multiplicity

Fix an affine equation $a_0+\sum_{j=1}^k a_j w_j=A(w)$ vanishing
on $F$ with nonzero linear part. Denote the latter's homogeneous
form by $A^*=\sum_j a_j X^{j-1}Y^{k-j}$. For each subset $S$ of
at most $l-1$ exterior labels choose a similar equation $B(w)$
vanishing on $F\cup S$. Consider the degree-$k$ coefficients
$$
        C_w=(X-Y)\big(B^* A(w)-A^* B(w)\big).
$$
They vanish on ignored labels and are a polynomial combination of
vertex incidence rows. Indeed $Y-X$ is their sum, and
$Yw_{j+1}-Xw_j$ is their sum weighted by the $j$th vertex digit.
Writing $m_j=X^{j-1}Y^{k-j}$, every difference
$m_h w_j-m_j w_h$ telescopes in the latter generators. For
$h>j$ factor out $X^{j-1}Y^{k-h}$ and telescope
$X^{h-j}w_j-Y^{h-j}w_h$. These differences and the constant part
give the displayed coefficients.

For each $p$ let $t_p$ be its $l$th-largest exponent among the
$P_w$, padding with zeros. Use (3) with $S$ the labels of exponent
strictly larger than $t_p$, and multiply by $p^{t_p}$. This kills
all other primary components at $p$, while $B(w)=0$ on $S$. Thus
$$
      (X-Y)B^*p^{t_p}\text{ annihilates }
                 \sum_{w\notin F} A(w)e_{w,p}.
$$
Multiplying the fixed forms $B^*$ for all choices of $S$ and using
$\prod_p p^{t_p}$ gives an annihilator of the whole affine
observation $\sum_w A(w)e_w$, of degree at most
$R/l+O_{b,k}(1)$ because each $t_p$ costs at least $lt_p$
in the total exponent count. Applying $A^*$ and a factor $X-Y$
to remove the constant therefore yields a nonzero raw annihilator
of degree below $r+O_{b,k}(1)$. This contradicts the digit estimate
and proves the packing.
