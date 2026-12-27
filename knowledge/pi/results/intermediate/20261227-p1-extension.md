# Sparse digit constraints in finite-type shifts

Status — `proof sketch`. This extends the local mean-square argument of
[Sparse decimal prescriptions and one forbidden word](20261227-p1-all-lengths.md),
referred to below as the base note. The examples concern separators.
They give no target-signed information about the digits of $\pi$.

## 1. A sufficient condition for P1′

Take a nonempty finite set $W$ of nonempty forbidden words over the digits of base $b\ge2$.
Let $\lambda=b^d$ be the exponential growth rate of legal words, so
$d=\dim_H\pi_b(\Sigma_W)$. Write $e(x)=\exp(2\pi i x)$.
For a length-$n$ mask $f$ define
$$
\mathcal N_n(f)=\sup_{0\le x\le1} b^{-n}
\sum_{k=0}^{b^n-1}\left|\sum_{a=0}^{b^n-1}f(a)e((k+x)a/b^n)\right|.
$$
Let $f_n$ indicate strings avoiding $W$ internally, with leading zeros
allowed. Suppose that for some $0<z<1$
$$
\mathcal N_n(f_n)\ll z^{-n}, \qquad \lambda^3 z>b^{5/2}. \tag{A}
$$
Then the P1′ conclusion holds for this shift. Namely, prescribe digits
on a density-zero set $F$, and suppose the projection $K$ of the allowed
infinite strings has dimension $d$. For each $0<s<d$ there is a positive
$\kappa$ with $\dim_H(K\cap\mathrm{BA}(\kappa))\ge s$, where
$\mathrm{BA}(\kappa)$ requires $|x-p/q|\ge\kappa/q^2$ for all integers
$p$ and positive integers $q$. For an irreducible graph one only needs
compatibility, and $\kappa$ is uniform over compatible assignments to
the fixed positions. Examples in §§4–6 include **any three forbidden
decimal words of lengths at least two**, any eight of lengths at least
three, five nonoverlapping pairs and up to $c_b b^{m/2}$ forbidden
words of lengths at least $m$ in every base for all large $m$.

### Reduction to one component

Use the graph of legal blocks of length $h=\max_{w\in W}|w|-1$, with
the empty block for $h=0$. Each edge appends one digit. A path from
a fixed state is determined by its labels. Every infinite path eventually
stays in one strongly connected component. Its dimension there is bounded
by the logarithm to base $b$ of the component's spectral radius, by the
cylinder cover. Equality for the unrestricted component follows from
the Perron transition measure, whose length-$n$ cylinders have mass
$O(\lambda_{\rm comp}^{-n})$. Any interval of length $b^{-n}$ meets
at most three level-$n$ digit cells. These observations and countable
stability over finite prefixes give the stated formula for $d$.

For entropy-neutral prescriptions there must therefore be an admissible
infinite path eventually staying in a component of spectral radius
$\lambda$. Fix its prefix through entry, of length $p\ge h$, and impose
the remaining prescriptions on paths starting at that state and staying
in the component. Returning to the original prefix sends $x$ to
$(a+x)/b^p$, which costs at most a factor $b^p$ in the BA constant.
For an irreducible graph one can take $p=h$ and all bounds are uniform
over the finite set of initial states.

In particular all three decimal families above have primitive graphs.
More generally suppose $|W|\le b-2$ and let $G$ be the digits never
appearing last in $W$. Choose $j$ never appearing first. If $j\in G$,
a run of $j$ longer than every forbidden word joins any two legal
blocks. Otherwise at most $|W|-(b-|G|-1)\le|G|-1$ forbidden words
end in $j$. Choose $i\in G$ that starts none of these. A long run
of $i$ followed by a long run of $j$ is then a legal bridge of any
sufficiently large total length. The only possible internal crossing
would start in $i$ and end in $j$.

### Digital estimates

Between given states in the component the number of unprescribed
length-$n$ paths, whenever positive, is $\asymp\lambda^n$. For a
periodic component this follows by taking the period power on each
cyclic class and fixing the residue of $n$. Short lengths are harmless.
Fixing a witness path at the boundaries of $r$ prescribed digits now
gives at least $C^{-(r+1)}\lambda^n$ paths whenever any exist.

The mask of an unprescribed run between two states has norm
$O(z^{-n})$. Indeed a path starting and ending in this component
cannot leave and reenter. For $n\ge2h$ one can partition by the first
and last $h$ digits to implement the endpoint tests. Multiplying $f_n$
by a fixed prefix-and-suffix mask costs only a polynomial in $n$ by
Fourier convolution and the unrestricted Dirichlet bound in §4.
Absorb this by decreasing $z$ slightly in (A). The mask norm is
submultiplicative under concatenation, by summing first over the high
digits of the frequency. Splitting at the prescribed digits and summing
over boundary states therefore costs at most $C^{r+1}z^{-n}$.

As in §2 of the base note, use the uniform law on admissible paths
through horizon $H$. Given the terminal state of a segment and its
starting prefix, all its allowed paths have equal weight, even with
future constraints. Thus the conditional length-$n$ probability masks
after $j$ digits, summed over terminal states, have unnormalized
shifted Fourier sum at most
$$
C^{r+1}\left(\frac b{\lambda z}\right)^n
\ll_\epsilon b^{\alpha n+\epsilon(j+n)},\qquad
\alpha=\log_b\frac b{\lambda z}<2d-\tfrac32 .
$$
Here $r\le |F\cap[1,j+n]|=o(j+n)$ in tail coordinates. The prefix
density $g_j$, obtained by placing a uniform real tail after the first
$j$ digits, has $\|g_j\|_\infty\ll_\epsilon b^{(1-d+\epsilon)j}$.
There are finitely many conditional profiles at each depth, one per
incoming state.

## 2. A fourth moment extends the frequency range

Use the continued-fraction block measure $\mu$ of §3 of the base
note. Recall its construction. Take a large even $r$, then a finite
alphabet $[1,A]$ such that its length-$r$ cylinders have total length
above $1/2$. Weight these blocks independently in proportion to length.
The normalized map of a complete parent is
$F_\rho(x)=(1+\rho)x/(1+\rho x)$, with $\rho=0$ for the empty parent
and $1/(A+1)\le\rho\le1$ otherwise, by the denominator recurrence.
Since $1/2\le F_\rho'\le2$, a $t$-block cylinder of length $l$ has
mass at most $8^t l\le l^\delta$ with $\delta=1-3/r$, using
$l\le2^{-rt}$. Stopping at the first whole block below a given length
gives disjoint interiors and comparable lengths. Hence
$\mu(I)\ll |I|^\delta$, also uniformly in normalized complete parents.
The support lies in $\mathrm{BA}(1/(A+2))$ by continued fractions.

Put $R=b^M$, $Q=\sqrt R$. Stop the fresh process after a parent at
length $R^{-1}$ and call the maps $\gamma$, of weights $p_\gamma$.
For one **common** frequency $|\xi|\asymp kR$ and any fixed $\eta<1/4$,
we claim
$$
\sum_\gamma p_\gamma\left|\int e(\xi F_\rho(\gamma(y)))\,d\mu(y)\right|^2
\ll_\epsilon R^{1-\delta+\epsilon} k^{-\delta}
\quad(1\le k\le R^\eta). \tag{B}
$$

Write $\gamma(y)=(ay+b')/(cy+q)$, $u=a/c$, $v=q/c$. Then
$c\asymp Q$, $0\le u\le1$, $1\le v\le A+1$, $aq\equiv1\bmod c$
and $p_\gamma\ll Q^{-2\delta}$. Stopping words have disjoint interval
interiors and $a,c,q$ determine $b'$. Subtract the constant phase at
$u$ and use the exact identity
$$
R(F_\rho(\gamma(y))-F_\rho(u))=-\frac{L}{y+w},\qquad
L=\frac{R(1+\rho)}{c^2(1+\rho u)^2},\qquad
w=v-\frac{\rho}{c^2(1+\rho u)}.
$$
For $Q$ large both shape parameters stay in a compact subinterval
of $(0,\infty)$. For $\rho>0$ the map $(u,v)\mapsto(L,w)$ is a
uniformly smooth change of variables, with Jacobian bounded away
from zero since $\rho\ge1/(A+1)$.

Write $B(L,w)=\int e(-(\xi/R)L/(y+w))\,d\mu(y)$. On any such
fixed compact rectangle we have
$$
\iint |B|^4\,dL\,dw\ll k^{-2\delta}\log(2+k). \tag{C}
$$
Insert a smooth nonnegative majorant of the rectangle supported in
the positive quadrant. Expanding the fourth power gives two pairs
$Y=(y_1,y_2)$ and $Z=(z_1,z_2)$. Put $U_Y=y_1+y_2$, $V_Y=y_1y_2$,
$\Delta=|U_Y-U_Z|+|V_Y-V_Z|$. The phase before the frequency factor
is $L(S_Y-S_Z)$ up to sign, where $S_Y=\sum_i1/(w+y_i)$.
Its gradient has size $\gg\Delta$ because the first two power sums
$S_Y,T_Y=\sum_i1/(w+y_i)^2$ of the reciprocal pair recover
$$
D_Y=\frac2{S_Y^2-T_Y}=w^2+wU_Y+V_Y,\qquad
U_Y=S_YD_Y-2w,\qquad V_Y=D_Y-w^2-wU_Y
$$
with uniformly bounded difference quotients. Conversely
$S_Y=(2w+U_Y)/D_Y$, so all fixed-order derivatives of the phase
are $O_j(\Delta)$. Integration by parts in the gradient direction
therefore gives $O_j((1+k\Delta)^{-j})$.

For $0<t<1$ the fourfold product probability of $\Delta\le t$ is
$O(t^{2\delta}\log(2/t))$. Indeed the squared pair gaps differ by
$O(t)$ since $(y_1-y_2)^2=U_Y^2-4V_Y$. If the first gap is at most
$\sqrt t$, then after fixing $y_1$, the variables $y_2,z_1$ each
lie in intervals of length $O(\sqrt t)$ and $z_2$ in an interval
of length $O(t)$ from the sum constraint. On a dyadic first gap
$a>\sqrt t$ the corresponding lengths are $O(a),O(t/a),O(t)$,
allowing both orderings. Each range costs $O(t^{2\delta})$ by the
interval bound. Dyadic summation proves (C).

For a nonempty parent and fixed $c$ let $G(u,v)$ be $|B|^2$ times a smooth nonnegative
cutoff equal to one on the parameter rectangle, and periodize in
both variables to $G_0$. We have
$$
\int G\ll k^{-\delta},\qquad
\|G_0\|_2\ll k^{-\delta}\sqrt{\log(2+k)},\qquad
\|G_0\|_{C^j}\ll_j k^j.
$$
The first bound follows by expanding the square and integrating
twice in $v$, where the phase difference has derivative of size
$\asymp|y-z|$, then applying the interval bound. The second follows
from (C) and bounded overlap.

Overcount the stopping maps by all inverse residue pairs modulo $c$.
The zero mode contributes $O(c k^{-\delta})$. By the
[Weil bound for arbitrary moduli, p. 1](https://sites.math.rutgers.edu/~chanillo/kloosterman-sums-notes.pdf),
the other modes through $T=kQ^\epsilon$ cost at most
$$
\tau(c)c^{1/2}\|G_0\|_2
\left(\sum_{0<\max(|h|,|l|)\le T}\gcd(h,l,c)\right)^{1/2}
\ll c^{1/2}\tau(c)^{3/2}T\,k^{-\delta}\sqrt{\log(2+k)} .
$$
The gcd sum is $O(\tau(c)T^2)$ by counting multiples of each divisor.
The derivative bound makes the remaining tail $O(Q^{-10})$ by taking
enough derivatives. Since $k\le Q^{2\eta}$ and $2\eta<1/2$, the
nonzero modes are absorbed for small enough $\epsilon$.

For the empty parent $\rho=0$, $B$ is independent of $u$. Each $q$
has at most two possible $a$'s, so overcount by the whole $v=q/c$
mesh. The one-variable integral of the cutoff times $|B|^2$ is
$O(k^{-\delta})$ by the same two integrations by parts. The normalized
Riemann sum error is $O(k/c)=O(k^{-\delta})$ since $k^{1+\delta}\le Q$.
Summing over $c\asymp Q$ with the weight bound proves (B) in both cases.

## 3. Exponents and the rational slice

Here are the changes to §§4–5 of the base note. Choose $0<\beta<\eta<1/4$
so that $(1-d)/2+\beta(\alpha-1/2)<0$, possible by (A).
For a complete parent of length $\asymp b^{-N}$ telescope $g_H$ from
$g_N$. In increment $j$ take $M=\lfloor(j-N)/(1+\beta)\rfloor$,
$D=N+M$, $l=j-D=\beta M+O(1)$ and frequency cutoff $K_0=\lfloor R^\eta\rfloor$.
Each incident depth-$D$ cell contributes its mass times $b^D$ times
a zero-mean conditional density difference on the unit cell. Pad this
difference by zeros to a fixed integer period larger than twice the rescaled
descendant lengths plus four. Its coefficient sum for
$T\le|k|<2T$ is
$$
\ll_\epsilon b^{\alpha l+\epsilon j}\min(1,T/b^l).
$$
Indeed §1 bounds the first $l$ digits over each full frequency grid.
The last step has Fourier factor $O(\min(T/b^l,b^l/T))$ from zero
mass and bounded variation, paying for extra grids at high frequencies.
The profile has total variation $O(b^l)$, so Fejér truncation costs
$O(b^lK_0^{-\delta})$ in each normalized descendant by integrating
the kernel tail at every jump against the interval bound.

There are $O(R^d)$ incident positive cells with bounded multiplicities.
The parent meets boundedly many depth-$N$ cells and each admits
$O(\lambda^M)$ continuations. Thus truncation and the retained
integral, respectively, cost at most a common factor
$O_\epsilon(b^{(1-d+\epsilon)N}R^{O(\epsilon)})$ times
$$
R^{1-\delta} b^l K_0^{-\delta},\qquad
R^{(1-d)/2+1-\delta} b^{(\alpha-\delta/2)l}.
$$
For the second bound use Cauchy–Schwarz on the incident descendants
at each frequency. Their total weight is $O(R^{d-\delta})$, and
(B) bounds the weighted second moment with common frequency
$k b^D$ times the parent length divided by the fixed period. Sum
the dyadic bounds using
$\sum_T T^{-\delta/2}\min(1,T/b^l)\ll b^{-\delta l/2}$.
At $\delta=1$ the two exponents are $\beta-\eta$ and
$(1-d)/2+\beta(\alpha-1/2)$. Both are strictly negative.

Choose $\delta$ near enough to one, then $\epsilon$ small enough to
retain decay and $d+\delta-1-\epsilon>s$. Hence the complete parent
integral of $g_H(t-x)$ against the conditional law is uniformly
$O_\epsilon(b^{(1-d+\epsilon)N})$ for all translates and horizons.
For the empty parent the absolute integrated tail past a fixed $n_0$
costs less than $1/2$ uniformly. The translates $t=a/b^{n_0}$ average
$g_{n_0}(t-x)$ to one, so one such translate gives
$g_H(t-x)\,d\mu(x)$ mass at least $1/2$ along a subsequence.
Stopping at length $b^{-N}$ and using the parent bound shows that
these measures give intervals mass $O(|I|^{d+\delta-1-\epsilon})$.
Take a weak limit and reflect by $x\mapsto t-x\bmod1$. Its support
satisfies every finite constraint by compactness, with no rational
endpoints since rational translation preserves BA with constant
at least $1/((A+2)b^{2n_0})$. The interval bound gives dimension
at least $s$. This is a fixed-level result for each $s<d$.

## 4. Explicit families

**Five decimal pairs.** Forbid any five distinct pairs such that no
last digit of a forbidden pair is a first digit of a forbidden pair.
For example take $01,02,03,04,05$. Then $\lambda=5+\sqrt{20}$ by
the count recurrence $a_n=10a_{n-1}-5a_{n-2}$, $a_0=1$, $a_1=10$.
No marked occurrences overlap. Group the five choices at each
marked position into a single two-digit mask of norm at most $\sqrt5$
by Parseval. Inclusion-exclusion and concatenation bound the generating
series of the norms at $z$ by $D(z)/(1-\sqrt5 z^2D(z))$, where $D$
majorizes the unrestricted gap norms.

For $U=10^n$, $n\ge1$, the unrestricted norm is at most
$1+(2/\pi)\log U$. In fact rephase the Dirichlet kernel using
$m=-(U-1)/2,\ldots,(U-1)/2$ in steps of one. For $0<x<1$ its sign
at $(k+x)/U$ is $(-1)^k$. Summing in $k$ gives the normalized absolute
sum $U^{-1}\sum_m e(m(x-1/2)/U)/\cos(\pi m/U)$, maximized at $x=1/2$.
Pairing opposite terms yields
$(2/U)\sum_{0\le j<U/2}\csc(\pi(j+1/2)/U)$.
After the first term, convexity bounds the rest by
$2\int_{1/U}^{1/2}\csc(\pi x)\,dx\le(2/\pi)\log(2U/\pi)$.
The first term decreases for $U\ge10$ and
$2/(10\sin(\pi/20))+(2/\pi)\log(2/\pi)<1$.
Thus $D(z)=1/(1-z)+(2\log10/\pi)z/(1-z)^2$ suffices.
At $z=3/8$ we have $\sqrt5 z^2D(z)<0.95$ and
$\lambda^3 z>318>10^{5/2}$, proving (A).

**Arbitrarily many words in each base.** Delete redundant words
containing shorter forbidden words. Choose $t=b^{23/24}$,
$z=b^{-1/4}$, and
$D(z)=1+3z/(1-z)+(\log b)z/(1-z)^2$, using the elementary
Dirichlet bound $3+n\log b$ of the base note. It suffices that
$$
\sum_{u\in W}t^{1-|u|}\le b-t,\qquad
E=\sum_{u\in W}|u|z^{|u|/2}<1/(1+D(z)).
$$
For fixed $b$ both hold if all words have length at least
$C_b\log(2+|W|)$ for a sufficiently large $C_b$. The first inequality
gives $\lambda\ge t$ by induction from
$a_n\ge b a_{n-1}-\sum_{|u|\le n}a_{n-|u|}$, proving $a_n/a_{n-1}\ge t$.
In particular $\lambda^3z\ge b^{21/8}>b^{5/2}$.

For the second inequality group inclusion-exclusion marks into
clusters of successively overlapping occurrences. A fixed cluster
string has signed coefficient of absolute value at most one. To see
this, order all its forbidden occurrences by increasing start. Their
ends strictly increase since no word contains another. If the first
starts at the left endpoint, give it weight $c_1=-1$. The weight
$c_i$ of chains ending at occurrence $i$ is minus the sum of the
previous weights whose occurrences overlap $i$. They form a suffix,
so each prefix sum of the $c_i$ equals an earlier prefix sum after
the first step, hence is $0$ or $-1$. The last weight gives the
coefficient if the last occurrence reaches the right endpoint, and
otherwise the coefficient is zero.

Every realizable cluster string has a covering chain without triple
overlap, obtained by deleting a middle occurrence whenever the ones
on either side overlap. Its length is at least half the total length
of the chain words. A new word $u$ has at most $|u|$ possible overlap
lengths. Thus counting these chains bounds the sum of $z^{\rm length}$
over distinct cluster strings by $E/(1-E)$. Each fixed string has norm
one. Summing over unrestricted gaps and clusters now costs at most
$D(z)/(1-D(z)E/(1-E))<\infty$, proving (A). This argument imposes
no restriction on overlaps.

## 5. Up to three decimal words of lengths at least two

Delete redundant words as in §4. Let $N_l$ be the number of distinct
realizable cluster strings of length $l$, and $R(y)=\sum_{l\ge2}N_l y^l$.
Group all clusters of a given length into one signed mask. Its entries
have absolute value at most one by §4, so Parseval bounds its norm
by $\sqrt{N_l}$, uniformly in the grid shift. Thus for $z^2<y$ the
cluster cost is at most
$$
C(z)=\sum_{l\ge2}\sqrt{N_l}z^l
\le z^2\sqrt{\frac{R(y)}{y^2(1-z^2/y)}}.
$$
Writing $D(z)=1/(1-z)+1.467z/(1-z)^2$ by the decimal estimate in §4,
we need $D(z)C(z)<1$ and $\lambda^3 z>10^{5/2}$.
The count induction of §4 gives $\lambda\ge9.69$ since
$10-3/9.69>9.69$. Thus $z=.349$ works for the second inequality.

**At most two forbidden pairs.** Write $p$ for the number of pairs
and bound the number of longer words by $q=3-p$. In the graph whose
edges are the forbidden pairs there are at most $p$ walks of any fixed
positive length. Indeed with at most two edges, either all outdegrees
or all indegrees are at most one. Group any covering cluster chain
into maximal runs of pairs and single longer words. Put $v=y/(1-y)$.
The initial costs of the two kinds are bounded by $pyv$ and $qy^3$.
The matrix bounding the additional costs, in the same order, is
$$
M=\begin{pmatrix}0&qy^2\\pv&qv\end{pmatrix}.
$$
A longer word following a pair overlaps it by just one digit, since
no word contains another. After a longer word, a pair run of $j$
edges adds $j$ digits, and another longer word adds at least one
digit with at most one possible alignment per added length and word.
Every chain determines its string. At $y=1/5$ the row sums are below
one, and
$$
R(y)\le (pyv,qy^3)(I-M)^{-1}(1,1)^{\mathsf T}\le 1/8
\quad (p=0,1,2).
$$
Consequently $D(.349)C(.349)<.946$.

**Three forbidden pairs.** Now $N_l$ counts walks of $l-1$ edges.
Except for the graph $aa,ab,ba$ with $a\ne b$, we have $N_l\le l+1$.
If all indegrees or all outdegrees are at most one, the count is
at most three. Otherwise the three edges are $xy,xz,wy$ with
$z\ne y$ and $w\ne x$, by intersecting a row and a column of size
at least two. If $x=y$ and $w\ne z$, a walk of at least two edges
may have an entering edge, an exiting edge, and loops between, giving
at most four possibilities. If $x=y$ and $w=z$, this is the exception.
If $x\ne y$, two loops give $l+1$ walks, one loop gives at most three,
and with no loop the only possible two-edge continuation is
$x\to z=w\to y$. Therefore outside the exception
$$
R(y)\le y^2(3-2y)/(1-y)^2,
$$
and $y=.30$ gives $D(.349)C(.349)<.961$.

In the exception the forbidden-edge walks give $N_2=3,N_3=5$
and $N_{l+2}=N_{l+1}+N_l$, so $R(y)=y^2(3+2y)/(1-y-y^2)$.
The **allowed** graph has Perron root solving
$\lambda=8+8/\lambda+8/(\lambda-1)$ by using one common eigenvector
entry for the eight other digits. Hence $\lambda>9.73$. Take
$z=.344$ and $y=.27$. Then $\lambda^3z>316.8>10^{5/2}$
and $D(z)C(z)<.989$. This completes (A) in every case.

## 6. Many forbidden words

Suppose there are at most $q$ forbidden words, all of lengths at least
$m\ge3$. Use the no-triple-overlap covering chains of §4 and $R,C$
from §5. Each chain starts with one of the $q$ words. Every subsequent
word and the increment of its right endpoint determine the extension.
Consecutive increments $a,b'$ satisfy $a+b'\ge m$, since the last of
three consecutive words starts at or after the first one's exclusive
end.

**Every base.** For all sufficiently large $m$ depending on $b$,
take $q\le c_b b^{m/2}$ with $c_b>0$ small enough. Set
$$
t=b(1-1/(5m)),\qquad z=b^{-1/2}(1+1/m).
$$
Then $q t^{1-m}\le b-t$ for large $m$, so $\lambda\ge t$ by §4
and $t^3 z>b^{5/2}$.

Assign each cluster string one covering chain without triple overlap.
Group the strings by initial word length $L\ge m$ and subsequent
right-end increments $a_1,\ldots,a_r$. At most $q^{r+1}$ strings
occur per group. Keep the original signed coefficient of each string,
so Parseval bounds the group norm by $q^{(r+1)/2}$. Define on positive
integer indices
$$
u_a=q^{1/4}z^{a/2},\qquad
T_{ac}=\sqrt q\,z^{(a+c)/2}{\bf1}_{a+c\ge m}.
$$
The sum of the group costs with weight $z^{L+\sum_i a_i}$ bounds
the total cluster cost, since $\sqrt{\sum N_i}\le\sum\sqrt{N_i}$
for the group sizes. Summing first over $L$ yields
$$
C(z)\le\frac{\sqrt q\,z^m}{1-z}
\left(1+\sum_{r\ge1}u^{\mathsf T}T^{r-1}u\right).
$$
The symmetric nonnegative matrix $T$ has row sums at most
$\theta=\sqrt q\,z^{m/2}/(1-\sqrt z)$. Thus its $\ell^2$ operator
norm is at most $\theta$ by Cauchy–Schwarz. Choosing $c_b$ small
ensures $\theta\le1/2$ since $q z^m\le e c_b$. The series is then
bounded by $2\|u\|_2^2=2\sqrt q\,z/(1-z)$, giving
$C(z)\ll_b q z^m\ll_b c_b$. The unrestricted gap majorant
of §4 stays bounded in terms of $b$. Choosing $c_b$ sufficiently
small ensures $D(z)C(z)<1$, proving (A).

**Eight decimal words of lengths at least three.** For $m=3$
the increments cannot contain consecutive ones. Count them by
an optional initial one and then any number of increments at least
two, each followed by an optional one. This improves the bound to
$$
R(y)\le q y^3(1+qy)\big/\big(1-qy^2(1+qy)/(1-y)\big).
$$
At $q=8$, $y=.145$ and $z=.325$ the denominator is positive.
Since $N_2=0$, Cauchy–Schwarz gives
$C(z)\le z^3\sqrt{R(y)/(y^3(1-z^2/y))}$, hence $D(z)C(z)<.915$
using the decimal $D$ of §5. Also $10-8/9.918^2>9.918$ gives
$\lambda\ge9.918$, so $\lambda^3 z>317>10^{5/2}$.

The criterion leaves general P1′ open, including all shifts of
dimension at most $5/6$ for which (A) is impossible. No statement
here asserts full dimension at a single fixed BA constant.

## 7. Prescribed packets after a legal prefix

For the three explicit decimal families with at most eight forbidden
words, use the [ALA condition](20260902-ba-ala-intersection-problem.md)
as in §6 of the base note. Let $\mathcal A$ have nine digits, omitting
$a$, and let $c\in\mathcal A\cap\{1,\ldots,8\}$. The localized full
dimension conclusion holds precisely when **every forbidden word
contains $a$**. A forbidden word over $\mathcal A$ would occur inside
some required label of each sufficiently large length.

Conversely, take a guard in $\mathcal A$ that never ends a forbidden
word. There are at most eight excluded digits. Prescribe any legal
finite prefix. For all sufficiently large $k$, start the concatenation
of all $uc$ with $u\in\mathcal A^k$ at one-based digit $10^k+2$.
The starts lie in the required window since $(k+1)9^k=o(10^k)$.
These prescriptions have density zero by summing $O(k9^k)$ positions
through level $k$. Filling the gaps with the guard gives a legal path.
No forbidden word can end inside the long guard run after the prefix,
and every later word of forbidden length avoids $a$. Recurring markers
exclude ambiguous decimals. Apply §1 and take $s$ up to $d$.

For larger families a legal prefix may have no continuation into
a full-entropy component. For example forbid $0^{m-1}j$ for $1\le j\le9$
and $m\ge2$. Every forbidden word contains zero, yet the prefix
$0^{m-1}$ forces an all-zero tail. This prescription loses dimension.

**Label** — `experiment`. Run
`python workflows/experiments/p1_extension_audit.py` from the repository
root with assertions enabled to check the explicit numerical margins
of §§4–6. The measure argument remains a proof sketch.
