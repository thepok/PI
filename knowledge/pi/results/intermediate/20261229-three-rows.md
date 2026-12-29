# Three rows of Salikhov residues and the sharp cost of linear tests

**Label — proof sketch with an exact finite check.** Use the actual
$R_j=-w_ja_j,\ g_j=w_jb_j$ from [Salikhov gcd](20261228-salikhov-gcd.md)
and [grid length](20261229-grid-length.md), with decimal logs and
$\sigma=4.441788\ldots,\ \beta=1.428486\ldots$ as there. Take just
the three rows $j=n,n+1,n+2$. A list $r\in(8\mathbb Z)^3$ needs one
common center $x\in[3,4]$ with
$$
                 |r_j-xg_j|\le5\cdot10^{\theta n}.
$$
Observe the residues of the three integers $R_j$ modulo primes
$n/64<p<4n$. Only the first residue modulo each prime is used.
Charge $\log p$ per mismatching scalar, separately on each row.
For every sufficiently large $n$ the following hold.

* With $\theta=.005$ and total charge at most $.03n$ the **only**
  passing list is $R$. This includes the constant tolerance $5$.
* With $\theta=-.28$ the same conclusion holds even when omitting
  every prime selected by $\Phi_j$ on any of the three rows. Thus
  the observations in this version use just the primitive terms
  with integration denominators divisible by $p$, at first order.
* Two rows, even with exact matches at **all** odd primes through
  $4(n+2)$ and $\theta=-.28$, admit at least $10^{.68n}$ lists.

There is also a sharp cost assertion. Allow scalar linear tests
$L(r)=L(R)\bmod p$ on the triple, charging $\log p$ per scalar.
For $-.28\le\theta\le.005$ the least total test weight for
uniqueness with **exact** matches is
$$
                         (\sigma+2\theta)n+o(n).                 \tag{1}
$$
Arbitrary fixed linear tests obey the lower bound. For the upper
bound the primes above suffice, with the stated omission allowed
at $\theta=-.28$. At mismatch allowance $\eta n$, $0\le\eta\le.03$,
the upper bound increases by $3\eta n+o(n)$. The final probabilistic construction improves this to
$\eta n+o(n)$ and proves optimality among scalar tests of
individual weight $o(n)$.

## The obstruction with too few observations

Take $b=2$ or $3$ rows and put $0\le y_i\le g_i/20$ independently
in $8\mathbb Z$. There are $10^{b\sigma n+o(n)}$ choices. Group them
by their linear observations of total weight $W$, and by the
intervals of width $10^{\theta n}$ containing
$y_i-y_1g_i/g_1$ for each row other than the first, numbering these
rows from one. There are at most
$10^{W+(b-1)(\sigma-\theta)n+o(n)}$ groups. Subtract one member of
the largest group from each member. For each resulting vector $v$,
the list $R+v$ passes with center $\pi+v_1/g_1$. Indeed the actual
errors are at most $10^{-\beta n+o(n)}$. This gives the lower bound
in (1), and the two-row assertion follows since
$\sigma-.28-8\log e>.68$ by the prime number theorem.

## Valuations on one triple

Let $Z=wd$ for the third column of
[Salikhov density](20261228-salikhov-density.md), $J=\det[R,g,Z]$
on this triple, and
$$
 G_p=\min_i v_p(g_i),\quad
 \delta_p=\min_{i<j}v_p(R_i g_j-R_j g_i),\quad J_p=v_p(J).
$$
All indices hereafter are in the triple unless indicated otherwise.
From the determinant formula and [grid length](20261229-grid-length.md),
$$
 J_2=-4.5n+O(\log n),\qquad \log|J|=(\sigma-2\beta)n+o(n).
$$

We also have $G_2=\delta_2=-2n+o(n)$ in the sense that both
satisfy this estimate, uniformly for large $n$. The lower bounds
follow by integrality of $4^i g_i$ and $R_i$. For the reverse bound
choose $i$ odd near $n$ and $j\in[n+\epsilon n,n+2\epsilon n]$
with $v_2(g_j)=-2j+O(\log n)$, using
[binary precision](20261228-salikhov-binary.md). Since
$v_2(R_i)=O(\log n)$, the minor on $i,j$ has valuation
$-2j+O(\log n)$.

To transfer this back, each forward recurrence matrix on normalized
values loses at most the valuation of its last recurrence coefficient,
using the integer row in [grid rigidity](20261228-grid-rigidity.md).
This is bounded by $v_2(T_3(t))+O(1)$ there, since
$V_t\mid32(2t+1)$. On $h$ consecutive steps the cost is
$O(h+\log n)$ with an absolute constant. Indeed for any fixed nonzero
integer polynomial $P$ of degree $l\ge1$ and leading coefficient of
valuation $v$, the inputs with $v_2(P(t))\ge k>v$ occupy at most $l$
classes modulo $2^{\lceil(k-v)/l\rceil}$. Otherwise interpolate on
$l+1$ inputs from different classes and compare leading coefficients.
Sum over $k=O(\log n)$. The transferred minor is a linear combination
of the original minors with at most twice this loss, so letting
$\epsilon$ decrease gives the assertion.

At odd primes call a prime regular if
$\sqrt{4n+8}<p<4n$, it misses the quartic $Q(n)$ of Salikhov gcd,
and the floors of $ai/p$ for $a=1,2,3,4$ are unchanged over the
triple and in the factorial arguments of the determinant. Exclude
exact endpoints as well. The excluded large primes where a floor
changes or an endpoint occurs divide a fixed product of linear
factors $an+c$, of total log $O(\log n)$. At all nonregular odd
primes together the sums of $G_p,\delta_p,|J_p|$, weighted by
$\log p$, are $o(n)$. Indeed the primitive and factorial bounds of
[grid length](20261229-grid-length.md) give
$|J_p|,\ -\min v_p(Z_i)\le O(\log n/\log p)$ where needed, and
$0\le G_p\le\delta_p\le J_p-\min v_p(Z_i)$.
Above $4n+8$ only the quartic can contribute.

Put $k=\lfloor n/p\rfloor$ and $u=\{n/p\}$. Here is the local
table. The $J_p$ column holds for every regular prime. The $G_p$
and $\delta_p$ columns apply for $k<64$.

| Class | $u$ | $v_p(w_i)$ | $J_p$ | $G_p$ | $\delta_p$ |
|---|---|---:|---:|---:|---:|
| A | $(0,1/4)$ |1|3|1|2|
| B | $(1/4,1/3)$ |1|2|1|1|
| C | $(1/3,1/2)$ |1|1|1|1|
| D | $(1/2,2/3)$ |0|1|1|1|
| E | $(2/3,3/4)$ |1|3|1|2|
| F | $(3/4,1)$ |1|2|1|1|

The factorial formula gives
$J_p=3v_p(w_i)+4\lfloor2u\rfloor-\lfloor4u\rfloor-\lfloor3u\rfloor$.
Always $G_p\ge1$ by $g_i=D_i u_i/4^i$ with $u_i$ integral.
We prove below that $Z_i$ is integral at every regular prime, so
$1\le G_p\le\delta_p\le J_p$ even for $k\ge64$.

## Local calculation and finite certificate

Write $D(X)=25-X^2$, $H(X)=X^4+6X^2+25$,
$B=X^2H^2/D^3$, $F_j=5B^j/D$ and $\zeta=-1+2i$.
For even rational $Y$ with poles only at $\pm5$, denote by $L(Y)$
the coefficient of $1/D$ left after integrating the polynomial
and higher pole terms. It is ten times the residue at $-5$.
Let $A(Y),C(Y)$ be the imaginary and real parts at $\zeta$ of
the odd rational primitive omitting the logarithm.

Use the operation $\mathcal C$ of [dyadic gcd](20261229-dyadic-gcd.md),
extracting $X^{p-1}$ in the basis over the rational functions of
$X^p$ and renaming $X^p$ as $X$. Put $Y_j=\mathcal C F_j$.
Modulo $p$ the triple $(b_j,p a_j,p d_j)$ equals
$$
            (-1)^j\big(L(Y_j)/20,\ 2\chi A(Y_j),\ 2C(Y_j)\big),
       \qquad \chi=(-1)^{(p-1)/2}.
$$
Indeed simple residues survive unchanged. After multiplying the
rational primitive by $p$, only integration indices divisible by
$p$ survive and their remaining divisors are units, since
$4j<p^2$. The new endpoint is $\zeta^p=-1+2\chi i$.
Odd primitives fix the additive constant. Real and imaginary
parts are taken coefficientwise, also at split primes.

For $j=kp+r$, $Y_j=B^k\mathcal C F_r$. The latter factor
$\mathcal C F_r$ is even with denominator dividing
$D^{1+\lfloor3r/p\rfloor}$. This follows by extracting the surviving
powers at the poles. At infinity the largest possible polynomial
degree is determined by the monomials $X^{p-1},X^{3p-1}$ of
$F_r$ of degree at most $4r-2$ in its polynomial part. Thus it
is proper in A, has at most a constant polynomial part in B–E
and at most a quadratic one in F. In D–F, factoring
$X^p H(X)^p$ before extraction forces a numerator multiple of
$X^2 H(X)$ by evenness. In particular $Y_j=0$ in D, proving
integrality of $Z_j$ there. Elsewhere this follows from $p d_j$
being integral and $v_p(w_j)=1$. This settles C and D.

For A,B take $e=0$ and for E,F take $e=1$. The preceding degree
bounds put all three $Y_j$ in the span of
$$
      Y=B^k X^{2e}H^e/D^{1+2e},\qquad X^2 Y.
$$
Only the first generator is needed in A,E. For $0\le k<64$ and
both $e$ the exact check below gives
$$
 L(Y)\ne0,\qquad
 L(Y)A(X^2Y)-L(X^2Y)A(Y)\ne0
$$
over the rationals. Since there are finitely many checks all hold
modulo sufficiently large primes. Consequently $C$ is in the span
of $L,A$ on the two generators. The column $Z$ modulo $p$ is
therefore a linear combination of $R$ and $g/p$. Subtract that
combination using integral lifts to see $J_p\ge\delta_p+1$.
This proves B,F. In A,E the same argument applies, and the rank
one bound on the single generator makes $\delta_p\ge2$.
If $G_p\ge2$, all three $L(Y_j)$ vanish and hence so do $A(Y_j)$
and $C(Y_j)$. Then $J_p\ge4$, impossible. This proves the table.

Run `python -B workflows/experiments/pi_three_rows.py` with assertions enabled. It reduces
the generators at $65537$ using $i=256$. In each case expand
$X^2=25-D$, $H=800-56D+D^2$, and subtract derivatives of
$X/D^j$ with coefficients of $D^{-j-1}$ equal to $50j$ to remove
higher poles. Integrate the remaining polynomial directly. For
$e=0,1$ the products over $k$ of the first entries and determinants
modulo $65537$ are respectively $(58272,38111)$ and $(11513,22340)$.

## Three successive tests

Define
$$
 G_*=\frac1n\sum_{p\ \mathrm{odd}} G_p\log p,\qquad
 D_*=\frac1n\sum_{p\ \mathrm{odd}} \delta_p\log p .
$$
Let $l=\log e,\ x_0=l/64$ and let $a_0$ be the sum of the weights
of A,E on the regular band $n/64<p<4n$, divided by $n$, in the
limit. By the prime number theorem each interval $(a,b)$ in the
table contributes
$$
 l\sum_{\substack{0\le k<64\\ k+a>0}}
               \left(\frac1{k+a}-\frac1{k+b}\right).
$$
Thus $.25054<a_0<.25056$ and D has limiting weight between $.27910$
and $.27912$, checked in the script. Since the regular primes below
the band have $1\le G_p\le\delta_p\le3$, up to $o(1)$ we have
$$
 4l\le G_*\le4l+2x_0,\qquad
 a_0\le D_*-G_*\le a_0+2x_0,\qquad
 4l+a_0\le D_*\le4l+a_0+2x_0 .
$$
Set
$$
 T=G_*-2\log2,\qquad
 F=\sigma-\beta+2\log2-D_*,\qquad C=\beta+D_*-G_* .
$$
For all large $n$ they satisfy
$$
 1.135<T<1.150,\qquad 1.613<F<1.629,\qquad 1.678<C<1.693,
 \qquad T+F+C=\sigma.
$$

Put $u=r-R$ and expand over the rationals
$u=cR+dg+fZ$. For each of three stages take a set of regular
primes from the band, with total log weight divided by $n$ just
above, respectively,
$$
     F+\theta+\eta,\qquad C+\theta+\eta,\qquad T+\eta.             \tag{2}
$$
Specifically add a sufficiently small fixed positive $\epsilon$
and overshoot by at most $O((\log n)/n)$. The available rate is
$4l-x_0>1.7303$, or above $1.4511$ omitting D at $\theta=-.28$.
Hence we can nest the sets with the third inside the first inside
the second. For raw observations one may simply use the full
available band at all stages. In either version at most $\eta n$
of the weight at each stage may be lost.

At the first stage use, for each matching prime, that $u$ is a
multiple of $g/p$ modulo $p$. At every odd prime we have
$v_p(f)\ge\delta_p-J_p$ by expansion of $\det[R,g,u]=fJ$.
Matching adds at least one, by subtracting an integral multiple
of $g/p$ from $u$. At two,
$v_2(f)\ge2.5n-O(\log n)$ since $4^{n+2}\det[R,g,u]$ is integral.
Now $\sum_{p\ {\rm odd}}J_p\log p
=(\sigma-2\beta+4.5\log2)n+o(n)$ by the determinant estimates.
If $f\ne0$, the rational product formula yields
$$
 \log|f|\ge
 (2.5\log2 +D_*-\sigma+2\beta-4.5\log2
       +F+\theta+\epsilon)n+o(n)
 =(\beta+\theta+\epsilon)n+o(n).
$$
But subtracting $\pi g$ and $xg$ from the outer columns of
$\det[R,g,r]$ gives $\log|f|\le(\beta+\theta)n+o(n)$.
Hence $f=0$.

At the second stage, select a pair $i,j$ attaining $\delta_p$.
Require $u_i g_j/p-u_j g_i/p=0\bmod p$. The two-row determinant
identity gives $v_p(c)\ge G_p-\delta_p$ at every odd prime, with
an extra one at each matching prime since $G_p=1$ there.
At two the same identity gives $v_2(c)\ge-o(n)$.
If $c\ne0$, this gives $\log|c|\ge(\beta+\theta+\epsilon)n+o(n)$.
As in [grid length](20261229-grid-length.md), two ratios $R_i/g_i$
on the three rows differ by at least a constant times
$10^{-(\sigma+\beta)n}$ by the signed asymptotic. Comparing
$r_i/g_i=(1+c)R_i/g_i+d$ with $x$ gives the contradictory upper
bound $\log|c|\le(\beta+\theta)n+o(n)$.

Finally $u=dg$. At each odd prime $v_p(d)\ge-G_p$, with an extra
one when $u$ vanishes modulo a matching prime of the third set.
At two $v_2(d)\ge2n-o(n)$. This gives $\log|d|\ge\epsilon n+o(n)$
for nonzero $d$, whereas $|d|\le1+o(1)$ by the common center.
This proves uniqueness, including the raw-residue assertions.
The actual list always passes at $\pi$.

## How to spend only the sum of the three weights

On the third set use the three coordinate observations. On the first
set outside the third let $h=g/p$ modulo $p$ and choose $i$ with
$h_i\ne0$. Use the two observations $r_i h_j-r_j h_i$ for $j\ne i$.
These force $u$ to be a multiple of $h$, also enough for stage two.
On the second set outside the first use just the one stage-two
observation. These last primes can all be chosen in class C, where
$\delta_p=1$. Indeed already $2n<p<3n$ supplies limiting weight
$\log e>C-F$. In this case a suitable pair is found by testing
$R_i h_j-R_j h_i$ for nonvanishing modulo $p$.

The total scalar cost is precisely the sum of the three set weights.
A mismatch at one prime can remove that prime from every stage
where used, always within the stated budget. Let $\epsilon$ decrease
after taking the upper limit to get (1). The test coefficients are
determined by $g$ and index choices. Even if communicated separately,
the selected subsets and pairs cost $O(n/\log n)$ bits by the prime
number theorem. One can use the full raw band without computing
$D_*$ or selecting any pair. To calibrate the compressed sizes,
$D_*$ needs only local valuations. Outside the table and above
$\sqrt{4n+8}$ the regular valuations are at most three, so residues
of $R$ modulo $p^3$ there suffice for that preprocessing.
The unused irregular and small prime costs are $o(n)$. This
preprocessing does not add modulus powers to the observations.

## Sharp cost with erroneous scalar observations

There is a stronger existence result. Require each scalar to
have weight $o(n)$ uniformly, as in the band above. Count only
scalar outputs, with the linear maps known to the tester. For
fixed $\theta$ in the stated range and $0\le\eta\le0.03$, the
optimal asymptotic weight allowing mismatch cost $\eta n$ is
$$
                  (\sigma+2\theta+\eta)n+o(n).                 \tag{3}
$$
This means uniqueness against the actual data when the candidate
may disagree at that weight. In fact the upper construction gives
pairwise separation strictly above $\eta n$, hence also correction
of arbitrary observed errors of total weight at most $\eta n/2$.

For necessity discard scalars of total weight $\eta n-o(n)$.
There are enough scalars by the exact lower bound and one can
stop just before crossing the budget by the individual size
restriction. Exact agreement on the remainder must imply
uniqueness. Apply the same lower bound to the remainder.

For sufficiency set $A_1=T,\ A_2=F+\theta,\ A_3=C+\theta$,
in increasing order. Consider **all** nonzero $u\in(8\mathbb Z)^3$
within $10\cdot10^{\theta n}$ in maximum norm of $tg$ for some
$|t|\le1$. This includes every difference of distinct candidate
lists. Let $S$ be the set of regular primes in the available band
where all three entries of $u$ vanish modulo $p$.
Put $s=n^{-1}\sum_{p\in S}\log p$.
For any prescribed $S$ the number of such vectors is at most
$$
                10^{n\sum_{j=1}^3(A_j-s)_++o(n)} .              \tag{4}
$$
The error is uniform in $S$. To see this, take the difference
of any two such vectors, writing it as $cR+dg+fZ$. It vanishes
on $S$ and differs from a bounded scalar multiple of $g$ by
$O(10^{\theta n})$ on each row.

* When $f\ne0$, the first-stage inequalities with matching
  weight $sn$ give
  $(\beta-F+s)n+o(n)\le\log|f|\le(\beta+\theta)n+o(n)$.
  Separation on the real line bounds the number of possible
  third-column coefficients by $10^{(A_2-s)_+ n+o(n)}$.
* Within a fixed third-column coefficient the difference has
  $f=0$. For $c\ne0$ the second stage gives
  $(\beta-C+s)n+o(n)\le\log|c|\le(\beta+\theta)n+o(n)$.
  This costs at most $10^{(A_3-s)_+ n+o(n)}$ choices.
* Within both fixed coefficients $|d|=O(1)$ and, if $d\ne0$,
  $\log|d|\ge(s-T)n+o(n)$. This costs at most
  $10^{(A_1-s)_+ n+o(n)}$ choices.

Multiplication gives (4). Comparing a nonzero vector directly
with zero also shows $s\le A_3+o(1)$.

Take three nested prime sets in increasing order with normalized
weights, up to $o(1)$,
$$
      1.135,\qquad 1.613+\theta,\qquad
      \sigma-2.748+\theta+\eta+\epsilon .
$$
The first two are below $A_1,A_2$. The last fits the available
band for sufficiently small fixed $\epsilon>0$, even with class
D omitted at $\theta=-.28$. These choices do not need $R$.
For each set, at each of its primes, choose one independent
uniform linear form in three entries over $\mathbb F_p$.
The total weight divided by $n$ is
$\sum A_j+\eta+\epsilon+o(1)$. The contribution from primes
in $S$ is at most
$$
   \min(A_1,s)+\min(A_2,s)+s+o(1)
      =\sum_j\min(A_j,s)+o(1).
$$
For fixed $u$ and fixed allowed mismatches of weight $\le\eta n$,
the remaining tests outside $S$ therefore have total weight
at least $n(\sum_j(A_j-s)_++\epsilon)+o(n)$. Each must vanish
on a nonzero vector modulo its prime and does so with probability
$1/p$, independently. Multiply these probabilities and apply (4).
There are $10^{o(n)}$ choices of $S$ and of discarded tests,
since there are only $O(n/\log n)$ tests. Thus with probability
tending to one no such vector passes. Letting $\epsilon$ decrease
after taking the upper limit proves (3). This is an existence
argument with known test coefficients. It does not assert the
same cost if communicating a random design is charged as well.

## Scope for the 90 menus

Every passing center satisfies
$|x-\pi|\le10^{-(\sigma-\theta)n+o(n)}$. In particular, with the
external input of [shifted blocks](20261227-shifted-blocks.md),
for every fixed $\epsilon>0$ the first
$\lfloor(\sigma-\theta-\epsilon)n\rfloor$ fractional digits of every
passing center agree with those of $\pi$, since the actual shifted
distance to an integer is at least $10^{-o(n)}$ there. Conversely
truncating $\pi$ after $\lceil(\sigma-\theta+\epsilon)n\rceil$
places still passes. Thus at three rows these observations determine
a long common prefix even with the stated errors. They leave open
whether the distinguished prefix can belong to a two-digit language
with one digit never doubled. The lower bound (1) counts arbitrary
lists and need not be sharp for that restricted family. No fourth
recurrent pair follows.
