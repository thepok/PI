# Leading digits under RH and a sieve for substitutions

**Label — proof sketch.** Use the two irrational degree-two
morphic models, base $b$, and rational bilinear expression
$Axy+Bx+Cy+F$, $A\ne0$, of
[quadratic frequency](20261229-quadratic-frequency.md).
Put $U=\log N,\ T=\log U$ and
$$
 V=(s+1)^3\log(2+s),\qquad
 L=\max(\sqrt T,T^{2/3}/(s+1)^{1/3}),\qquad
 D_s=U^{-1}\exp(\kappa L-KV).
$$
Assume the Riemann hypothesis for the Riemann zeta function.
For fixed suitable $c,\kappa,K>0$ and all large $N$, each word
of each length $1\le s\le c(U/T)^{1/3}$ occurs at least $ND_s$
times between fractional positions $N/5$ and $2N/3$.
Allow **$\sqrt{ND_s}$** substitutions per input through $N$ and
arbitrary later digits. With GRH for quadratic Dirichlet characters
one may more generally take error counts $e_x,e_y$ obeying
$$
 e_x+e_y\le\sqrt N\exp(-C_1L-KV/2),\qquad
 e_x e_y\le ND_s
$$
for a sufficiently large $C_1$. These bounds apply separately at
each $N,s$, uniformly in the changes. One can shrink $c$ after
choosing $K$ so $KV\le U/20$.

Thus at length $s\le c'(T^2/(\log T)^3)^{1/10}$ we retain the
gain $\exp(\kappa L/2)$ over $N/\log N$. At the long end, for any
fixed small $\eta>0$ one may shrink $c$ to have $D_s\ge N^{-\eta}$.
Taking $x=y$ applies to the square, and taking a nonaffine
fractional-linear relation rules out simultaneous approximations
of $\pi,1/\pi$ by such models at the stated edit costs. No such
model for $\pi$ alone is presumed.

## A real product, using only zeta RH

For $h\ge1$ every point of the circle is within $e^{-h}$ of
$\log_b\prod m_i$ modulo one with $O_b(h)$ factors in
$[C_b h^2,2C_b h^2]$. In fact fix a nonnegative smooth nonzero
function $W$ supported inside $(1,2)$ and sample an integer $m$
with probability proportional to $\Lambda(m)W(m/Y)$.
The [smoothed explicit formula, Exercises 20 and 22](https://terrytao.wordpress.com/2021/02/12/246b-notes-4-the-riemann-zeta-function-and-the-prime-number-theorem/)
gives under RH, for real $t$,
$$
 \sum_m \Lambda(m)W(m/Y)m^{it}
 =Y^{1+it}\widehat W(1+it)+O_W(\sqrt Y\log(2+|t|)),
 \qquad \widehat W(z)=\int W(v)v^{z-1}dv .
$$
Indeed each nontrivial zero contributes
$O_W(\sqrt Y(1+|t+\Im\rho|)^{-2})$ by integration by parts,
and unit intervals about height $u$ contain $O(\log(2+|u|))$
zeros. Trivial zeros contribute $O_W(Y^{-2})$.
At $t=2\pi j/\log b$, $j\ne0$, the main transform has modulus
uniformly below $\widehat W(1)$ by strict triangle inequality and
decay. With $Y=C_b h^2$ and $C_b$ large, the Fourier coefficients
of the law of $\log_b m$ at $1\le |j|\le 100e^{2h}$ therefore have
modulus at most a fixed $\theta<1$.

For $C'_b h$ independent factors, rounded up, test against a
height-one triangular tent of radius $e^{-h}$ at the desired point.
Its mean is $e^{-h}$, the sum of absolute Fourier coefficients is
one by the convolution formula, and the sum beyond $100e^{2h}$
is at most $e^{-h}/10$ by the bound $e^h/(\pi^2j^2)$.
Choose $C'_b$ so that $\theta^{C'_b h}<e^{-h}/2$. Positivity of
the expected tent gives the product.

## Transfer, retaining the angular concentration

Use the notation of [quadratic frequency](20261229-quadratic-frequency.md)
including its nonzero shell $S(a_0)$, cleared denominator $B_0$,
word center $z_*$ and tolerance $\rho=b^{-B_0(s+1)}/4$.
Take $p=\lfloor\lambda L\rfloor$ with small fixed $\lambda$ and
$C=2^{p+1}S(a_0)$. For positive $C$ put $z=1+z_*$ and otherwise
put $z=2-z_*$. With $h=C_2(s+1)$ for large fixed $C_2$, target
$\log_b(z/|C|)$ in the lemma. Thus for an integer $w$,
$$
  \big||C| b^{-w}\prod m_i-z\big|<\rho/4,\qquad
   w\asymp p+(s+1)\log(2+s),\qquad b^{-w}=o(\rho).
$$
The last assertion is uniform since $p\to\infty$ and one can
increase $C_2$. In particular the normalized amplitude stays
bounded by three even for odd bases.

For the single quadratic field of the bilinear product, choose
different split primes $P_i\in(h^{30},2h^{30}]$ with angles
in $(0,h^{-4})$ and the fixed coordinate congruences. This uses
[Coleman's imaginary-quadratic sector estimate as stated by Khale et al., p. 1](https://arxiv.org/pdf/2008.09677#page=1).
Take the principal ray class modulo a fixed integer multiple of
$2m_0$ at least six, where $m_0$ is the coordinate period.
Only the unit one is congruent to one, so the character argument
is the argument of that generator. The interval length equals
the lower endpoint $h^{30}$ and the angular width
$(h^{30})^{-2/15}$ exceeds the required power $-5/24+\epsilon$.
Thus there are $\gg h^{26}/\log h$ available prime ideals of
rational prime norm, with at most two per rational prime.
Taking $C_2$ large, total rotation from all their powers is
$O(h^{-1})$ since $\sum m_i\ll h^3$. Hence
$$
         H_1=a_0\prod P_i^{m_i-1},\qquad \log H_1\ll V.
$$

As in the linked proof take $p$ distinct additional split primes
in $(\exp(T^4),\exp(\sqrt U)]$, with angles bounded by
$\delta/\min(p,C_0\sqrt{p(s+1)})$ and the same congruences.
For their squarefree products $P$ put $\mathcal W=\sum_P1/P$.
The reciprocal sum and independent-sign estimates there give
$\mathcal W\ge4^p$ and relative coefficient error at most $\rho/8$
for large fixed $C_0$ and small fixed $\lambda$. The prime pools
are disjoint since $\log h=O(T)$. All such $H=H_1P$ satisfy
$H\le N^{1/10}$ by shrinking $c$. Thus $X=DN/(4H)$ obeys
$H\le X^{1/3}$, where $D$ is the fixed floor denominator.

Apply the gap and carry sieves there for $Hq$ with a final prime
$q\in(X,2X]$ using the same fixed small angle condition. Indeed
$\prod_{r\mid H}(1-1/r)^{-1}=O(1)$ over primes $r$,
$(H,j)\le |j|$ for nonzero shifts, and the divisor cutoff
$O(\sqrt{HX})$ is $O(X^{2/3})$. The radius
$2w+\lceil10\log_b U\rceil+10=o(\sqrt{\log X})$ suffices.
There remain
$$
                  \gg N\mathcal W/(H_1 U)                         \tag{1}
$$
distinct centers $l=\lfloor Hq/D\rfloor$ with the absolute
future tail of the unperturbed quadratic convolution at most one
in units at $l$, and no other nearby norm. The displacement is
$w$ in the reading argument. The earlier argument using total support already allows
$\sqrt N D_s$ edits per input. The next steps give the larger
allowance in the statement.

## Saving errors with a second prime sieve

For the stronger claim consider a single edit at position $t$
multiplied by the other unedited quadratic row. At displacement
$i$ from a center the possible contributions satisfy
$$
 t+\lfloor m^2/d\rfloor=l+i,\qquad
 Dm^2+J=dHq,\qquad J=dD(t-i)+O_{d,D}(1).
$$
Here $d$ is the fixed denominator of that row, so there are only
boundedly many integer choices for $J$ by clearing the floors.
Take $|i|\le O(U)$ and $1\le t\le N$, so $|J|=O(N)$.
For fixed $P,J$, first count $m$ in residues modulo $H$.
There are at most
$$
                    O(C_3^s\sqrt{H_1}\,2^p)
$$
residues, since a quadratic congruence modulo $r^v$ for prime
$r\nmid 2D$ has at most $2r^{v/2}$ roots by stripping valuations,
and at most two for $v=1$. The fixed factor $a_0$ costs a
constant. Each progression lies in a box of length
$Y\asymp\sqrt N/H$ in its progression parameter, since $m\ll\sqrt N$.

In each progression the prime requirement on $q$ leaves
$O(YT/U)$ possibilities uniformly. To see this use primes
$U^{10}<r\le N^{1/100}$ not dividing $2dDH$ and forbid
$r\mid Dm^2+J$. The number of forbidden residues is
$1+(-DJ/r)$ with the Legendre symbol, since $H$ is invertible.
When $J=0$ it is always one. Otherwise the symbol comes from
a quadratic character of modulus $O(N)$, possibly imprimitive or
principal. Under quadratic Dirichlet GRH its reciprocal prime sum
over these ranges is bounded below by $-O(1)$, also if the
upper limit is replaced by $N^\epsilon$ for any small fixed
$\epsilon>0$. The principal case is immediate. Otherwise take the primitive
real character $\chi$ of conductor $q_0\ll N$ inducing the symbol.
Use [Lamzouri, Li and Soundararajan, Lemma 2.3](https://arxiv.org/pdf/1309.3595#page=7).
At argument four it gives $|\Re B(\chi)|\ll\log(2q_0)$.
At argument $z\ge U^{10}$ it gives uniformly
$$
   \sum_{r\le z,\ r\ {\rm prime}}\chi(r)\log r/r
      =\tfrac12\log(q_0/\pi)-|\Re B(\chi)|+O(1).
$$
Here removing the linear damping costs $O(1)$ by Chebyshev,
and higher prime powers cost $O(1)$ by absolute convergence.
Subtract at $U^{10}$ and partially sum to get $O(1/T)$ for
the reciprocal prime sum. The omitted imprimitive primes in this
range cost $o(1)$ since their product divides a modulus of size
$O(N)$.
Removing prime divisors of $2dDH$ costs $o(1)$ in reciprocal sum.

For detail, use the squarefree Selberg weights of
[the growing gap sieve](20261229-growing-quadratic-words.md#growing-gaps-around-the-selected-norms)
on primes with positive forbidden density $g(r)=(1+(-DJ/r))/r$,
cut off at $R=N^{1/100}$. With $w_r=g(r)/(1-g(r))$,
the product of $1+w_r$ through $R^\epsilon$ is $\gg U/T$
by the preceding lower bound and Mertens. The weighted mean of
the logarithm of the squarefree product is $O(\epsilon\log R)$,
so truncating at $R$ retains half the weight for small $\epsilon$.
For a squarefree modulus $f$ the joint test has count
$Yg(f)+O(f)$ by counting residue classes, with $Y$ the full
length of the box. As the sieve coefficients have modulus at
most their index, the total error $O(R^6)$ is negligible since
$Y\gg N^{2/5}$. This proves the progression bound.

Sum first over residue classes and then $P$. At each displacement
one edit therefore costs at most
$$
       O\left(\frac{\sqrt N\mathcal W}{\sqrt{H_1} U}\,
                              T C_3^s 2^p\right).                 \tag{2}
$$
Exclude centers with an error coefficient in $(l-w,l]$, or
absolute future error tail exceeding one in units at $l$.
For the edit times row terms use (2) for $w$ earlier or current
positions and sum the future with weights $b^{-i}$ through
$10\log_b N$, after which polynomial growth of the digit
convolutions gives a negligible tail. The linear terms and edit
times edit terms cost $O((w+1)(\sqrt N+e_xe_y))$ by the original
geometric sum bound. The ratio of the remaining edit cost to
(1) is at most a constant times
$$
      \frac{e_x+e_y}{\sqrt N}(w+1)T C_3^s 2^p\sqrt{H_1}.
$$
This is $o(1)$ for the stated asymmetric budgets after taking
$C_1,K$ sufficiently large. The symmetric budget follows too
since $L=o(T)$. The word now follows as in the original reading
argument, with at most $B_0$ centers per start. This proves both
claims under quadratic GRH.

## Removing quadratic GRH from the symmetric error allowance

Use the prime sieve only above $\exp(U^{1/8})$. It then gives
$O(Y U^{1/8}/U)$ in place of $O(YT/U)$, provided the same lower
bound $-O(1)$ for the reciprocal character sum holds in the shorter
range. We show that for each displacement and each fixed choice of
the floor corrections, at most $O(\sqrt N U^{-10})$ values of $t$
fail this sufficient condition. Imprimitive factors may be ignored
since primes in this range dividing $J\ne0$ cost $o(1)$.
The cases $J=0$ and principal characters are immediate.
For primitive conductor at most $U^{100}$ use
[Siegel–Walfisz, Theorem SW](https://ford126.web.illinois.edu/sieve_notes_large_sieve.pdf#page=18)
and partial summation, since the modulus is at most the 800th
power of the logarithm throughout.

For conductors in $[D',2D')$ above this cutoff use dyadic prime
intervals $[Z,2Z)$ between $\exp(U^{1/8})$ and $R^\epsilon$,
allowing a shorter final interval. Put
$k=\lceil 2\log(2D')/\log Z\rceil$. Raise
$\sum_{Z\le r<2Z}\chi(r)/r$ over the allowed interval of primes
to the $k$th power. The coefficient list has length at most
$(2Z)^k$ and squared norm at most $k!(2/Z)^k$ because each
integer has at most $k!$ ordered representations.
The [multiplicative large sieve, Theorem 3](https://kskedlaya.org/18.785/largesieve2.pdf#page=1)
up to $2D'$ thus bounds the number of primitive characters for
which any of these prime sums exceeds $1/U$ in modulus by
$$
              O\big(U\,4^k k! U^{2k}\big)\ll (D')^{1/4},
$$
using $k\le1+2\log(2D')/U^{1/8}$ and $D'\gg U^{100}$.
All others give total $O(1)$. For a fixed exceptional primitive
quadratic character, the squarefree part of $-DJ$ is fixed, of
absolute value at least $D'/4$ by the discriminant formula.
As $J$ is affine in $t$ with nonzero fixed slope, it gives
$O(\sqrt{N/D'})$ possible positions. Summing over dyadic conductors
proves the asserted exceptional bound.

For good positions in (2) replace $T$ by $U^{1/8}$, still harmless
against the $U^{-1/2}$ in the symmetric edit allowance. At exceptional
positions use the unsieved bound, replacing $T$ by $U$.
At each displacement the number of such edits is bounded by the
geometric mean of $O(\sqrt N U^{-10})$ and $\sqrt{ND_s}$, hence
$O(\sqrt N U^{-5}e^{\kappa L/4-KV/4})$. This absorbs the extra
factor and $\sqrt{H_1}$ for large $K$, and summing displacements as
before completes the proof.

This last improvement in substitutions also applies **without RH**
to the single-form result of
[quadratic frequency](20261229-quadratic-frequency.md), using its
original $D_s$ and changing $\sqrt N D_s$ to $\sqrt{ND_s}$.
There the number of small primes is $M$ instead of $O(s)$, so
replace $C_3^s$ by $O(2^M)$ and use its larger penalty $V(s)$
to dominate $M$, $\log H_1$ and $\log(w+1)$ with any fixed slack.
