# Sparse decimal prescriptions and one forbidden word

Status: `proof sketch`, 2026-12-27. No Lean verification or priority claim.
The main step to scrutinize is the **mean square over complete continued-fraction
cylinders** in §3. Only the finite mask estimate in §2 uses a computer.
The previous [fixed-word argument](20260905-fixed-word-full-dimension.md)
and the [31-digit refinement](../../workstreams/OPEN_PROBLEMS.md#p1-the-ba--ala-intersection-problems)
use a pointwise Fourier bound. Here a local second moment buys a larger
exponent for a shorter range of frequencies.

## 1. Statement

Let $w$ be any nonempty decimal word of length $m$. Let $F$ be any
fixed subset of the positive positions with $f(n)=|F\cap[1,n]|=o(n)$.
Prescribe digits on $F$ compatibly, i.e. some infinite sequence avoiding
$w$ obeys them. Let $K$ be the set of real projections of all such
sequences. Write $d=d_w$ for the unrestricted avoidance dimension and
$\mathrm{BA}(\kappa)=\{x: |x-p/q|\ge\kappa/q^2 \text{ for all }p\in
\mathbb Z,q\ge1\}$.

**Claim.** For every $0<s<d$ there is $\kappa>0$ depending on $w,F,s$
but uniform over the compatible assigned digits, with
$$
\dim_H(K\cap\mathrm{BA}(\kappa))\ge s.
$$
In particular the union over $\kappa$ has dimension $d$. This would give
P1-FD-loc, P1-FD, P1-PD and P1-NE, including $m=1$. See §6.
General finite-type shifts in P1′ and all prescribed occurrences in
the digits of $\pi$ are outside the claim.

Throughout, $e(x)=\exp(2\pi i x)$, and constants in $\ll$ may depend
on the fixed construction. They are independent of digit assignments,
horizon, scales, parent cylinder and translation.

## 2. Two bounds for the decimal process

Use the usual automaton whose state is the longest proper prefix of $w$
currently a suffix, discarding a path when $w$ is completed.
Its digit-count matrix $D$ is primitive. Repeating a digit different
from the first and last of $w$ for at least $m$ steps resets every state,
then spelling a proper prefix reaches its state. This works at every
length at least $2m$ by padding the reset. With $\lambda$ the Perron
root, $(D^n)_{ij}\asymp\lambda^n$ for $n\ge 2m$. Thus $d=\log_{10}\lambda$
by the cylinder cover and the Markov measure with edge probabilities
$h_j/(\lambda h_i)$ for a positive right eigenvector $h$.
For $m=1$, $\lambda=9$. For $m\ge2$ it suffices to avoid the initial
pair of $w$. The counts $a_n$ for that pair satisfy
$a_0=1,a_1=10,a_n\ge10a_{n-1}-a_{n-2}$. Induction on the ratios gives
$\lambda\ge9.89$ since $10-1/9.89>9.89$.

For a finite horizon $H$, take the uniform law on legal words through
$H$ including all prescriptions to that point. For $0\le j\le H$
write $g_j$ for its density after keeping the first $j$ digits and
appending a uniform real tail. These are decimal conditional expectations
of $g_H$, starting with $g_0=1$. We suppress $H$.

**Counting with fixed endpoints.** On an interval of $l$ digits
containing $r$ prescribed positions, between two given automaton states,
the number of paths, if positive, is at least
$\lambda^l C^{-(r+1)}$ for a fixed $C$. Keep one admissible path's
states on either side of every prescribed digit. Independently replace
every free run of length $\ge2m$ between its fixed endpoints. Short
runs lose at most $\lambda^{2m}$ each. The same argument applies from
the initial state. Since subsequent completions depend only on the
terminal state, it follows that
$$
\|g_j\|_\infty\ll_\epsilon 10^{(1-d+\epsilon)j}.\tag{1}
$$
In fact the conditional probability of an individual length-$l$ path
from depth $j$ is at most $C^{r+1}\lambda^{-l}$. This follows also by
conditioning on its terminal state, given which every allowed path has
equal weight, even with arbitrary future prescriptions.

**Fourier bound.** For a positive prefix at depth $j$ and $l\le H-j$,
let $\sigma_v$ be the conditional probabilities of the next $l$-digit
integers $a$ ending at state $v$ (joint probabilities, summing to one
over $a,v$). For $0\le i\le l$, we claim
$$
\sum_v\sum_{k=0}^{10^i-1}
 \left|\sum_a\sigma_v(a)e((k+x)a/10^l)\right|
 \ll_\epsilon 10^{\alpha i+\epsilon(j+l)},\qquad 0\le x\le1,
\tag{2}
$$
where $\alpha=.353$ if $m=1$, and $.453$ otherwise. We first prove the full-grid case $i=l$. Negative frequencies follow
by conjugation or by shifting the grid.

For $i=l$, let the shifted norm of an unnormalized length-$l$ mask be
the supremum over $x$ of the above grid sum for its indicator
multiplied by $10^{-l}$. This norm is submultiplicative for concatenated
independent constraints. For lengths $p,q$, write
$k=k_0+10^p k_1$, $0\le k_0<10^p$, and sum the $q$-digit factor
first with shift $(k_0+x)/10^p$. A fixed string costs one.

* For $m=1$, on a free stretch use probabilities $1/9$ directly.
  Put $m_a(t)=|\sum_{0\le u\le9,u\ne a}e(ut)|/9$ for the omitted
  digit $a$. The shifted sum for $l$ free digits is
  $\mathcal L_a^l1(x)$ with
  $\mathcal L_a h(x)=\sum_{b=0}^9m_a((x+b)/10)h((x+b)/10)$.
  The [integer certificate](../../../../workflows/experiments/verify_digit_bound.py)
  constructs a positive 2,000-cell step function with
  $\mathcal L_a h\le(9/4)h$ for each $a$. On each branch subcell it
  bounds the midpoint squared mask by a rational upper cosine
  polynomial, rounds the square root upward and adds $9/20000$ by
  rephasing around digit 4.5 and using the Lipschitz bound.
  The comparisons are exact. Reflection covers the other five digits.
  Hence the normalized cost is $\ll(9/4)^l$ on each free run.
  A prescribed digit has normalized cost 10. The extra $C^{r+1}$
  is absorbed in $O_\epsilon(10^{\epsilon(j+l)})$.
* For $m\ge2$, a free length-$i$ string without avoidance constraints
  has norm $D_i\le3+i\log 10$ for $i>0$ and $D_0=1$.
  Indeed, for $U=10^i$ each Dirichlet term is bounded by
  $\min(1,1/(2\,\mathrm{dist}(k+x,U\mathbb Z)))$ by the sine bound.
  Take the closest point on either side at cost one each and use the
  harmonic sum for the rest. If some positions are fixed in the run,
  split it at these positions, paying $D_j$ on the resulting free pieces.

  For clarity first use **no prescriptions** and avoid $w$ internally
  in an $l$-digit block. Expand by inclusion-exclusion over all marked
  starts of $w$. A cluster consists of overlapping marked copies,
  successive start differences in $1,\ldots,m-1$. A nonempty
  intersection within a cluster fixes the entire cluster string and
  costs one. Between clusters are unrestricted gaps, possibly empty.
  The sum of norms is bounded coefficientwise by the series
  $D(z)/(1-C_m(z)D(z))$ with
  $D(z)=\sum_iD_i z^i$ and
  $C_m(z)=z^m/(1-\sum_{h=1}^{m-1}z^h)$.
  At $z=1/2.8=5/14$ we have
  $D(z)\le1+3z/(1-z)+(\log10)z/(1-z)^2<4.67$,
  $C_2(z)<.199$, and $C_m(z)\le z^3/(1-z/(1-z))<.103$
  for $m\ge3$. Thus the norm is $\ll 2.8^l$.
  This estimate still holds on imposing any fixed initial and final
  strings. In each gap those strings clip at most the two ends,
  with the same increasing majorant $3+i\log 10$ for nonempty gaps. Inconsistent intersections
  are empty.

  An incoming state excludes a union of at most $m-1$ initial
  strings completing an earlier copy. To end in state $v$ require
  the corresponding suffix and exclude all longer competing suffixes.
  For $l\ge m$ finite inclusion-exclusion therefore costs a constant
  depending only on $m$; smaller lengths are absorbed into it.
  Splitting at $r$ prescribed digits and summing over boundary states
  now gives norm $\le C^{r+1}2.8^l$. Conditional on a terminal state
  the counting bound changes this by at most
  $C^{r+1}(10/\lambda)^l$. Use
  $\log_{10}(28/9.89)<.453$ and $r\le f(j+l)$.

For $i<l$ separate the first $i$ digits and the remaining $l-i$.
For each intermediate state the remaining paths have one common
conditional law. Their phase multiplies the first factor by a number
bounded by the conditional probability of ending in $v$. Sum over $v$
and apply the full-grid case to the first factor. This proves (2).

## 3. Averaging over bounded continued fractions

Take a sufficiently large even integer $r$ and choose $A$ so large
that the regular continued-fraction cylinders of length $r$ with
partial quotients in $[1,A]$ have total length $Z>1/2$. This is
possible by the partition into all cylinders of that length.
Choose these blocks independently with probabilities $|I|/Z$, and
write $\mu$ for the resulting probability on $[0,1]$. Its support
lies in $\mathrm{BA}(1/(A+2))$ by the elementary convergent error
formula and Legendre's criterion.

Every whole-block word acts by a matrix of determinant one with
nonnegative integer entries, as a composition of $y\mapsto1/(a+y)$.
A parent map $P$, normalized by subtracting its left endpoint and
dividing by its image length $\ell$, takes the form
$$
 F_\rho(y)=\frac{(1+\rho)y}{1+\rho y},\qquad 0\le\rho\le1.
$$
This includes the empty parent. The derivative lies between $1/2$ and
$2$. Hence a child/parent length ratio is at least half the isolated
block length. Each pair of digits contracts with derivative at most $1/4$. Thus a
$t$-block cylinder of length $h$ has mass at most
$8^t h\le h^\delta$, where $\delta=1-3/r$, since $h\le 2^{-rt}$.
Stopping at the first whole-block cylinder of length at most $u$
gives intervals of lengths $\asymp u$ with disjoint interiors, since
the alphabet is finite. Thus $\mu(I)\ll |I|^\delta$ on all intervals.
The conditional law inside a complete parent is exactly $P_*\mu$.
All the rescaled conditional laws have the same Frostman bound.

Put $R=10^M$, $Q=\sqrt R$. Stop the **fresh** continued-fraction
process after the parent at length $R^{-1}$. Write $\gamma$ for its
stopping maps and $p_\gamma$ for their conditional probabilities.
For a frequency $\xi$ with $|\xi|\asymp kR$ put
$$
 B_\gamma(\xi)=\int e(\xi F_\rho(\gamma(y)))\,d\mu(y).
$$
Uniformly for $1\le k\le R^{.165}$ and any sufficiently small
$\epsilon>0$ we have
$$
 \sum_\gamma p_\gamma |B_\gamma(\xi)|^2
 \ll_\epsilon R^{1-\delta+\epsilon} k^{-\delta}.
 \tag{3}
$$
The implied constants allow fixed comparability factors for $\xi$.
The frequency is common to the cylinders in the sum.

**Proof of (3).** Write $\gamma(y)=(ay+b)/(cy+q)$.
The length is $1/(q(c+q))$, $0<c\le q\le(A+1)c$, and hence
$c\asymp Q$. Put $u=a/c,\ v=q/c$. Then $0\le u\le1$,
$1\le v\le A+1$, $aq\equiv1\bmod c$, and
$\gamma(y)=u-1/[c^2(y+v)]$. The matrices occur with bounded
multiplicity. Indeed the stopping words are prefix-free and their
interval interiors are disjoint, and $a,c,q$ determine $b$.

For fixed $c$ set
$$
 \psi(u,v,y)=R\big(F_\rho(u-1/[c^2(y+v)])-F_\rho(u)\big).
$$
All needed derivatives are bounded on a fixed slight enlargement of
the parameter rectangle for $Q$ large. In particular
$$
 \partial_y\psi=\frac{(R/c^2)(1+\rho)}
 {((1+\rho u)(y+v)-\rho/c^2)^2}.
$$
Its $v$ derivative is negative and bounded away from zero. Choose
a nonnegative smooth cutoff $\chi$ equal to one on the rectangle
and supported in that enlargement. Define
$$
 G(u,v)=\chi(u,v)\left|\int e((\xi/R)\psi(u,v,y))\,d\mu(y)\right|^2.
$$
We can overcount all the stopping words by summing $G$ over
integer $a,q$ with $aq\equiv1\bmod c$, since $G$ is nonnegative.

Expanding the square, the $v$ derivative of the phase difference
before multiplying by $\xi/R$ has magnitude $\gg |y-z|$, and its
higher $v$ derivatives are $O_j(|y-z|)$. Two integrations by parts
in $v$ give a kernel bounded by $C(1+k|y-z|)^{-2}$. Integrating
against $\mu\times\mu$ by the Frostman bound gives
$\int G\ll k^{-\delta}$. Periodize $G$ in both variables with period
one to obtain $G_0$. There is bounded overlap, so
$\|G_0\|_2\ll k^{-\delta/2}$ and
$\|G_0\|_{C^j}\ll_j k^j$ for each fixed $j$.

The Fourier sum over the pairs of inverse residues has zero-mode
contribution $\ll c k^{-\delta}$. At nonzero $(h,l)$ use the classical
[Weil bound for arbitrary moduli, p. 1](https://sites.math.rutgers.edu/~chanillo/kloosterman-sums-notes.pdf)
$$
 |S(h,l;c)|\le \tau(c)c^{1/2}\gcd(h,l,c)^{1/2}.
$$
Here $\tau(c)$ counts divisors. Up to $T=kQ^\epsilon$ in maximum
norm, Cauchy–Schwarz and Parseval give a nonzero contribution
$\ll c^{1/2}\tau(c)^{3/2}T k^{-\delta/2}$. Indeed
$\sum_{0<\max(|h|,|l|)\le T}\gcd(h,l,c)\ll T^2\tau(c)$ by counting
nonzero pairs divisible by each divisor of $c$, axes included.
Beyond $T$, use $|\widehat G_0(h,l)|\ll_j k^j\|(h,l)\|_\infty^{-j}$
and the trivial sum bound $c$ to get $O(Q^{-10})$ by taking $j$
sufficiently large depending on $\epsilon$.

Summing over $c\asymp Q$ and using $p_\gamma\ll Q^{-2\delta}$
therefore costs at most
$$
 \ll_\epsilon Q^{2-2\delta}
 (k^{-\delta}+Q^{-1/2+2\epsilon} k^{1-\delta/2}).
$$
Here $\tau(c)^{3/2}\ll_\epsilon Q^\epsilon$. Since
$k^{1+\delta/2}\le Q^{.33(1+\delta/2)}\le Q^{.495}$, the second
term is absorbed for sufficiently small $\epsilon$. This proves (3).
Bounded $Q$ is covered by changing the constant.

## 4. Local control of changes of the decimal density

All periodic real arguments below are modulo one unless a larger
period is specified. Fix a complete continued-fraction parent $P$
of length $\ell\asymp10^{-N}$, including the empty one at $N=0$.
Use its probability law $\mu_P=P_*\mu$.
We prove uniformly in the translate $t$ and horizon $H\ge N$
$$
 \int g_H(t-x)\,d\mu_P(x)
 \ll_\epsilon 10^{(1-d+\epsilon)N}. \tag{4}
$$
Here and below $\epsilon$ can be arbitrarily small. We will also
get uniform convergence of the telescoping *error bound*, sufficient
for the rational grid argument in §5. No consistency across $H$ is needed.

Telescope from $g_N$ using increments $\Delta_j=g_{j+1}-g_j$,
$N\le j<H$. Set
$$
 M=\lfloor(j-N)/1.163\rfloor,\quad L=j-N-M=.163M+O(1),
 \quad D=N+M,\quad R=10^M,\quad K_0=\lfloor R^{.165}\rfloor .
$$
For bounded $M$ use (1). Otherwise take the descendants $P\gamma$
of §3. They have lengths $\asymp10^{-D}$. In the coordinate
$10^D(t-x)$ each meets a bounded number of unit cells $[b,b+1)$.
A cell carries mass $p_b$ under the original digital law, with
indices reduced modulo $10^D$. For positive mass, the increment on
this cell in coordinate $y=10^D(t-x)-b$ is
$$
 10^D p_b\, W_s(y),
$$
where $W_s$ is the difference of the two conditional densities after
$L+1$ and $L$ further digits, and $s$ the incoming automaton state.
At fixed $D,H$ these profiles depend only on $s$, not on $b$.
They have zero integral. Extend each by zero outside $[0,1)$ and
periodize with a fixed integer period $B$ larger than twice the
maximum rescaled descendant length plus four. For every incident
cell the other copies miss that descendant. Thus the sum over
incident cells is exact up to null endpoints.

**Fourier cost of a profile.** Write $c_s(k)$ for its period-$B$
coefficients. For dyadic $T\ge1$,
$$
 \sum_{T\le |k|<2T}|c_s(k)|
 \ll_\epsilon 10^{\alpha L+\epsilon j}
       \min(1,T/10^L). \tag{5}
$$
Indeed, condition on the terminal state after $L$ further digits.
The polynomial for those digits is the one in (2) at frequency $k/B$.
The remaining factor is the difference between the Fourier transforms
of the next-digit step density and the uniform density, both on
$[0,1]$, evaluated at $k/(B10^L)$. This is
$O_B(\min(|k|/10^L,10^L/|k|))$ by zero mass and integration of ten
steps. A full grid of $B10^L$ consecutive frequencies costs
$O_{B,\epsilon}(10^{\alpha L+\epsilon j})$ for the polynomials, by
splitting into residues modulo $B$ in (2). Above $10^L$ the extra
grids are paid for by the reciprocal factor. This proves (5).

**Truncation.** Replace each padded profile by its Fejér mean with
$|k|<K_0$. Its total variation is $\ll_B10^L$, since a nonnegative
density on a mesh $10^{-l}$ with integral one has sum of heights
$10^l$. For each jump at $y_0$ the pointwise error is bounded by the
jump magnitude times
$C_B\min(1,(K_0\,\mathrm{dist}(y,y_0+B\mathbb Z))^{-1})$
by the Fejér kernel tail. On each rescaled descendant the conditional
law is uniformly $\delta$-Frostman. Dyadic summation, using $\delta<1$,
bounds the integrated error per profile there by
$O(10^L K_0^{-\delta})$.

There are $\ll10^{dM}$ incident positive cells counted with
multiplicity. The reflected parent meets $O(1)$ depth-$N$ cells,
each with at most $O(\lambda^M)$ admissible continuations. Only
$O(1)$ disjoint comparable descendants meet any one depth-$D$
cell. Each descendant has conditional mass $p_\gamma\ll R^{-\delta}$.
With (1), the total truncation error is therefore
$$
 \ll_\epsilon 10^{(1-d+\epsilon)N}
 R^{1-\delta+\epsilon}10^L K_0^{-\delta}. \tag{6}
$$

**Retained frequencies.** The translation and the cell index only
supply phases of modulus one. For each fixed $k\ne0$, the common
frequency in (3) has magnitude $|k|10^D\ell/B\asymp |k|R$.
Sum the moduli of the normalized transforms over the incident
descendants with weights $p_\gamma$, counting bounded repetitions.
Cauchy–Schwarz gives
$$
 \ll_\epsilon (R^{d-\delta})^{1/2}
              (R^{1-\delta+\epsilon}|k|^{-\delta})^{1/2}.
$$
After multiplying by the maximum $10^Dp_b$ from (1), and bounding
each profile coefficient by the sum over the fixed finite state
set, the total retained integral in absolute value is bounded as
follows. Use (1) and (5) with $\epsilon/3$ each so that the two
losses depending on $N$ fit inside a single $\epsilon N$ exponent.
$$
 \ll_\epsilon
 10^{(1-d+\epsilon)N}
 R^{(1-d)/2+1-\delta+3\epsilon}
 10^{(\alpha-\delta/2)L}. \tag{7}
$$
In fact the dyadic sum of $T^{-\delta/2}\min(1,T/10^L)$
is $\ll 10^{-\delta L/2}$, so (5) gives exactly this saving.
There is no zero mode.

**Exponent check.** At $\delta=1,\epsilon=0$ the exponent of $R$
in (6) is $-.002$. In (7) it is
$$
 (1-d)/2+.163(\alpha-1/2).
$$
For $m=1$ it is below $-.001$ using $d=\log_{10}9$.
For $m\ge2$ it is below $-.005$ using $d\ge\log_{10}9.89$.
Consequently both bounds decay geometrically in $M$ for $\delta$
sufficiently close to one and $\epsilon$ sufficiently small.
Each $M$ occurs at most twice. Summation and (1) prove (4);
the integrated increments after any cutoff have a geometrically
small total uniformly in the horizon for the empty parent.

## 5. A single rational slice

First choose $\delta<1$ as close to one as needed above with
$d+\delta-1>s$, then choose $\epsilon>0$ small enough to keep
$d+\delta-1-\epsilon>s$ and the strict savings. For the empty
parent choose $n_0$ so the integrated increments from $n_0$ onward
sum in absolute value to less than $1/2$, for every $H\ge n_0$.
For $q=10^{n_0}$ the average of $g_{n_0}(a/q-x)$ over
$0\le a<q$ is exactly one for every $x$ by the equal decimal grid.
Some fixed $t=a/q$ therefore makes
$\rho_H=g_H(t-x)\mu$ have mass at least $1/2$ on an infinite
subsequence of horizons.

For any interval of length $\asymp10^{-N}$, stop the original
continued-fraction construction at that scale. Only boundedly many
parents meet it, each with mass $\ll10^{-\delta N}$. Bound their
integrals by (4), or by (1) if $H<N$. Hence uniformly
$$
 \rho_H(I)\ll |I|^{d+\delta-1-\epsilon}.
$$
Take a weak limit on that subsequence. It is nonzero, satisfies the
same bound and is supported on the bounded-quotient set.
Reflection $x\mapsto t-x\bmod 1$ places the limit on $K$ because
each fixed finite constraint holds eventually in the closed union
of the corresponding cylinders. Equivalently, take nested closed
unions and use compactness of the symbolic space. Rational endpoints
carry no mass. The reflected measure retains the interval bound,
splitting at the wrap if necessary. The reflected support is in
$\mathrm{BA}(1/((A+2)q^2))$ by using denominator $qv$ for each
proposed approximation with denominator $v$. The mass distribution
principle proves the claim. The numerator and subsequence can depend
on the assignment, but $n_0$ and the resulting constant do not.

## 6. The particular P1 windows

Use the [frozen ALA quantifiers](20260902-ba-ala-intersection-problem.md)
and [windows](20260902-diophantine-separator-theorems.md) of the repo.
Given any legal prefix, prescribe it. Before each packet put $m$ copies
of a guard in $A\cap\{1,\ldots,8\}$ different from the first and last
digits of $w$. Starting at one-based digit $10^k+2$ put the concatenation
of all $uc$ with $u\in A^k$ in any fixed order. The starting offsets
$10^k+1+i(k+1)$ are in $J_k=[10^k+1,10^{k+1})$ for all large $k$,
since $(k+1)9^k=o(10^k)$. Use only these large $k$. The prescriptions
are compatible by filling gaps with the guard. Packets cannot contain
$w$ since one digit of $w$ is absent from $A$. The prescribed set has
density zero by summing the geometric bound $O(k9^k)$ through level $k$.
The marker $c$ rules out decimal ambiguity. This proves the stated
localized implication within this proof sketch. Taking the union over
positive constants gives the full dimension claim, with no assertion
that one fixed constant attains it.

The result would enlarge the class of **counterexamples to generic
premises** for $\pi$. The constructed numbers deliberately omit $w$.
It supplies neither an occurrence in $\pi$ nor a new obstruction to
the cardinality of its recurrent digit set.

## 7. Reproduction and limits

Run the following from the repository root with Python 3.10 or later.

~~~text
python workflows/experiments/verify_digit_bound.py
python workflows/experiments/p1_cluster_audit.py
~~~

The first program supplies the finite inequality used for one missing
digit. The second checks the rational majorants and exercises the
signed cluster expansion, endpoints and prescribed positions on small
alphabets. Its enumerations have label `experiment`. Neither program checks
the passage to infinite measures. In particular, §3 uses the complete
modulus Weil bound, and §4 needs a common frequency across descendants
and a bounded number of conditional profiles. An arbitrary sparse
subshift of lower dimension need not satisfy the two strict exponent
tests there. The argument does not assert P1′ in that generality.
