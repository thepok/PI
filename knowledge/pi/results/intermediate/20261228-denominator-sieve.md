# A denominator sieve for the modified Salikhov integrals

**Label** — `proof sketch`. There is an explicit sequence of positive
integers $u_n$ for large $n$, given by a single rational-function
coefficient. If only three adjacent decimal pairs recur in $\pi$, then
eventually the last $\lfloor3.2n\rfloor$ decimal places of $u_n$ belong
to a list of size at most $10^{3.114n}$. The list needs **no fractional digits of
$\pi$**. With the first $\lfloor1.3n\rfloor$ fractional digits given,
a similar test handles every two-digit alphabet, even with both loops.
Two consecutive coefficients suffice to remove the prescribed prefix
from this last test.
With $3n$ digits given it handles every three-digit alphabet.

The list construction uses integer and rational operations. It never uses
the actual approximant numerator, its residue or the integral error sign.
The integer part is fixed to 3. Sparsity of the list is a counting
theorem. Escape of the actual coefficient is a separate **conjecture**.
There is no new recurrent pair claimed here.

## The coefficient and the lists

Unsubscripted logarithms have base ten. Put
$$
 D_n=\operatorname{lcm}(1,\ldots,4n),\qquad
 \Phi_n=\prod_{\substack{p\ \mathrm{prime},\ p>\max(5,\sqrt{3n})\\
                       1/2\le\{n/p\}<2/3}}p,\qquad F_n=D_n/4^n .
$$
Define $H(w)=25(w-1)^4+6(w-1)^2+1$ and
$$
 u_n=\frac{(-1)^n 2^{1-\lfloor 5n/2\rfloor}}{\Phi_n}
        [w^{3n}]\frac{(w-1)^{2n}H(w)^{2n}}{(2-w)^{3n+1}}.          \tag{1}
$$
In particular this coefficient can be specified independently of any
approximation to $\pi$. For a concrete version take
$$
 A=3.307,\quad W=5.86,\quad C=1.19,\quad
 V=10^{\lfloor An\rfloor},\quad L=\lfloor Wn\rfloor.
$$

Use closed decimal cells of width $10^{-L}$ in $[3,4]$, labeled by the
$L$ fractional places at the left endpoint (integer part 3). Let
$\mathcal K$ be one of the following families.

| Test | Allowed fractional digits of the cell | $a$ | $d$ |
|---|---|---:|---:|
| Isolated digit | Anything for the first $\lfloor\sqrt n\rfloor$ places. Thereafter one fixed pair of digits with one specified member never doubled. Take the union over these choices. | 0 | $\log_{10}((1+\sqrt5)/2)$ |
| Two digits | A given prefix of $\lfloor1.3n\rfloor$ places followed by any word on some alphabet of size two. | 1.3 | $\log_{10}2$ |
| Three digits | A given prefix of $3n$ places followed by any word on some alphabet of size three. | 3 | $\log_{10}3$ |

For any modulus $M$ put $v\bmod M$ on the list if $1\le v\le V$
and there are integers $r,s$ with
$$
       s\mid v,\quad s\ge10^{Cn},\quad (r,s)=1,\qquad
       \operatorname{dist}\left(\frac{r}{F_ns},I\right)\le10^{-L}
                \quad\text{for some }I\in\mathcal K.               \tag{2}
$$
The integer lift $v$ is **also** varied in forming this list.
All the alternatives for $r$ in (2) are used, including those for which
the resulting numerator would have no connection with the integral.

| Test | Eventual upper bound for list size | Example $M$ |
|---|---:|---:|
| Isolated digit | $10^{3.114n}$ | $10^{\lfloor3.2n\rfloor}$ |
| Two digits | $10^{3.262n}$ | $10^{\lfloor3.28n\rfloor}$ |
| Three digits | $10^{3.254n}$ | $10^{\lfloor3.28n\rfloor}$ |

**Label** — `conjecture`. The actual $u_n\bmod M$ escapes the first
list at arbitrarily large $n$ with the displayed modulus. This implies
at least four recurrent adjacent pairs. For either prefix test use the
actual prefix of $\pi$. Arbitrarily late escapes imply respectively
three or four recurrent digits. Each prefix test examines only the
unknown suffix through (2). The bound on its list size is uniform in
the given prefix.

## Why these are denominators for actual $\pi$

**Label** — `proof sketch`, using
[Zeilberger and Zudilin, Part II, (1)–(4), Lemma 3 and Propositions 1–2](https://arxiv.org/pdf/1912.06345v2#page=4)
and the [two-adic companion calculation](20260906-salikhov-mod5-support.md#linear-depth-two-adic-companion-divisibility).
Here is the normalization, including why the power of four survives in
the test even when the fraction is reducible.

Write $t_n=\lfloor5n/2\rfloor$ and take
$$
 R_n(x)=\frac{5x^{2n}(x^4+6x^2+25)^{2n}}{(25-x^2)^{3n+1}},\qquad
 I_n=i(-1)^{n+1}\int_{-1-2i}^{-1+2i}R_n(x)\,dx=a_n+b_n\pi .
$$
The coefficient $A_{n,0}$ of $(x+5)^{-1}$ at $-5$ equals the
coefficient extracted in (1), by $x=5(w-1)$. The logarithmic term is
$b_n=(-1)^n A_{n,0}/2$. Write $q_n=2^{2-t_n}b_n$ and
$c_n=2^{2-t_n}a_n$. Lemma 1 gives $q_n\in\mathbb Z$.
Lemma 3 gives $\Phi_n\mid A_{n,0}$. Since $\Phi_n$ is odd,
$u_n=q_n/\Phi_n$ is integral. With $B_n=D_n/\Phi_n$, Proposition 1
gives $P_n=-B_nc_n\in\mathbb Z$ and
$$
 D_nu_n\pi-P_n=2^{2-t_n}B_n I_n.                                 \tag{3}
$$

For clarity, the local argument for $4^n\mid P_n$ is short. Work
over $\mathbb Q_2(i)$ with $v_2(2)=1$. Set
$\alpha=-1-2i$, $x=\alpha+4it$, $u=2i/(2-i)$ and $v=-2i/(3+i)$.
The integrand including $dx/dt$ and its prefactor becomes
$$
 \frac{5(-1)^n2^{6n}}{(7-i)^{3n+1}}\,t^{2n}(t-1)^{2n}
 \frac{(\alpha+4it)^{2n}(-1+2it)^{2n}(-1-2i+2it)^{2n}}
      {(1+ut)^{3n+1}(1+vt)^{3n+1}} .
$$
The front factor has valuation $(9n-1)/2$. The remaining coefficient
of $t^j$ has valuation at least $\max(0,(j-4n)/2)$ since
$v_2(u)=1$, $v_2(v)=1/2$. Integrate the power series termwise at
$t=1$. The logarithmic part of the partial fraction primitive now
vanishes. Indeed its two endpoint ratios lie in $1+\mathfrak m$ and
their product is $i$, whose two-adic logarithm is zero. The
nonlogarithmic endpoint difference is the same rational $a_n$.
The division by $j+1$ therefore gives
$v_2(a_n)\ge (9n-1)/2-\log_2(4n+1)$, since the linear growth beyond
$4n$ dominates the further logarithmic loss. Thus
$v_2(c_n)\ge 2n+1-\lfloor\log_2(4n+1)\rfloor$. The power of two in
$B_n$ exactly compensates the floor since $4n+1$ is odd and greater
than one. This proves the claimed divisibility.

The [source asymptotics, pp. 12–13](https://arxiv.org/pdf/1912.06345v2#page=12)
give $b_n^{1/n}\to\Lambda$ and $\limsup |I_n|^{1/n}=\rho$,
where $\Lambda$ and $\rho$ are the large real root and common
modulus of the small roots of
$108X^3-2359989X^2+138304X-2048$. The prime number theorem and
[(10) of the same paper](https://arxiv.org/pdf/1912.06345v2#page=9)
give $\log D_n/n\to4\log e$ and $\log\Phi_n/n\to\phi$ with
$\phi=(0.64527561\ldots)\log e$. In particular
$$
 \nu=\log\Lambda-\tfrac52\log2-\phi=3.30667043\ldots,\qquad
 \omega=\log(\Lambda/\rho)=5.87027448\ldots,\qquad
 f=4\log e-\log4=1.13511793\ldots .
$$
Thus $u_n=10^{(\nu+o(1))n}$, $F_n=10^{(f+o(1))n}$, and
$|\pi-P_n/(D_nu_n)|\le10^{(-\omega+o(1))n}$.

Reduce $(P_n/4^n)/u_n=r/s$. Then $s\mid u_n$ and
$$
 \left|\pi-\frac{4^nr}{D_ns}\right|\le10^{(-\omega+o(1))n}.       \tag{4}
$$
By the [irrationality exponent two for $\pi$](../negative/20261213-ridout-decimal-separator.md#what-the-literature-adds)
applied with the written denominator $D_ns$,
$$
       \log s/n\ge\omega/2-4\log e-o(1)>1.19 .
$$
See also the [OpenAI curve-period theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean)
and the representation $\pi=4\int_0^1 dx/(1+x^2)$.
This step does not require the numerator $4^nr$ and $D_ns$ to be
coprime. A reduced denominator gives at least as strong a lower
bound on the error. A bounded reduced denominator cannot approximate
$\pi$ with vanishing error.

If only three pairs recur, the eventual directed graph on recurrent
digits is strongly connected. One digit or a deterministic cycle is
impossible for an irrational. Three edges therefore leave exactly two
digits, both cross edges and just one loop. Its tail obeys the first
menu. For either alphabet test the analogous eventual restriction
follows directly by deleting finitely recurring digits. Consequently
the cell of $\pi$ is in the appropriate list of cells for all large
$n$ under the indicated failure hypothesis. Equation (4) makes
$v=u_n$ a witness in (2). This proves the escape implications.

## Counting all possible lifts

Work more generally with $A>\nu$, $W<\omega$ arbitrarily close
to those endpoints. Write $z=(\log S)/n$ in a dyadic denominator
range $S\le s<2S$. Distinct reduced $r/s$ give centers $r/(F_ns)$
separated by $1/(4F_nS^2)$. Each center contributes at most $V/S$
possible $v$. Let $B=f+2z$. The number of centers has base-ten
logarithm divided by $n$ at most
$$
 \begin{cases}
       d(B-a)_+ + o(1),             & B\le W,\\
       d(W-a)+B-W+o(1),             & B\ge W .
 \end{cases}                                                            \tag{5}
$$
For the exact split use $F_nS^2\le10^L$ and its complement.
On the first side cover by decimal cells of depth
$\lfloor\log(F_nS^2)\rfloor=Bn+o(n)$. Each intersects only
boundedly many separated centers. Through the prefix
length there is just one possible prefix in either prescribed test.
Beyond it there are at most a constant times $10^{dj}$ choices for
$j$ further places. In the first test use the Fibonacci count for
avoiding a double, and allow $10^{o(n)}$ for the free initial places.
Enlarging by one fine cell costs only a bounded factor. In the second
case each of the allowed full cells accounts for
$O(1+F_nS^2 10^{-L})$ centers. The two estimates agree up to $10^{o(n)}$
when $B=W+o(1)$, including any discrepancy between the exact
and asymptotic splits.

Add $A-z$ to (5). In the first range the result is decreasing in
$z$ for all three menus, since $2d<1$. In the second it is increasing.
There are $O(n)$ ranges. Thus for the concrete parameters the list
exponent is at most the larger of
$$
 A-C+d(f+2C-a)_+ ,\qquad
 2A+f-W+d(W-a).                                                    \tag{6}
$$
The first numbers are below $2.852,2.784,2.363$, respectively.
The second are below $3.113786$, $3.261815$ and
$3.253685$, respectively. This proves the table, since
projection onto residues can only reduce the count.

Let $A\downarrow\nu$ and $W\uparrow\omega$. With
$\kappa=2\nu+f-\omega=1.87818431\ldots$, every exponent strictly
above
$$
          \kappa+d(\omega-a)
       = 3.1049991\ldots,\quad 3.2539740\ldots,\quad
         3.2476532\ldots                                             \tag{7}
$$
respectively is available by fixing suitable parameters. In natural
logarithms the first threshold is $7.1495247\ldots$. The smallest
possible prescribed prefix cost for an exponential saving **by this
bound** is governed by $d(\omega-a)<\nu-\kappa$. These statements
do not assert optimality among arithmetic tests.

## Several denominator coefficients, one common cell

A stronger test uses only low decimal places of each coefficient.
Fix $k\ge1$. Use $m=n,\ldots,n+k-1$ and replace (2) by simultaneous
tests with $F_m$, one independently chosen lift $v_m$ and fraction
$r_m/s_m$ per index, but **one common cell** $I$. Use the same
$L,V$ at every index. Retain the tuple of $v_m\bmod M$.

Here we may additionally use
[Yu's finite-prime inequality, expanded statement](https://github.com/YinkaiYu/pi-ridout-theorem/blob/cd15c3cb954bcfae74d765b29ef142d2dbb22352/lean/Main.lean#L8-L14)
with numerator prime set $\{2\}$ and empty denominator set.
Its lower bound for the error in (4) is
$4^n(D_ns)^{-2-\epsilon}$ for each fixed $\epsilon>0$.
Consequently $\log s/n\ge(\omega+\log4)/2-4\log e-o(1)>1.45$.
Use $C=1.45$ in this version. All the preceding conclusions for
one index used just exponent two.

Put $K=2A+f-W$ and $t=W-A-f$, so $K=A-t$ and $t<1.45$.
For any **one** cell and one index the dyadic spacing argument gives
$$
     O\big((V/S)(1+F_mS^2 10^{-L})\big)
           \le 10^{(K+o(1))n}
$$
possible lifts, since $z\ge C-o(1)>t$ and $z\le A$.
Thus the tuple list has at most
$$
          10^{(kK+d(W-a)+o(1))n}                                    \tag{8}
$$
entries. The preceding entropy cost for the common cell is paid only
once. For example, with $A=3.307,W=5.86$ the first menu allows
$M=10^{\lfloor2.51n\rfloor}$ for two consecutive coefficients or
$10^{\lfloor2.31n\rfloor}$ for three. A pair with
$M=10^{\lfloor2.8n\rfloor}$ handles **all two-digit tails without
a prefix**, taking $a=0,d=\log 2$. At any fixed $k$, the limiting
exponent **per coordinate** from (8) is
$$
                 \kappa+d(\omega-a)/k .
$$
No distribution law for consecutive coefficients is assumed or proved.

For the two-index examples even $C=1.19$ and exponent two suffice.
Group the dyadic ranges by their smallest $z$. If $z\ge t$ the same
per-cell argument works. Otherwise a coordinate attaining the minimum
restricts the number of possible cells to
$10^{(d(f+2z)+o(1))n}$ by (5), since $f+2t<W$ and each center meets
only boundedly many enlarged cells. Each coordinate has at most
$10^{(A-z+o(1))n}$ lifts per cell by the preceding spacing bound.
Thus these ranges cost at most $2(A-C)+d(f+2C)+o(1)$ in the
exponent, below $2K+dW$ for both $d=\log((1+\sqrt5)/2)$ and
$d=\log2$ at the displayed parameters.

## What sparsity means

There is a distinction between the modulus size and the number of
plausible denominators for one real. We give a calibration that
also respects the prescribed prefix. It makes no randomness assumption
about (1).

Let $x$ vary in $[3,4]$ with Lebesgue measure. Take a dyadic range
$U/2<v\le U$, with $U=V/2^j\ge 10^{3.305n}$, $j=0,1,\ldots$.
These ranges include every $u_m$ for large $n$. Write $A'=(\log U)/n$, $t'=W-A'-f$ and $K'=A'-t'$.
For each tested $m$ put $X_m=F_m x\bmod1$ and take
$\epsilon_m=UF_m 10^{-L}/8=10^{(-t'+o(1))n}$. Call $v$ in this range
admissible here if $\|vX_m\|\le\epsilon_m$. The associated rational
is within $10^{-L}/4$ of $x$. Almost surely for all large $n$ there
are $\asymp U\epsilon_m$ such $v$. Indeed $X_m$ has bounded density.
Apply Dirichlet with $Q=\lfloor U/10\rfloor$ to find a reduced
$p/q$ with $q\le Q$, $|qX_m-p|\le1/Q$. The probability that any
$q\le100/\epsilon_m$ works is $O(1/(U\epsilon_m))$, summable.
Thereafter on each full consecutive block of $q$ indices the
points lie within $1/Q$ of a translated uniform grid. Counting full
blocks and allowing one more for the remainder proves the assertion.
All these estimates have uniform exponential margins over the $O(n)$
dyadic ranges. The actual $u_m$ in its range satisfies the
admissibility condition for $x=\pi$ by (4) and $W<\omega$.

For a **single index**, for almost every $x$ all but an exponentially
small fraction of the admissible $v$ escape the displayed lists, with
the specified prefix now that of $x$. Indeed for fixed $v$ and a
uniform point in a fixed prefix cell of length $10^{-\lfloor an\rfloor}$,
admissibility has probability $O(\epsilon_n)$, since
$vF_n10^{-\lfloor an\rfloor}\to\infty$ for all three choices.
A list of size $B$ has at most $B(1+U/M)$ possible lifts. Averaging
over prefixes bounds the expected number of admissible lifts on the
list by $O((B/M)U\epsilon_n)$. The table makes $B/M$ exponentially
small. Apply Markov's inequality and Borel–Cantelli.

Even the **two-index** examples without prefixes have this calibration
for pairs of admissible lifts. Write $F_{n+1}/F_n=b/a$ with positive
integers $a,b=10^{o(n)}$, since $D_{n+1}/D_n\le(4n+4)^4$.
Then $Y=F_n x/a\bmod1$ has bounded density. For fixed $u,v$ in the
two ranges, the probability of both hits is
$$
 \ll \epsilon_n\epsilon_{n+1}
       +\max(\epsilon_n,\epsilon_{n+1})
          \frac{\gcd(au,bv)}{\max(au,bv)} .
$$
For uniform $Y$, condition on the phase at the larger frequency.
The other phase runs over a translated uniform mesh with the indicated
spacing. The bounded density only changes the constant. The sum of
the gcd ratios over **all** $u,v$ is at most
$\min(U_1,U_2)10^{o(n)}$, where $U_1,U_2$ are the respective
upper endpoints. Indeed $\gcd(au,bv)\le ab\gcd(u,v)$ and the sum of
$\gcd(u,v)$ is at most $\sum_{h\le\min(U_1,U_2)}h(U_1/h)(U_2/h)$.
Sum the first term only over the $O(BU_1U_2/M^2)$ lifts of the tuple
list. Divide by $U_1U_2\epsilon_n\epsilon_{n+1}$. The resulting bound is
$O(B/M^2)+O(1)/\min(U_1\epsilon_n,U_2\epsilon_{n+1})$ up to
subexponential factors, exponentially small again. Apply the same
summability argument over all pairs of ranges.

On the other hand, there are genuine three-pair controls for which
every such admissible lift belongs to the first list. For
example take a typical real in $[3,4]$ formed by independent unbiased
blocks $11,12$, using the [finite-prime packing argument](../negative/20261213-ridout-decimal-separator.md#packing-argument).
It has the same numerator-prime inequality as used above. For such
an $x$, $\|h F_m x\|\ge 10^{-(4\log e+o(1))n}/h$ uniformly for
$1\le h\le U$, by applying that inequality to $4^m p/(D_mh)$
with $p$ nearest to $h F_m x$. Thus the denominator $q$ in the
Dirichlet argument is at least $10^{(A'-4\log e-o(1))n}$, larger
than $100/\epsilon_m$. This gives the same order of admissible
counts. The same count of admissible $v$ holds for $x=\pi$ itself
by the cited finite-prime inequality. Membership of those $v$ on the
first list is a separate question for $\pi$.
For the control, reducing the numerator over $v$ gives $s\ge10^{1.45n}$
by the same inequality at error $10^{-L}$ for the concrete $W$.
All the approximants lie in the enlarged common cell of $x$.
This also gives the lower floor $10^{(kK+o(1))n}$ for the number
of **unprojected** tuples for the first menu, so the limiting
per-coordinate cost $\kappa$ as $k$ grows cannot be lowered by
counting unprojected lifts alone. For this last bound use $U=V$, so $A'=A+o(1)$.

There are also many admissible lifts on the **first** list even for
almost every $x$. To see this take a fixed control $y$ as above and
$U\le V$. Let $S$ be its admissible set at one index $m$, so
$|S|\asymp U\epsilon_m$. For uniform $Y$ on the circle, the count
of $v\in S$ with $\|vY\|\le\epsilon_m$ has mean $2\epsilon_m|S|$.
The same mesh calculation bounds its variance by
$O(\epsilon_m|S| U^{o(1)})$. Indeed for fixed $u\in S$ the sum of
$\gcd(u,v)/\max(u,v)$ over $v\in S$ is at most twice the number of
divisors of $u$, by grouping multiples of each divisor. The mean is
exponentially large as $A'-2t'>0$. Chebyshev and Borel–Cantelli,
using the bounded density for $Y=F_m x\bmod1$, show that almost
every $x$ eventually shares exponentially many such lifts with $y$.
This holds for each of the $k$ indices, and all their combinations
are on the no-prefix tuple list using the common cell of $y$.
Thus even for a normal real one can select approximants so that the
denominator test always fails. Which approximants arise matters.

These comparisons concern freely varying approximants and fixed
menus. They do not predict the law of (1). In particular no estimate
above rules out its exceptional membership at every large index.

## Exact finite variant

**Label** — `experiment`. Run
`python workflows/experiments/pi_denominator_menus.py`.
Take the actual $u_9$, the prefix $3.141$, $L=52$ and the smaller
tolerance $10^{-52.74}$. The first menu gives
$90\,\mathrm{Fib}_{51}=1{,}832{,}850{,}996{,}660$ labelled suffixes of
length 49, including repetitions across menus. None has a closed
cell within this tolerance of **any** $4^9r/(D_9u_9)$. This includes
all denominators $s\mid u_9$ and uses no lower cutoff for $s$.
Machin bounds certify a hit for $\pi$ itself with reduced
$s=73924563779808386297046605053$. This checks one exact lift
with a supplied prefix. It does not show escape from the projected
list with its arbitrary lifts, initial digits and larger tolerance.

For a left endpoint $X/10^L$, let $A_*=D_nu_n$,
$M_*=4^n10^L$ and $R_*=\lfloor A_*10^{L-5.86n}\rfloor$.
The test is exactly $-R_*\le r M_*-A_*X\le A_*+R_*$.
The program splits the suffix into two halves, sorts the residues
of the second half and searches the resulting cyclic interval for
each first half. It checks adjacency at the join and compares small
instances with complete enumeration.

After just $3.14$ an explicit $8,4$ menu avoiding $44$ admits even
irrational continuations at this precision. With `--n 8 --k 3`,
15 labelled cells pass and the actual $\pi$ fails the accuracy
requirement. Thus neither the prefix nor the onset of the asymptotic
bound can be taken for granted. The [continuation test](20261228-denominator-continuations.md)
uses longer prefixes to examine every word on much larger grids.
