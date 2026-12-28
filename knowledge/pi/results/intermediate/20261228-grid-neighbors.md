# Long runs of Salikhov grids without near neighbors

**Label** — `proof sketch`. Put
$$
 D_n=\operatorname{lcm}(1,\ldots,4n),\quad
 \Phi_n=\prod_{\substack{p>\max(5,\sqrt{3n})\\
                 1/2\le\{n/p\}<2/3}}p,\quad
 q_n=2^{2-\lfloor5n/2\rfloor}b_n,\quad
 A_n=D_nq_n/\Phi_n,
$$
where $p$ runs over primes and $a_n+b_n\pi=I_n$ uses the
[modified Salikhov normalization](20260906-salikhov-mod5-support.md#source-and-normalization).
Write $Y_n=\log_{10} A_n$, $X_n=Y_n-n\log_{10}4$,
$L=\lfloor5.86n\rfloor$, $k=\lfloor\sqrt n\rfloor$.
A candidate is an integer $r$ for which $x=4^n r/A_n$ is within
$10^{-5.86n}$ of a closed decimal prefix interval of depth $L$.
After the first $k$ digits the prescribed prefix uses some ordered
pair of distinct digits $a,c$ with no consecutive $c$'s. Different
candidates can use different menus and initial prefixes.

For any fixed positive integer $B$ there are arbitrarily late, arbitrarily long runs
of consecutive $n$ on which **distinct candidates differ by more than
$B$ in grid index**. In fact their difference cannot equal $v10^s$
for integers $1\le |v|\le B$, $s\ge0$, $|v|10^s\le 10^{X_n-k}$.
For a fixed integer part and a fixed initial $k$-digit prefix,
the number of distinct rational candidates (also after reduction)
on these runs is
$$
      O\big(\varphi^{X_n-k}B^{-\log_{10}\varphi}\big),
      \qquad \varphi=(1+\sqrt5)/2,
$$
with an absolute constant for $n$ sufficiently large depending on $B$.
In particular it is $o(\varphi^{X_n-k})$ along a subsequence.
The argument below gives a further test even for a **single**
candidate, using affine combinations of its shifted numerator residues.
The [simultaneous grid argument](20261228-grid-rigidity.md) instead
keeps one real fixed over a much longer interval of indices. Here
even the real being tested can vary from one index to the next.

## Two irrational steps on constant runs

The [divisibilities and asymptotics of Zeilberger and Zudilin](https://arxiv.org/pdf/1912.06345#page=9)
(Lemma 3 and Propositions 1–2) give $q_n/\Phi_n\in\mathbb Z$,
$A_n\in\mathbb Z$ and $P_n=-D_n2^{2-\lfloor5n/2\rfloor}a_n/\Phi_n\in\mathbb Z$.
Here $P_n/A_n=-a_n/b_n$ is unreduced. The
[companion valuation](20260906-salikhov-mod5-support.md#linear-depth-two-adic-companion-divisibility)
and $v_2(D_n)=\lfloor\log_2(4n)\rfloor$ give $4^n\mid P_n$.
With $\Lambda=21851.691396\ldots$ the real root of
$108x^3-2359989x^2+138304x-2048$, the prime number theorem and
their (10) give
$$
 \lim Y_n/n=(4-0.64527561\ldots+\log\Lambda-\tfrac52\log2)/\log10
           =5.043848\ldots,\qquad X_n/n\to4.441788\ldots .
$$
Here $\log$ without subscript is natural. By their
[Proposition 2](https://arxiv.org/pdf/1912.06345#page=12),
$|P_n/A_n-\pi|<10^{-5.87n}$ eventually, since the base-ten logarithm
of the ratio of $\Lambda$ to the nonreal root modulus is
$5.87027\ldots$.

We need a consecutive ratio, stronger than a root limit. Use the
[published recurrence and initial values](https://sites.math.rutgers.edu/~zeilberg/tokhniot/oSALIKHOVpi3.txt)
$\sum_{j=0}^3 P_j^*(n)b_{n+j}=0$, denoting its four polynomial
coefficients by $P_j^*$ to avoid confusion with numerators.
The source uses $-I_n/5$, so its initial conditions are multiplied
by $-5$ for $I_n$. The signs of the four polynomial coefficients are $-,+,-,+$. As checked in the
[local recurrence calculation](20260906-salikhov-mod5-support.md#signed-asymptotic-for-the-actual-integral),
all coefficients of $-10^4 P_2^*-P_1^*-10^8P_3^*$ are positive.
Thus $b_0=1/4,b_1=1196,b_2=18662336$ give inductively
$R_n=b_{n+1}/b_n>10^4$ for $n\ge1$. Dividing the recurrence by
$P_3^*(n)b_{n+2}$ gives
$$
 R_{n+2}=\frac{2359989-138304/R_{n+1}
                    +2048/(R_{n+1}R_n)}{108}+o(1).
$$
Indeed the leading coefficients are proportional to those of the
cubic. The displayed map on $[10^4,\infty)^2$ is bounded with
sum of absolute partial derivatives below $1/1000$. Since it fixes
$(\Lambda,\Lambda)$ in the sense that the output there is $\Lambda$,
taking the limsup of $|R_n-\Lambda|$ forces it to vanish.

Consequently $q_{n+2}/q_n\to\Lambda^2/32$. On any runs where $D_n,\Phi_n$ are constant the
increments from $n$ to $n+2$ of $Y_n,X_n$ are respectively
$$
         \omega_Y=\log_{10}(\Lambda^2/32),\qquad
         \omega_X=\log_{10}(\Lambda^2/512)
$$
up to $o(1)$ as the starting index tends to infinity. Both are
irrational. The cubic is irreducible modulo 11 by testing its
eleven arguments, so no positive power of $\Lambda$ is rational,
since the conjugate roots have unequal moduli to $\Lambda$.

## Making both integer factors constant

For **every** fixed $J$ there are arbitrarily large $N$ for which
both factors are constant on $N-J\le n<N$. In fact one may use
$N=A t^M$ for fixed positive integers $A,M$ and every sufficiently
large integer $t$.

Consider the step from $n-1$ to $n$ inside this run. A change of
$D_n$ requires a prime power among $4n-i$ for $0\le i\le3$.
A prime crossing the lower cutoff of $\Phi_n$ has
$p^2\in(3n-3,3n]$. Otherwise a change of membership requires
$p>\sqrt{3(n-1)}$ to divide one of $2n-1,3n-1,3n-2$.
Indeed a wrap of $n\bmod p$ is outside the interval on both
sides, and at the two interior boundaries the new residue is
$\lceil p/2\rceil$ or $\lceil 2p/3\rceil$. In particular the
upper bound $p\le2n$ needs no separate test.

All numbers listed, including $3n,3n-1,3n-2$ for the square cutoff,
are a finite list $a_iN-c_i$ with $a_i,c_i>0$ since $n<N$.
Choose pairwise coprime squarefree $d_i$ with
$\phi(d_i)/d_i<1/2$, using disjoint batches of primes and divergence
of the sum of prime reciprocals. Here $\phi$ is Euler's totient.
Take $M=2\prod_i d_i$. For each prime dividing any $a_i c_i$,
choose the nonnegative valuation of $A$ by CRT to equal
$v_p(c_i/a_i)\bmod d_i$ for every $i$. Use no other primes.
Then $Aa_i/c_i=w_i^{d_i}$ for some positive rational $w_i$ and
$$
 a_i N-c_i=c_i\prod_{e\mid d_i}\Phi^{\rm cyc}_e(w_i t^{M/d_i}),
$$
where $\Phi^{\rm cyc}_e$ is the cyclotomic polynomial. Each factor
has positive degree at most $M\phi(d_i)/d_i<M/2$. After clearing
fixed denominators every prime divisor is therefore $o(\sqrt N)$.
Also there are at least two relatively prime polynomial factors over
$\mathbb Q$ for each $i$, since distinct cyclotomic polynomials have
no common roots. Their integral versions have bounded gcd at every
$t$ by Bézout. If the original integer were a prime power, each
factor, apart from a divisor of a fixed denominator-clearing
constant, would have to be a power of that prime. Two such growing
factors contradict the gcd bound. This excludes every change above.

It follows that for **any** two compact null sets on the circle
there are arbitrarily late, arbitrarily long runs on which $X_n,Y_n$
modulo one each stay a fixed positive distance from their respective
sets (the distance may depend on the requested length). To see this,
fix a requested length $l$. In each coordinate forbid the $l$ translates
corresponding to offsets $0,\ldots,l-1$ from an even starting index.
These limiting offsets are fixed since the one-step increments use
$R_n\to\Lambda$ and the parity of $n$. Enlarge the union in each
coordinate by a small closed neighborhood of measure below $1/4$.
An irrational rotation spends less than $1/3$ of every sufficiently
long orbit segment there, uniformly in its initial point. This follows
by majorizing the indicator by a continuous function of integral below
$1/3$ and approximating by trigonometric polynomials, whose nonconstant
averages tend uniformly to zero by the geometric sum. Thus some even
start avoids both neighborhoods. Choose $J$ first large enough for
those finitely many two-step trials and their $l$ offsets, then take
$N$ large in the construction. All the accumulated errors are $o(1)$
since $J$ is now fixed.

For each fixed choice of the sets and $l$, this produces
$\gg T^{1/M}$ disjoint successful runs below $T$ for large $T$,
since consecutive values of $At^M$ eventually differ by more than
$J$. One may even prescribe either sign of $\pi-P_n/A_n$ at the
first index of each run. Indeed the
[signed asymptotic and irrational phase](20260906-salikhov-mod5-support.md#signed-asymptotic-for-the-actual-integral)
give the sign of $\cos(n\theta+\psi)+O(1/n)$ with $\theta/\pi$
irrational. On the even trials an open arc with the desired signed
cosine greater than $1/2$ has limiting frequency $1/3$, uniformly
in the initial phase. Take neighborhoods and majorants in the two
other coordinates with integrals below $1/10$ each. The same
union bound works without any joint independence assumption.

## From phases to candidates

Let $K$ be the union over the 90 menus of the images in $[0,1]$
of infinite fractional strings with no consecutive $c$'s. Include
$0.999\ldots=1$ when allowed. It is compact, covered by
$O(\varphi^d)$ intervals of length $10^{-d}$ at every depth $d$,
by counting binary words without adjacent ones. For a candidate $x$
and any $k\le j\le L$,
$$
               10^j x\in\mathbb Z+K+[-2,2]10^{j-L}.             \tag{1}
$$
Extend its witnessing prefix by the repeated digit $a$ and shift.
This also handles ambiguous endpoints.

For two candidates let $h>0$ be their index difference.
If $h=v10^s\le 10^{X_n-k}$, $1\le v\le B$, put
$j=\lceil X_n-\log_{10} h\rceil$. Then $k\le j\le X_n+1$, so
$$
   10^{j-X_n}h\in[1,10)\cap(\mathbb Z+K-K+o(1)).
$$
The compact set $F=(\mathbb Z+K-K)\cap[1/2,11]$ is null since
$\varphi^2<10$. Hence $X_n$ modulo one is within $o(1)$ of
$\bigcup_{v=1}^B(\log_{10}v-\log_{10}F)\bmod1$.
Avoid this compact null set as above. For the count use prefixes
through $d=\lceil X_n-\log_{10}B\rceil+1$. The diameter of each
thickened $d$-cell is smaller than $B10^{-X_n}$, so it contains at
most one candidate. There are $O(\varphi^{d-k})$ such cells.

## A test on individual numerators and their affine combinations

Fix $B$, a coefficient bound $C$ and a run length. We can choose
the runs above and a fixed number $R$ of leading digits depending
on those three choices with the following property. Take $1\le t\le4$
candidates $x_i=4^nr_i/A_n$ (repetitions allowed), integers
$|c_i|\le C$, and arbitrary integer shifts $k\le e_i\le0.80n$.
For any integer $z$ put
$$
 h=\left|4^n\sum_i c_i10^{e_i}r_i-zA_n\right|,\qquad 0<h\le A_n.
$$
Among the first $R$ significant decimal digits of $h$, padding
with trailing zeros as needed, there are at least
**7, 4, 3, 2 distinct digits** for $t=1,2,3,4$ respectively.
In particular the test applies to either nonzero residue sign.

Indeed set $j=\lceil Y_n-\log_{10}h\rceil$. Then $0\le j\le Y_n+1$
so $e_i+j\le L-\Omega(n)$. By (1), $10^{j-Y_n}h\in[1,10)$ is
within $o(1)$ of
$$
 F_c=\left(\mathbb Z\pm\sum_i c_i K\right)\cap[1/2,11].
$$
Write $m_t=6,3,2,1$ respectively and let $M_t\subset[1,10]$ be
the compact set of mantissas using at most $m_t$ distinct digits
in an infinite decimal representation starting with a nonzero digit.
Include limits such as $9.999\ldots=10$. If the first $R$ digits
fail the test, the mantissa of $h$ is within $10^{1-R}$ of $M_t$
by repeating the last digit. Each set
$$
        (\log_{10} M_t-\log_{10} F_c)\bmod1
$$
is compact null, since at mesh $10^{-d}$ the covering cost is
$O_C((m_t\varphi^t)^d)$ and $m_t\varphi^t<10$ in every case.
These are finitely many sets. Use their union for $Y_n$ in the
rotation argument and choose $R$ large enough for the resulting
positive clearance. The quantifiers here fix $B,C$ and the requested
run length before $R$ and the infinite choice of runs.

### Consequence if the original digits have only three recurrent pairs

In that case the late decimal digits use one of the menus by strong
connectivity and irrationality. Hence $r=P_n/4^n$ is a candidate for
all large $n$. For this candidate alone the last test holds even for
$$
 k\le e_i\le5.86n,\qquad v=\sum_i c_i10^{e_i}\ne0,
$$
and each of the residues of $vP_n$ and $-vP_n$ modulo $A_n$
is nonzero. To see it use
[the tail estimate (3)](20261228-cauchy-rank.md#arithmetic-estimate-at-the-actual-tails)
on the bounded-height linear polynomial
$\sum_i c_i X_i-m$ at $X_i=\{10^{e_i}\pi\}$, with $m$ the nearest
integer to their weighted sum. Its value is nonzero by irrationality,
so $\|v\pi\|\ge10^{-o(n)}$ uniformly. The error
$|v|\,|P_n/A_n-\pi|$ is exponentially small. Thus $h/A_n\ge10^{-o(n)}$
and $j=o(n)$. Apply (1) directly to $\pi$ at $e_i+j$, where
the eventual mask holds with no upper cutoff, and transfer back
with error $O_C(10^{5.86n+j-5.87n})=o(1)$. This gives the same
compact obstruction as before.

Decimal shifting alone supplies more candidates if integer parts
are free. Under the same hypothesis $10^s P_n/4^n$ is a candidate
index for $1\le s\le0.005n$, by the error bound above. Its distance
from $P_n/4^n$ exceeds $10^{X_n}$, already outside the exclusion
range. The tests do not force a nearby second candidate or a
violation for the actual numerator. In particular no fourth
recurrent pair follows.
