# Binary precision of the Salikhov approximants in density

**Label** — `proof sketch`. Use the
[modified Salikhov normalization](20260906-salikhov-mod5-support.md)
$$
 I_n=a_n+b_n\pi,\qquad
 (c_n,q_n)=2^{2-\lfloor5n/2\rfloor}(a_n,b_n),\qquad
 -a_n/b_n=P_n/Q_n
$$
with the last fraction reduced and $Q_n>0$. Write $v=v_2$,
$v(2)=1$, $s=s_2$ for binary digit sum and $v(0)=+\infty$.

For uniform integers $1\le n\le X$ the two errors
$$
                 E_n=v(q_n)-s(3n),\qquad
                 J_n=v(c_n)-2n+s(n)
$$
converge jointly in distribution to finite integer-valued random
variables. This also holds for any fixed finite list of shifts,
using the same Haar-random two-adic integer for all the shifts.
In particular both errors are tight. With probability tending to one
$$
 Q_n\text{ is odd},\qquad
 v(P_n)=2n-s(n)-s(3n)+J_n-E_n .
$$
Consequently, in natural density,
$$
 v(q_n)=(1/2+o(1))\log_2 n,\qquad
 v(P_n)=2n-(1+o(1))\log_2 n.                                 \tag{1}
$$
The fluctuation of $v(q_n)$ about $\tfrac12\log_2 X$ divided by
$\sqrt{(\log_2 X)/4}$ tends in law to the standard normal, as does
that of $v(P_n)$ about $2n-\log_2 X$ divided by
$\sqrt{(2/3)\log_2 X}$.

The tightness and (1), including oddness of $Q_n$ with probability
tending to one, also hold in **every fixed regular language of
base-five indices** sampled uniformly among accepted words of
length $L$, along lengths where their number is at least
$\exp(\eta L)$ for some fixed $\eta>0$. Leading zero padding is
allowed. In particular this covers $5\nmid q_n$ by the
[modulo-five automaton](20260906-salikhov-mod5-support.md)
and the family $36+\sum_{j=3}^{L-1} d_j5^j$, $d_j\in\{1,2\}$.
No normal limit is claimed on these restricted populations.

See the [joint result](20261228-salikhov-density.md)
for precision at two and five on the same indices.
The estimates concern reduction of the rational pair. They give no
ordered decimal residue or prescribed digit of $\pi$.

## A measurable normalization of the multiplier

Write $n=2t+e$ with $e=0,1$, $a=t+e$, $d=3t+e$. Put
$$
 A_n=\binom{2n}{a}25^d,\qquad F(n)=q_n/A_n .
$$
Since $s(2n)=s(n)$ and $s(3n)=s(d)+e$, the factorial formula gives
$$
                 E_n=v(F(n))-e(1+v(t+1)).                      \tag{2}
$$
We extend $F$ measurably to $\mathbb Z_2$ with its Haar probability.
Taking the residue at $x=5$ in the source integrand via
$x=5\sqrt{1+z}$ gives
$$
 q_n=2^{-\lfloor5n/2\rfloor}[z^{3n}]
         (1+z)^{n-1/2}(32+56z+25z^2)^{2n}.
$$
In fact the integrand times $dx$ becomes $(-1)^{n+1}/2$
times the displayed power series times $z^{-3n-1}dz$, and the
residue is $-2(-1)^n b_n$. Use
$u_{n,h}=\prod_{i=0}^{h-1}(2n-1-2i)/(h!/2^{v(h!)})$,
so $\binom{n-1/2}h=2^{-2h+s(h)}u_{n,h}$. Group the quadratic
factors by choosing $a+k$ nonquadratic terms, of which $j$ are
linear. This gives
$$
 \begin{split}
 F(n)&=\sum_{k\ge0} 25^{-k}
       \prod_{i=1}^{k}\frac{d-i+1}{a+i}\,T_{e,k}(t),\\
 T_{e,k}(t)&=\sum_{j=0}^{2k+e}\binom{a+k}j 7^j
       2^{k+e+s(2k+e-j)}u_{n,2k+e-j}.
 \end{split}                                                    \tag{3}
$$
At positive integers the product vanishes for $k>d$. This is
the normalized version of
[the fixed sieve, (4c)](https://github.com/thepok/PI/blob/b95d2a18790675620c33bb087c45bcfc0b74e5d9/knowledge/pi/results/intermediate/20261017-salikhov-fixed-binary-sieve.md).

On the parity class $e$, $t$ is Haar in $\mathbb Z_2$. The
binomial polynomials take integral values by continuity, and
$u_{n,h}$ is a unit. Outside the countable set of poles, term $k$
has valuation at least
$$
 k+e-M_k,\qquad M_k=\max_{1\le i\le k}v(a+i),\quad M_0=0.
$$
Indeed at every power of two the numerator interval of length $k$
contains at least as many multiples as the denominator interval
minus one, and only the levels through $M_k$ can lose anything.
Thus $\Pr(M_k\ge k/2)\le k\,2^{-\lceil k/2\rceil}$ for $k\ge1$.
The series converges almost everywhere, and tails beyond $k=K$
have valuation at least $K/2$ apart from probability
$O((K+1)2^{-K/2})$.

For $1\le n\le X$ the same conclusion holds with an additional
$O((\log(2X))^2/X)$ in the exceptional probability. Each
congruence costs at most one extra integer per parity, and
$2^{k/2}\le X+k+1$ is necessary, so only $O(\log(2X))$
values of $k$ enter. The same proof allows any fixed shifts.

It follows that the joint laws of
$(n,F(n+j_1),\ldots,F(n+j_l))$ converge weakly on
$\mathbb Z_2\times\mathbb Q_2^l$ to those of the corresponding
Haar functions. For fixed truncation this follows from uniform
residues modulo every fixed power of two and continuity off a
finite null set. The tail bounds let the truncation grow, for
example by first testing bounded Lipschitz functions. In particular
any fixed polynomial identities on these variables valid at all
large integers pass to Haar almost everywhere. Rational identities
can be cleared if the denominator polynomials have only finitely
many zeros on each parity class.

## Excluding a positive measure zero set

Write $B_n=2^{\lfloor5n/2\rfloor-2}A_n$, so $b_n=B_nF(n)$.
The ratio $B_{n+1}/B_n$ is nonzero rational in $n$ on each parity,
explicitly
$$
 2^{2+e}25^{1+e}
 \frac{(2n+2)(2n+1)}{(a+1)^{1-e}(d+1)(d+2)^e}.
$$
Use the [published recurrence](https://sites.math.rutgers.edu/~zeilberg/tokhniot/oSALIKHOVpi3.txt)
$\sum_{j=0}^3 T_j(n)b_{n+j}=0$. Its four degree-nine leading
coefficients, divided by $2237820$, give
$$
 \chi(X)=108X^3-2359989X^2+138304X-2048 .
$$
The forward transition on three consecutive values is an invertible
matrix of rational functions, with a companion matrix limit at
infinity. For **every** fixed positive $h$, the three evaluations
at $n,n+h,n+2h$ determine the three initial values outside a
finite exceptional set of $n$. Indeed the corresponding determinant
at infinity, evaluated on the basis of geometric solutions, is
a Vandermonde on the $h$-th powers of the three roots of $\chi$.
These powers are distinct. The cubic is irreducible since it has
no root modulo eleven. Its transitive Galois action cannot preserve
an equality class partition of the powers with a class of size two.
If all powers coincide the roots have common absolute value less
than three by their product, impossible by their sum.

For the normalized sequence, each transition between lists of
values is modified on the left and right by invertible diagonal
factors given by ratios $B_{n+j}/B_n$. Thus the same determinant
is a nonzero rational function on each parity. Applying the joint
convergence just proved gives, on a single conull set for all
positive integer $h$, the implications
$$
 F(n)=F(n+h)=F(n+2h)=0\quad\Longrightarrow\quad
 F(n)=F(n+1)=F(n+2)=0\quad\Longrightarrow\quad
 F(n+j)=0\quad(j\in\mathbb Z).
$$
Use the one-step recurrence also backwards and discard the countably
many exceptional translates.

If $\{F=0\}$ had positive Haar measure, its intersection with
its translates by $h,2h$ would have positive measure for all
sufficiently large $h=2^k$. This follows by approximation in
measure by finite unions of residue classes. The set on which
all translates vanish would then have positive measure. It is
invariant under $n\mapsto n+1$, hence conull, since invariance
makes its conditional measure the same in every residue class
modulo $2^j$ for every $j$.

But for $e=0$ the term $k=0$ is one. On $8\mid t$ we have
$M_k=\lfloor\log_2 k\rfloor<k$ for $1\le k<8$. For $k\ge8$
the union with $M_k\ge k$ costs at most
$\sum_{k\ge8} k2^{-k}=9/128<1/8$ under the conditional law
given $e=0$. Thus $F$ is a unit on a set of positive measure.
This proves almost sure nonvanishing. The valuation is continuous
off zero, so (2) gives the claimed integer limiting law for $E_n$.

## The companion has just two exceptional two-adic centers

In fact for a fixed $\alpha\in40+64\mathbb Z_2$ with
$v(\alpha-40)=8$, one has for every $n\ge1$
$$
 J_n=
 \begin{cases}
 2 & n\text{ odd},\\
 1 & n\equiv2\pmod4,\\
 5 & n\equiv4\pmod8,\\
 1+v(n)+v(n-\alpha)&8\mid n .
 \end{cases}                                                    \tag{4}
$$
Here are details including a finite verification rule. Use the
[convergent primitive](20260906-salikhov-mod5-support.md#linear-depth-two-adic-companion-divisibility)
over $\mathbb Q_2(\mathrm i)$ and the
[beta integrals](20261228-salikhov-gcd.md#the-exact-two-part)
in that normalization. Put
$$
 \begin{split}
 W_n(t)&=(1+4\mathrm i t/(-1-2\mathrm i))^{2n}
         (1-2\mathrm i t)^{2n}
         (1+2\mathrm i t/(-1-2\mathrm i))^{2n}\\
       &\qquad{}\cdot(1+u t)^{-3n-1}(1+w t)^{-3n-1},\\
 u&=2\mathrm i/(2-\mathrm i),\qquad
 w=-2\mathrm i/(3+\mathrm i),\\
 H(n)&=\sum_{j\ge0}[t^j]W_n(t)
                  \prod_{i=1}^j\frac{2n+i}{4n+1+i}.
 \end{split}
$$
Here $W_n$ is divided by the unit constant term of the source
series. Thus $a_n$ equals $H(n)$ times the source prefactor
of valuation $(9n-1)/2$, that unit, and
$(2n)!^2/(4n+1)!$ of valuation $-s(n)$. This includes $n=0$
by the same primitive, with $a_0=0$. Consequently
$$
                      v(H(n))=J_n-(3+e)/2 .
$$

On every disc $n=r+64x$, $0\le r<64$, $H$ is a convergent
power series in $x$ on the closed unit disc. Every coefficient
of degree at least two has valuation **strictly above $17/2$**.
To prove this, set $m=\lfloor j/2\rfloor$. The even factors
of the product denominator cancel with the initial
$\lceil j/2\rceil$ numerator factors at cost
$2^{-\lceil j/2\rceil}$. The remaining $m$ numerator factors
are consecutive and the other denominators are odd units with
linear coefficient divisible by $64$. The linear factors of
$W_n(t)$ have $t$-coefficients of valuation at least $1/2$.
For each binomial polynomial of index $l$, its numerator is a
product of $l$ consecutive linear factors in $x$ with slopes
divisible by $64$. Through levels one to six it therefore supplies
at least $\sum_{a=1}^6\lfloor l/2^a\rfloor$ to the valuation
of every coefficient. The uncovered factorial cost is at most
$l/64$. Thus for $j\ge32$ every coefficient in term $j$ has valuation
at least
$$
          -1/2+\lfloor j/4\rfloor+\lfloor j/8\rfloor-j/64
               >17/2 ,
$$
tending to infinity. This also proves the claimed convergence.

For $j<32$, in a coefficient of degree $q\ge2$ selecting $q$
linear powers gains at least $6q$, also for powers from the
reciprocals of odd factors. At a given level $a$ this selection
can remove at most $q$ of the guaranteed multiples from the
binomial products and the remaining $m$ numerator factors.
The sum of the binomial indices is $j$. Thus the valuation is at least
$$
 -1/2+v(m!)+6q-
 \sum_{a=1}^4\min\{q,\lfloor j/2^a\rfloor+\lfloor m/2^a\rfloor\}.
$$
The minimum in $q$ is at two. For $j$ in $0$–$3$, $4$–$7$,
$8$–$15$, $16$–$31$ the respective sums at two are at most
$1,3,5,7$, while $v(m!)\ge0,1,3,7$ respectively. This proves
the coefficient estimate.

The two evaluations $x=0,1$ on each disc are enough. Their
$J$ values, computed directly by the rational recurrence, are
$$
\begin{array}{c|c}
r &(J_r,J_{r+64})\\\hline
\text{odd}&(2,2)\\
2\bmod4&(1,1)\\
4\bmod8&(5,5)\\
8&(9,9)\\
16,24,48,56&(8,8)\\
32&(9,9)\\
0&(+\infty,10)\\
40&(12,10)
\end{array}
$$
For reproduction use the
[exact recurrence evaluator](../../../../workflows/experiments/salikhov_mod5_support_20260906/full_pair.py)
in its own directory.

~~~python
from full_pair import recurrence_sequences
a, _ = recurrence_sequences(127)
def v(x):
    return (x & -x).bit_length() - 1
def J(n):
    return (v(a[n].numerator) - v(a[n].denominator)
            + 2 - 5*n//2 - 2*n + n.bit_count()) if a[n] else None
print([(r, J(r), J(r+64)) for r in range(64)])
~~~

For equal entries the constant term dominates throughout the
disc. Indeed two elements of the same valuation in this field
have difference of strictly larger valuation, since its residue
field has two elements. On the last two discs the linear coefficient
has valuation $17/2$, so
$$
 v(H(r+64x)-H(r+64y))=17/2+v(x-y) .
$$
The root on the first is $x=0$. On $r=40$ divide the function
by $(1+\mathrm i)^{17}$. At nonnegative integral $x$ the resulting
valuation is integral or infinite and its value at zero has valuation
two. Given a residue with valuation at least $k$, the two lifts
modulo $2^{k+1}$ have function values differing by valuation $k$.
Exactly one has valuation above $k$ by the residue field, hence
at least $k+1$ by integrality. Their nested limit is the unique
zero $x_0\in\mathbb Z_2$, with $v(x_0)=2$ by the difference
identity. Set $\alpha=40+64x_0$. It is not a positive integer,
since the [source bounds](20260906-salikhov-mod5-support.md#signed-asymptotic-for-the-actual-integral)
$|I_n|\le4^n$ and $b_n\ge1196\cdot10000^{n-1}$ imply $a_n\ne0$
for $n\ge1$. This gives (4), proving the
claimed joint convergence with (2) since the exceptional centers
have Haar measure zero.

## Fluctuations for the full interval

Put $l=\log_2 X$ and $m=\lfloor l-\log_2 l\rfloor$. The low
$m$ bits are within $O(2^m/X)$ in total variation of independent
fair bits. The omitted high bits of $n$ and $3n$ cost $O(\log l)$.
For a fair input bit $B$ and incoming carry $C$ in multiplication
by three, the output bit is $(B+C)\bmod 2$ and the new carry is
$\lfloor(3B+C)/2\rfloor$. Thus the carry chain on $0,1,2$ has matrix
$$
             M=\tfrac12\begin{pmatrix}1&1&0\\1&0&1\\0&1&1\end{pmatrix}
$$
with stationary row $\pi_0=(1,1,1)/3$. The two centered bits are
$(B-1/2)(1,(-1)^C)$. For real $u,w$ multiply each transition by
$\exp(\mathrm i t(B-1/2)(u+(-1)^Cw))$, giving $M(t)$.
The simple eigenvalue $1$ continues analytically to $\lambda(t)$.
Because $M'(0)\mathbf1=0$, differentiating the eigenvector equation
with normalization $\pi_0 v(t)=1$ gives $\lambda'(0)=0$,
$v'(0)=0$ and
$$
 \lambda''(0)=\pi_0 M''(0)\mathbf1=-(u^2+w^2+2uw/3)/4 .
$$
All other eigenvalues stay strictly inside the unit disc near
zero. The characteristic function obtained from $M(1/\sqrt m)^m$
applied to $\mathbf1$ therefore tends to
$\exp(-(u^2+w^2+2uw/3)/8)$ for every initial carry.
This proves the joint normal law of the digit sums centered at
$l/2$ and scaled by $\sqrt l$, with variances $1/4$ and covariance
$1/12$. The same limit holds conditional on any fixed low bits.

Since $J_n,E_n$ are tight, subtracting $v(q_n)$ from $v(c_n)$
gives a positive number with probability tending to one.
Reduction gives the claimed equality and odd denominator.
For the second normal law use $u=w=1$, giving variance $2/3$.
Replacing $\log_2X$ by $\log_2 n$ changes the centers by a tight
quantity. This proves (1).

## Transfer to regular populations in base five

Here are details avoiding any assumption about independent binary
digits on a thin set. Include the all-zero word if accepted during the conditioning
argument. At the end discard $n=0$, whose probability tends to zero. Read base-five words from low to high by a fixed
deterministic automaton, reversing the language first if necessary.
Call a strongly connected component branching if some vertex has
two internal outgoing edges, counting distinct labels separately.

There is a fixed block length $D$ such that every internal length-$D$
path of a branching component has at least two alternatives including
itself with the same endpoints. Indeed every vertex of such a
component has two different closed walks of the same positive
length, by reaching a branch, taking two distinct closed walks
from that branch in either order, and returning. Take a common
multiple $d$ of all these lengths and of the lengths of simple
cycle components. A sufficiently long path repeats a vertex at
the same time modulo $d$. Remove the intervening segment and
restore its length at the initial vertex by closed walks, with
at least two choices.

With probability tending to one only $O(\log L)$ positions lie
outside branching components, counting the bounded number of
transitions between components as well. To see this, fix the
component sequence, its entry and exit states, connecting edges
and internal lengths. There are polynomially many such records.
Records without branching have only one word each, negligible
by the exponential population assumption. Within each remaining
record, a run of $a$ edges in a simple cycle can be shortened
by $d\lfloor a/d\rfloor$ and those edges inserted at the first
branching component by at least $2^{\lfloor a/d\rfloor}$ choices
of walks. The modified paths recover the original path and the
choices given the record. Thus that record has probability at
most $2^{-\lfloor a/d\rfloor}$. This proves the assertion by
summing over records and taking a sufficiently large logarithmic
cutoff.

Partition into consecutive blocks of $D$ digits. Condition on
the above record, block boundary states, and letters in blocks
not entirely inside branching components. On every retained
record all but $O(\log L)$ blocks are independent uniform choices
from subsets of $\{0,\ldots,5^D-1\}$ of size at least two.
Indeed each internal block has only its endpoints and component
prescribed. Also some consecutive run of these blocks has length
$\gg L$, because the number of components is bounded. All
estimates below are uniform under this conditioning.

### Two-adic approximation

Write $A=5^D$. Some $c>0$ depending only on the language gives
$$
 \sup_a\Pr(n\equiv a\bmod 2^u)\ll2^{-c\min(u,L)}
                    \qquad(u\ge1).                             \tag{5}
$$
Indeed vary $\min(\lfloor u/\log_2 A\rfloor,\text{run length})$
consecutive independent blocks in the long run. After an odd
factor is removed their different values are distinct modulo
$2^u$, giving the bound. The same holds for any fixed shifts.

Every weak subsequential limit of the two-adic index laws is
absolutely continuous with respect to Haar measure. For each
fixed character of exact order $2^u>A$, its average tends to
zero, since every independent block multiplies the absolute
bound by a factor at most $\rho_u<1$. Indeed the positional
multiplier is odd and the block can take at least two distinct
values below $2^u$. Only finitely many block laws and odd
residues occur for fixed $u$. Fourier inversion on each finite
binary quotient shows that every limit is a mixture of uniform
measures on classes modulo $2^{\lfloor\log_2 A\rfloor}$.

For (3), the bad event $M_k\ge k/2$ costs at most
$O(k2^{-c'\min(k,L)})$ by (5), and only $k=O(L)$ can occur.
The discarded records are counted once. Thus along every weakly
convergent subsequence the same truncation proof gives the law
(2), (4) evaluated at the limiting index. Its absolute continuity
ensures that all the exceptional null sets remain null. Compactness
of $\mathbb Z_2$ now implies tightness of both errors along the
whole population. If the limiting residues are known to be
uniform, the full Haar limiting law follows. This is the case
for the displayed two-choice family, by applying the character
argument to single free digits differing by one at every level.

### Binary digit sums on the same population

Put $M=\lfloor L\log_2 5\rfloor$ and $e(x)=\exp(2\pi\mathrm i x)$.
For each fixed nonzero integer $h$ we prove
$$
        M^{-1}\sum_{a=1}^M e(h n/2^a)\longrightarrow0
                       \quad\text{in mean square}.               \tag{6}
$$
For any independent block $Y$, its characteristic function
$|\mathbb E e(tY)|$ is bounded by the maximum $\psi(t)$ over
the finitely many uniform laws on subsets of $\{0,\ldots,A-1\}$
of size at least two. This continuous function is bounded by
one, with equality only if $t$ is rational of denominator below
$A$ modulo one.

Fix $K$. Put $j=\lfloor a\log_A 2\rfloor$ and
$y_a=A^j/2^a=A^{-\{a\log_A2\}}$. For all but $O_K(\log L)$
values of $a$ the $K$ consecutive blocks with indices $j$ through
$j+K-1$ (from zero) are independent. For $b>a$ the corresponding
off-diagonal expectation in (6) is bounded in absolute value by
$$
              \prod_{i=0}^{K-1}\psi(hA^i y_a(1-2^{a-b})).
$$
For fixed $K$ removing $2^{a-b}$ costs $o(1)$ on average by
uniform continuity, since bounded gaps have vanishing proportion.
The diagonal is negligible. By irrationality of $\log_A 2$,
equidistribution bounds the limiting mean square by
$$
            2\int_0^1\prod_{i=0}^{K-1}
                       \psi(hA^i A^{-x})\,dx .
$$
This tends to zero by dominated convergence. Indeed a positive
infinite product would imply
$\|A!\,h A^i A^{-x}\|\to0$ by compactness and the equality
condition on $\psi$. Nearest-integer errors would then multiply
by $A$ eventually, so must vanish, possible at only countably
many $x$.

Apply (6) also with $3h$. Continuous majorants and minorants of
the half circle $[1/2,1)$ and trigonometric approximation show
that $s(n)/M$ and $s(3n)/M$ tend to $1/2$ in probability. Only
boundedly many higher bits are missing. Finally
$\log_2 n/M\to1$ in probability, since a positive fraction of
leading digits all zero would force linearly many prescribed
independent blocks. This proves (1) on the restricted populations
by the same reduction argument.
