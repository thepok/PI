# The nine translates and rank loss in the original digits

**Label** — `proof sketch`, using the [interval-rank theorem](20261227-interval-rank.md).
The [sums of nine decimal shifts](20261227-nine-shifts.md) modulo one are identical for
$x$ and $x+j/9$. The following labels retain the choice of translate.
For $0\le j<9$ put
$$
 x_n^{(j)}=\{10^n(x+j/9)\},\qquad
 d_n^{(j)}=\lfloor10x_n^{(j)}\rfloor,\qquad
 a_n^{(j)}=\lfloor9x_n^{(j)}\rfloor,\qquad
 c_n^{(j)}=d_n^{(j)}-a_n^{(j)} .
$$
Take $x$ irrational. The binary label $c_n^{(j)}$ is one exactly
when the next digit different from $d_n^{(j)}$ is smaller.
Indeed $9x_n^{(j)}=d_n^{(j)}+x_{n+1}^{(j)}-x_n^{(j)}$, so we
are comparing the two tails in lexicographic order.
Thus each maximal run of the same digit has one label throughout.
For a complex parameter $h$ define
$$
 F_{j,h}(n)=d_n^{(j)}-h c_n^{(j)},\qquad
 F_{j,\infty}(n)=-c_n^{(j)} .
$$
In particular $F_{0,h}$ is computed directly on the original digits.
An eventual two-digit alphabet of gap $h>0$ makes $F_{0,h}$ eventually
constant at the lower digit. Conversely if $h$ is finite and $F_{0,h}$ is eventually
constant, irrationality implies that both binary values recur and
$d_n^{(0)}$ has exactly two recurrent digits.

## At most one exceptional direction per translate

Set $x=\pi$. Fix $C>0$ and $0<\epsilon<1$. Use $N$ consecutive
starts $i\le n<i+N$ with $0\le i\le CN$. For a stream $F$ test
the affine rank of
$$
 (1,F(n),\ldots,F(n+k-1))
$$
over $\mathbb C$, calling a direction exceptional if this rank
is less than $k+1$. Uniformly for all sufficiently large $N$,

* If $3k\le(1-\epsilon)N$, each translate has at most one
  exceptional direction in $\mathbb C\cup\{\infty\}$. A finite
  exception is rational. In particular at least **eight of the nine**
  integer gaps $1,\ldots,9$ give full affine rank on the original
  digits.
* If $17k\le(1-\epsilon)N$, either there is a translate with
  **every** direction of full affine rank, or the only exceptional
  direction on **each** translate is $h=1$. In the second case
  the exceptional streams are exactly $a_n^{(j)}$.

The second alternative is genuine. For an irrational tail on two
adjacent digits the $a_n^{(j)}$ are all eventually constant.
The [three-pair control](20261227-sparse-subspace.md) can have
this form while satisfying the arithmetic input. No conclusion
selects the missing direction for $\pi$.

## Finite-state identities

Let $y_n=\lfloor10\{9\cdot10^n x\}\rfloor$ be the digits of $9x$.
The state $a_n^{(j)}$ is the residue of $a_n^{(0)}+j$ in
$\{0,\ldots,8\}$. In particular $\sum_j a_n^{(j)}=36$. With $E$
the forward shift, direct subtraction gives
$$
 9d^{(j)}=(10-E)a^{(j)}+y,\qquad
 9c^{(j)}=(1-E)a^{(j)}+y .
$$
Thus $c_n^{(j)}=\lfloor(a_n^{(j)}+y_n)/9\rfloor$,
$\sum_j c_n^{(j)}=y_n$ and the counts of ones in any two of
the nine binary streams on the same interval differ by at most one.
For this last bound telescope $9(c^{(j)}-c^{(l)})$ and use that
$a_n^{(j)}-a_n^{(l)}$ takes two possible values differing by nine.

Write $u_h=h-1$, $P_h(X)=9+u_h(X-1)$ for finite $h$, and
$u_\infty=1$, $P_\infty(X)=X-1$. Then
$$
               9F_{j,h}=P_h(E)a^{(j)}-u_h y.               \tag{1}
$$
For $x=\pi$, the stream $y$ satisfies the same linear interval-rank
bound as the digits of $\pi$. The proof there applies unchanged
to $9\pi$, since the archimedean coefficient is still an irrational
curve period. In particular a nonzero polynomial of degree below
$m$ cannot send $y$ to a constant on $m+\epsilon N$ consecutive
starts at offsets $O(N)$ for $m=O(N)$, once $N$ is large. Complex
coefficients are allowed since the underlying digit matrices are real.

## Eliminating the label sequences

Suppose $s$ exceptional choices $(j_l,h_l)$ have constants
$\lambda_l$ such that $\sum_l\lambda_l a^{(j_l)}$ is constant.
We only need identities holding at every start. Choose nonzero
polynomials $Q_l$ of degree below $k$ so that
$Q_l(E)F_{j_l,h_l}$ is constant on the tested starts. Put
$$
 Q=\prod_l Q_l,\quad P=\prod_l P_{h_l},\quad
 R=\sum_l\lambda_l u_{h_l}\prod_{p\ne l}P_{h_p}.
$$
Multiply (1) by $\lambda_l Q(E)(P/P_{h_l})(E)$ and sum.
The state contribution is constant, and each left side uses at most
$(s-1)(k-1)+(s-1)=(s-1)k$ extra shifts of its tested constant.
Hence $(QR)(E)y$ is constant on the first $N-(s-1)k$ starts.
Since $\deg(QR)\le sk-1$ if nonzero, we must have $R=0$
when $(2s-1)k\le(1-\epsilon)N$.

For two exceptions on the same translate take weights $1,-1$.
The rational functions $u_h/P_h$ are all distinct, so the two
directions must coincide. Since the affine minors have rational
coefficients in $h$, a unique finite exception is rational. Indeed
at least one such minor is a nonzero polynomial and every conjugate
of a common root is a common root.

For one exception on each translate take all weights one. Then
$\sum_l u_{h_l}/P_{h_l}=0$. Each nonzero summand is
$1/(X-z)$ for some $z$, with residue one even at the infinite
direction. Equal poles add and no pole can cancel. Thus every
$u_{h_l}$ is zero, proving the second assertion.

## What an actual two-digit tail does under all nine translations

Suppose some translate has exactly two recurrent digits. Renumber
the translates cyclically to make this one $j=0$. On a tail write
$d_n^{(0)}=a+g e_n$, with $1\le g\le9$ and $e_n$ binary. Then
$c_n^{(0)}=e_n$, $a_n^{(0)}=a+(g-1)e_n$ and
$y_n=(10-g)e_n+(g-1)e_{n+1}$ as in the
[two-digit calculation](20261213-three-recurrent-digits.md#a-wider-set-of-sufficient-hits).
Let $b$ be the residue of $a+j$ in $\{0,\ldots,8\}$. Substituting
in the finite-state identities gives
$$
 (d_n^{(j)},c_n^{(j)})=
 \begin{cases}
 (b+g e_n,e_n),&b+g-1<9,\\
 (b+(g-10)e_n+e_{n+1},e_{n+1}),&b+g-1\ge9.
 \end{cases}
$$
The first line occurs for exactly $10-g$ translates and preserves
the pair count. In the other $g-1$ translates at least three digits
recur. Indeed both binary crossings and at least one loop recur.
Their increments over $b$ are $1,g-10$ and either $0$ or $g-9$,
three distinct values. Thus if any translate has only three recurrent
pairs, **exactly $10-g$** have three recurrent pairs. The others have
at least four, even though all nine-shift sums are unchanged.

For $x=\pi$ under this two-digit hypothesis, on starts beyond the
tail cutoff every direction has full affine rank even for
$k\le(1-\epsilon)N$, except exactly $h=g$ in the first line.
Indeed every other stream is a constant plus $B(E)e$ for a nonzero
polynomial of degree at most one. A failed rank test gives
$Q(E)B(E)e$ constant there with $\deg Q<k$. This would contradict
the interval-rank theorem at width $k+1$ for the digits of the
chosen translate $\pi+j_0/9$, also an irrational curve period.

## A multiplier estimate for the integer gaps

This part also uses Darling's Theorem B in the one-coordinate form
cited below.

Fix $\eta>0$, set $\rho=\min(1,\eta)/8$, $\alpha=\rho/100$ and
$H=\lfloor10^{\alpha i}\rfloor$. For $1\le h\le9$ integral put
$$
 V_{j,h}(i)=\sum_{n\ge0}F_{j,h}(i+n)10^{-n-1}.
$$
For all sufficiently large $i$ there is at most one gap per
translate failing
$$
 \|m V_{j,h}(i)\|>10^{-2\rho i}\qquad (1\le m\le H).
$$
If every translate has a failure, all fail at gap one. Each passing
gap gives discrepancy $O(1/H)$ of the multiplied stream modulo one
on every interval of at least $10^{\eta i}$ consecutive integer
multipliers, by the [arc estimate](20261227-mask-translations.md#why-arcs-are-allowed)
and the geometric sum. These exceptions are defined separately from
the affine-rank test.

Indeed write $A_j=\sum_{n\ge0}a_{i+n}^{(j)}10^{-n-1}$ and
$Y=\{9\cdot10^i\pi\}$. Summing (1) gives
$$
 9V_{j,h}(i)\equiv9h A_j-(h-1)Y\pmod1,\qquad \sum_j A_j=4 .
$$
For two failures on one translate use weights $1,-1$, and for one
failure on each translate use all weights one. Let $m_l$ witness
the failures, and $P=\prod_l(9h_l m_l)$. Multiply each congruence by
$\lambda_l P/(9h_l)$ and sum. Its multiplier is an integral multiple
of $m_l$. This gives
$$
 \|q Y\|\ll P10^{-2\rho i},\qquad
 q=P\sum_l\lambda_l(h_l-1)/(9h_l)\in\mathbb Z .
$$
Unless all nine gaps are one in the second case, $q\ne0$ by strict
monotonicity and nonnegativity of $(h-1)/h$. But $9|q|\ll P\ll H^9$,
so the [one-coordinate lower bound](20261227-occurrence-masks.md#selecting-good-words)
with this $\rho$ gives $\|qY\|>10^{-\rho i/2}$, a contradiction.

## A finite test for the last direction

**Label** — `conjecture`. At arbitrarily large $k$ with $i=N=20k$,
the original $\pi$ digits have no exceptional direction among the
nine integer gaps. This would give at least three recurrent digits
and hence four recurrent pairs. The proof above permits one such
exception, and a binary tail would force one.

**Label** — `experiment`. Run `python workflows/experiments/pi_carry_rank.py`
from the repository root. At $k=4,8,16,32$ and $i=N=20k$, the exact
sets of exceptional translates were the same at each size.

| Input | Translates with rank loss | Direction |
|---|---|---|
| Tracked $\pi$ | None | None |
| $11,12$ blocks | All nine | 1 |
| $11,17$ blocks | $0,1,2,8$ | 6 |
| $00,09$ blocks | $0$ | 9 |

Block $j$ uses the second choice precisely when the tracked digit at
$j$ is odd. The program finds each next different digit inside the
finite sample. For $b_n=\mathbf1_{a_n^{(0)}+j\ge9}$ it computes
$d_n^{(j)}=d_n^{(0)}+j-10b_n+b_{n+1}$ and
$c_n^{(j)}=c_n^{(0)}-b_n+b_{n+1}$.

For each sampled translate it interpolates affine minors in $h$
modulo 1009 from $0,\ldots,k$. Each degree is at most $k$. A minor
of degree $k$ modulo that prime certifies full rank at infinity.
For the no-exception cases the tested minors have gcd one modulo
1009. They cannot have a common complex root. A nonconstant primitive
integer factor common to them would retain positive degree modulo
1009 since it divides the full-degree minor over the integers.
In each exceptional case the displayed direction gives a constant
stream, and the full-degree minor is proportional to the $k$th
power of the corresponding linear factor since the columns there
are affine shifts of a single binary stream. The experiment covers
all complex directions at the stated finite sizes only.
