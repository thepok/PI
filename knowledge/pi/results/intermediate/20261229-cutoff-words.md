# One bit or two digits from each Salikhov approximant

**Label** — `proof sketch`. Let $y_n=-a_n/b_n$ be the actual modified
Salikhov approximant. Use the cutoff $m_n=\lfloor\omega n\rfloor$ of
[grid words](20261228-grid-words.md#the-exact-input-and-its-limitation),
where $\omega=5.87027448\ldots$. Form the integers
$$
 A_n=\lfloor 10^{m_n}y_n\rfloor\bmod 100,\qquad
 B_n=\mathbf1_{A_n\bmod10\ge5}.
$$
Each observation uses one rational only. For a stream $D=A$ or $B$ put
$M=100$ or $2$ respectively and $k=\lceil\log_M N\rceil$. Let $P_D(N)$
count the distinct length-$k$ words starting at $N\le n<2N$ on $D$,
allowing them to extend beyond the right edge.

* If just three decimal pairs recur in $\pi$ and there are only finitely
  many [recurrent rectangle lags](20261229-fixed-rectangles.md), then
  both $P_D(N)=N^{o(1)}$. In fact each stream has $O(k^5)$ recurrent
  length-$k$ words, counting arbitrarily rare ones.
* Without either restriction on $\pi$, its word entropy $h_\pi$
  (natural logs) satisfies
  $$
     \limsup_{N\to\infty}\frac{\log P_D(N)}{\log N}
                        \le \frac{\omega h_\pi}{\log M}.        \tag{1}
  $$
  In particular under three recurrent pairs $P_A(N)\le N^{0.614+o(1)}$,
  since $h_\pi\le\log((1+\sqrt5)/2)$. Even a power lower bound
  along a subsequence on the **one-bit** statistic excludes the sparse
  alternatives. If $P_A(N)>N/2$ infinitely often then at least **six**
  adjacent pairs recur. Indeed (1) forces $h_\pi\ge (\log 100)/\omega
  >\log 2$. With at most five edges the recurrent graph has outdegrees
  at most two, except possibly for outdegrees $3,1,1$, since each
  recurrent vertex has an outgoing edge. In that case give the first
  vertex weight 2 and the other two weight 1. The sum of the weights
  of the successors is at most twice each vertex's weight, so again
  the path count is $O(2^k)$.

## Uniform control at digit boundaries

We prove a finite estimate. For any fixed integer offset $s$ and
alphabet size $M\ge2$ set
$$
  D_n=\lfloor M\{10^{m_n+s}y_n\}\rfloor.
$$
This includes $(s,M)=(-2,100),(-1,2)$. Let $p(l)$ count all length-$l$
words on $\pi$ and $p_*(l)$ count just recurrent ones. For $1\le k\le
C\log N$, the number of different length-$k$ words on $D$ starting
**anywhere** at $n\ge N$ is
$$
             O_{s,M,C}\big(k^4 p(\lceil\omega k\rceil)\big).       \tag{2}
$$
With both word counts restricted to recurrence the same inequality
holds for every $k$, by taking $N$ arbitrarily large at fixed $k$.
Indeed all sufficiently late length-$l$ words on $\pi$ recur.
Submultiplicativity gives $\log p(l)=h_\pi l+o(l)$. Each of the
three sparse alternatives has $p_*(l)=O(l)$ by the position and
bounded type of at most one defect cluster in a sufficiently late
$l$-window. This forces $h_\pi=0$, since beyond the cutoff for
each fixed $l$ one can split long words into recurrent $l$-words
and a remainder. This proves the claims from (2).

Let $\lambda=\alpha/\Lambda$ be the nonreal root ratio of
[grid words](20261228-grid-words.md#why-the-threshold-is-exactly-seven).
Write $\Delta_t=m_{n+t}-m_n$, $x=\{10^{m_n+s}\pi\}$. By the
[signed asymptotic](20260906-salikhov-mod5-support.md#signed-asymptotic-for-the-actual-integral),
there are complex $Z_n$ with $0<c_s\le|Z_n|\le C_s$ such that
$$
 10^{m_{n+t}+s}y_{n+t}
      \equiv 10^{\Delta_t}\big(x-\Re(Z_n\lambda^t)\big)
                              +O_s(1/N)\pmod1                 \tag{3}
$$
for $n\ge N,t\ge0$. Indeed $Z_n$ is a fixed nonzero constant
times $10^{s-\{n\omega\}}(\alpha/|\alpha|)^n$ and
$10^{\Delta_t}|\lambda|^t\le10$.

**At most four ambiguities per short block.** For any fixed $K$
there exists $c>0$ such that for $0\le t<c\log N$ at most four
of the expressions on the right before the error are within $K/N$
of $M^{-1}\mathbb Z$. This holds uniformly in $x\in[0,1]$ and
$c_s\le|Z|\le C_s$.

First, the five bases $1,\lambda,\bar\lambda,\sigma\lambda,
\sigma\bar\lambda$ give an invertible matrix of powers at **any**
five distinct nonnegative exponents. Here $\sigma$ is the Galois
automorphism exchanging $\Lambda$ and $\alpha$. The four ratios
are distinct since their two denominator roots differ. To see the
invertibility, the [minimal polynomial calculation](20261228-grid-words.md#why-the-threshold-is-exactly-seven)
shows that all six ratios $z$ satisfy $v_5(z-1)>1$ in a common
extension. Indeed $5^{-6}P(1+5U)$ has unit leading coefficient
and reduces to $U^6$. Choose $\eta$ with
$1<u=v_5(\eta)<\min_{z\ne1}v_5(z-1)$, extending the field if needed.
A dependence would give $R(X)=\sum_{i=1}^5 b_i X^{t_i}\ne0$ over
the splitting field vanishing at all five bases. Write
$m=\min_{j<5} v_5(R^{(j)}(1))$, finite by Vandermonde.
All later derivatives have valuation at least $m$ by reducing
falling factorials modulo $\prod_i(X-t_i)$ in the integral falling
factorial basis. In $R(1+\eta U)$ the first five coefficients
have minimum valuation $\le m+4u$. Every later coefficient has
valuation at least $m+ju-v_5(j!)>m+4u$ since $v_5(j!)\le(j-1)/4$.
After scaling to primitive coefficients the reduction has degree
below five, yet is divisible by $U^5$ from the five transformed
roots reducing to zero. This proves invertibility.

For five ambiguities let $T=1+\max t_i$. After division by
$10^{\Delta_{t_i}}$, the vector
$(x-Z\lambda^{t_i}/2-\bar Z\bar\lambda^{t_i}/2)_i$ is within
$O(K/N)$ of a rational vector $r$ with numerators and denominators
bounded by $\exp(O_{s,M}(T))$. In the five-column basis above
the coordinates of $r$ are in the splitting field. The inverse
matrix has entries of modulus $\le\exp(O(T))$ and every nonzero
coordinate of $r$ has modulus $\ge\exp(-O_{s,M}(T))$.
For both statements clear denominators in the determinants by
integers of size $\exp(O_{s,M}(T))$ and bound each of their finitely
many conjugates by the same order. A nonzero algebraic integer
has nonzero integral norm. Thus for small enough $c$ the last two
coordinates vanish. Applying $\sigma$ to this exact representation
of the rational vector proves it lies in the span of columns
one, four and five as well. Hence only the constant coordinate
survives. Applying the same inverse bound to the approximation now
gives $|Z|\ll \exp(O(T)) K/N$, a contradiction.

## Counting words

Split $0\le t<k$ into $O_C(1)$ short blocks as just above.
At each block origin one can restart (3) with the actual new
$x,Z$ since its displayed main terms agree modulo one after
reindexing. There are therefore $O_{s,M,C}(1)$ ambiguous sites.

There are at most $k+1$ possible patterns of $\Delta_t$ as
$\{n\omega\}$ varies. For each pattern fix the first
$\lceil\omega k\rceil$ digits of $x$. This costs at most
$p(\lceil\omega k\rceil)$ choices. The remaining real parameter
in that decimal cell and the two components of $Z$ enter (3)
affinely. Each main term ranges over an interval of bounded length,
since $\Delta_t\le\lceil\omega k\rceil$ and
$10^{\Delta_t}|\lambda|^t\le10$. Cut these three parameters by
the $O_{s,M}(k)$ planes where a main term meets an $M^{-1}\mathbb Z$
boundary or either edge of its $K/N$ neighborhood, taking $K$
larger than the error constant. This gives $O_{s,M}(k^3)$ faces
of all dimensions by the elementary hyperplane arrangement bound.
On any face containing an actual sample, every nonambiguous digit
is fixed and the bounded number of other sites have at most two
choices each. This proves (2). The arithmetic of the particular
root ratios prevents uncontrolled choices at exact boundaries.

## Finite calibration

**Label** — `conjecture`. For every dyadic $N\ge64$, both $P_B(N)$
and $P_A(N)$ exceed $N/2$. Either conjecture can fail at a finite
scale even if every word occurs on $\pi$. No power lower bound
is proved.

**Label** — `experiment`. The two right columns use the rounded
square-marker replacement of [grid words](20261228-grid-words.md#exact-finite-checks).
This replacement retains the signed approximation errors to high
precision. The underlying replacement real
$3+\sum_{i\ge2}10^{-i^2}$ has only the pairs 00, 01 and 10
recurrently and no recurrent rectangular lag.

| $N$ | $P_B$ | $P_A$ | replacement $P_B$ | replacement $P_A$ |
|---:|---:|---:|---:|---:|
| 64 | 41 | 48 | 26 | 17 |
| 128 | 72 | 128 | 40 | 51 |
| 256 | 169 | 249 | 58 | 64 |
| 512 | 324 | 503 | 76 | 82 |
| 1024 | 645 | 977 | 132 | 80 |
| 2048 | 1281 | 1865 | 179 | 79 |

Run `python workflows/experiments/pi_cutoff_words.py --extended`
from the repository root. Add `--fast` for the optional gmpy2 rational
backend. The default smaller check goes through 512. The larger one
uses 24135 fractional places for the control, the smaller one 6100.
Both give the displayed entries through 512. At precision $K$ take
$\lfloor 10^K y_n\rfloor$, subtract an integer Machin lower bound
for $10^K\pi$ and add $3\cdot10^K+\sum_{2\le i\le\sqrt K}10^{K-i^2}$.
The checker encloses the ideal translated observation with the
two Machin endpoints and two extra units for truncating the rational
and the replacement real. Both bounds give the same digits for every
sample. The recurrence and certified cutoff
brackets for the actual rational observations use no rounded values
of $\pi$. All word counts use integer arithmetic.
