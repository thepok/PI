# A tradeoff between decimal changes in π and prescribed words in π⁹

**Label** — `proof sketch`. The bounds below are elementary. They
work for every positive real $x$, using terminating zeros at decimal
endpoints. Write $d_i$ for its fractional digits, numbered from one.
Define
$$
 \begin{aligned}
 M(T)&=1+\#\{1\le i\le T:d_i\ne d_{i+1}\},\\
 U(T)&=\#\{1\le i\le T:1\le d_i\le 8\}.
 \end{aligned}
$$
For $k$ a power of three and $\ell\ge1$ with $3^{k-2}>10^\ell$,
let $W(T)$ be the minimum over **all** decimal words of length
$\ell$ of their occurrence counts in $x^k$, at starts
$0\le n<T$ (positions $n+1,\ldots,n+\ell$).
Leading zeros and overlapping occurrences count. We obtain
$$
 U(N)\ll_{x,k,\ell}
      M(k^2N)^{k-1}\left(W(k^2N)+M(k^2N)^k\right).              \tag{1}
$$
In particular take $x=\pi$, $k=9$, $\ell=3$. At least one of
the following holds.

* There are arbitrarily long runs of zeros or of nines in $\pi$.
* For every sufficiently large $T$, at least one of the following
  two inequalities holds, with a fixed constant $c>0$.
  $$
           M(T)\ge c T^{1/17},\qquad W(T)\ge c T^{9/17}.       \tag{2}
  $$

Thus if the endpoint assertion fails and even one three-digit word
in $\pi^9$ is nonrecurrent, the **actual change count in π** grows
at least as a positive power, uniformly on all large prefixes.
Conversely if the endpoint assertion fails and
$\liminf M(T)/T^{1/17}=0$, all thousand words occur at least
$cT^{9/17}$ times on the same unbounded sequence of prefix lengths
in $\pi^9$. The second inequality in (2) applies to each word separately
on any sufficiently large scale where the first bound fails.

Indeed, unless the endpoint assertion holds, there is a fixed
upper bound $H$ on lengths of runs of either endpoint digit.
Positions outside $1,\ldots,8$ contribute at most $H M(N)$
to the length $N$. Put $N=\lfloor T/k^2\rfloor$ in (1). Then
$$
          T\ll M(T)^{2k-1}+M(T)^{k-1}W(T)
$$
by monotonicity. This gives (2) and the analogous alternative
with exponents $1/(2k-1)$ and $k/(2k-1)$.
A subpolynomial change count and bounded endpoint runs would
therefore give **every** fixed word in every sufficiently large
power $x^{3^j}$, with the exponent guarantee for each fixed $j$
once $3^{3^j-2}>10^\ell$.

This is a disjunction. None of the three outcomes for $\pi$ is
selected, and it does not give a new unconditional lower bound on
$M$ alone. The target information entering the proof is a residue
of an actual digit in the original stream. That residue determines
a long cycle traversing **all** target intervals in a different
stream, the power. The argument does not return the visits to the
original stream.

## First pass through the digits

Set
$$
 P(z)=9\lfloor x\rfloor+d_1+\sum_{i\ge1}(d_{i+1}-d_i)z^i,
 \qquad P(1/10)=9x.
$$
Write $c_i=[z^i]P(z)^k$ and
$$
 Z_n=\sum_{i=0}^n c_i10^{n-i},\qquad
 E_n=\sum_{i>n}c_i10^{n-i}.
$$
Thus $10^n x^k=(Z_n+E_n)/9^k$. For every $T\ge1$,
$$
 \#\{0\le i<T:c_i\ne0\}+\sum_{0\le n<T}|E_n|\ll_{x,k} M(T)^k. \tag{3}
$$
Indeed the sum of absolute coefficients through $T$ is bounded
by the $k$th power of the corresponding sum for $P$. Interchange
the absolute tail sums. Each $i\le T$ costs at most $|c_i|/9$.
At $i=T+v$ use $|c_i|\ll (M(T)+v)^k$ and sum against $10^{-v}$.

The key congruence is
$$
       Z_n\equiv d_{\lfloor n/k\rfloor+1}\pmod3.                \tag{4}
$$
Over $\mathbb F_3$, $P(z)^k=P(z^k)$ by Frobenius. As
$10\equiv1\bmod3$, the prefix sum telescopes to the claimed digit.

### Counting visits on the grid

Call a position good if $3^{k+1}\nmid Z_n$. On intervals without
new nonzero coefficients, $Z_{n+1}=10Z_n$, so goodness is constant.
At a good start the reduced fractional part of $Z_n/9^k$ has
denominator $3^e$ with $k\le e\le 2k$. Multiplication by ten runs
through the entire grid of numerators in one class modulo nine,
of spacing $1/D$ for $D=3^{e-2}$. Indeed
$v_3(10^{3^j}-1)=j+2$ by cubing from $10=1+9$. The order modulo
$3^e$ is consequently $D$, the number of such numerators.

Every complete cycle contributes at least $\lfloor D/10^\ell\rfloor$
points to each half-open decimal word interval, thus at least
$D/(2\cdot10^\ell)$. Every grid point lies at distance at least
$1/(9^k10^\ell)$ from all boundaries, since it is nonintegral with
denominator a power of three. If $|E_n|<10^{-\ell}$ the true word
is the same as the grid word. By (3) the other starts cost
$O_{x,k,\ell}(M(T)^k)$. Splitting just before each nonzero $c_i$
loses at most $9^{k-1}$ positions per interval to incomplete cycles.
Thus with $G(T)$ the number of good positions in $[0,T)$,
$$
                G(T)\ll_{x,k,\ell} W(T)+M(T)^k.                \tag{5}
$$
In particular, writing $B(N)$ for the number of digits among the
first $N$ not divisible by three, (4) gives
$$
                   kB(N)\le G(kN).                             \tag{6}
$$

## Second pass and the cost of division by three

The digits 3 and 6 are invisible in (4). Put $y=x/3$, denote its
digits by $e_i$, and write $Q$ for its series defined like $P$.
In long division, let $r_0=\lfloor x\rfloor\bmod3$ and
$$
      10r_{i-1}+d_i=3e_i+r_i,\qquad 0\le r_i<3.
$$
Whenever $d_i=3$ or $6$, the digit $e_i$ equals $3r_{i-1}+1$ or
$3r_{i-1}+2$, respectively. Both are units modulo three.
Define $Z'_n=[z^n]Q(z)^k/(1-10z)$, with coefficient extraction
on the entire quotient. Then $Z'_n\equiv e_{\lfloor n/k\rfloor+1}$
modulo three by the same telescoping.

We need to compare these **integer prefixes**, since a carry in
the series for $y$ need not be small at the same positions as a
carry for $x$. Define
$$
 R(z)=\sum_{i\ge0}(r_{i+1}-r_i)z^i .
$$
Long division gives $P-3Q=(1-10z)R$, including the constant
term. Consequently
$$
  Z_n-3^k Z'_n=[z^n]R(z)
              \sum_{j=0}^{k-1} P(z)^{k-1-j}(3Q(z))^j .        \tag{7}
$$
Here again $[z^n]$ applies to the whole product.

Through degree $T-1$ the support of $R$ consists exactly of
the positions $i$ where $d_{i+1}$ is a unit modulo three.
This is a union of at most $M(T)$ intervals of total length
$B(T)$. Include their translates by one and the at most $M(T)$
singleton positions supporting $P$. The resulting interval list
covers all three supports through degree $T-1$ by the formula for
$P-3Q$. It has $O(M(T))$ members of total length
$O(B(T)+M(T))$. The sumset of any ordered $k$ of the intervals
has at most the sum of their lengths many positions. Summing
over the ordered choices shows that the right side of (7)
can be nonzero at only
$$
                 O_k(M(T)^{k-1}(B(T)+M(T)))                    \tag{8}
$$
positions below $T$. Counting individual terms would lose the
benefit of the intervals.

Take $T=kN$. Each original digit 3 or 6 among the first $N$
makes $Z'_n$ a unit at $k$ consecutive positions. Outside (8)
this gives $v_3(Z_n)=k$, hence a good position. Adding the first
pass gives
$$
        kU(N)\le G(kN)+O_k(M(kN)^{k-1}(B(kN)+M(kN))).
$$
Use (6) at $kN$ and (5) at $k^2N$ to obtain (1).

## A shorter list of targets in the cube

Take $k=3$ in the prefix argument. The estimate (5) for every
word need no longer hold, since the smallest grid has just three
points. We can retain **whole periodic words** instead.

For $s=3,6$, $r\in\{1,2,4,5,7,8\}$, let $\mathcal W_{s,r}(L)$
be the length-$L$ prefixes of all rotations of the purely periodic
decimal of $r/3^s$. For fixed $L\ge1$ put
$$
 V_s(T)=\max_r\ \min_{w\in\mathcal W_{s,r}(L)}
              \#\{0\le n<T:w\text{ starts at }n\text{ in }x^3\}.
$$
Each cycle at $s=6$ has 81 positions and includes all ten digits.
At $s=3$ the six cycles, up to rotation, are
$$
                  037,\ 074,\ 148,\ 185,\ 259,\ 296.
$$
Write $G_s(T)$ for the number of starts for which $Z_n/9^3$
has reduced denominator $3^s$. Among these some class $r$
accounts for at least $G_s(T)/6$ starts. On a complete cycle in
this class each prefix in $\mathcal W_{s,r}(L)$ occurs at least
once on the grid. The same boundary argument with
$|E_n|<10^{-L}$ and (3) therefore gives
$$
              G_s(T)\ll_{x,L} V_s(T)+M(T)^3 .
$$
By (4), $3B(N)\le G_6(3N)$. By (7) and (8) the other interior
digits give
$$
   3(U(N)-B(N))\le G_3(3N)+O(M(3N)^2(B(3N)+M(3N))).
$$
Hence if neither endpoint has unbounded runs, for each fixed $L$
and all large $T$,
$$
          T\ll_{x,L} M(T)^5+M(T)^2 V_6(T)+V_3(T).              \tag{9}
$$
In particular at least one of the following holds at each such scale.

* $M(T)\gg T^{1/5}$.
* Every length-$L$ rotation prefix of some indicated 81-cycle
  appears $\gg T^{3/5}$ times in $x^3$.
* Every length-$L$ rotation prefix of some indicated three-cycle
  appears $\gg T$ times in $x^3$.

If $\pi^3$ has at most two recurrent decimal digits and neither
endpoint run in $\pi$ is unbounded, this gives
$M(T)\gg T^{1/5}$ by taking $L=1$. The argument uses no assumption
on how often the nonrecurrent digits appeared early on.

Finally combine the first pass at $k=3$ with the second at $k=9$.
Let $W_3$ count the least frequent digit of $x^3$ and $W_9$ the
least frequent triple of $x^9$. At scale $9N$ use
$B(9N)\ll W_3(27N)+M(27N)^3$, since each 81-cycle visits every
digit. At scale $N$ use the second pass at $k=9$. With bounded
endpoint runs and $N=\lfloor T/27\rfloor$ this gives
$$
         T\ll_x M(T)^{11}+M(T)^8 W_3(T)+W_9(T).
$$
Thus the alternatives now are $M(T)\gg T^{1/11}$,
$W_3(T)\gg T^{3/11}$ or $W_9(T)\gg T$. The last one gives
a positive proportion for **every** triple at the indicated scales.

## When the change positions have few distinct sums

At $T=k^2N$ put $S=\{0\}\cup\{1\le i\le T:d_i\ne d_{i+1}\}$.
Write $H_j=|jS|$ for the number of sums of $j$ elements, allowing
repetition, and $M=M(T)$. A refinement of (1) is
$$
      U(N)\ll H_{k-1}\left(W(T)+H_k\log(2+M^k/H_k)\right).      \tag{10}
$$
In particular, on scales with $H_k=O(M)$, bounded endpoint runs
and a nonrecurrent word of the indicated length in $x^k$ would
require $M\gg\sqrt{T/\log T}$.

First, the support of $c_i$ through $T$ has size at most $H_k$.
If $|E_n|\ge10^{-\ell}$ there is a $j\ge1$ with
$|c_{n+j}|\ge10^{j/2-\ell}$, since $\sum_{j\ge1}10^{-j/2}<1$.
For $i=n+j\le T$, each nonzero coefficient thus excludes at
most $O_\ell(\log(1+|c_i|))$ starts. By concavity and (3)'s
coefficient bound the total is $O(H_k\log(2+M^k/H_k))$.
For $i=T+v>T$ we have $v\le j$ and
$|c_i|\ll (M+j)^k$, so necessarily $j=O(\log(2+M))$.
This last case only affects starts close to $T$, at an absorbed cost.

Next split the support of $R$ into intervals of constant original
digit, each beginning at an element of $S$. Use the same interval
list as for (8), keeping the translates untrimmed. Every interval
sum in (7) contains a summand from $R$. Select a longest interval
among its summands, choosing the one from $R$ if all are singletons.
If its length is $d$, the sum is contained in the interval of
length $kd$ starting at this interval's left endpoint plus some
element of $(k-1)S+\{0,\ldots,k\}$. The selected interval comes
from $R$ or its translate, so the sum of lengths of the possible
selected intervals is at most $2B(T)$. At the second pass with
starts below $kN$ use just the intervals through degree $kN-1$,
of total selected length at most $2B(kN)$. This reduces (8) there
to $O_k(H_{k-1} B(kN))$. Combining the two improvements gives (10).

## Finite tests

**Label** — `experiment`. Run from the repository root with
Python 3.10+ and assertions enabled.

```text
python workflows/experiments/pi_power_grid.py
```

The script uses signed integer coefficient convolutions and
certified intervals. It checks (4) at all 2048 starts in both
passes. For the second pass it tests the grid for $y=x/3$
directly, using $Q(1/10)^9=3^9 x^9$. This finite check concerns
the individual grids. The comparison (7) is algebraic.

| Input for the series | Unit residues | Units with certified small tail | Unit grid words agreeing with the actual triple |
|---|---:|---:|---:|
| $\pi$ | 1274 | 0 | 0 |
| $\pi/3$ | 1224 | 0 | 0 |

In particular the grid gives no useful triple prediction on this
sample. This matters because the loss in (3) can exceed the number
of starts by a large factor when changes are frequent.

As controls take numbers with integer part three, a fixed background
and five exceptional digits at positions $4,27,118,16000,35000$.
The background and exceptional digits are $(1,9),(8,0),(3,1),(6,8)$.
For the first two use the direct grid and for the last two divide
by three first. Each control omits most digits in the original stream.
In the ninth power, each has a **single uninterrupted grid segment**
with small tail certifying all thousand triples. Its length is
14500 for the direct examples and 2187 for the others. Both
decreasing-digit examples exhibit both signs of the small tail.
These controls show why even the all-word outcome for a power
cannot certify the missing words of the original stream.
