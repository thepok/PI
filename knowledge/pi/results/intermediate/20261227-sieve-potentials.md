# Five-adic potentials on the graph of sieve hits

**Label** — `proof sketch`, under the same integer Subspace Theorem
as the [rectangle bound](20261227-sieve-rectangles.md). Keep its
definitions of $M,K,B,s,\lambda,\beta,t,m,H_n,H_n^*,J_n$, including
the uniform extension. Write $E_n$ for any of the three counts.
One can use the labels of single edges, without paying for the
rarity of a whole complete grid.

For an integer $r\ge2$ suppose $U\ge1$ has the property below.
Set $w=1$ for the unrestricted alphabet or $w=1/U$ when consecutive
ones are forbidden. For every probability vector on $\mathbb Z/5$ require
$$
 \sum_{i\bmod 5}
 (p_i^{1-1/r}+w^{1/r}p_{i+1}^{1-1/r})^r\le U.                 \tag{1}
$$
Then
$$
 \limsup_n \frac{\log_\lambda(1+E_n)}n
 \le s-\frac{s-\beta\log_\lambda U}{r}.                     \tag{2}
$$


For the unrestricted counts take $r=5$ and $U=2.125002$.
The integer certificate below gives the following bounds,
conditional on that finite check. A separate entropy argument
for $J_n$ at the end uses no box search.

| Count | Log base | Upper bound on growth exponent |
|---|---:|---:|
| $H_n$ | 2 | $0.48147833$ |
| $H_n^*$ | 2 | $0.54403464$ |
| $J_n$ | $\varphi$ | $0.54776419$ |

In particular $H_n\le 1.397^n$ and $J_n\le1.302^n$ eventually.
The first exponent can be compared directly to the original
$\log_5(9/4)=0.50385927\ldots$.

## Short paths give a potential on each vertex

Use the graph of hits in the rectangle bound, for one alphabet and
one representative per hit. Write $X,Y$ for the two low halves, so
$|X||Y|=O(\lambda^t)$ for the ambient vertex sets. Keep a largest
class after fixing the $\lceil 3\log_5 n\rceil$ least significant
bits. This costs a polynomial factor. Delete at most half the remaining
edges so that every nontrivial component has diameter $O(n)$.
Indeed take balls around a nonisolated vertex starting at radius one.
For some $h=O(n)$ the number of edges inside the radius-$(h+1)$ ball
is at most twice that for radius $h$, since there are only exponentially
many edges. Keep the induced radius-$h$ ball, discard its crossing
edges, and repeat on the graph with these vertices removed.

In $R=\mathbb Z/5^{m-t}\mathbb Z$ give each remaining edge the label
$$
             L=\sum_{i=0}^{m-t-1}\epsilon_{t+i}10^i .
$$
Each component has potentials $A_x,B_y\in R$ with $L=A_x+B_y$ on
all its edges. To see this, take a breadth-first tree and solve on
the tree, fixing any root value. Each remaining edge closes an even
cycle of length $O(n)$. On this cycle the alternating sums of both
low blocks vanish. As in the first arithmetic restriction, the
alternating sum $P$ of floors is divisible by $5^t$, and for the
alternating multiplier sum $k_*$,
$$
                     |M Q k_*\pi-P|=O(n).
$$
Here $Q=1$ in the original sieve. For $k_*\ne0$ the product in
the integer theorem is $O(n^2K5^{-t})$ and $P/(M Q k_*)\to\pi$,
again impossible. Thus $k_*=0$ and $P=0$. Reducing the represented
words modulo $5^n$ gives vanishing of the alternating label sum
in $R$, since $v_5(d-a)\le1$ and $m<n$. This proves consistency.

**Each side's potentials are injective inside a component.** If two
distinct vertices on one side had the same potential, take a simple
even path between them of length $O(n)$. The alternating label sum
is zero in $R$. On the low blocks only the two endpoints remain,
giving one nonzero difference $W=c10^jD$ on a block of length
$h\le\lceil t/2\rceil$, with $c=d-a$, $0<|D|<10^h$, $j+h\le t$.
Hence the alternating sum of floors is $W+P$ for some $5^m\mid P$.
For $Z=M Q k_*$ formed from the alternating sum of multipliers,
$$
                         |\pi Z-W-P|=O(n).
$$
If $Z=0$, the fixed lowest bits make $W+P$ divisible by
$5^{\lceil3\log_5 n\rceil}$, forcing $W+P=0$. But the least
differing bit gives $v_5(W)\le t<m$. If $Z\ne0$, the second
arithmetic restriction applies with product $O(n^2 K10^h/5^m)$,
still exponentially small. We have $W/Z=o(1)$ and $P/Z\to\pi$,
so there is no fixed rational dependence. This proves injectivity.

## Entropy of a random edge

Use natural logarithms. For a uniform remaining edge let $X,Y$
now denote its endpoints and $C$ its component. Write
$$
 \mathcal F(X,Y)=H(X)+H(Y)-r I(X;Y)
 =rH(X,Y)-(r-1)(H(X)+H(Y)).
$$
The component is known from either endpoint. Thus $\mathcal F$
is its conditional average plus $(2-r)H(C)$, a nonpositive
correction. Within a component replace the endpoints by their
potentials using injectivity. Expand both in base five, least
significant digit first. The chain rule bounds the functional above
by the sum of the digit functionals conditioned on the
**joint** past, since conditioning on more information can only
reduce the entropies with negative coefficients.

At position $i$ the past determines $\epsilon_t,\ldots,\epsilon_{t+i-1}$
by reduction of $A+B$ modulo $5^i$, using $10^j=5^j2^j$.
Thus the two incoming base-five digits, up to separate translations
and multiplication by $2^{-i}$ modulo five, have sum
$\epsilon_{t+i}\in\{0,1\}$. In detail, subtract the already known
decimal sum through $i-1$ from the sum of the two lower base-five
parts, divide by $5^i$, and absorb this known correction into one
digit before scaling. These are bijections for each fixed past.

Call the transformed digits $z,u$. If both sums are allowed, with
marginals $p_z,q_u$, set $w_0=1,w_1=w$. The log-sum inequality
and Hölder give
$$
\begin{aligned}
 \mathcal F(z,u)+\mathbb E\log w_{z+u}
 &\le r\log\sum_{z+u\in\{0,1\}}
           w_{z+u}^{1/r}p_z^{1-1/r}q_u^{1-1/r}\\
 &\le \log\sum_i(p_i^{1-1/r}+w^{1/r}p_{i+1}^{1-1/r})^r
 \le\log U .
\end{aligned}
$$
When a previous one forces zero, $u=-z$ and the left side is
$(2-r)H(z)\le0=\log(Uw)$. Start in state zero, dropping any
constraint at the first join. The log weights telescope to give
$\mathcal F(X,Y)\le (m-t+1)\log U$.

There are at least $E_n$ divided by a polynomial in $n$ edges left
if the alphabet was chosen to maximize the count and $E_n>0$.
Consequently
$$
 r\log E_n-(r-1)t\log\lambda-O(\log n)
             \le (m-t+1)\log U.
$$
Letting $\delta$ decrease to zero proves (2). The bound remains
exponential and does not settle the proposed linear threshold.

## The finite five-cycle certificate

**Label** — `experiment`. Run [pi_cycle_bound.py](../../../../workflows/experiments/pi_cycle_bound.py)
with standard Python. The 27,083 boxes, including split boxes,
use only integer arithmetic. For $r=5,w=1$ write $p_i=x_i^r/\sum x_j^r$
and use homogeneity and cyclic symmetry to put $x_0=1$, $0\le x_i\le1$.
Set $y_i=x_i^{r-1}$. The required inequality is
$$
 \sum_{i\bmod 5}(y_i+y_{i+1})^r
       \le U\left(\sum_i y_i^{r/(r-1)}\right)^{r-1}.
$$
On any dyadic box in $x$ take its center $c$ and write $C=\sum c_i^r$.
The right side is convex in $y$, with supporting plane
$$
 U C^{r-2}\big(r\sum_i c_i y_i-(r-1)C\big)
$$
at $y_i=c_i^{r-1}$. It suffices that this plane dominate the convex
left side at every corner, since taking coordinatewise powers
maps boxes and corners to boxes and corners. The script keeps the
minimum difference for each possible endpoint of the current
coordinate as it walks around the cycle and closes back to $x_0$.
This tests all sixteen corners. If the check fails, bisect a
coordinate and verify both children. No box is discarded by a
depth or precision cutoff.

## A sharper argument for isolated digits

Here $w$ denotes the **length** $m-t$ of a high label. The next
calculation uses base-two entropy and the graph before pruning.
We prove the exponent bound
$$
 s-\frac{s/2-\beta c/\log_2\lambda}{3},
 \qquad c=3/8,\quad\lambda=\varphi .
$$

### Resampling one vertex

Use entropy in bits. Let $N_1,N_2$ be the vertex counts, $E>0$
the edge count, and $p=E/(N_1N_2)$. Draw an ordered $3$-by-$3$
complete grid uniformly, allowing repetitions. Denote the row and
column triples by $R,C$. Given $C$, the three rows are independent
uniform samples from the common neighborhood of $C$. The analogous
statement holds given $R$. These are also the conditional laws when
resampling a single vertex while retaining the other five.

There are at least $(N_1 N_2)^3 p^9$ such grids by two applications
of Jensen's inequality as in the linked note. Thus
$$
 H(R_1\mid C)=\tfrac13(H(R,C)-H(C))
 \ge \log_2 N_1+3\log_2 p .
$$
The column bound follows by symmetry. It suffices to prove
$$
 H(R_1\mid C)+H(C_1\mid R)\le 2cw+O(1). \tag{3}
$$
Indeed $\log_2(N_1N_2)\le t\log_2\lambda+O(1)$, so
$6\log_2 E\le 5t\log_2\lambda+2cw+O(1)$. Now let $\delta$
tend to zero.

### Charging each label coordinate to its direction

For one high bit, every complete rectangle has zero mixed differences
and hence depends on at most one axis. This holds for the whole
array of all possible rows against a fixed triple of columns.
Call the row side available given $C$ if that array is constant
across columns in every row. Equivalently, the sampled grid has
no variation across columns. Indeed if even one potential row
varies across columns, every potential row is identical.

Given availability let $u$ be the distribution of the bit on a
uniformly resampled row, read in the first column. Three independent
rows give variation across rows with probability
$D(u)=1-\sum_x u_x^3$. When unavailable the first-column bit is
deterministic. Define availability and the distribution analogously
for the column side. Thus the sum, over the two sides, of
$$
 \mathbb E[\mathbf1_{\rm available}(1+D(u))]
$$
is exactly two. Each side pays one minus the probability of variation
across the opposite side, plus the probability of variation across
its own side.

Given $C$, the first-column label determines $R_1$ by the second
arithmetic restriction, and conversely for $C_1$ given $R$.

### Words without consecutive ones

Apply the same availability argument to **two consecutive bits**
as a single symbol in $\{00,10,01\}$. Both bit matrices together
depend on at most one axis, since two nonconstant matrices using
opposite axes would have a common one. Write the probabilities of
$10,01,00$ as $p,q,z$. With $h$ binary entropy, the local charge
now uses
$$
 F(p,q)=H(p,q,z)-\tfrac12(h(p)+h(q))
 \le \tfrac38(2-p^3-q^3-z^3). \tag{4}
$$
For any random word, its entropy is at most one plus the sum of
$F$ over neighboring bit pairs. This follows by averaging the
forward and backward chain rules, conditioning only on the previous
bit in each direction. Apply this bound conditionally given the
opposite triple. Unavailable pairs contribute zero, so (4) and
the same charge identity prove (3).

Here are details of the elementary inequality (4). Put
$p=m+t,\ q=m-t,\ z=1-2m$, and let $F_0=F(m,m)$, so
$$
 F_0=(1-m)\log_2(1-m)-m\log_2 m-z\log_2 z.
$$
By continuity it suffices to work in the interior. Twice
differentiating in $t$ gives
$$
 F(p,q)\le F_0-\frac{z}{2(\ln2)m(1-m)}t^2 .
$$
Indeed the negative second derivative is
$(1/p+1/q-1/(1-p)-1/(1-q))/(2\ln2)$ and is smallest at $t=0$,
by expanding the symmetric reciprocal pairs in powers of $t^2$.
The right side of (4) decreases by $(9/4)mt^2$ from $t=0$.

Write $g=F_0-(3/8)(2-2m^3-z^3)$. We have
$$
 g''=-1/((\ln2)m(1-m)z)+(3/8)(12m+24z)<-2
$$
since $m(1-m)z\le1/8$ and $\ln2<0.7$. At $m=1/4$,
$g<-0.0025$ and $-0.007<g'=\log_2(4/3)-27/64<0$.
The resulting quadratic upper bound gives $g<0$ everywhere.

* For $m\le0.36$ the coefficient of $t^2$ subtracted from $F_0$
  is at least $0.86$, exceeding $(9/4)m$.
* For $0.36\le m\le0.4$, $g\le g(0.36)<-0.07$ by concavity.
  The coefficient is still above $0.59$, so the possible excess
  over $g$ is at most $(0.9-0.59)0.4^2<0.05$.
* For $m\ge0.4$ use $F\le F_0$ and the lower bound
  $(3/8)(1+6mz)$ for the right side of (4), attained at $|t|=m$.
  At $m=0.4$ one has $F_0<0.552<0.555$. Thereafter
  $F_0'\le\log_2(1/6)<-9/4$ while the derivative of this lower
  bound is at least $-9/4$.

The stated decimal comparisons for rational arguments of logarithms
can all be verified by clearing denominators and comparing integer
powers. This proves (4).
