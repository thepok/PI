# Two scales of isolated digits in π and the alphabet of its square

**Label** — `proof sketch` with a finite check. Suppose decimal $\pi$ has only three
recurrent adjacent pairs. Write them as $aa,ac,ca$ with $a\ne c$.
Use one-based fractional positions, and let $A$ be the set of
positions of $c$ after a fixed prefix beyond which only these pairs
occur. Put $h=c-a$, $F(X)=|A\cap[1,X]|$. We allow arbitrary sum
multiplicities and do **not** require the consecutive gaps to diverge.

Assume that for a sufficiently small absolute $\eta>0$ there are
arbitrarily large $X$ with
$$
                F(X)\le \eta\,\frac{(\log X)^2}{\log\log X}.       \tag{1}
$$
If $\pi^2$ has only two recurrent digits, their set $Y$ must be
one of the following. Choose $p=0$ for $a=0,9$ and
$p\in\{1,4,7\}$ for $a=3,6$, subject to the table.

| $\lvert h\rvert$ | Allowed $p$ | $Y$ |
|---:|:---|:---|
| 1 | $0,1,4,7$ | $\{p,p+2\}$ |
| 2 | $0,1$ | $\{p,p+8\}$ |
| 5 | $0,1,4$ | $\{p,p+5\}$ |

Both digits then occur $\gg(\log X)^2$ times through **each**
sufficiently large $X$ satisfying (1). In particular, if $3\mid a$
and $|h|\notin\{1,2,5\}$, two recurrent digits in the square would
force $F(X)\gg(\log X)^2/\log\log X$ for all large $X$.
When $3\nmid a$, (1) already gives nine specified recurrent digits
by the [square pattern estimate](20261229-square-patterns.md).
In this case **at least eleven adjacent pairs recur in $\pi^2$**.

We isolate sums of one marker from each of two widely separated
scales. The [single-marker expansion](20261229-sidon-square.md#looking-from-a-marker)
instead looks at corrections from sums close to a marker itself.

## Selecting pairs of scales

Write $H=\lfloor\log_2 X\rfloor$. For each integer
$\lceil H/3\rceil\le j\le H-2$, choose a marker $n_j$ in
$[2^j,2^{j+1})$ whose distance from its predecessor exceeds
$2^j/H^3$. Such a choice exists for large $H$. There are markers in
both the first and last quarters by the
[proportional-interval property](20261229-reciprocal-markers.md#on-which-scales-must-the-reciprocal-contribute)
for $\pi$. The total number of gaps is $O(H^2)$ by (1).

For $i<j$ put $J=2^i$, $N=2^j$, $m=n_i$, $n=n_j$. Require
$J\le N/H^5$, losing $O(H\log H)$ pairs. Exclude two further events.
$$
\begin{array}{ll}
 \text{(i)} & v-n\in[J/H^4,4J]\quad\text{for some }v\in A,\\
 \text{(ii)}& v+w-n\in[J/2,4J]\quad\text{for some }v,w\in A,\ v,w<n .
\end{array}                                                       \tag{2}
$$

For (i), each $v\in A\cap[N,4N]$ excludes $O(\log H)$ choices of
$i$ for this $j$. Each $v$ is in at most three such dyadic bands.
In (ii) both summands are in $S_j=A\cap[N/H^3,2N]$ by the gap
before $n$. The quantity $v+w-n$ is a distance in the set
$S_j\cup(n-S_j)$.

For any finite set of $s$ real numbers there are only $O(s)$
dyadic $J$ having a distance in $[J/2,4J]$. Indeed, listing the
consecutive gaps $g$ of the ordered set, such a distance gives
$\sum_{g\le4J}g/J\ge1/2$. In the sum over dyadic $J$ each $g$
contributes $O(1)$ by geometric summation. Thus (ii) costs
$O(\sum_j |S_j|)=O(F(X)\log H)$ pairs. The total loss is
$O(H\log H+\eta H^2)$.

We can additionally require
$$
                  \mathbf1_A(n+2)=\mathbf1_A(m+2).              \tag{3}
$$
Before any exclusions the same-bit pairs number at least
$H^2/9-O(H)$ by splitting the indices into two classes.
Choose $\eta$ small enough. There remain $\gg H^2$ pairs satisfying
all conditions. The positions $s=n+m$ are distinct and below
$X-10$ for large $X$. For fixed $j$ this follows from distinct $m$.
For $j'>j$ the gap before $n_{j'}$ exceeds $2^{j'}/H^3$, larger
than the offset $m<2N/H^5$.

## Both summands and the direction of the error

Write
$$
 \pi=u+h\sum_{v\in A}10^{-v},\qquad
 u=10^{-L}\left(\lfloor10^L\pi\rfloor+\frac a9\right)
$$
where $L$ is the prefix length. For any marker $v$ put
$U_v=\sum_{q\ge0}\mathbf1_A(v+q)10^{-q}$. Then
$1\le U_v\le100/99$ since consecutive ones are forbidden.

There are no markers in $[s-J/2,s+J/2]$ by (i). For any pair
sum in this interval, (ii) excludes two summands below $n$, and
two summands at least $n$ are too large. Write the larger summand
as $n+q$. Condition (i) forces $0\le q<J/H^4$.
If the smaller summand were below $m$, the gap before $m$ would
place the sum below $s-J/H^3+J/H^4$. Thus in
$[s-J/(2H^3),s+J/2]$ the sums are precisely the mixed sums
$(n+q)+(m+r)$ in that interval with $q,r\ge0$. Both orders
occur and the sum at $s$ is isolated on its **left**. The mixed
sums on the right can include entire clusters.

For any fixed $K\ge4$, expand $10^{s-K}\pi^2$ modulo one. Earlier
pair sums through $s-K$ contribute integers. Through $s+J/2$
the remaining quadratic contribution is exactly $10^{-K}$ times
the part of $2h^2U_n U_m$ with $q+r\le J/2$. Farther terms of
either sum cost $o(10^{-K})$, uniformly as $H\to\infty$.
Indeed a coefficient at position $s+r$ counts at most $s+r$
ordered pairs and $J\ge2^{H/3}$. The term from $u^2$ and the
linear terms before the empty marker interval contribute a
rational phase $\theta_K$ modulo one. All later linear terms
together cost $O(10^{-K}10^{m-4J})$ by (i). Hence
$$
 10^{s-K}\pi^2\equiv\theta_K+10^{-K}(2h^2+\rho)\pmod1,\qquad
       \rho=2h^2(U_n U_m-1)+o(1),\qquad \rho>0.                 \tag{4}
$$
For the strict sign, a marker $m'$ in $[2.2J,2.4J]$ exists by
the same proportional-interval property. The positive term at
$n+m'$ alone outweighs the possible negative later linear terms,
since $m'-m\le1.4J$ and $4J-m\ge2J$. This ensures approach from
the correct side even when the displayed main correction vanishes
in the limit.

## Reading the digits

For $a=0,9$ the phase in (4) is zero. For $a=3,6$, write
$u=v/(3\cdot10^L)$ with $3\nmid v$. The phase is $p/9$ with
$p\in\{1,4,7\}$ since $10\equiv1\bmod9$, $v^2\equiv1\bmod3$
and the linear terms have denominator dividing three.

Take $K=4$ and $t=|h|$. The four digits ending at $s$ give the
four-place integer, padded on the left,
$$
       1111p+2t^2+e,\qquad
       e=\lfloor p/9+\rho\rfloor,\qquad
       0<\rho\le 2t^2\cdot199/9801+o(1).                       \tag{5}
$$
There is no overflow. To make the small check explicit, for $p=0$
the possible integer parts $2t^2+e$ in order $t=1,\ldots,9$ are
$$
 2,\ 8,\ 18,\ 32,\ 50\text{–}51,\ 72\text{–}73,\
 98\text{–}99,\ 128\text{–}130,\ 162\text{–}165 .
$$
For the other phases $t\le6$. For each $p$ use
$0\le e\le\lfloor p/9+2t^2\cdot199/9801\rfloor$ (the upper
arguments are nonintegral). Keeping four-place strings with at
most two distinct digits gives
$$
\begin{array}{c|l}
 p & (t,\ \text{four digits})\\ \hline
 0 &(1,0002),(2,0008),(5,0050),(7,0099)\\
 1 &(1,1113),(2,1119),(5,1161)\\
 4 &(1,4446),(4,4477),(5,4494)\\
 7 &(1,7779).
\end{array}
$$
For $4477$ the excess $4/9+\rho-1$ is in $[0,0.1)$, giving a
third digit zero immediately afterwards. For $0099$, if both bits
in (3) vanish, $U_m,U_n\le1+10^{-3}/(1-10^{-2})$, giving $\rho<1$.
If both equal one, then $1.969\le\rho<1.99$ for large $H$, so the
second ensuing digit is among $6,7,8$. Both cases exclude $0099$
from a two-digit tail. This proves the claimed table. At every
selected position its four-digit block contains both digits of
$Y$, which proves the count after allowing at most fourfold overlap.

## Pairs beyond the period-nine cycle

For $3\nmid a$ the phase $\theta_4$ in (4) is $v/81$ with
$v\equiv a^2\bmod9$, by the same expansion. These nine phases
form one period-nine orbit under multiplication by ten. The cycle
word is $012345679$, $049382716$ or $086419753$ according as
$a^2\bmod9$ is $1,4$ or $7$. All nine cycle edges recur by the
square pattern estimate.

The six-digit block from $s-3$ through $s+2$ always contains
at least two different pairs outside that cycle. To check this,
put $w=100+\mathbf1_A(n+2)$. By (3) and isolation of the letter
$c$, both $100U_n$ and $100U_m$ lie in $[w,w+1/9]$. Thus the
six-digit integer, padded with leading zeros, lies between
$$
 \left\lfloor\frac{10^8v+2t^2(9w)^2}{8100}\right\rfloor
 \quad\text{and}\quad
 \left\lfloor\frac{10^8v+2t^2(9w+1)^2}{8100}\right\rfloor .
$$
Indeed (4) gives the floor of
$10^6v/81+200t^2U_nU_m+o(1)$. There is no wrap since $v\le79$
and $t\le8$. The lower argument is nonintegral because its
numerator is prime to three, and the finite set of upper arguments has a
positive minimum distance to the next strictly larger integer.
Therefore both bounds hold for large $H$.

Here is the entire finite check in Python 3, with assertions enabled.
For each residue the maximum $t$ follows from the possible loop
digits $a$. The function returns adjacent pairs as two-letter strings.

```python
def pairs(z):
    return {z[i:i+2] for i in range(len(z)-1)}

for r, t_max in [(1, 8), (4, 7), (7, 5)]:
    cycle = pairs(f"{10**10*r//81:010d}")
    assert len(cycle) == 9
    for t in range(1, t_max+1):
        for v in range(r, 81, 9):
            for w in (100, 101):
                lo = (10**8*v + 2*t*t*(9*w)**2)//8100
                hi = (10**8*v + 2*t*t*(9*w+1)**2)//8100
                for z in range(lo, hi+1):
                    assert len(pairs(f"{z:06d}") - cycle) >= 2
```

Since these blocks occur arbitrarily late, at least two extra pairs
recur. This proves the eleven-pair assertion.

## Further patterns when the gaps diverge

If consecutive marker gaps tend to infinity, then $U_m,U_n\to1$,
so $\rho\to0$ from above. For $3\mid a$ the blocks now have
$e=0$ in (5), and for every fixed flank length the digit $p$
repeats on both sides for all sufficiently large selected pairs.
Use (4) with larger $K$ on the left and the small positive error
on the right. At least one choice of $p$ gives all these patterns
arbitrarily late.

For $3\nmid a$, addition of $2h^2$ to the four
digits ending at $s$ changes this word locally, with no overflow
since the largest phase is at most $79/81$ and $2h^2\le162$.
To see the alignment on the left, taking a larger $K$ multiplies
the phase forward to $\theta_4$ after $K-4$ shifts, with no
change in the list of earlier linear terms. On the right
$\rho\to0$ preserves every fixed number of ensuing digits.
Pass to an infinite subsequence with the same phase at $K=4$.

These conditional results leave the number of
recurrent adjacent pairs in $\pi$ itself open.
