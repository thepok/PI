# Dilated residues and a determinant count

**Label** — `proof sketch`. This variant of the [five-adic sieve](20261227-five-adic-sieve.md) targets four
recurrent adjacent decimal pairs. It restricts the allowed two-letter
words, then adds integer dilations and their possible carries. The
exponent below is for this changed family. It gives no improvement for
the original unrestricted two-letter count.
The same proof with both letters unrestricted gives a strict
improvement for the mean over dilations, including that original
count at dilation one.

Put $B=9/4$, $L=9/8$, $K=\lfloor B^n\rfloor$, $T=\lfloor L^n\rfloor$,
$D=\lceil\log_{10}T\rceil$, $R=10^D$. Let $\varphi=(1+\sqrt5)/2$ and
$$
 d=\log_5\varphi,\qquad e=\log_{10}\varphi.
$$

## The sieve

For distinct digits $a,b$ let $W_s(a,b)$ be the set of numbers written
with exactly $s$ decimal slots from $\{a,b\}$ and no $bb$. Leading
zeros count, and $W_0(a,b)=\{0\}$. Define $G_n(x)$ to count **distinct**
integers $1\le k\le K$ for which
$$
 \lfloor5^nkx\rfloor\equiv mQ+c\pmod{5^n},\qquad
 Q\in W_n(a,b),\quad 1\le m\le T,                         \tag{1}
$$
for some ordered pair $a,b$ and some carry
$$
 c=\lfloor my\rfloor,\qquad
 \frac VR\le y<\frac{V+1}{R},\qquad V\in W_D(a,b).
$$
No divisibility of $k$ by $m$ is required. The crossing between $Q$ and
$V$ is left unrestricted. The carry test is the finite integer range
$\lfloor mV/R\rfloor\le c\le\lfloor(m(V+1)-1)/R\rfloor$.
Let $P_n(x)$ count distinct successful pairs $(k,m)$. Then
$G_n(x)\le P_n(x)$.

**Label** — `conjecture`. One sufficient target for π is
$$
                     \liminf_n G_n(\pi)/T=0.                \tag{2}
$$

Indeed suppose some fixed positive integer multiple $Mx$ is irrational
and has at most three recurrent adjacent decimal pairs. Its eventual
graph on recurrent digits is strongly connected. With three vertices
and at most three edges the stream would eventually be periodic. With
two vertices the transitions in both directions are necessary and
exactly one loop is present, since alternation is periodic. Thus after
some fixed $r$ fractional digits it uses $\{a,b\}$ with no $bb$.
For each $1\le m\le \lfloor T/(M10^r)\rfloor$ take
$$
                     k=mM2^n10^r\le K .
$$
The final $n$ decimal digits of $\lfloor10^{n+r}Mx\rfloor$ give $Q$.
Its fractional tail gives $y=\{10^{n+r}Mx\}$ and the next $D$ digits
give $V$. Taking the floor after multiplication by $m$ gives (1).
These distinct multipliers show
$$
               \liminf_n G_n(x)/T\ge 1/(M10^r).
$$
Hence (2) forces four recurrent pairs for every fixed positive integer
multiple of π. In particular the 11/12 block control from the [shifted
blocks note](20261227-shifted-blocks.md) fails (2), although its repeated-coefficient estimates
suffice for the upper bound below. A concrete failing control is
$3+\sum_{j\ge1}10^{-2^j}$, which gives all $T$ multipliers at every
level with $M=1,r=0$.

For uniform $x$ on a unit interval, the measure of even one hit is
$$
 O(KT\varphi^n T^e/5^n)=O(0.84^n).
$$
In fact $|W_s|=O(\varphi^s)$ by the Fibonacci recurrence, each $m,V$
allows at most two carries, and $\varphi^D=O(T^e)$. Summing tails proves
eventual vanishing for almost every $x$. This gives no pointwise
estimate for π.

## Counting the multipliers for π

Use the one-term estimate of Darling's Theorem B as stated in the local
five-adic sieve. For every fixed $\eta>0$ and all large nonzero
integers $z$ in absolute value, it gives
$\|z\pi\|c_{\{5\}}(z)>|z|^{-\eta}$, where $c_{\{5\}}$ removes powers of
five. Subject to this external input, set $\gamma=2/(1+d)$. Then
$$
         G_n(\pi)\le P_n(\pi)\le K^{d+o(1)}T^{\gamma d+e}.     \tag{3}
$$
In powers of $K$ the right side has exponent
$d+(\gamma d+e)\log_B L=0.39621074\ldots$ up to $o(1)$.
The forced count has exponent $\log_B L=0.14524435\ldots$.
Counting separately for each $m,V$ by the original low-digit
argument would instead give $K^{d+o(1)}T^{1+e}$, with exponent
$0.47459\ldots$.

**Proof.** Fix one witness per successful $(k,m)$. With some $p\in\mathbf Z$,
$$
          |5^nk\pi-m(Q+V/R)-5^np|<2.
$$
Here the floor error is less than one and the carry interval has
width $m/R\le1$. Write $g=\gcd(k,m,p)$ and
$(u,v,w)=(k,m,p)/g$. Split into dyadic ranges $J\le g<2J$, $J\le T$.
For each such range write $U=T/J$ and choose
$$
       t=\left\lceil\log_5(K/J^2)+\gamma\log_5 U\right\rceil,
       \qquad s=\lfloor\gamma\log_5 U\rfloor.
$$
Uniformly $0.35n<t<0.62n$ for large $n$. Group witnesses
by $a,b,V$ and by the last $t$ decimal
digits $Q_t$ of $Q$. Define
$$
 w_t=5^{n-t}w+v(Q-Q_t)/5^t\in\mathbf Z.
$$
For every member of a group,
$$
 \left|5^{n-t}u\pi-w_t-v\frac{Q_t+V/R}{5^t}\right|
              <\frac{2}{J5^t}.                              \tag{4}
$$
For two members form $\Delta=v'u-vu'$. Eliminating the two real
coefficients in turn gives
$$
 |5^{n-t}\Delta\pi-(v'w_t-vw'_t)|<4T/(J^2 5^t),                 \tag{5}
$$
$$
 \left\|\Delta\,\frac{Q_t+V/R}{5^t}\right\|
           <4K/(J^2 5^t)\le 4/5^s,\qquad |\Delta|\le KT/J^2.    \tag{6}
$$

**Counting slopes inside a group.** If $\Delta=0$, (5) gives
$v'w_t=vw'_t$, since $4T/(J^2 5^t)<1$. All triples $(u,v,w_t)$
of a given slope $u/v$ therefore lie on one rational ray. Their
common divisors have no prime factor other than five. Indeed a prime
other than five dividing all three would also divide $w$ by the
formula for $w_t$, against $\gcd(u,v,w)=1$. Since $1\le v\le T$, the
ray contributes only $O(n)$ possible triples, each obtained from
its primitive vector by a power of five. Each permits at most $2J$
original pairs $(k,m)=(gu,gv)$.

Now pick a vector $P_i=(u_i,v_i)$ for each of the $r$ distinct slopes
in the group. For some $i$, the values
$\det(P_i,P_j)$ with $j\ne i$ include at least $(r-1)/2$ distinct
nonzero integers. Indeed, each unordered pair $j,h$ of different
indices can collide under projection $P\mapsto\det(P_i,P)$ for at
most one $i$, since $P_j-P_h$ is parallel to at most one chosen
direction. Averaging the at most $\binom r2$ collisions over $i$ gives
a projection with at most $(r-1)/2$ collisions. Every repeated value
beyond its first occurrence costs at least one collision. Thus the
group contributes at most $O(nJ)$ times one plus the number of its
distinct nonzero determinants.

**How many determinants.** Across all groups at this $J$, the number
of distinct nonzero $\Delta$ in (5) is at most
$U^{2-\gamma}\exp(o(n))$. In fact, for the difference $h$ of any two
distinct such determinants, allowing zero as well, we have
$|h|\le 2KT/J^2$ and $\|5^{n-t}h\pi\|<8T/(J^2 5^t)$.
The multiplier $5^{n-t}h$ has absolute value between $5^{n-t}$ and
$2(5BL)^n$. The external input therefore gives, uniformly,
$$
          |h|\ge c_{\{5\}}(h)
                  \ge (J^2 5^t/T)\exp(-o(n)).
$$
Spacing in $[-KT/J^2,KT/J^2]$ proves the count since
$KT^2/(J^4 5^t)\le U^{2-\gamma}$. With $h=\Delta$, the same estimate
gives $5^{\nu_5(\Delta)}\le U^{2-\gamma}\exp(o(n))$.

**How many groups per determinant.** Fix a nonzero $\Delta$,
$a,b,V$, and let $q=\nu_5((b-a)\Delta)$. We have $q\le t-s$ for all
large $n$, since
$5^q\le5T^{2-\gamma}\exp(o(n))$ whereas
$5^{t-s}\ge K/J^2\ge K/T^2$. Among the $t$ decimal positions in
$Q_t$, indexed upwards from zero at the units place, fix all but
the $s$ consecutive positions $t-s-q,\ldots,t-q-1$. There are
$O(\varphi^{t-s})$ choices for the two outside fragments. For those
fixed fragments, varying the middle positions changes the phase in
(6) by a fixed unit modulo $5^s$ times
$$
            \frac{1}{5^s}\sum_{i=0}^{s-1}e_i10^i,
                           \qquad e_i\in\{0,1\}.
$$
These phases are distinct modulo one, by taking the least index where
two binary strings differ. They have spacing at least $5^{-s}$.
Hence (6) permits only $O(1)$ strings, including when $s=0$.
There are at most $O(T^e\varphi^{t-s})$ groups per determinant.

**Summation.** Altogether this dyadic range contributes at most
$$
 \exp(o(n))\,J T^e\big(\varphi^t+
                          U^{2-\gamma}\varphi^{t-s}\big).
$$
The two terms have the same order because $2-\gamma=\gamma d$.
The bound becomes
$$
           \exp(o(n)) K^d T^{\gamma d+e}J^{1-2d-\gamma d}.
$$
The exponent of $J$ is $-0.05833\ldots$. Summing gives (3).

The bottleneck is the possible number of distinct rational rays.
When the counterfactual two-letter tail holds, the forced family itself
has proportional triples at one fixed $n$ and $r$. Estimate (3) allows
that family.

## Mean over dilations with both letters unrestricted

Drop the $bb$ restriction in both $Q$ and $V$. Let $H_{n,m}(x)$
count the successful $k$ for fixed $m$ in this enlarged sieve.
At $m=1$ the only possible carry is zero, so $H_{n,1}$ is exactly
the original two-letter count $H_n$. Write
$$
 D_2=\log_5 2,\qquad E_2=\log_{10}2,\qquad
 \gamma_2=2/(1+D_2).
$$
Every step of (3) still applies with $2$ replacing $\varphi$, including
the single-block estimate in (6). Now $\gamma_2<\gamma$, the lower
bound for $t$ is unchanged, and $1-2D_2-\gamma_2D_2<0$. Since
$\gamma_2 D_2=2E_2$,
$$
 \frac{1}{T}\sum_{m=1}^{T} H_{n,m}(\pi)
 \ \le\ K^{D_2+o(1)}T^{3E_2-1}
 \ =\ K^{0.4166009258\ldots+o(1)} .
$$
Here $3E_2-1<0$ because $8<10$. This saves a power compared to
the $K^{D_2+o(1)}$ low-residue bound. At dilation one alone
the [graph estimate](20261227-sieve-potentials.md) is already
stronger, with exponent below $0.41155$ in powers of $K$. For any fixed
$0.416600926<\alpha<D_2$, the fraction of $m$ with
$H_{n,m}(\pi)>K^\alpha$ is exponentially small. This gives no new
bound for the specified dilation $m=1$.

The conjectural target for three recurrent digits is that the
displayed mean has liminf zero. Indeed any fixed multiple with only
two recurrent digits forces the first $\lfloor T/(M10^r)\rfloor$
dilations each to have a hit by the construction above. The same
conclusion follows from the weaker condition that the fraction of
nonempty dilations have liminf zero. For uniform $x$ the expectation
of the mean is $O(K\,2^n T^{E_2}/5^n)=O(0.933^n)$ by the carry count.
Thus the mean tends to zero almost everywhere by summability. The
remaining gap is from a growing bound on that average to excluding
positive proportions of nonempty dilations.

More generally one may use any family of possible future tails
covered by $T^{\sigma+o(1)}$ intervals of length $1/T$.
Use their left endpoints in (4), absorbing at most one unit of
error before division there. Group by interval in place of $V$.
The same proof replaces $e$ or $E_2$ from the carry count by
$\sigma$, leaving $\gamma$ or $\gamma_2$ unchanged. For unrestricted
two-letter words the saving over the low-residue estimate persists
for $\sigma<1-2E_2=\log_{10}(5/2)$.

## Experiment

**Label** — `experiment`. Run Python 3 on [pi_dilated_residues.py](../../../../workflows/experiments/pi_dilated_residues.py). It enumerates
the finite carry ranges and all successful multipliers, with integer
rounding checked against rational Machin enclosures. The single-dilate
column restricts to $m=1$. The sparse control above is checked at each
of its $T$ forced arguments.

| $n$ | $T$ | single dilate | $G_n(\pi)$ |
|---:|---:|---:|---:|
| 4 | 1 | 18 | 18 |
| 5 | 1 | 11 | 11 |
| 6 | 2 | 9 | 15 |
| 7 | 2 | 10 | 17 |
| 8 | 2 | 10 | 18 |
| 9 | 2 | 6 | 15 |
| 10 | 3 | 2 | 8 |
| 11 | 3 | 0 | 4 |
| 12 | 4 | 0 | 9 |
| 13 | 4 | 2 | 13 |
| 14 | 5 | 3 | 7 |
| 15 | 5 | 2 | 5 |
| 16 | 6 | 0 | 2 |
| 17 | 7 | 0 | 3 |

At $n=11$ the single-dilate count is zero while the enlarged test has
four hits including $k=392$. Finite results do not settle (2).

For the unrestricted two-letter version, the same sweep gives

| $n$ | $T$ | $H_{n,1}(\pi)$ | $\sum_{m\le T}H_{n,m}(\pi)$ |
|---:|---:|---:|---:|
| 4 | 1 | 19 | 19 |
| 5 | 1 | 18 | 18 |
| 6 | 2 | 15 | 35 |
| 7 | 2 | 18 | 49 |
| 8 | 2 | 19 | 43 |
| 9 | 2 | 12 | 36 |
| 10 | 3 | 7 | 34 |
| 11 | 3 | 10 | 48 |
| 12 | 4 | 9 | 70 |
| 13 | 4 | 6 | 52 |
| 14 | 5 | 7 | 50 |
