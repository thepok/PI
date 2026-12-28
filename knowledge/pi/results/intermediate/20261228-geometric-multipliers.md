# Three recurrent pairs along geometric multipliers

**Label** — `proof sketch`. Put $s=\log_{10}(1+\sqrt2)<0.383$.
For any irrational $x$, integer $g\ge2$ coprime to ten, and integer $H\ge1$,
at most $O(H^s)$ of
$$
                       g^j x,\qquad 0\le j<H,
$$
admit **any rational translate** with at most three recurrent adjacent
decimal pairs. The constant is absolute. This includes every arithmetic
progression of $H$ exponent indices by replacing $x$ and $g$.
For at most two recurrent digits the same assertion holds with
$s=\log_{10}3$. A finite-window version for $\pi$ is below. Both exponents $s$
can be reduced by $1/2000$ as proved below. All the bounds
extend to any integer multiplier $g\ge2$ other than a power of
ten. Neither assertion excludes $j=0$.

## A common multiplier and two residue constraints

As in [binary slopes](20261227-binary-slopes.md#one-common-signed-expansion-test),
group the selected indices by the ordered digit pair, loop digit first.
There are at most 90 groups, since the recurrent graph is strongly
connected and a cycle would give a periodic tail. Normalize the digits
by sending the loop digit to zero and the other to one. The resulting
irrational tails use $0,1$ without adjacent ones.

For each group there exists a positive rational $c$ with every
$c g^j$ a positive integer representable with signed decimal digits
$-1,0,1$ in which equal nonzero digits are never adjacent. Indeed
take the same sufficiently late cutoff in all streams. The normalized
tails have the form $y_j=g^j z+b_j$ with common irrational $z$ and
rational $b_j$. For $T y=\{10y\}$, the vector of real differences
$T^n y_j-g^{j-j_0}T^n y_{j_0}$ for the least selected index $j_0$
takes only finitely many values by boundedness and rational residues.
Two distinct equal-length blocks of $y_{j_0}$ have identical pairs
of initial and final vector states, by unbounded block complexity.
Subtract the block identities at these two starts. The corresponding
block integer differences have ratios $g^{j-j_0}$, yielding $c$ after
taking absolute values. A difference of two words without adjacent
ones has the stated signed restriction.

Split each group by $j\bmod4$, and write its integers as
$u G^h$, where $G=g^4$, $0\le h<H$ and $u$ is the integer at the
least remaining exponent. Strip a common power of ten so $u$ is a
unit modulo ten, by its least significant nonzero digit. Write
$$
  a=v_2(G-1)\ge4,\qquad b=v_5(G-1)\ge1,\qquad
  Q_k=2^{(k-a)_+}5^{(k-b)_+}.
$$
By lifting the exponent, $G$ has exact order $Q_k$ modulo $10^k$.
Take $k$ largest with $Q_k\le H$. Then $H<10Q_k$ and each low
$k$-digit residue accounts for at most ten indices.

The signed words of length $l$ number $O((1+\sqrt2)^l)$ by the
two-state count of endings in zero or nonzero. We can save the
initial digits forced by the valuations even when $a$ and $b$
are large and unequal.

* The first $\min(b,k)$ digits, read from the right, are fixed
  by the residue modulo $5^{\min(b,k)}$, since $-1,0,1$ are
  distinct modulo five.
* When $a>b$ and $k>b$ the next $l=\min(a,k)-b$ digits are prescribed
  modulo $2^l$ after subtracting the first $b$ digits and dividing
  by $10^b$. There are at most $2^{\lceil l/2\rceil}$ legal
  possibilities. For each successive two positions the parity of
  the first requires either zero or one of the two signs.
  After zero the next digit has at most two choices. After a
  nonzero digit it has at most one, since its parity is determined
  by the remaining residue and the preceding sign cannot repeat.
  Division by ten after removing a known digit loses just one
  bit of modulus.
* The remaining $(k-\max(a,b))_+$ digits have the unrestricted
  signed word count.

Thus the total is $O(Q_k^s)$, since $\sqrt2<5^s$ and
$10^s=1+\sqrt2$. This proves the claim. Without the adjacency
rule use $3^l$ unrestricted words and at most $2^l$ in the second
step, with $2<5^{\log_{10}3}$. In that case the digit range in the
normalization is simply the pair of recurrent digits.

## Common windows for actual $\pi$

Fix $0<\beta<1$. Put $\alpha=\log_{10}\varphi$, where
$\varphi=(1+\sqrt5)/2$, and write
$$
 I=[\lceil N^{(1+\beta)/2}\rceil,N),\qquad
 \mathcal G(N)=(\log N)^{3/2}/\log\log N .
$$
Use zero-based starts in the fractional digits. For all sufficiently
large $N$ allow positive integers $m,P$, with $g,H$ as above, and
$$
          m\le 10^{N^\beta},\qquad
          P g^{2\alpha(H-1)}\le N^\beta .                       \tag{1}
$$
Consider the streams of $m g^j\pi+b_j$ for $0\le j<H$.
Allow any translations independently provided $10^i b_j\bmod1$
has common period $P$ on $I$.

* On $I$ all but $O_\beta(H^s)$ of these streams have **four
  different adjacent pairs**, each counted at least $c_\beta\log N$
  times. This uses the [published irrationality bound for
  $\pi$](https://arxiv.org/abs/1912.06345).
* Conditional on [Anderson's Theorem 4](20261227-common-multiplier.md#external-input-and-scope)
  the same holds with $c_\beta\mathcal G(N)$ occurrences.
  Constants $c_\beta>0$ may differ.

For example, for $g=3$ these statements apply to $\pi,3\pi,9\pi,\ldots$
over runs of order $\log N$ exponents. They also allow a common
starting exponent of order $N^\beta$ by absorbing it into $m$.
Which indices are exceptional may change with the window.

### Intervals with few edges

Use $B$ disjoint packets in $I$, specified below. Call an index
clean in a packet if the walk of its adjacent pairs there uses
at most three distinct directed edges. A walk of this kind can
use the graph with both crossings on two digits and exactly one
loop. Otherwise every cyclic component is a simple cycle, and
there are at most three steps between different components.
In particular, out of four consecutive disjoint subintervals of
edge starts at least one stays entirely within a cycle of length
$p\le3$.

First take $B\gg_\beta\log N$ disjoint packets
$[A,16^4 A)$, with $A$ increasing by a factor $16^4$ and starting
at the left endpoint of $I$. If there is a cyclic run as above in
an entire subinterval $[D,16D)$, $D=16^r A$, $0\le r<4$,
compare fractional tails at $D$ and $D+pP$. Their translations agree.
This gives
$$
 \|m g^j(10^{pP}-1)10^D\pi\|\le10^{-15D+pP}.
$$
The multiplier of $\pi$ is a positive integer of size
$10^{D+o(D)}$ by (1). This contradicts
$\|q\pi\|>q^{-6.104}$ for sufficiently large positive integers $q$.

For the stronger version use [the unmarked bands](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier)
with $X=N^{1-\beta}$. Take $B\gg_\beta\mathcal G(N)$ disjoint
packets $[A,A+24U)$ of starts there, with $K/N^\beta\to\infty$,
$K\le U/20$, on which
$$
        \|c10^i\pi\|>10^{-6U} \qquad(1\le c\le10^K).             \tag{2}
$$
In the nonbranching case a clean walk visits at most two cyclic
components. Visiting three would require at least three cycle edges
and two connecting edges. With at most three transitions, a cyclic
run lasts at least $8U$ starts. Comparing tails $pP$ apart again
contradicts (2), since $m g^j(10^{pP}-1)\le 10^K$ and $pP=o(U)$.

Every clean index thus uses a two-digit graph with one loop.
It remains to show that only $O(H^s)$ indices can be clean in
one packet. Indeed a stream with fourth-largest pair count below
$B/200$ loses at most $97B/200$ packets to edges outside its top
three. Summing the clean counts over the packets gives the result.

### One signed difference per packet

Let $j_0$ be the least clean index if there is one, and put
$t_i=\{10^i (m g^{j_0}\pi+b_{j_0})\}$ and $M=g^{H-1}$.
Take $L=8A$ in the first version and $L=8U$ in the second.
Use starts $i=A+kP$, $0\le k\le C_0 M^{2\alpha}$ for a sufficiently
large absolute $C_0$. Their maximum displacement is $O(N^\beta)$,
hence $o(A)$ in the first version and $o(K)$ in the second.

Each of $t_i,t_{i+L}$ can have only $O(M^\alpha)$ different
initial words of length $r=\lceil\log_{10}(100M)\rceil$. Indeed
these words stay inside the packet and the number of binary words
of length $r$ without adjacent ones is $F_{r+2}\ll\varphi^r$
with $F_1=F_2=1$. Choose distinct starts $i<i'$ with both initial
words identical at the two respective endpoints. For every clean
$j$, the difference of the corresponding fractional tails at
$i,i'$ is exactly $g^{j-j_0}(t_i-t_{i'})$, and likewise at $i+L,i'+L$.
Indeed the identity holds modulo one by the common translation period.
The right side is below $1/100$ in modulus. The left side is at most
$9(10/99)+10^{-r}$ by the no-adjacency rule, so no wrap is possible.

Subtract the second identity from $10^L$ times the first.
The differences of the length-$L$ block integers are
$$
          g^{j-j_0} D,\qquad
          D=10^L(t_i-t_{i'})-(t_{i+L}-t_{i'+L}).
$$
Here $D$ is a nonzero integer. Otherwise for
$c=m g^{j_0}(10^{i'-i}-1)$ we would have
$\|c10^i\pi\|\le10^{-L}$ by equality of the two blocks.
In the first version $c10^i=10^{A+o(A)}$, contradicting the same
published bound. In the second $c\le10^K$ contradicts (2).
For each of the nine possible digit gaps $d$, divide the block
differences by $d$ and take absolute values. Within a group
the common positive rational factor is $|D|g^{-j_0}/d$.
The signed expansion bound therefore applies in each packet.

## Uniform strict power saving

In all the estimates above one can replace $s$ by $s-1/2000$,
including for variable $g$. Here are details independent of any
external cancellation theorem. Write $\lambda=10^s$, and let $D_n$
be the signed integers formed by $n$ allowed digits, leading zeros
permitted. This works for either digit rule. All these integers give
distinct residues modulo $10^n$, by successive reduction.

**Two separated blocks.** Suppose $q=10^n$, $B=10^d$ with $d\ge n$,
$G=1+BD$ and $u,D$ both coprime to ten. Among $0\le t<q$ the count
with $uG^t$ signed-admissible is
$$
                    O\big(\lambda^n 10^{-n/1000}\big).
$$
It suffices to consider large $n$. All successes have the same low
$d$ signed digits $c$, since $uG^t\equiv u\bmod B$. Set
$a=(u-c)/B$, $b=uD$, $A=uD^2$. The binomial theorem gives
$$
 (uG^t-c)/B \equiv a+bt+B A\binom t2 \pmod{Bq}.
$$
Hence $w=a+bt\bmod q$ must lie in $D_n\bmod q$. Also
$$
              z=A\binom t2+\lfloor(a+bt)/B\rfloor
$$
must belong to $D_n+\{0,-1\}$ modulo $q$, by looking at the block
beginning $2d$ places from the right. The correction accounts for
flooring the possibly negative intervening signed $d$ digits.

Put $l=\lfloor n/500\rfloor$, $R=10^l$, and $e(x)=\exp(2\pi i x)$.
The last test requires $\|z/q-v/R\|\le1/(9R)+1/q\le1/(4R)$ for
some $v\in D_l$. The kernel
$$
             K_R(x)=R^{-2}\left|\sum_{j=0}^{R-1} e(jx)\right|^2
$$
is at least $4/\pi^2$ there when applied to $z/q-v/R$. Its Fourier
coefficients are nonnegative, sum to one, and have constant term
$1/R$. It therefore suffices to show, uniformly for $1\le k<R$,
$$
 \left|\sum_{\substack{0\le t<q\\ a+bt\bmod q\in D_n\bmod q}}
                  e(kz/q)\right|\ll\lambda^n 10^{-n/500}.
 \tag{3}
$$
Indeed summing the kernels over $v$ gives an upper bound
$O(\lambda^{n+l}R^{-1})$ as needed, since $s<1/2$.

**Quadratic cancellation.** Removing the floor in (3) costs at most
$2\pi R/q$ per term. The phase becomes $kAt^2/(2q)+\theta t$
up to a constant. On $0\le t<q$ expand $e(\theta t)$ into the
$q$ additive characters. Their coefficients have total absolute
value $O(1+\log q)$, by the geometric-sum bound
$\min(1,(2q\|\theta-j/q\|)^{-1})$ at frequency $j$.
Since $q$ is even, $e(kAt^2/(2q))$ is periodic modulo $q$.
Substituting $t\equiv b^{-1}(w-a)\bmod q$ thus reduces the task to
bounding, for arbitrary integer $L$,
$$
 \sum_{w\in D_n}e\left(\frac{Cw^2+2Lw}{2q}\right),
 \qquad C=kA(b^{-1})^2,\quad \gcd(C,q)\le k.
$$
Here $b^{-1}$ is any integer inverse modulo $q$.

Split $w=w_0+10^m w_1$, $m=\lfloor n/2\rfloor+1$, $r=n-m$.
As $2m>n$, the high block has phase
$(Cw_0+L)w_1/10^r$ up to a constant, with only the preceding
digit restricting its initial state. Each slope
$v=Cw_0+L\bmod 10^r$ has at most $10^{m-r}k\le100R$ low blocks by
the linear congruence.

For each fixed preceding digit let $F(v)$ be the sum of
$e(vw_1/10^r)$ over allowed high blocks. Orthogonality gives
$$
              \sum_{v\bmod 10^r}|F(v)|^8\ll 10^r E^r,
 \qquad E=250\text{ or }1107,\qquad 10E/\lambda^9<0.9 ,
$$
respectively with or without the adjacency rule. Indeed, dropping
the preceding-digit condition and negating four words, the moment
counts eight words summing to zero modulo $10^r$, times $10^r$.
Every column sums to zero separately since its absolute sum is at
most eight. Without adjacency this gives $[x^0]\,(1+x+x^{-1})^8=1107$
choices per column. With adjacency, classify columns by the number
$i=0,\ldots,4$ of positive signs, equal to the number of negative
signs. The transition count from $i$ to $j$ is
$[x^jy^j]\,(1+x)^i(1+y)^i(1+x+y)^{8-2i}$. The resulting matrix
$$
 \begin{pmatrix}
 1&56&420&560&70\\
 1&43&240&230&20\\
 1&32&131&92&6\\
 1&23&69&37&2\\
 1&16&36&16&1
 \end{pmatrix}
$$
sends $(100,53,29,16,10)^\top$ componentwise below $250$ times
itself. Starting in state zero proves the moment bound.
For an independent finite check run
`python workflows/experiments/pi_geometric_moment.py`.
The script enumerates all $3^8$ possible next columns from each
state and verifies the rational inequalities by integer arithmetic.

Hölder over the low blocks for each preceding digit therefore
bounds the quadratic sum by
$$
 O\big(\lambda^{7m/8}(R\,10^r E^r)^{1/8}\big)
           \ll\lambda^n (R\,0.9^r)^{1/8}.
$$
Since $r=n/2+O(1)$ and
$(\tfrac12\log_{10}(10/9)-1/500)/8>1/500$, this proves (3)
even with the $O(1+\log q)$ Fourier cost.

**Reduction to these blocks.** Return to the original $G=g^4$ and
put $d_0=\max(a,b)$ with the original valuation notation.
At every $k\le d_0$ the elementary forced-digit count above is
$O(Q_k^{s-0.01})$, since $\sqrt2<5^{\log_{10}(1+\sqrt2)-0.01}$
and $2<5^{\log_{10}3-0.01}$. This suffices if $H\le Q_{d_0}$.
Otherwise split $h$ modulo $Q_{d_0}$. There are at most
$O(Q_{d_0}^{s-0.01})$ successful classes. Within each, the new base
$G^{Q_{d_0}}$ has both valuations of its difference from one equal
to $d_0$, by lifting the exponent. The new exponent is less than
$H/Q_{d_0}$ using the least nonnegative representative.

Let $p=\lceil\log_{10}(H/Q_{d_0})\rceil$, $j=\lceil p/2\rceil$,
$n=p-j$. Split these exponents once more modulo $10^j$.
There are at most $O(\lambda^j)$ successful classes because the
first $d_0$ signed digits are fixed and the next $j$ distinguish the
classes by exact order modulo $10^{d_0+j}$. The final base has
both valuations $d=d_0+j\ge n$, each multiplier is still a unit,
and the final exponent lies in $[0,10^n)$. Applying the two-block
bound (using a constant for bounded $n$) now gives
$$
 O\big(Q_{d_0}^{s-0.01}\lambda^{p}10^{-n/1000}\big)
                  \ll H^{s-1/2000},
$$
uniformly as asserted.

## Multipliers sharing factors with ten

These conclusions extend to **every integer $g\ge2$ other than a
power of ten**, keeping (1) with the original $g$. If
$v_2(g)=v_5(g)$ write $g=10^a g_1$ and let $j_*$ be the largest
exponent being tested in a group. If $c g^j$ is signed-admissible,
so is $10^{a(j_*-j)} c g^j=(10^{aj_*}c)g_1^j$. This shifts
digits and allows the coprime estimate.

When $v_2(g)\ne v_5(g)$ at most **five** exponents are exceptional
in the infinite assertion. In the finite one, the same bound of
five holds after decreasing the constants $c_\beta$. To see this,
every nonzero signed-admissible integer has equal 2- and 5-adic
valuations by looking at its last nonzero digit. On each clean
packet there is a single nonzero integer $D$ such that
$g^{j-j_0}D/d_j$ is signed-admissible, with digit gap
$1\le d_j\le9$. Thus
$$
 (j-j_0)(v_2(g)-v_5(g))+v_2(D)-v_5(D)
                = v_2(d_j)-v_5(d_j)\in\{-1,0,1,2,3\}.
$$
Any six streams with fewer than $B/1000$ fourth-pair occurrences
each would have a common clean packet by the same union bound.
For the infinite statement, compare unnormalized tails of all
selected streams at once by the finite-state argument above.
The nonzero block differences are again $g^{j-j_0}D$, and dividing
by the respective digit gaps gives the same valuation equation.
The argument also works for the two-digit version of the infinite
statement.

The restriction on $g$ matters. Multiplying by ten just moves the
decimal point. Even the coprime estimate is consistent with the
original number being exceptional, for instance a decimal using only zero and one
with ones at the positive square positions. No assertion here
establishes four recurrent pairs for $\pi$ itself.
