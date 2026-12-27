# Three simultaneous decimal tails from one short-period return

**Label** — `proof sketch`. Keep the parameters $N=2^k$, $H=\lfloor\sqrt{k}\rfloor$,
$q$ the largest power of three at most $2k$, and the numerator test (1) of
[repeated residues](20261227-repeated-residues.md). No common class or
second numerator will be needed. Consider only integer orders
$$
             3H/5\le t\le 4H/5.
$$
Write $D=9\cdot3^{v_3(t)}$, $Q=q/D$, $M=(10^t-1)/D$.
Set $R=\lfloor H^{1/4}\rfloor$. Exclude $t$ if for some integers $a,b$
$$
           0<\max(|a|,|b|)\le R,\qquad Q\mid9(a+b10^t).          \tag{1}
$$
This excludes only $O(H^{3/4})$ orders at each large level.

Suppose **one** nonexcluded $t$ gives
$$
 |Mq10^n x-p|<10^{-H},\qquad 3\nmid p,\qquad N\le n<2N+k.      \tag{2}
$$
Writing $x_i=\{10^i x\}$, let
$$
 U_j=(x_{n+t+j}-x_{n+j},\ x_{n+2t+j}-x_{n+t+j})\pmod1.
$$
Every open square of side $d\ge C H^{-1/12}$ on the two-dimensional torus
contains $U_j$ for $\gg Hd^2$ distinct $0\le j<H/10$ at large $k$.

If (2) holds at infinitely many levels with the indicated orders, then
every triple of circle points can be translated together into the limit
set $F$ of the decimal tails. The number $p_x(r)$ of recurrent words of
length $r$ satisfies
$$
                         p_x(r)\ge10^{2r/3}.                    \tag{3}
$$
The entropy exponent $2/3$ is sharp even with successes at **every**
large level. In particular this criterion can hold without unboundedly many
repeated labels, which would give all words. No converse implication
with this restricted range of orders is assumed. The new
arithmetic question for $\pi$ is whether even this single return occurs
infinitely often at nonexcluded orders. None of the observed levels
$9\le k\le21$ tests the asymptotic conclusion, since $Q\le3$ there.

## Why most orders work

Throughout the range $Q\ge cH$ for an absolute $c>0$. All $Q$ are powers
of three, hence multiples of the largest such power $Q_0\le cH$.
With $b=0$ condition (1) is impossible for large $H$. For fixed $a,b$
with $b\ne0$, two distinct excluded orders $t,t'$ for this pair obey
$Q_0\mid9b(10^t-10^{t'})$. Thus $Q_0\mid81b(t-t')$ by the elementary
valuation identity $v_3(10^u-1)=2+v_3(u)$. These orders are spaced by
$\gg H/R$, giving $O(R)$ orders per pair and the claimed $O(R^3)$ total.

## Simultaneous distribution

From (2), modulo one,
$$
 U_j=\frac{p10^j}{Q}(1,10^t)
        + O(10^{t+j-H}/Q).
$$
For $j<H/10$ the perturbation is exponentially small. Use the common
law in [repeated residues](20261227-repeated-residues.md#why-the-labels-reach-a-prescribed-target)
with $J=\lfloor H/10\rfloor$ instead of $\lfloor H/3\rfloor$.
The same inner bound there is $O(k^{-1/12})=O(H^{-1/6})$ for each
nonzero frequency $(a,b)$ of maximum norm at most $R$. Indeed the
reduced denominator of $p(a+b10^t)/Q$ exceeds nine by (1), is a power
of three and is at most $2k$. The estimate uses only elementary
completion. The fixed change in $J$ changes just the constants.

Test the unperturbed points with a product of two height-one triangles,
each supported on the middle half of its target interval. Its mean is
$d^2/16$. In each variable the Fourier coefficients are bounded by
$C\min(d,1/(dh^2))$ for $h\ne0$, with absolute sum $O(1)$ and tail
above $R$ of size $O(1/(dR))$. Thus the total error is
$O(H^{-1/6}+1/(dR))$. At the stated widths and with $C$ sufficiently
large the mean remains $\gg d^2$. The perturbation fits inside the
margins and each offset has probability $O(1/H)$, proving the count.

For any desired two successive differences, take limits of the three
tails as the level grows. This gives the simultaneous translation
assertion by compactness. In particular
$(v-u,w-u)$ for $u,v,w\in F$ fills the torus. At length $r$, each point
of $F$ belongs to a closed interval of a recurrent word, by a subsequence
argument. Each triple of words therefore covers area at most $4\cdot
10^{-2r}$ in these two coordinates. Apply the resulting lower bound at
$mr$ and use $p_x(mr)\le p_x(r)^m$ before letting $m\to\infty$.
This proves (3) and gives at least 22 recurrent pairs. The
[configuration bound](20261227-simultaneous-tails.md) deals with more rows.

## One bounded ternary multiplier for a prescribed triple

**Label** — `proof sketch`, using [Host's theorem as stated and proved
by Hochman, Theorem 1.1, p. 2](https://arxiv.org/pdf/2103.08938#page=2).
Suppose the input eventually avoids a word $w$. For every fixed open
box $V\subset\mathbb T^3$, there is $A=A(w,V)$ such that at every
sufficiently large success in (2) some **single** $0\le a\le A$ gives
$$
     3^a(x_{n+j},x_{n+t+j},x_{n+2t+j})\bmod1\in V
$$
at $\gg_{w,V}H$ distinct offsets $0\le j<H/10$. The exponent may
change with the level. This does not select zero as the exponent.

Let $F_w$ be the compact set of circle values of digit streams omitting
$w$, including endpoint aliases. It is covered by $O_w(10^{hr})$ closed
decimal intervals of length $10^{-r}$ for
$h=|w|^{-1}\log_{10}(10^{|w|}-1)<1$, by inspecting disjoint blocks.
Use the same common law on offsets as above and let $\mu$ be a
subsequential weak limit of the triple distributions with all three
tails in $F_w$. Then $\mu$ is supported on $F_w^3$ and invariant under
multiplication by ten, since changing the first uniform summand of the
offset by one changes the law by $O(1/H)$ in total variation. Its image
by $(u,v,z)\mapsto(v-u,z-v)$ is Haar on $\mathbb T^2$ by the fixed
frequency estimate above.

Almost every ergodic component $\nu$ of $\mu$ has the same Haar image,
since that image measure is itself ergodic. For any nonzero
$g\in\mathbb Z^3$ the factor $g\cdot(u,v,z)\bmod1$ of $\nu$ has
positive entropy. Indeed, suppose the first coefficient is nonzero,
permuting coordinates if necessary. Restrict its value to an interval
of length $10^{-r}$. Cover each of the last two coordinates by the
indicated $O_w(10^{hr})$ intervals. In each resulting box the first
coordinate lies in $O_g(1)$ intervals of length $O_g(10^{-r})$.
Thus the pair of differences is restricted to area
$O_{g,w}(10^{-2(1-h)r})$, also bounding the mass of the factor interval.
The length-$r$ decimal partition entropy is at least
$2(1-h)r\log 10-O_{g,w}(1)$, as required.

The factor is ergodic under multiplication by ten, and 3 and 10 are
multiplicatively independent. Host's theorem and Weyl's criterion,
applied to the countably many $g$, give joint equidistribution under
multiplication by three for $\nu$-almost every triple, hence also for
$\mu$-almost every triple. Finally if the bounded-exponent assertion
failed, take successes with $H\to\infty$ for which the probability
of visiting $V$ at some $0\le a\le i$ is at most $1/2$, with $i\to\infty$.
A weak limit gives mass at most $1/2$ to each fixed finite union of
these open preimages, contrary to equidistribution. Pigeonhole over
$0\le a\le A$ and use the maximum point weight $O(1/H)$.

## Sharpness

At each large $k$ choose any nonexcluded $t$ in the stated interval.
For $i=0,1,2$ write $z_i=10^{it}/q\bmod1$. There is a common $\theta$
such that in the first $t$ digits of each $\theta+z_i\bmod1$, the
digits at positions congruent to $i$ modulo three are zero. Indeed
choose the digits of $\theta$ backwards, starting with any fixed
suffix beyond place $t$. At a position there is just one constraint,
and varying the digit of $\theta$ there cycles the designated output
digit through all ten possibilities, regardless of the incoming carry.
This can be expressed using floors, so endpoints cause no ambiguity.

Round $\theta$ down to $\alpha=a/(10^t-1)$ and put $y=\alpha+1/q$.
Because $10^t\alpha\equiv\alpha$, the first $3t$ digits of $y\bmod1$
consist of the three consecutive length-$t$ prefixes for $\alpha+z_i$.
Each such prefix differs as an integer modulo $10^t$ from its
constrained prefix by subtracting at most two. This affects the last
digit and at most one preceding digit plus a run of zeros converted
to nines, including the case of wraparound.

Place these $3t$ digits starting at $N=2^k$ at each large level and
put zeros elsewhere. Then $Mq y=aQ+M$ is an integer prime to three
and the altered suffix costs at most $Mq10^{-3t}<10^{-H}$, as
$2t-H\ge H/5$. This proves (2). For any fixed $r$, sufficiently late
length-$r$ factors meet at most two of the large blocks or zero gaps.
Each block splits into a segment with one residue class of positions
zero, a possible constant segment of nines and at most two exceptional
digits. Thus $p_x(r)\le r^{O(1)}10^{2r/3}$ for $r\ge2$ by choosing the
boundedly many breakpoints and residue classes. Combined with (3)
this gives entropy exactly $2/3$ in base ten. The decimal is irrational
and misses words.

## A finite improvement for single digits

**Label** — `experiment`. The [Python test](../../../../workflows/experiments/pi_triple_borrows.py) gives at least
**six** recurrent digits under the simultaneous translation assertion,
conditional on its finite integer calculation. One pair of target
differences from a common first point suffices. They may lie anywhere
in the open nine-digit cylinders
$$
                       .310818380,\qquad .689155529 .
$$
For an alphabet of at most five digits, enlarge to five and subtract
the least digit from all of them. This preserves differences of tails.
For each of the 126 possibilities track the two unknown borrows.
If the input triple has digits $u,v,w$, the pair of output digits is
$e,f$ and the present borrow vector is $(a,b)\in\{0,1\}^2$, the next
one must be
$$
              (v-u+10a-e,\ w-u+10b-f)\in\{0,1\}^2 .
$$
This follows by writing each real difference of tails as the target
fractional tail minus its borrow. Choose nonterminating irrational
targets inside the cylinders so this rule never encounters an endpoint.
The numbers of possible alphabets remaining after each successive
digit pair are $101,75,41,35,28,17,8,4,0$. This particular deduction
uses a finite calculation. The distribution and entropy statements
above are independent of it.
