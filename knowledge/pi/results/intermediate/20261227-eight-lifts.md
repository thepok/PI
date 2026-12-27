# Eight shifts and a single possible exception

**Label** — `proof sketch`. The classification below uses only
irrationality. The quantitative result for $\pi$ uses Anderson's
Theorem 4 as in the [common multiplier argument](20261227-common-multiplier.md).

Write $Tz=10z\bmod1$ and let $K$ be the set of numbers with a
fractional decimal expansion on 0 and 1 without consecutive ones.
For digits $a\ne b$ put $h=b-a$ and let $h_0$ be the largest divisor
of $|h|$ coprime to ten. Use the following list of 186 numbers,
called lifts here.
$$
 y_{a,h,j}(x)=\frac{x-a/9+j}{h},\qquad 0\le j<h_0.
 \tag{1}
$$
There are $2\sum_{d=1}^9(10-d)d_0=186$ labels.

Fix $80/99\le c<.85$. A label passes if sums modulo one of **eight**
distinct shifts $T^{n_i}y_{a,h,j}(x)$ hit $(c,1)$ for every
prescribed cutoff and minimum spacing.

* For irrational $x$, at most one label fails. **All pass if and
  only if at least four decimal pairs recur in $x$.**
* For $\pi$, put $X_0\le X\le N$ with $X_0$ sufficiently large and
  $G(X)=(\log X)^{3/2}/\log\log X$. On starts
  $[\lceil N/\sqrt X\rceil,N)$ **at least 185 labels** each have
  $\gg_c G(X)^8$ increasing eight-tuples with spacing at least
  $N/X$ giving such a hit. For each such label one can even choose
  $\gg_c G(X)$ successful tuples with all starts mutually spaced
  by at least $N/X$ across tuples. The possible exception can depend
  on the scale.

The argument gives no hit for the last label.
The finite experiment below imposes a more restrictive arithmetic
progression of starts.

## A sharp one-sided test for a single orbit

Let $F$ be an infinite compact circle set with $TF=F$. For a positive
integer $r$ write $rF$ for the sumset, allowing repetition. Then
$$
          8F\subset [0,c]\quad\Longleftrightarrow\quad F\subset K
             \qquad(80/99\le c<.85).
 \tag{2}
$$
Sufficiency follows from $\max K=10/99$. For necessity put
$t=c-.8$, so $0<t<.05$. As in the
[backward path argument](20261227-positive-shifts.md#a-grid-from-two-backward-paths),
$T$ cannot be injective on $F$. Otherwise the uniformly continuous
inverse contracts all sufficiently small distances by ten, forcing
a fixed finite bound on the number of arbitrarily small sets
covering $F$. Choose $u,u+a/10\in F$ for some $1\le a\le9$.

If the difference has order two or five, the backward paths give
a grid with maximum gap at most $.15$. Here are the details.
The successive orders have ratios in $\{2,5,10\}$ divisible by the
preceding ratio. A ratio $g$ costs $g-1$ slots to cover the
enlarged grid by choosing between the two preimages at that level.
Using just $j<g$ slots leaves maximum gap at most
$(g-j)/(gm)$ from an old grid of order $m$, since $j+1$ different
cosets are covered. Pad unused slots by any fixed point.

* From order five, four slots remain. They give order 25 or
  gap at most $6/50$.
* From order two, seven slots remain. A ratio ten gives gap at
  most $3/20$. Otherwise reach order four with six slots remaining,
  then order eight or gap at most $4/40$.

Both contradict the missing arc of length $1-c>.15$.

For $a=3,7$, replace $r=0,1,2$ of the eight slots by copies of
an arbitrary $y\in F$. The others give $9-r$ distinct tenths
translated by $8u+r(y-u)$. The missing $1+r$ positions have
step $\pm3$ modulo ten, so no two are adjacent. Thus the residue
of $8u+r(y-u)$ modulo $.1$ is in $[0,t]$, since at least one of
the positions starting at $.8$ and $.9$ is present. Denote the residue
for $r=0$ by $\theta$. Choose the representative $\delta$ of
$y-u$ modulo $.1$ in $[-\theta,t-\theta]$. Then
$\theta+2\delta\in[0,t]$ literally, since $2t<.1$ and
$-t\le\theta+2\delta\le2t$. Hence $TF$ lies in an arc of
length $5t<.3$, impossible for a set containing the pair.

Orient the remaining pair as $u,u+.1$. For any $y\in F$,
the eight points $7u+y+j/10$ with $0\le j\le7$ must fit in
$[0,.8+t]$ modulo one. A wrap would require a point at least $.9$.
Thus $\{7u+y\}\in[0,.1+t]$. Using both $y=u$ and $y=u+.1$ yields
$8u=j+\theta$ with $0\le j\le7$ and $0\le\theta\le t$. In particular
$$
 F\subset u+[-\theta,.1+t-\theta]\pmod1 .
$$
Using $y=Tu,T^2u$ in turn shows that
$$
 w=(j+17\theta)/8,\qquad 3w+7\theta
$$
belong to $[0,.1+t]$ modulo one, by computing $17u$ and $107u$.
The first lies in $[0,1)$, and then the second does too. Therefore
$j=0$ and $\theta\le8(.1+t)/107<.012$.

It follows that $F\subset[-7\theta/8,.15)$ modulo one. A negative
representative would give $\{8y\}\ge1-7\theta>c$, impossible.
Now $y,Ty\in[0,.15)$ implies $y<.115$. Thus $8y<1$ and
$y\le c/8<.11$. Applying this to every forward iterate gives
$F\subset K$.

Both endpoint constants in (2) are sharp. Use $K$ itself for
$80/99$. For $.85$ use the limit set of the decimal with a five
at each square position and zeros elsewhere. It is
$\{0\}\cup\{5\cdot10^{-j}:j\ge1\}$. In its eightfold sumset the
maximum fractional part is $.5+7\cdot.05$, by counting the parity
of the terms equal to $.5$. With seven or fewer terms the maximum
is at most $.8$, showing why the eight slots matter in (2).

## Detecting the alphabet and the isolated digit

For an irrational $y$ the set of limits of $T^n y$ as $n\to\infty$
is infinite, compact and maps onto itself. If it were finite,
the distance to the nearest point of the resulting periodic set
would eventually multiply by ten at every step. This contradicts
irrationality and convergence of those distances to zero.

Each element of the eightfold sumset of the limit set can be
approached by actual sums with arbitrary cutoff and spacing, by
approximating the summands in order. If a lift fails, (2) puts
its limit set in $K$. Its actual late digits are then binary with
no 11. Indeed late shifts are all in $[0,.109)\cup(.99,1)$, and
any in the latter arc would stay there forever with distance to
one multiplying by ten. Conversely a tail of this form precludes
all sufficiently late hits.

Since $x\equiv a/9+hy\pmod1$, such digits in the lift yield
exactly the digits $a,b=a+h$ in the late tail of $x$, with $b$
isolated. This is termwise substitution, valid also for $h<0$.
Conversely if at most three pairs recur in $x$, the strongly
connected graph of recurrent pairs has two vertices and three
edges. Otherwise it would be a cycle, contradicting irrationality.
Write $a$ for the vertex with a loop and $b$ for the other. From
some position $m$ onward we have $T^m x=a/9+hz$ with $z\in K$.
Put
$$
 D_m=\lfloor10^m x\rfloor-a(10^m-1)/9 .
$$
Choose $j$ in (1) with $D_m+10^mj\equiv0\bmod h_0$. Then
$10^m y=z+(D_m+10^m j)/h$. The remaining denominator disappears
under sufficiently many applications of $T$, so this label fails.
It is unique since the two digits and loop are determined, and
two different $j$ for these digits give shifts eventually separated
by at least $1/h_0\ge1/9>10/99$.

Any chosen label can be the sole exception among irrational inputs.
In $x=(p+a/9+hz)/10^m$ take an irrational $z\in K$ and an integer
$p$ satisfying the displayed congruence with $p$ replacing the floor.

## Many hits for at least 185 lifts of π

Use the [unmarked bands](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier),
retaining every other packed interval in order. We have
$H\gg G(X)$ intervals of starts, each of length $24U$ with
$U$ depending on the interval. Different retained intervals are
separated by at least $N/X$. The band construction gives a common
$K_*\to\infty$ as $X\to\infty$, with $U\ge20K_*$ and
$$
        \|q\,10^n\pi\|>10^{-6U}
        \quad(1\le q\le 10^{K_*})
 \tag{3}
$$
for all starts in each interval. Here $K_*$ is the parameter
called $K$ in that construction. Its divergence follows from the
lower bound on $P_*$ and $\log U_h=O(\sqrt{\log X})$ there.

For each label count **sets of eight different retained intervals**
from which one can select a successful tuple. Suppose that the
second smallest count is $o(H^8)$ on some sequence with $X\to\infty$.
Fix two such labels along a subsequence. Work with the joint point
$Z_n$ on the three-torus of shifts of $\pi$ and both lifts.

Pass diagonally to a subsequence so that for every nonnegative
integer $d$ and every open set in a fixed countable basis the
fraction of intervals meeting it via some $Z_n$ at least $d$ starts
from both ends converges. Let $F_d$ consist of points for which
every such basic neighborhood has positive limiting fraction.
These sets are nonempty, compact and nested. Indeed any compact
set disjoint from $F_d$ is covered by finitely many neighborhoods
with zero limiting fraction. This applies to the whole space if
$F_d$ is empty, impossible since the interval lengths tend uniformly
to infinity.

Shifting the sampled positions gives $TF_{d+1}\subset F_d$
and $F_{d+1}\subset TF_d$, using $T$ coordinatewise.
For the second inclusion, if $z\notin TF_d$, take a closed
neighborhood disjoint from $TF_d$. Its preimage is compact and
disjoint from $F_d$, so only a vanishing fraction of intervals
can meet that neighborhood with the extra margin. By compactness,
$F=\bigcap_d F_d$ satisfies $TF=F$.

Its first projection $F_x$ is infinite. Otherwise it would be
periodic under $T$ with some common period $p$. Set $q=10^p-1$.
For some fixed $d$ every point of the first projection of $F_d$
would satisfy $\|qz\|<1/11$, by nested compactness.
Thus on all but $o(H)$ intervals every start in the trimmed interior
satisfies this bound. The signed remainders must multiply by ten
on consecutive steps, since $10/11+1/11=1$ and the inequalities
are strict. On $24U-2d$ such starts the first distance is below
$10^{-6U}$. This contradicts (3) since $K_*\to\infty$.

For either lift, its projection $F_y$ is therefore infinite by
$x_n\equiv a/9+hT^n y\pmod1$, where $x_n=T^n\pi$. If eight
points of $F_y$ sum into $(c,1)$, fix sufficiently small neighborhoods
of joint preimages in $F$. Each neighborhood is met by a positive
fraction of intervals. Choosing eight different intervals in order
and forgetting that order gives $\gg H^8$ successful sets, a
contradiction. By (2) both projected sets lie in $K$.

If the two labels differ only in $j$, the separation already
noted makes this impossible. Otherwise $F_x$ lies in the intersection
of two different sets $a/9+hK$ on the circle. This intersection
is finite. With a common decimal expansion, different alphabets
force a constant stream, and opposite choices of isolated digit
on the same alphabet force alternation. For a terminating alias
the tails must be all zeros and all nines, hence the respective
loop digits are 0 and 9. At the position where the expansions first
differ, the digits must be $b,b-1$ with $1\le b\le9$. Both are
isolated in their respective descriptions, so the preceding digits
would have to differ. This is possible only at the first position.
Also allow the circle identification of 0 and 1.

This final contradiction gives a uniform positive lower bound for
the second smallest count divided by $H^8$. Removing all sets
meeting a selected eight-set costs $O(H^7)$ sets, proving the
disjoint selection by greedy iteration.

## Testing equally spaced starts

**Label** — `conjecture`. For $x=\pi$ and every $\ell\ge10$,
put $N=2^\ell$, $g=N/16$. For **each** label in (1) there is
an $i\in[N,N+g)$ such that
$$
            .85<\left\{\sum_{r=0}^7 10^{i+rg}y_{a,h,j}(x)\right\}<.99 .
$$
Even unboundedly many such levels would give four recurrent pairs.
The theorem above allows different spacings, the larger target
$(c,1)$, and one exceptional label. The conjecture requires the
actual fractional part in a specified interval for the last label
as well. The sparse control $3+1/9+7\sum_{m\ge2}10^{-m^2}$ fails at
$(a,h,j)=(1,7,4)$ since that lift equals a member of $K$ modulo one.

**Label** — `experiment`. Run
[pi_eight_lifts.py](../../../../workflows/experiments/pi_eight_lifts.py)
from the repository root. On the tracked digits, level 9 misses only
$(7,-6,1)$. Each level from 10 through 21 passes. The numbers of
successive start positions needed to cover all labels, in order, are
$$
          51,\ 37,\ 38,\ 43,\ 45,\ 39,\ 35,\ 49,\ 40,\ 43,\ 45,\ 29 .
$$
These are prefix checks only. The script retains the integer parts
modulo $9\cdot2520$ and twelve fractional places. Multiplication by
nine clears the translation denominator, so the total scaled
uncertainty for eight terms is at most 72 units. Negative denominators
reverse the enclosure. The control was also checked at levels 10–12.
