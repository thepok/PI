# Adding two sets of decimal words with a forbidden block

**Label** — `proof sketch`. Fix a decimal word $w$ of length $\ell\ge1$
and put $W=10^\ell$. Let $A,B$ be nonempty sets of length-$d$ words
avoiding $w$, read as integers with leading zeros allowed. For absolute
constants $c,C>0$,
$$
             |A+B|\ge C^{-1}(|A||B|)^{(1+c/W)/2}.             \tag{1}
$$
This holds even for the sum modulo $10^d$. The sets may be sparse.
The order $1/W$ in the exponent is sharp. All entropies use natural
logarithms.

## Sparse lift labels

Let $q\ge2$ be any integer and $S\subset\mathbf Z/q$ have size $s\ge2$.
Suppose for some common $z$ each $a\in S$ has a start $n(a)$ with
$$
                 \|10^{n(a)}x-z-a/q\|\le1/q.                 \tag{2}
$$
Write $K=|S+S|/s$ for modular doubling and $d=\lceil\log_{10}q\rceil$.
Every word of length $\ell$ with
$$
                10^\ell\le c_1\frac{\log s}{\log(2K)}          \tag{3}
$$
occurs within the first $d$ digits at **at least half the labels**.
Here $c_1>0$ is absolute, and each target can use its own half.
One start can supply at most three labels. Unbounded right side
therefore forces disjunctivity even for $s=q^{o(1)}$. If the labels
lie in one modular arithmetic progression of length $P$, then
$K\le2P/s$ regardless of its direction.

Indeed let $E$ be the labels missing $w$ in these digits. For $D=10^d$
take $A$ to be the distinct integers
$\lfloor D\{10^{n(a)}x\}\rfloor$ with $a\in E$. Each cell has at most
four labels by (2), since $D\ge q$. Modulo $D$ these integers are within
$1+D/q\le11$ of $Dz+Da/q$. Each modular sum of labels thus permits
at most 45 integer sums modulo $D$. If $|E|\ge s/2$, (1) gives
$$
             45 Ks\ge C^{-1}(s/8)^{1+c/W},
$$
contradicting (3) for small enough $c_1$.

For [one primitive class](20261227-primitive-class.md), take the
labels $p=b+ma$ at a common $m,q,b$ and use $z=b/(mq)$.
Even radius one on the numerator gives (2). For $\pi$ the published
irrationality measure input in that note already supplies
$s\gg\sqrt{B_0}$ in $[N,8N)$ for $J=2$ and the growing parameter
$B_0$ denoted there by $B$. If $\pi$ eventually misses $w$, every such large class
therefore satisfies
$$
                   K\gg s^{c/W}\gg B_0^{c/(2W)}
$$
after decreasing the absolute constant $c$ if necessary. The known
label count supplies no useful upper bound on doubling. The
[fixed-denominator alternative](20261228-fixed-ternary.md) allows a deeper return
instead of a large class at the original power of three.

## Entropy gain in one block

Put $L=\lceil 2\ell\log_2 10\rceil$ and $G=\mathbf Z/10^L$.
Take independent $G$-valued $X,Y$ supported on words whose top
$2\ell$ digits avoid $w$. Write $X_0,Y_0$ for their units digits.
We claim
$$
 \Delta=H(X+Y)-\tfrac12(H(X)+H(Y))
      \ \gg\ \frac{\ell}{W}\big(H(X_0)+H(Y_0)\big).             \tag{4}
$$
In this section sums are in the indicated finite group.

Let $P,Q,R$ be the laws of $X,Y,X+Y$. The two mutual informations
$I(X+Y;X)$ and $I(X+Y;Y)$ sum to $2\Delta$ by independence.
The first is the average over $a\sim P$ of the relative entropy of
the translate $Q+a$ from $R$. Relative entropy dominates the
squared distance of the square roots in $\ell^2$, by
$-\log t\ge2(1-\sqrt t)$. Thus for a fixed $\eta=10^{-6}$ there
are sets $U,V$ of respective $P,Q$ mass at least $1-\eta$ such that
$$
 \|\sqrt{Q+a}-\sqrt R\|_2\ll\sqrt\Delta\quad(a\in U),\qquad
 \|\sqrt{P+b}-\sqrt R\|_2\ll\sqrt\Delta\quad(b\in V).
$$
Here $Q+a$ means translation of the law. Consequently shifts in
$U-U$ move $\sqrt Q$ by $O(\sqrt\Delta)$, and likewise $V-V$
for $\sqrt P$. These bounds also control total variation by Cauchy.

If $\Delta$ exceeds a sufficiently small absolute constant, (4)
already holds. Otherwise any sum of two shifts from $U-U$ moves
$Q$ by less than $1/4$ in total variation, so the shifted $V$
intersects $V$. Thus $(U-U)+(U-U)\subset V-V$, and the reverse
inclusion with $U,V$ interchanged holds too. Hence
$U-U=V-V=H$ is a subgroup.

If $h=|H|\ge W^2$, each coset meets every top-$2\ell$ cell in at
least $\lfloor h/W^2\rfloor\ge h/(2W^2)$ points.
At least a fraction $8\ell/(9W)$ of these cells contain $w$.
Indeed use the first $\ell$ possible starts in a uniform
$2\ell$-digit word. Their probabilities sum to $\ell/W$ and
pair intersections sum to at most
$(\ell/W)\sum_{j\ge1}10^{-j}=\ell/(9W)$ by overlap.
For the forbidden union $F$ we have $Q(F)=0$, so
$$
 \frac{4\ell}{9W}\le\mathbb E_{t\in H}(Q+t)(F)
 \le\mathbb E_{t\in H}\|\sqrt{Q+t}-\sqrt Q\|_2^2\ll\Delta.
$$
This proves (4) since both digit entropies are bounded by $\log 10$.

If $h<W^2\le2^L$, then $h\mid10^{L-1}$ since $h\mid10^L$ and
neither $2^L$ nor $5^L$ divides $h$. Thus $H\subset10G$.
Both $U,V$ lie in single cosets, so after translation the two
units digits have nonzero probabilities $a,b\le\eta$. Write $t=a+b$.
For $t>0$, the probability of a nonzero digit sum modulo ten lies
between $t-2ab$ and $t$. Hence
$$
 H(X_0+Y_0)\ge (1-t/2)t\log(1/t),\qquad
 H(X_0)+H(Y_0)\le t\log(18e/t).
$$
The second bound follows by maximizing entropy on the nine nonzero
digits and using concavity. Since $t\le2\eta$, the first bound is
at least $3/4$ of the second. Data processing in the two mutual
informations gives
$\Delta\ge H(X_0+Y_0)-(H(X_0)+H(Y_0))/2$.
This proves (4), with $t=0$ immediate.

## Adding with carries

Now take $X,Y$ independent uniform on $A,B$ and $Z=X+Y\bmod10^d$.
Number digits from the units digit upwards. For each offset
$0\le u<L$, partition the digits from low to high into an initial
piece of length $\min(u,d)$, full blocks of length $L$, and a
possible final short piece. Use the chain rule for $H(Z)$.
In each piece, conditioning on the lower digits of both inputs can
only decrease the conditional output entropy. It fixes the incoming
carry and leaves the input pieces conditionally independent.
Their sum in the piece is therefore a translate of a modular sum.

Each piece contributes at least half the sum of its conditional
input entropies by independence. Each full block starting at digit
$i$ also gains, by (4), at least
$$
 c_2\frac{\ell}{W}
       \big(H(X_i\mid X_{<i})+H(Y_i\mid Y_{<i})\big).
$$
Averaging over the $L$ offsets counts each $0\le i\le d-L$ once
in the sum of gains. The omitted highest digits cost at most
$2L\log10$ before multiplying by $c_2\ell/(WL)$. Thus
$$
 H(Z)\ge \tfrac12(H(X)+H(Y))+
    c_2\frac{\ell}{WL}\big(H(X)+H(Y)-2L\log10\big).
$$
Since $L\asymp\ell$ and $\ell/W$ is bounded, the entropy upper bound
by log support size proves (1).

## A full progression reaches longer words

**Label** — `proof sketch`. A complete progression of $s$ distinct
labels in (2) forces **all** length-$\ell$ words within those $d$
digits as soon as $s\ge 1000 W^2$. The power two is optimal up to
absolute factors, even for arbitrarily large powers of three as $q$.

Write the step as $h$ modulo $q$, and suppose every assigned prefix
misses one word. Take $J=d-\ell-2$, which is nonnegative since
$q\ge s$. At every common advance $0\le j\le J$ the rational
progression with step $\beta_j=10^j h/q$ on the circle, translated
by the advancing common origin, is within $10^j/q\le1/(10W)$ of
the actual tails. Thus it misses the middle open half of the target
cell, an arc of length $1/(2W)$.

For each $j$ choose a reduced $a_j/b_j$ with $1\le b_j\le s$ and
$|\beta_j-a_j/b_j|\le1/(s b_j)$ by Dirichlet approximation, using
the indicated real representatives. The first $b_j$ points are
within $1/s$ of a translated complete $b_j$-grid, hence
$1/b_j+2/s\ge1/(2W)$ and $b_j<3W$. At successive advances
$$
      |10 a_j b_{j+1}-a_{j+1}b_j|
             \le (10b_{j+1}+b_j)/s<1.
$$
The integer on the left vanishes. The initial error is nonzero
since the order of the step is at least $s>b_0$. Consequently
$$
     \frac{1}{q b_0}\le|\beta_0-a_0/b_0|
                \le\frac{10^{-J}}{s b_J},
$$
forcing $s\le b_0 q10^{-J}<300 W^2$, a contradiction.

For sharpness take large $\ell$, $b=10^{\ell-1}$, and choose a
power of three $q>W^5$ congruent to one modulo $b$, possible by
periodicity of the units. Set $h=(q-1)/b$ and
$s=\lfloor b W/100\rfloor$. The $s$ points
$$
           y_i=\{4/9+i h/q\},\qquad 0\le i<s,
$$
give distinct labels in a progression with step coprime to $q$ since $(h,q)=1$.
For $0\le j\le d-\ell$ they differ from the phases
$4/9+10^j i/b$ by a downward shift of size
$10^j i/(bq)\le1/10$. For $j\ge\ell-1$ these reference phases
are all $4/9$ modulo one. Earlier the shift is less than $1/W$
and the reference phases have distance at least $4/(9b)>2/W$
from the integers, since the grid denominator is a power of ten.
Thus no point contains $9^\ell$ in its first $d$ digits.
Insert precisely these prefixes in one decimal separated by zeros
and finish with an irrational binary-digit tail. Each resulting
tail differs from its reference $y_i$ by less than $10^{-d}\le1/q$.
It satisfies (2), and the decimal omits $9^\ell$ everywhere.
This example is for each fixed $\ell$, with $s$ bounded in terms
of $\ell$, as the upper bound requires.

## Scope and sharpness

For a sparse success take $q=3^k$, $N=q10^{\lceil k/3\rceil}$,
and the $k$ labels $1+3j\lfloor q/(3k)\rfloor$, $0\le j<k$.
At disjoint starts in the middle of $[N,2N)$ insert the first
$2d$ digits of each label divided by $q$, with $3d$ zeros between
blocks. Use zeros elsewhere at all large levels. These unit labels
satisfy (2) with $z=0$ and have $K\le2$. Only $O(k^2)$ distinct
$d$-prefixes occur there, including near the boundaries, permitting
only $O(k^2)$ labels even at tolerance $1/q$ for any common translation.

For the other direction take $w=9^\ell$. Let $C_n$ count all
length-$n$ words avoiding $w$. For $n\ge\ell$ a first hit at the
end gives $C_n\ge10C_{n-1}-C_{n-\ell}$. Thus
$C_n/C_{n-1}\ge10(1-2/W)$ by induction, since
$(1-2/W)^{-(\ell-1)}\le2$ and the earlier ratios are ten.
The set of all these words has sumset size at most $2\cdot10^n$,
so its doubling is at most $C_n^{O(1/W)}$ for large $n$ at fixed
$\ell$. This proves sharpness of the exponent in (1).

This also gives a single irrational avoider for the label test for
each fixed $\ell$. In the same windows as above insert all allowed
prefixes of length $n=\lfloor\log_{10}(q/4)\rfloor$, each followed
by two zeros. They fit since $10^n\le q/4$. Use zeros elsewhere.
The arbitrarily long zero gaps and recurring nonzero digits give
irrationality. The chosen tails are separated by more than $2/q$
on the circle, since their length-$n$ cells have width at least
$4/q$ and each tail is within the first hundredth of its cell.
Round each $q$ times tail to an integer prime to three within one.
The resulting labels are distinct and satisfy (2) with $z=0$.
Here $s=C_n$ and $K\le q/s\le s^{O(1/W)}$ for all large levels.
Consequently no fixed positive power condition $K\le s^\epsilon$
can by itself imply disjunctivity.
