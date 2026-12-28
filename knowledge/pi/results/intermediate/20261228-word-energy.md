# Additive energy and approximate progressions with one forbidden word

**Label** — `proof sketch`. Fix a word $w$ of length $\ell\ge1$ and put
$W=10^\ell$. Let $r=3$ or $4$. For nonnegative weights $f_i$ on
$\mathbf Z/10^d$, suppose **only the first** is required to be supported on length-$d$
decimal words avoiding $w$, with leading zeros allowed. For every $t$,
$$
  \sum_{x_1+\cdots+x_r=t}\prod_{i=1}^r f_i(x_i)
       \le C\prod_i\|f_i\|_p,\qquad
  \frac1p=1-\frac1r-\frac{c}{W}.                             \tag{1}
$$
Norms use counting measure. All constants are absolute. In particular
for a set of $s$ avoiding words the number of modular additive
quadruples $x+y=z+t$ is $O(s^{3-c/W})$, and the number of modular
three-term progressions $x+y=2z$ is $O(s^{2-c/W})$, after changing $c$.
For the latter push the third weight forward under multiplication by
$-2$, which costs at most a factor two. Both exponent losses have
sharp order. This strengthens the [word sumset bound](20261228-word-sumsets.md)
directly, without an inverse theorem. More generally if each word
supporting $f_1$ has at most $v$ occurrences of $w$, counting overlaps,
(1) holds with the extra factor $\exp(Cv)$.

## A test at any scale

Choose a law on nonnegative starts $n$ and use independent samples of
$X=\{10^n x\}$. For $0<\delta<1/10$ set
$$
 d=\lceil\log_{10}(1/\delta)\rceil,\qquad
 \chi=\Pr(\|X-X'\|\le\delta)
$$
with $X'$ an independent copy. Use either
$\lambda=(1,1,-2)$ or $(1,1,-1,-1)$, any translate $\beta$, and the event
$$
                  E=\{\|\textstyle\sum_i\lambda_i X_i-\beta\|\le\delta\}.
$$
Then
$$
 \Pr(E\text{ and at least one sampled }d\text{-prefix misses }w)
                         \ll \chi^{1+c/W}.                   \tag{2}
$$
Consequently if $\Pr(E)\ge\chi/K$ for some $K\ge1$, every word with
$$
                W\le c_1\frac{\log(1/\chi)}{\log(2K)}          \tag{3}
$$
occurs $\gg\log(1/\chi)/W$ times in **each** sampled prefix
on at least half the successful
tuples. Each word may use its own half. The starts whose prefixes
contain this word have probability $\gg1/K$. Replacing $2K$ by $2KW$
in (3) makes one half work simultaneously for all $W$ words, by the
union bound. The law and width can change at every scale. Unbounded
right side in (3) forces disjunctivity.

For the proof fix a missed coordinate $j$. Divide the real relation
by $\lambda_j$, so the sum of $Y_i=\{(\lambda_i/\lambda_j)X_i\}$ lies
within $\delta$ of one of at most two points modulo one. In particular
$Y_j=X_j$. With $D=10^d$ the sum of the cells $\lfloor DY_i\rfloor$
modulo $D$ therefore has $O(1)$ possibilities, since $D\delta\le10$.
For the corresponding mass functions, restricting the $j$th to the
miss, one has
$$
        \|f_i\|_1\le1,\qquad \|f_i\|_2^2\ll\chi.
$$
Indeed the preimage of a cell lies in boundedly many cells of the
original mesh, and each original cell meets boundedly many preimages,
as all absolute ratios are between $1/2$ and $2$. Use Cauchy and
$\sum_a\Pr(\lfloor DX\rfloor=a)^2\le\chi$. Interpolation gives
$\|f_i\|_p\ll\chi^{1-1/p}$. Thus (1) gives (2) by summing over $j$.
For (2) the same reasoning permits different independent laws, with the
geometric mean of their collision probabilities in place of $\chi$.

To get the marginal claim, even conditioned on any one sample the
probability of $E$ is $O(\chi)$. Fix all but two other coordinates.
At the above mesh only boundedly many partner cells are possible
for each cell in either direction, so Cauchy gives this estimate.
For the count of occurrences use (1) with
$v=\lfloor c_3\log(1/\chi)/W\rfloor$ for sufficiently small absolute
$c_3>0$. The factor $\exp(Cv)$ absorbs at most half the exponent
gain in (2). Decrease $c_1$ to make the resulting bad probability at most
$\chi/(2K)$, or $\chi/(2KW)$ in the simultaneous assertion.

## Sparse labels for the decimal of π

Take $S\subset\mathbf Z/q$, $|S|=s$, with assigned starts satisfying
$\|10^{n(a)}x-z-a/q\|\le1/q$ for some common $z$. For integer $h\ge0$
count tuples in $S^r$ satisfying
$$
                   |\textstyle\sum_i\lambda_i a_i-t|_q\le h,   \tag{4}
$$
where $|\cdot|_q$ is distance to $q\mathbf Z$. Put $u=h+1$.
For $q>100u$ the number of such tuples with at least one assigned
prefix of length $d=\lceil\log_{10}(q/(5u))\rceil$ missing $w$ is
$$
                  \ll u\,s^{r-1}(u/s)^{c/W}.                 \tag{5}
$$
Indeed choose labels uniformly and apply (2) with $\delta=5u/q$,
$\beta=t/q$. The common $z$ cancels and $\chi\ll u/s$ by grid spacing.
Thus if there are at least $u s^{r-1}/K$ tuples in (4), at least half
of those tuples have $\gg \log(s/u)/W$ occurrences of $w$ on every
coordinate whenever
$W\le c_2\log(s/u)/\log(2K)$. Apply the same subtraction with $v=\lfloor c_4\log(s/u)/W\rfloor$
for small absolute $c_4>0$, bounding the exceptional tuples by
(5) times $\exp(Cv)$. This requires no converse transfer of
approximate phase relations to (4).

For $\pi$ the [primitive class estimate](20261227-primitive-class.md)
gives $s\gg\sqrt B$ in $[N,8N)$ at $J=2$ with its own parameter $B$.
For its numerators $p=b+ma$ use $z=b/(mq)$. If $\pi$ eventually
misses $w$, every such large class, and every subset with its own
size $s$, satisfies (5) at all the indicated scales. At $h=0$ the
normalized energy and normalized progression count of the full class
are $O(B^{-c/(2W)})$. Even when $h+1\le B^{1/4}$, normalizing by
$u s^{r-1}$ gives $O(B^{-c/(4W)})$. The arithmetic input supplies
large classes, but no matching lower bound on these configurations.
In fact the very subsets constructed there have unusually few such
configurations regardless of word occurrence, as detailed below.

### The witnesses in the primitive class proof are Sidon

**Label** — `proof sketch`. Keep $Q,B,J,g$ from the
[primitive class construction](20261227-primitive-class.md#counting-the-labels),
with $M=100J$, $V=\lceil\sqrt{g/M}\rceil$. For the common $q,m,b$
in **each of its three cases**, the labels $a=(p-b)/m\bmod q$
actually selected by the proof form a Sidon set. That is, each
residue has at most one unordered representation as a sum of two
selected labels, allowing repeats. More generally, sums with equal numbers of terms
are unique as multisets whenever each label has multiplicity at most
nine on either side. Sums of ten terms are unique even without this
restriction. This holds for all permitted
$J\ge2$ without assuming any missing word.

Write $x_i=10^i\pi$. In the interval of $g$ starts chosen by
[the two exclusions](20261227-primitive-class.md#excluding-two-obstructions-in-the-same-interval),
the second exclusion implies
$$
          \|Lx_i\|>|L|/Q\qquad(0<|L|\le10^g,\ L\in\mathbb Z).
$$
Indeed every rational of denominator $|L|$ also has the allowed
form with denominator $(Q/3^B)|L|$.

In the regular case the selected approximations satisfy
$|x_i-p/(mq)|<31/(MmQ)\le31/(200Q)$ since $q=Q$.
For the retained nonregular starts with valuation below $V$, the
unreduced approximation with denominator $hQ$, $1\le h\le M$,
has error below $1/(11MhQ)$ in $x_i$. Reduction leaves that
rational unchanged. Thus the same $31/(200Q)$ bound works in
both cases.

Suppose equal-length sums agree modulo $q$. Cancel all common
terms and suppose $t>0$ terms remain per side. The same signed sum
of numerators is divisible by $mq$. Take the earliest remaining
start as $i$ and use offsets from $i$ as exponents. A start has at
most one numerator by the strict error $<1/J\le1/2$. Thus the two
sides have disjoint sets of exponents. Write $L$ for the difference
of their sums of powers of ten, orienting the largest exponent $e$
positively. With multiplicities at most nine, the positive side is
at least $10^e+t-1$ and the negative side at most $10^e-1$. Thus
$$
     t\le L<10^g,\qquad
     \|Lx_i\|<62t/(200Q)<L/Q ,
$$
a contradiction. For sums of ten terms allowing multiplicity ten,
$|L|\le10(10^{g-1}-1)<10^g$. A zero difference would give identical
multisets since a carry consumes all ten terms, and the same must
then hold on the other side. A nonzero difference is divisible by
nine and $62t/200<9$, again impossible.

In the remaining case the proof uses only the numerators
$10^{jT}p'$ from one high-valuation start, with
$0\le jT\le V/4$, $T=\operatorname{ord}_m(10)$ and $(p',q)=1$.
Reduce the same numerator congruence modulo $q$ and cancel $p'$.
Both sums of powers are below
$11\cdot10^{V/4}\le11\cdot10^{B/40}<3^B\le q$
for large $B$, since $V\le g$ and $A\ge2B$ in that construction.
Thus they agree as integers and the same uniqueness argument applies.

Every subset of these witnesses inherits the bound. Fixing the
last $r-2$ labels in (4) leaves at most $2h+1$ possible residues
for the first pair sum, with at most two ordered representations
each. Thus the total count, even with no prefix restriction, is
at most $2(2h+1)s^{r-2}$. After normalization by $u s^{r-1}$
this is at most $4/s$, hence $O(B^{-1/2})$ for the constructed
set at $J=2$. The lower-bound test therefore needs $K\ge s/4$, so
these witnesses alone cannot yield
an unbounded $\log(s/u)/\log(2K)$ in the lower-bound test.

The construction guarantees a subset of the labels meeting the return
condition at the same $q,m,b$. Within the chosen $g$ starts the
Sidon conclusion extends to **all** such labels if
$Jmq\ge4Q/9$, in particular when $q=Q$. Indeed the return bound
alone gives $\|Lx_i\|<4/(Jmq)\le9/Q$, and every nonzero $L$
above is divisible by nine. Likewise $Jmq\ge2Q$ suffices for
equal-length sums with multiplicities at most nine since it gives
$\|Lx_i\|<2t/(Jmq)\le t/Q$. No such general assertion is made for
smaller products or for starts outside the interval.

## A local entropy deficit

All logarithms in the proof are natural. Suppose random variables
$X_1,\ldots,X_r$ on a finite cyclic group have fixed sum. They need
not be independent. Put
$$
 \Delta=(1-1/r)\sum_i H(X_i)-H(X_1,\ldots,X_r).
$$
Each projection forgetting one coordinate determines the tuple.
Thus $\Delta$ is the average, over omitted coordinates, of the
relative entropy of the remaining joint law from the product of
its marginals. In particular it is nonnegative and cannot increase
under a common quotient map, by the log-sum inequality.

Use $G=\mathbf Z/10^L$ with $L=\lceil 2\ell\log_2 10\rceil$.
Let $F$ consist of words with $w$ in the top $2\ell$ digits.
We claim
$$
                 \Delta+P_1(F)\gg\frac{\ell}{W}\sum_i H(X_i\bmod10). \tag{6}
$$
Write $P_i$ for the marginal laws. For distinct $i,j$ take the fixed
sum relation, solving for coordinate $j$ after omitting it. Replace
the other variables by independent ones with the same marginals.
The new law on tuples has square-root distance in $\ell^2$ at most
$\sqrt{r\Delta}$ from the original law, since relative entropy
dominates squared square-root distance by $-\log t\ge2(1-\sqrt t)$.
The analogous replacement omitting $i$ therefore differs from the
first by at most $2\sqrt{r\Delta}$.

In both replacements the remaining $r-2$ coordinates $Z$ have the
same product law. Conditional on $Z$, the two laws of coordinate $i$
are $P_i$ and a reflection of $P_j$ around $t-\sum Z$. Thus
$$
 \mathbb E_Z \sum_x
   \left(\sqrt{P_i(x)}-\sqrt{P_j(t-\textstyle\sum Z-x)}\right)^2
                                                        \le4r\Delta .
$$
For each $k$ choose a set $U_k$ of $P_k$-mass at least $1-10^{-30}$
on which each such conditional expectation with $Z_k$ fixed is
$O(\Delta)$, for all pairs $i,j$ avoiding $k$. This is Markov and
a finite union bound. Comparing two choices of $Z_k$ with the other
entries held common, then averaging, shows that every shift in
$U_k-U_k$ moves $\sqrt{P_j}$ by $O(\sqrt\Delta)$ for every $j\ne k$.

Unless (6) already holds we may take $\Delta$ smaller than a fixed
absolute constant. Two successive such shifts then move $P_j$ in
total variation by less than $1/4$, by Cauchy. The shifted $U_j$
must intersect $U_j$. Hence
$(U_k-U_k)+(U_k-U_k)\subset U_j-U_j$ for every $j\ne k$.
All the difference sets are therefore one subgroup $H$.

If $|H|\ge W^2$, each coset meets every top-$2\ell$ cell in at
least $|H|/(2W^2)$ points. At least a fraction $8\ell/(9W)$ of
the cells contain $w$, by inclusion-exclusion on the first $\ell$
starts since overlapping pairs at gap $a$ cost at most $1/(W10^a)$.
Averaging a uniform shift in $H$ thus gives $P_1$ mass at least
$4\ell/(9W)$ on average in the cells containing the target. For every such shift $a$,
$$
 (P_1+a)(F)\le 2P_1(F)+
        2\|\sqrt{P_1+a}-\sqrt{P_1}\|_2^2\le2P_1(F)+O(\Delta)
$$
by the triangle inequality on $F$. This gives (6) since each
units digit has entropy at most $\log 10$.

Otherwise $|H|<W^2\le2^L$ implies $|H|\mid10^{L-1}$ and $H\subset10G$.
Each units digit has a mode of mass at least $1-10^{-30}$. Their
modal tuple occurs with positive probability, so it satisfies the
sum relation modulo ten. Every departure changes at least two digits.
If $a$ is the sum of their individual departure probabilities, the
tuple therefore departs with probability at most $a/2$. For $a>0$
the joint units entropy is at most
$$
 \frac a2\log(2e10^4/a)
       \le\frac35 a\log(1/a)
       \le\frac35\sum_i H(X_i\bmod10).
$$
Data processing and $1-1/r\ge2/3$ give (6), also immediate if $a=0$.

## Passing to all digits and weights

For a fixed-sum law on $\mathbf Z/10^d$ with the first marginal
supported on words with at most $v$ occurrences of $w$, read digits from units upwards.
Use an initial piece of length $\min(u,d)$, full blocks of length
$L$, then any short remainder, for each $0\le u<L$. Conditional
on all lower digits, the sum modulo the current block size is fixed
because the carry is determined. Write $T$ for all lower digits
and $T_i$ for the lower digits of coordinate $i$ alone. The chain
rule contribution to $\Delta$ from a piece with input blocks $Y_i$
is exactly
$$
 \mathbb E\Delta(Y_1,\ldots,Y_r\mid T)
       +(1-1/r)\sum_i I(Y_i;T\mid T_i).
$$
Both terms are nonnegative. For a full block (6) bounds the first
term below by $c\ell/W$ times the sum of its units entropies
conditional on $T$, less the probability of $F$ in the first coordinate’s current block. The mutual informations pay for replacing $T$
by $T_i$ in those entropies, by data processing. Average over $u$.
Each digit except at most the highest $L$ is a full block's units
digit for one offset. Each occurrence of $w$ in the first coordinate
is contained in the top $2\ell$ digits for at most $\ell+1$ block
positions across all offsets. The total penalty after averaging
is therefore at most $v(\ell+1)/L$. Thus
$$
       \Delta\ge \frac{c\ell}{LW}
                   \left(\sum_i H(X_i)-rL\log10\right)-O(v).
$$
Since $L\asymp\ell$, the discarded term is bounded absolutely.

Finally give each admissible tuple probability proportional to
$\prod_i f_i(x_i)$, ignoring a zero sum of weights. The logarithm
of the normalizing constant equals joint entropy plus
$\sum_i\mathbb E\log f_i(X_i)$. Using the last bound, this is at most
$$
     O(1+v)+\sum_i\left(H(X_i)/p+\mathbb E\log f_i(X_i)\right)
                \le O(1+v)+\sum_i\log\|f_i\|_p ,
$$
by relative entropy against the normalized $p$th powers.
This proves (1).

## The sharp leading count for a fixed word

Here is a refinement of (2). Put $T=\log_{10}(1/\chi)$.
For every fixed $w$ and $0<\epsilon<1$ there is $a>0$ such that
$$
 \Pr(E\text{ and some sampled prefix contains }w
              \text{ fewer than }(1-\epsilon)T/W\text{ times})
                 \ll_{w,\epsilon}\chi^{1+a}.                 \tag{7}
$$
In particular at success probability $\chi^{1+o(1)}$ for
$\chi\to0$, a proportion tending to one of the successful tuples
meets the lower bound in every coordinate, simultaneously for
any fixed finite list of words. No uniformity in growing lengths
is needed here. There is also no assumption that $T$ is comparable
to the precision $d$.

To prove this fix $0<\eta<1$, and take a sufficiently large
**fixed** block length $L$ in the local argument above. Use just
the event $B$ that the first coordinate begins with $w$ in the
top $\ell$ digits of this block. In place of (6) we have
$$
   \Pr(B)+C_{\eta,w}\Delta\ \ge\
        \frac{1-\eta}{W\log 10}\, H(X_1\bmod 10).              \tag{8}
$$
Indeed, the small-subgroup case $|H|<2^L$ is paid for by $\Delta$
as before. Otherwise, each coset of $H$ has fraction at least
$1/W-2^{-L}$ in $B$. The same shift argument bounds the difference
between this lower bound and $\Pr(B)$ from above by $O(\sqrt\Delta)$
in total variation. Choose $L$ with $2^{-L}<\eta/(2W)$. For
sufficiently small $\Delta$ we get $\Pr(B)\ge (1-\eta)/W$.
Larger $\Delta$ are absorbed by the constant.

Now apply (8) with the same chain rule as above. Sum over the $L$
offsets without dividing by $L$. Every counted occurrence is charged
at most once, since its start is pinned to the top of a block.
For words in the first marginal with at most $v$ occurrences this gives
$$
      v+C'_{\eta,w}\Delta\ \ge\
           \frac{1-\eta}{W\log 10}(H(X_1)-L\log10).          \tag{9}
$$
Here $\Delta$ is for the full fixed-sum law. The constant absorbs
the $L$ copies of the deficit and the mutual informations.

Apply the cell reduction in (2), relabeling the chosen coordinate
as the first, and let the tuple have law proportional to the product
of the cell weights on any of the permitted sums. Set $\alpha=1-1/r$,
$U=\log(1/\chi)$ and $H_i=H(X_i)$ for this law. Since each mass
function has total at most one and sum of squares $O(\chi)$, relative
entropy against its normalized first and second powers gives
$$
   \alpha H_i+\mathbb E\log f_i(X_i)
   \le \min\{-(1-\alpha)H_i,\ (\alpha-1/2)H_i-U/2+O(1)\}
   \le -U/r-\tfrac16|H_i-U|+O(1).
$$
Thus the log of the sum of weights is at most
$-U-\Delta-\tfrac16|H_1-U|+O(1)$. With $\eta=\epsilon/4$ and
$v\le(1-\epsilon)T/W$, (9) gives $\Delta\gg_{\epsilon,w} U$
for large $U$ whenever $H_1\ge(1-\epsilon/4)U$. Otherwise the
absolute difference supplies the saving. Summing over the bounded
number of sums and coordinates proves (7).

The coefficient one cannot be increased even if $T/d\to0$. Take
$m\to\infty$, $d=m^2$, $\delta=10^{-d}$ and $\beta=0$. Insert
each possible $m$-digit string followed by $d+2$ copies
of a digit $c$ different from the last digit of $w$ at distinct
disjoint starts in one decimal, using new places for each $m$.
Choose uniformly from the starts for this $m$. The samples differ
from a uniform $10^m$-grid translated by $c10^{-m}/9$ by less
than $\delta/10$. The common translation cancels. Thus $\chi=10^{-m}$
and $E$ holds exactly when the grid relation holds, also of probability
$10^{-m}$. Conditional on success, each input remains uniform on the
grid since another coefficient is a unit. No occurrence can end in the padding. The mean count
in the prefix is $(m-\ell+1)/W$, and the count divided by $m$ converges
in probability to $1/W$ by independence at disjoint positions.

## Sharpness of the exponent losses

Take $w=9^\ell$ and all avoiding length-$d$ words. Generate a uniform
solution modulo $10^d$ to either the energy equation or the progression
equation by choosing $r-1$ independent uniform inputs and solving for
a coordinate of coefficient one. Every coordinate is uniform in each
next block given all lower digits, since one of the free coefficients
is also a unit. Let $p_j$ be the probability that the lowest $j$
digits of every coordinate avoid $w$. A first new occurrence in any
coordinate has probability at most $r p_{j-\ell}/W$ by conditioning
on the lower $j-\ell$ digits. Hence for $j\ge\ell\ge2$,
$$
 p_j\ge p_{j-1}-r p_{j-\ell}/W,\qquad
 p_j/p_{j-1}\ge1-2r/W
$$
by induction, since $(1-2r/W)^{-(\ell-1)}\le2$. Thus the number of
configurations is at least $10^{(r-1)d}(1-2r/W)^d$, giving exponent
$r-1-O(1/W)$ in the size of the set. This matches the order of the
loss for both equations.
