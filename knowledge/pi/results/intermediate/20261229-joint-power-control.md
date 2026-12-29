# Three recurrent pairs can coexist with every joint word in the higher powers

**Label** — `proof sketch`. Fix any finite decimal prefix of π. There
exists a real $x$ with this prefix and integer part three such that

* the only recurrent adjacent pairs of $x$ are $00,01,10$,
* for every $D\ge2$ the vector
  $(\{10^N x^2\},\ldots,\{10^N x^D\})$ visits every nonempty open
  box of the torus infinitely often, and
* the 1s after the prefix have diverging gaps, counting function
  $\asymp G(T)=(\log T)^{3/2}/\log\log T$ through $T$, and at most
  **nine** representations of each integer as a sum of two distinct
  such positions, ignoring order.

In particular the square contains every decimal word. The nine is
sharp, even if the gap condition is dropped. One can retain the
[band inequalities](20261227-distinct-differences.md#the-band-inequalities-and-exceptional-intervals)
and, under its external input, the
[field property](20261227-sparse-subspace.md) used for many rank
bounds. The elementary assertions above need neither arithmetic input.

This tests a proposed inference back to π. Even simultaneous full
word coverage in **all** the higher powers, the stated separation
estimates and an arbitrarily long prescribed prefix leave open
whether the original number has a fourth recurrent pair. This
example has no claimed exponential identity or curve-period
representation. It gives no missing word for π.

## Why eight cannot suffice

Let $x=u+h\sum_{a\in A}10^{-a}$ with $u,h$ rational and $A$ a set
of positive integers. This includes every two-digit tail. Write
$r(s)$ for the number of $a<b$ in $A$ with $a+b=s$. If eventually
$r(s)\le M$, the number of recurrent length-$l$ words of $x^2$ is at
most
$$
          (M+1)^l\exp\big(O_{u,h,M}(\sqrt l\log(2l))\big).          \tag{1}
$$
In fact the number of markers in any sufficiently late length-$l$
interval is $O_M(\sqrt l)$, since their distinct-summand pairs occupy
at most $2l$ sums of multiplicity at most $M$. The same local upper
bound holds for the set $2A=\{2a:a\in A\}$ of diagonal positions.

Take $q\ge1$ with $P=qu,H=qh$ integral, $B=q^2$. The coefficients in
$Bx^2=P^2+\sum_{s\ge1} f_s10^{-s}$ are eventually bounded, where
$$
       f_s=2PH\,\mathbf1_A(s)+H^2(2r(s)+\mathbf1_{2A}(s)).
$$
The two indicator words together have at most
$\exp(O_M(\sqrt l\log(2l)))$ choices by the local bound. The $r$
word has at most $(M+1)^l$. For a block beginning after digit $n$,
the additional carry
$\lfloor\sum_{i\ge1}f_{n+l+i}10^{-i}\rfloor$ has boundedly many
values. These data determine $\lfloor10^{n+l}Bx^2\rfloor\bmod10^l$.
Also specifying $\lfloor10^n Bx^2\rfloor\bmod B$ gives the same
integer modulo $B10^l$. Dividing by $B$ with floor gives the
canonical word of $x^2$, even with negative coefficients or an exact
decimal endpoint. This proves (1). When gaps tend to infinity the
factor outside $(M+1)^l$ can be reduced to $O((l+1)^2)$.

If every word occurs, each word recurs by considering arbitrarily
long extensions on its left. For $M\le8$ the bound is eventually
less than $10^l$. Thus if π has two eventual digits and its square
contains every word, the positions of either digit must give at
least nine representations at arbitrarily large sums. This uses
no assumption on the spacing of those positions.

## Prescribing a common shift for several powers

Use one-based fractional positions. Let $u$ be the terminating
prefix, and $x=u+\sum_{a\in A}10^{-a}$. Take a sequence of stages
repeating infinitely often each list
$$
   D\ge2,\qquad z_2,\ldots,z_D\in[0,1)
        \quad\text{with terminating decimal expansions}.
$$
At a stage choose an arbitrarily large integer $N$. For each $j$
and each digit $d_{j,i}$ at position $i$ of $z_j$, add
$d_{j,i}$ disjoint groups of $j$ fresh markers, **each** group
summing to $N+i$. All groups across the stage are disjoint.
Put the markers near $N/j$. The placement below ensures that every
multiset of at most $D$ markers containing no complete current
group has sum outside $[N-R,N+R]$ with $R\gg_D N^{4/5}$.
Repetitions of a single site are included in this requirement.

For $2\le r\le D$ it follows that, in the circle,
$$
 10^N x^r =
 \sum_{j=2}^r \frac{r!}{(r-j)!}\,z_j x^{r-j}+o(1)                 \tag{2}
$$
along repetitions of this list. To see it, label the $r$ factors.
For a specified group of size $j$ choose distinct slots for its
markers in $r!/(r-j)!$ ways, leaving $x$ in every other slot.
This gives the displayed expression. Any multiple counting requires
at least one extra current marker, hence contributes
$O_{D,z}(10^{-N/(2D)})$ in total, since every current marker is at
least $N/(2D)$ and $x<4$.

For terms containing no group, a marker sum below $N-R$ gives
an integer after scaling, since $u$ has fixed decimal length.
This includes the term $u^r$. Terms above $N+R$ have total size
$O_{D,u}((1+N)^D10^{-R})$ by counting ordered compositions at each
sum. These estimates prove (2) uniformly over all permitted branches.

For fixed $x$, the right sides without the errors form a triangular
map. After $z_2,\ldots,z_{r-1}$ are fixed, $r!z_r$ can place the
$r$th coordinate anywhere modulo one. Terminating choices therefore
give a dense image by successive approximation. Every one of them
is approached infinitely often by (2). In particular all prescribed
finite decimal words in these powers can occur at the same start.

## Placing the markers

Use the [binary choice tiles](20261227-distinct-differences.md#a-tree-of-marker-choices).
In the dyadic band $[2^s,2^{s+1})$ of zero-based digit indices, use
$h_s$ equal tiles, where $h_s$ is the least power of two at least
$C\sqrt s/\log s$. Start sufficiently late. A tile $[t,t+V)$
gets one regular marker with one-based position in a reserved
interval of length $\lfloor t^{3/5}\rfloor$ in its middle third.
All estimates below allow this full interval of choices. Special
markers from the groups above are additional fixed sites.

Choose the regular interval centers in increasing tile order,
stopping at the dyadic boundary $2P$ for each stage, where $P$
is as large a power of two as necessary. All previous special
markers are already fixed below the previous boundary.
For the new center exclude the relations
$$
              a+b=c,\qquad a+b=c+d                             \tag{3}
$$
to within $t^{7/10}$ whenever its coefficient after cancellation
is nonzero. Use earlier centers and special markers in the other
slots, allowing repetitions. Each condition forbids $O(t^{7/10})$
integers and there are only polynomially many in $\log t$ since
the total number of earlier sites is $O(G(t))$. This leaves room in
the middle third, of length $\asymp t\log\log t/\sqrt{\log t}$.
All uncertainties are $O(t^{3/5})$. A canceled common site in the
second relation leaves equality of two sites, excluded by spacing
unless the pairs are identical. In the first it leaves a single
positive site. Regular markers in different tiles have diverging
separation.

Now add the special groups with $P\le N\le1.1P$. Choose the first
$j-1$ sites of each group freely in
$[P/j,P/j+P/(100D^2)]$ and set the last equal to $N+i$ minus their
sum. Thus all lie between $N/(2D)$ and $1.5P$ for large $P$.
Make $P/(3D)$ greater than all earlier stage boundaries, and
$G(P/(3D))$ larger than the total number of special markers to date
including this stage. This gives the asserted count at every
intermediate scale. Use the centers for the regular sites in the
following tests.

1. Keep all distinct new sites separated from each other and from
   all other sites by more than $P^{4/5}$.
2. In (3) first cancel common sites. Impose a margin of $P^{4/5}$
   only when a new site remains after cancellation. Omit comparisons
   of two complete current two-element groups. A relation $z+b=z$
   with an old $b$ needs no margin since $b$ is positive.
3. For each multiset of at most $D$ sites with no complete current
   group, keep its sum farther than $P^{4/5}$ from $N$.

Each imposed test excludes a slab of a **nonconstant** integer
affine form in the independent variables, which include $N$.
Indeed all free site coefficients vanish only when every group
has equal coefficients on all its members. Its contribution is
then that common coefficient times $N+i$. For the last test this
leaves coefficient $-1$ on $N$, since no complete group is present.
For (3) a nonzero common coefficient needs at least two slots of
the same sign. Cancellation in the $N$ coefficient then requires
two complete two-element groups with opposite signs, already
excepted. The spacing test cannot have such an identity.

For fixed stage data there are $(\log P)^{O_D(1)}$ tests. Fixing
all but one variable of nonzero coefficient in a test, its excluded
fraction is $O_D(P^{-1/5})$. The union leaves a choice for large
$P$, and the $O(P^{3/5})$ uncertainties leave at least half the
requested margins. All future sites are beyond $2P$, so the third
test is permanent. The first two tests for later sites are enforced
as the construction continues. In particular every nontrivial
equality of two distinct-summand pair sums comes from complete
size-two groups at the same offset of one stage. Their multiplicity
is at most nine, and the prescribed lists attain nine infinitely often.

## Matching the local digit counts and the arithmetic tests

For a marker $n$ going to infinity, every sum of two earlier
markers stays at distance tending uniformly to infinity from $n$,
by the first test in (3) and its special-site counterpart. There
are at most 19 ordered representations at any position, including
a possible diagonal. It follows that
$$
                   \|10^n x^2-2x\|\longrightarrow0
                      \qquad(n\in A).                           \tag{4}
$$
In detail, write $x_{<n}$ for the truncation just before $n$.
In $10^n x_{<n}^2$ the constant and linear terms are integral
eventually by the growing gap and termination of $u$. The fractional
part from earlier pairs is bounded above by a geometric tail with
coefficient 19. The current marker contributes $2x_{<n}+10^{-n}$,
and the error from later sites tends to zero by the next gap.

For any fixed $K$ take a long enough π prefix at the outset so
that $2x$ and $2\pi$ share their first $K$ fractional digits,
strictly inside the same cell. This is possible by irrationality.
Thus (4) makes that entire word recur after **every** sufficiently
late marker of $x$. At $K=10000$ this includes at least 720 copies
of every digit by the [finite count](20261229-square-cache.md#the-finite-input-about-π)
at $h=1,j=0$. Even this local conclusion can coexist with the
joint coverage in (2) and just three recurrent pairs in $x$.

To keep the arithmetic tests, first finish reserving all intervals
and special sites. Then apply the
[rational exclusion](20261227-distinct-differences.md#a-tree-of-marker-choices)
at each regular tile, for each earlier history. A candidate fixes
the entire tile including its special sites. The same separation
of decimal cylinders holds since these extra sites are common to
all candidates. The exclusion costs $O(\sqrt V\log t)=o(t^{3/5})$
choices. Keep two remaining positions. The proof of the band
inequalities (1) in that note uses these rational tests and the
tile schedule alone. It applies for any prescribed fixed $B$ there
by choosing $C$ sufficiently large.

Under the arithmetic input of the
[sparse field construction](20261227-sparse-subspace.md#a-conditional-bound-on-a-finite-prefix),
give both children equal conditional probability. The prescribed
prefix and fixed extra sites do not affect the cylinder mass
bounds. A partial tile distinguishes at most two choices, and
two distinct histories separate at their first differing binary
digit. The maximum tile length through $L=2^{k+b}$ is still
$O_b(2^k\log k/\sqrt k)$. Hence the summable estimate (5) there
applies unchanged and almost every branch has the stated $P(x)$,
for example over $\mathbb Q(\pi)$.

## Finite check and scope

Run `python workflows/experiments/pi_joint_power_control.py`
with Python 3.10 or later. This checks a single stage without regular
tiles, $N=120000$, $z_2=0.091$, $z_3=0.011$, after twenty decimal
places of π. Direct integer powers give the twelve digits
`182000000000` and `781309588860` starting at place 120001,
respectively. It checks all sums of two and three sites within
$|s-N|<80$, including repeated sites, and the global maximum of nine
for sums of two distinct sites in this sample. The infinite
construction uses the counting argument above.

For context, [Mosquera and Shmerkin, Theorem 3.1](https://arxiv.org/pdf/1710.06812#page=6)
already gives power Fourier decay after squaring a homogeneous
self-similar decimal measure, for instance independent fair bits
at every second position. The sparse construction here imposes
growing gaps and a sharp bound on pair multiplicity. Its powers
need not be normal. In fact for the square, the terminating prefix
and the $O(G(T)^2)$ possible sum terms through $T$ give density
one of zeros. The raw coefficients are nonnegative and bounded.
Outside a fixed number of positions before each nonzero coefficient,
the geometric tail is less than one digit unit.


## The opposite control: every rational polynomial image has zero word entropy

The preceding construction places selected groups on purpose. In the
opposite direction one can keep the same sparse marker order and
arithmetic estimates while making **every nonconstant rational
polynomial of a single $x$ nondisjunctive**, not merely $x$ itself.
More precisely, for each fixed $P\in\mathbb Q[X]$ of degree $r\ge1$,
the number of distinct length-$k$ decimal words in $P(x)$ is at most
$$
             \exp\big(O_P((\log(2k))^{3r/2+1})\big).              \tag{8}
$$
This has zero exponential growth rate. An arbitrary fixed finite
prefix of $\pi$ can still be imposed on $x$.

Use the same [binary choice tiles](20261227-distinct-differences.md#a-tree-of-marker-choices)
without any special groups. At a tile starting at $t$, additionally
exclude each candidate marker $n$ whenever some integer combination
of it and earlier marker positions, with nonzero coefficient at $n$
and sum of absolute coefficients at most
$R(t)=\lfloor\sqrt{\log t}\rfloor$, has absolute value at most
$\sqrt{2t}$. (Positions here are one-based.) There are at most
$\exp(O(R(t)\log\log t))=t^{o(1)}$ combinations: encode them by
lists of signed sites, using the $O((\log t)^{3/2})$ earlier sites.
Each nonzero coefficient of $n$ excludes $O(\sqrt t)$ integers.
The total exclusions $t^{1/2+o(1)}$ are $o(V)$ at the tile
length $V$. Retain two children after also imposing the original
rational and distinct-difference exclusions.

For each fixed $r$, any difference of two sums of at most $r$ marker
positions, with repetitions, whose largest uncancelled site is
$n$ sufficiently large, now has absolute value greater than
$\sqrt n$. Thus, amongst multisets of at most $r$ markers with
sums in the same interval of $k$ consecutive integers, their
submultiset of sites exceeding $\max(T_r,k^2)$ must be identical,
where $T_r$ is a fixed threshold. There are only
$O_r((\log(2k))^{3/2})$ available small sites by the tile count.
Consequently such an interval contains at most
$O_r((\log(2k))^{3r/2})$ distinct sums, including all orders through
$r$. Taking $k=1$ also gives a uniform bound, depending on $r$,
on the number of ordered representations of any one sum, counting
all orders through $r$ (the large multiset is fixed and its order
has at most $r!$ possibilities).

Write $x=u+U(1/10)$ with $u$ the terminating prefix and
$U(z)=\sum_{a\in A}z^a$. Clear a fixed denominator $Q$ in $P(u+U(z))$,
obtaining an integer constant and coefficients $f_s$ bounded in
absolute value by a fixed $C_P$, by the representation bound.
The support of $f_s$ in any interval of length $k$ has size at most
$O_r((\log(2k))^{3r/2})$. Hence its raw coefficient words number at
most $\exp(O_P((\log(2k))^{3r/2+1}))$, by choosing the nonzero
locations and their bounded values. A canonical digit word of
$QP(x)$ at a given start is determined by the corresponding raw
word and the bounded integer carry from its right-hand tail.
Specifying also the residue modulo $Q$ of the integer part of
the scaled value at that start permits division by $Q$, exactly
as in the proof of (1). This works with negative coefficients
and proves (8).

Each branch still has exactly three recurrent adjacent pairs in
$x$, and the rational tests and tile counts are unchanged.
Under the external integer Subspace Theorem input, the
[binary-tree field proof](20261227-sparse-subspace.md)
depends on the two-child cylinder bounds and maximum tile length,
which are also unchanged. Thus almost every branch has the full
field property over $\mathbb Q(\pi,x)[i]$. In particular the
arithmetic shifted-Laurent-power separation used in the
[common moving multiplier estimate](20261229-multiplier-powers.md)
cannot select $t=1$: the same field input can hold while every
fixed polynomial image $t^d x^j$ with nonnegative integer $j$
is nondisjunctive, and every moving-multiplier comparison that uses
only those separation bounds remains compatible with this control.
Negative powers are not claimed to have (8).
This is a proof sketch, not a local Lean result, and gives no
digit recurrence for $\pi$.

Research funded by Marcel Richter (thepok).
