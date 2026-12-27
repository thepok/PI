# The exact simultaneous width threshold and the missing sign

**Label** — `proof sketch`. For irrational $x$ use the notation of
[adjacent widths](20261227-adjacent-width.md),
$$
 x_i=\{10^ix\},\quad g_i=x_{i+1}-x_i,\quad
 S_h=(-\infty,9/110]\cup[.09h,h/11]\quad(1\le h\le9).
$$
Write $D(u)=\min_h\operatorname{dist}(u,S_h)$ in ordinary distance,
$W(x)=\limsup_i D(|g_i|)$, and use the [Thue–Morse
threshold](20261227-thue-threshold.md) in **base 100**. Here
$\tau_b=(b-1)\sum_{j\ge0} t_j b^{-j-1}$, with $t_j$ the parity
of the binary digit sum of $j$. Then
$$
 \inf_{x\ {\rm irrational}}W(x)=\frac{\tau_{100}}{11}
   =.000909000900000909\ldots >1/1210.                     \tag{1}
$$
In fact the whole range $W(x)<1/1100$ comes from one code.
Up to reflection and deleting a finite prefix, the decimal is a
concatenation of 89 and 90. Write $Y$ for the base-100 fraction
obtained by changing these blocks to the base-100 digits 0 and 99.
Then $W(x)=\limsup_j\|100^jY\|/11$. The formula holds for every
irrational with this code. At equality the decoded binary sequence
has exactly the recurrent language of Thue–Morse, and conversely.
The extremizers have at least four recurrent decimal pairs.

**Rank consequence.** Under [interval rank](20261227-interval-rank.md),
if $W(\pi)=\tau_{100}/11$, then **every fixed positive lag**
individually gives full column gain on arbitrarily late scale ranges
in the sense of [the rank gap](20261227-rank-gap.md). Thus even
one positive lag failing full gain forces a **fixed positive**
improvement in (1) for $\pi$. The improvement need not be uniform
over controls satisfying the same arithmetic hypothesis.

**Actual π.** Under the inputs to the Thue–Morse note, for fixed
$0<\beta<1$, $\epsilon>0$ there are
$\gg_\beta(\log N)^{1/3}/(\log\log N)^{2/3}$ disjoint intervals
in $[N^\beta,N)$ separated by $N^\beta$ such that each contains
an $i$ with
$$
                 D(|g_i|)>\tau_{100}/11+10^{-\epsilon N}.
$$
The intervals work simultaneously for $x=(A\pi+B)/C$ with
$1\le|A|,|C|\le10^{N^\beta}$, $A,B,C$ integral. Starts can vary.
With just two-term separation, one such visit follows in each
sufficiently late power range for fixed rational affine images,
as explained below. The estimates for actual π are conditional on the
cited arithmetic inputs. No fixed gain in the threshold for π
is established.

**If one sign is missing.** Use $\delta=9/11000$ and fix $\eta>0$. In every
sufficiently late proportional window $[N,(1+\eta)N)$ for $\pi$,
at least one of the following holds, using just
[one-term separation](20261227-shifted-blocks.md#separation).

* For each sign and each $h$, some start in the window has
  $\operatorname{dist}(\pm g_i,S_h)>\delta+10^{-\epsilon N}$.
* For **one** sign a single start passes all nine tests at
  $10\delta+10^{-\epsilon N}$.

More precisely each failed sign forces the second alternative for
the opposite sign. The same choice between alternatives holds on
$\gg_\beta(\log N)^{3/2}/\log\log N$ disjoint intervals separated
by $N^\beta$ in $[N^\beta,N)$ under the [packed-band input](20261227-common-multiplier.md). The
factor ten is sharp. The second alternative by itself gives no
fourth pair.

## The small-width subshift

Suppose $D(|g_i|)\le e$ on a consecutive string, with
$.0009<e<1/1100$. Put $z_i=\|g_i\|$, so $z_{i+1}=\|10z_i\|$.
The allowed folded values lie in
$$
 A=[0,9/110+e],\quad B_1=[.09-e,1/11+e],\quad
 B_j=[.09j-e,.09j+.01+e]\quad(2\le j\le5).
$$
Within the string, a $B_j$ for $j\ge3$ can only stay there.
On such steps $z'=j-10z$, so the error from $j/11$ multiplies
by $-10$. Indeed $10B_j$ gives distances in
$[.1j-.1-10e,.1j+10e]$ clipped at $1/2$.
For $j=5$ the part below $.45$ maps above $.49$, hence cannot stay.

After any initial run in $A$, the only other possibility is the
system
$$
 B_1\longrightarrow B_1\text{ or }A,\qquad
 B_2\longrightarrow B_2\text{ or }B_1,\qquad
 A\text{ after } B_1\longrightarrow B_2.
$$
Here $z'=j-10z$ on $B_j$ and $z'=1-10z$ on this intervening
$A$. These follow by substitution. In particular $B_1\to A$
arrives at or above $1/11-10e$, so the following $B_2$ value is
strictly below $2/11$. A $B_2\to B_1$ step leaves above $2/11$
and arrives at or above $.1-10e>1/11$. A $B_1\to A$ step leaves
above $1/11$. Thus between successive changes each complete
$B_2$ run has even length and each complete $B_1$ run has odd
length by the $-10$ expansion.

One signed detail is essential. On $B_2,B_2,B_1$ at $i-1,i,i+1$,
reflect to have $g_i>0$. Since $z_i\ge(2-1/11-e)/10>.19$,
the only possible lift is $g_i=1-z_i$ and then
$g_{i+1}=z_{i+1}>1/11$. The digit identity
$$
                 d_{i+1}-d_i=10g_i-g_{i+1}
$$
gives a rise of 8 followed by a rise of at least one, since
$|g_{i+2}|<.9$. Thus $d_i=0$. Now $g_{i-1}=z_{i-1}$ would give
a rise of one into 0, so $g_{i-1}=z_{i-1}-1$. This forces
$2/11-z_{i-1}\le e$ by the band for $h=9$.

We record two consequences.

* In a finite string, except for its last two indices, **one parity**
  after the initial $A$ run has $\|11g_i\|\le11e$ throughout.
  Inside a $B_j$ run a point two steps from its right end is
  within $.011/100<e$ of $j/11$, and likewise at earlier points.
  In $B_1$ all but the last are within $e$ even by one step, and
  the last before $A$ is within $e$ from above. In $B_2$ the
  penultimate point before $B_1$ was checked above. Thus only
  isolated $A$'s and final $B_2$'s before $B_1$ may fail, all
  on the same parity by the run lengths. In an initial $A$ run
  both parities work except for the last two positions, since
  two successive small steps have $g'=10g$ by the digit identity.
* On an infinite string irrationality excludes staying in any one
  band forever. Hence the indicated complete runs repeat. Reflect
  so a final $B_2$ before $B_1$ has positive $g$. They all have
  this sign since the signed residue modulo one alternates between
  $z$ and $-z$ on each step in this system and those finals have
  even spacings. The following $B_1$ run of odd length $m$ and
  its $A$ have digits $(89)^{(m+1)/2}$ by the digit identity,
  starting in 8 and alternating unit changes. The $B_2$ run of
  even length $n$ has digits $(90)^{n/2}$. Indeed its final digit
  is 0 and its penultimate is 9 by the signed detail. Continuing
  backwards the only possible predecessor of digit 0 with
  $g=1-z$ in this run has $g_{\rm prev}=z_{\rm prev}-1$ and
  digit 9, since the other lift would rise into 0. Reflect this
  for a predecessor of digit 9. This proves the claimed coding.

## The score on the code

For the code written from position zero we have $x=(89+Y)/99$.
Let $u=\|100^j Y\|$. On block 89 the two signed widths are
$(1+u)/11$ and $(-1+10u)/11$. On block 90 they are
$-(9+u)/11$ and $(9-10u)/11$. The first magnitude has distance
exactly $u/11$ from the menu. The second has distance at most
$u/11$. Indeed the first two base-100 digits give
$u\le.0001$ or $.0099\le u\le.01$. In the first case the second
magnitude lies in its interval. In the second use the small band
for 89 and the lower endpoint $.81$ for 90, using $9u\le.09$.
This proves the formula.

An irrational $Y$ has $\limsup_j\|100^jY\|\ge\tau_{100}$.
Otherwise the admissible decomposition in the Thue–Morse note
has bounded substitution level on every sufficiently late word,
since a long initial substitution block would approximate the
threshold. There are boundedly many pieces of bounded periods,
forcing eventual periodicity by taking longer prefixes of that
same tail. The Thue–Morse word itself gives equality, since all
its factors are admissible.

At equality every recurrent binary word is admissible. A first
larger digit in a normalized recurrent factor would give a fixed
positive excess, since the threshold does not end in all ones.
Consequently 0111, 011011, 0110101 and their complements are
eventually absent. As in the finite observation in the cited note,
after a finite prefix there are no triples and all double starts
have one parity. Doubles must keep occurring by irrationality.
Thus a tail is $\mu(v)$, where $\mu(0)=01,\mu(1)=10$.
Every recurrent factor of $v$ is again admissible, by applying
$\mu$ to a putative violation. Repeat. At each fixed $j$ a tail
is tiled by $\mu^j$-blocks of a nonperiodic binary word. Each
length-$2^j$ factor there lies in two such tiles and hence occurs
in Thue–Morse, which has all four pairs. Conversely both types
of tiles recur and the initial tiles of Thue–Morse exhaust its
factors. This proves equality of the languages. The converse
follows by approximation with arbitrarily long recurrent factors.

## At equality every positive lag gives full gain

Fix $h\ge1$. Suppose it fails to give full gain. By the single-lag
argument of the rank-gap note, applied with lag range $h+1$,
$$
       D(E)(d_n d_{n+h})=B(E)d_n+\text{eventually periodic},
                 \qquad D\ne0 ,
$$
with rational polynomials and forward shift $E$. This form
survives reflection or deletion of a finite prefix. Kill the
periodic term by $E^q-1$ with $q$ its period, absorbing this into
both polynomials. Apply the resulting $D(-E)$ so the polynomial
on the left is even and still nonzero.

Write the decoded bits as $a_j$. The decimal digits are
$d_{2j}=8+a_j$ and $d_{2j+1}=9-9a_j$. Restrict the identity
to odd starts. With $F$ the forward shift on bit indices and
$r=\lceil h/2\rceil\ge1$, this gives
$$
            P(F)(a_j a_{j+r})+Q(F)a_j=c,\qquad P\ne0,
$$
on a tail. Indeed the product coefficient is $81$ for even $h$
and $-9$ for odd $h$ before the even filter. Only a fixed word
length enters. Every sufficiently late word of that length recurs,
and its complement recurs too since Thue–Morse has this property.
Add the same relation for the complemented bits. Then
$P(F)\mathbf1_{\{a_j=a_{j+r}\}}$ is constant on a tail.
A finite-valued sequence with a nonzero polynomial filter constant
is eventually periodic by solving for the last term and repeating
a state. These periodic equality bits also force eventual periodicity
of $a_j$, since along step $r$ each bit is then copied or flipped
according to the phase. This contradicts irrationality.

The rank conclusion means that for each fixed $h$ and $1<s<4/3$
there are arbitrarily large $K$ such that throughout $[K,sK]$
the $k-h$ lag-$h$ columns on rows $[k,5k)$ are independent
modulo the constant and $k$ raw digit columns. The ranges may
depend on $h$.

## The strict arithmetic transfer

Apply the base-100 strict theorem at $\lfloor N/3\rfloor$ with
$\beta<\beta'<1$ to the two affine images $99x,990x$. Both satisfy
its coefficient bounds for large $N$. Choose its margin greater
than $11\cdot10^{-\epsilon N}$ by using a smaller fixed exponent.
Map every interval of indices $j$ to both $2j,2j+1$, take the
convex hull of every two consecutive mapped intervals in disjoint
pairs and add four starts on the right. Sizes and separations meet
the stated bounds. If the desired escape failed on one hull,
apply the finite observation with $e=\tau_{100}/11+10^{-\epsilon N}$.
An initial $A$ run extending to the second interval gives
$\|11g_i\|\le11e$ throughout the first. Otherwise one parity
works throughout the second. Both contradict the visits since
$11g_i\equiv99\cdot10^i x\bmod1$.

For fixed affine images with two-term separation alone, use the
same proof with two disjoint power subranges strictly inside the
requested range. To ensure simultaneous visits for both parities
in each mapped interval, simply use the whole chosen subrange
for both images. No equality of visit indices is required.

## Why a missing sign costs ten times as much

If one signed test fails on a window, reflect so it is positive.
All relevant fixed rational endpoints can be tested with margin
$10^{-\epsilon N}$ by the one-term estimate after clearing fixed
denominators. Indeed $g_i$ is congruent to $9\cdot10^i\pi$ up
to reflection. So on the whole window $g_i$ lies within $\delta$
of the same $S_h$.

The proof of the adjacent-width jump applies to every two
successive digit rises inside this window. Their starting digits
are nonincreasing, and at equality the segment from the first
rise to the next consists of a spike $a,a+h,a$ and a wait at
$a$. There are at most nine strict drops. In a proportional
window every proportional subinterval contains a rise for large
$N$. Otherwise its digits are nonincreasing with at most ten
constant runs, excluded by one-term separation. Split into ten
equal pieces. One has no drop between its internal rises, so it
contains a proportional subinterval on the binary spike code.
Here and below discard bounded edge positions if needed.

Label $a,a+h$ as 0 and 1. In this paragraph 100 and 11
refer to the relabeled words. There must be two separated copies of
100 inside this binary part. Otherwise some proportional stretch
avoids 100, hence consists of initial zeros and an alternating
string since 11 is absent, again excluded by one-term separation
using multipliers 9 and 99. At the first copy let $z$ denote the
tail immediately after 1, normalized by subtracting $a/9$ and
dividing by $h$. Then $0<z<.00101010\ldots=1/990$ by comparison
with the infinite alternating continuation, broken downwards
within this segment because a second 100 occurs. At that 1,
$$
            109h/1100<-g_i=h(1-9z)/10<h/10.
$$
Its distance above $h/11$ is greater than $9h/1100$, and for
$h<9$ the next band starts at least $.01$ above $h/10$.
This gives the assertion including the margin by separation.

For the packed version use the common multiplier construction at
$X=N^{1-\beta}$, grouping 1000 successive packed intervals and
skipping one between groups. Each interval excludes a constant or
period-two block of length $8U$ anywhere inside. In each group
consider ten batches of 100. In the hull of any ten consecutive
intervals there is a rise, since at most nine strict decreases
cannot interrupt all ten intervals. In a batch without an internal
drop, the span between first and last rises contains the middle
80 intervals on the binary code. Any three consecutive such
intervals have a 100 in their hull by the same constant/alternating
argument. This supplies the two 100's. The one-term rational
margin is uniform for all indices in $[N^\beta,N)$.

Finally take alternating 01 with a single extra zero after copies
numbered $k^2$. The positive score is zero. At each 1 followed
by two zeros the normalized $z$ tends to $1/990$. At every
other 1 it is at least $.01$, giving a smaller distance. Thus
the opposite simultaneous score has limsup exactly $10\delta$.

## Exact controls under the arithmetic estimates

Both sharp constants can be attained **exactly** with the
fixed-base arithmetic estimates used above. For each of the
following constructions use a fixed finite prefix and tile every
sufficiently late dyadic band $[2^j,2^{j+1})$ in decimal positions
with tiles of length $V=4\cdot 2^{\lfloor\log_2 j\rfloor}$.
Independently choose either of two tiles with equal probability.

* For (1), encode $\mu^r(0)$ or $\mu^r(1)$ by 89 and 90, with
  $2^r=V/2$. Every fixed substitution level eventually aligns
  throughout the tail, so the recurrent binary language is exactly
  Thue–Morse by the two-tile argument above.
* For the missing sign take $(01)^{V/2}$ or
  $(01)^{V/4}0(01)^{V/4-1}0$. The extra zeros occur infinitely
  often almost surely and their separations tend to infinity.
  The same calculation gives $W=10\delta$ with one sign missing.

Here are details on the arithmetic scope. At a decimal depth $l$
a nonempty cylinder has mass between $2^{-f(l)-1}$ and $2^{-f(l)}$
where $f(l)$ counts completed tiles. The largest tile to depth $l$
is $O(\log(2+l))$. The argument in the
[sparse Subspace Theorem control](20261227-sparse-subspace.md#a-conditional-bound-on-a-finite-prefix)
therefore applies with $m=0$ and $g=O(\log n)$ at its truncation
length $L\asymp n$. Indeed use the actual law to depth $L$ then
free fair bits. Counting completed tiles gives precisely its first
measure estimate, with the free bits as unit tiles. For each fixed
number of interpolation points even finitely many initial tiles
give fixed positive separations for large $L$, since the two
options have disjoint continuations on the infinite support.
The resulting bound $\exp(-c n/\log n)$ is summable on its dyadic
scales. Thus the same integer Subspace Theorem property and hence
the separation inputs hold almost surely under that note's
specialization hypothesis.

For comparison, one can approach (1) with bounded rank excess
at **every** fixed lag. Fix $r=2^l$. In the 89/90 construction
use only tiles encoded from $\mu^l(0),\mu^l(1)$, always of length
$2r$, choosing the second option freely only at square tile
indices. The same cylinder argument now uses $g=O_r(\sqrt n)$
and still gives the integer Subspace Theorem property. Every
binary factor of length $r$ occurs in Thue–Morse, whence
$W\le(\tau_{100}+100^{-r})/11$. The decimal stream is a periodic
background plus a fixed finite filter of a marker at each changed
tile start. Every fixed-lag product has the same form on a tail,
with another filter, since the marker gaps tend to infinity and
all markers have the same phase. Thus all the indicated digit
and product columns together use at most $k+O_{r,h}(1)$ marker
shifts and periodic columns. This comparison needs only the
interval-rank input.

For the first two exact controls one can also check the band input
directly. For fixed $b\ge2$,
almost surely for all large $i$, simultaneously for
$1\le h\le\log i$ and integers $1\le D\le b^{i/(2h)}$,
$$
                     \|Db^i x\|>b^{-i/h}.
$$
In a dyadic group $T\le D<2T$, the centers $p/(Db^i)$ have
spacing at least $1/(4T^2b^i)$ after removing duplicates. The
bad intervals have radius $u=b^{-i/h}/(Tb^i)$. Take a support
point in each interval meeting the support. Their balls of radius
$R=1/(16T^2b^i)$ are disjoint, and the corresponding $2u$-balls
cover the bad set on the support. Both scales have decimal depth
$O_b(i)$, so grid comparison with the cylinder estimate gives
mass ratio
$$
           O_b((2u/R)^{c_b/\log i})
               \ll_b \exp(-c'_b i/(\log i)^2).
$$
Indeed at radius $R$ take a full finer cell containing the center
and at $2u$ count boundedly many cells of comparable width.
Summation over $O_b(i\log i)$ groups and values of $h$ proves
the assertion. This provides empty exceptional sets for each
fixed base at cutoff $U_h=\lceil e^h\rceil$ for all large $h$.
No threshold uniform in arbitrary bases is claimed.
