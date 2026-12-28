# Aligned rank after arbitrary local changes of digit values

**Label** — `proof sketch`. The [aligned rank bound](20261228-aligned-rank.md)
holds simultaneously for **all** real encodings which retain the
current digit. In particular for decimals it is immaterial how the
ten digits are spaced on a line. The encoding may even depend on
a growing number of preceding digits.

Use $0<\epsilon\le1$, $\rho>0$, $T$ sufficiently large and
$H=\lfloor(1+\epsilon)d\log T\rfloor$ as there. Take an integer base
$b\ge2$ and memory length $k\ge1$ including the current position,
subject to $s=b^k\le(\log T)^{1/4}/\log\log T$. Let $x_i$ be the fractional
digits of $\pi$ starting at zero. An admissible code is **any** map
$$
 f:\{0,\ldots,b-1\}^k\to\mathbb R,\qquad
 f(v)=f(w)\ \Longrightarrow\ v_{k-1}=w_{k-1}.
$$
Write $y_i^f=f(x_{i-k+1},\ldots,x_i)$. A code must be the same at
every position. Count complete encoded blocks at starts in a single
phase modulo $p$ inside $[T,T^{1+\rho})$, allowing their preceding
context to extend left.

For $1\le d\le c_{\epsilon,\rho}\log T$, at $\gg\epsilon H/\log H$
primes $p\le H$, for every admissible code, every phase and every
affine space of dimension at most $d$ in $\mathbb R^p$, at least
$\gg_{\epsilon,\rho}\log T$ encoded $p$-blocks lie outside that space.
The constants are independent of $b,k$. The same set of primes
works for shorter memories by ignoring the extra digits.
Under [Anderson's estimate](20261227-common-multiplier.md#external-input-and-scope)
the dimension range and the exception count both extend to order
$(\log T)^{3/2}/\log\log T$, with the same formula for $H$.

## Encoding and decoding a long recurrence

Take the $n$ disjoint intervals of the [menu argument](20261228-growing-menus.md#disjoint-intervals-and-a-sieve),
with $r=d+1$, $\eta=\epsilon/40$, $n\ge(d+1)/\eta$. Set
$$
 B=\lceil H^{1000s\log H}\rceil,\qquad C=(B+1)^{s^2},\qquad
 X=\lfloor T^{1/(1000s)}\rfloor.
$$
Here $\log C=O(s^3(\log H)^2)=o(\log X)$. On the second segment
of each interval there is no nonzero linear recurrence on the raw
digits of order at most $C$, by the
[integer relation argument](20261228-aligned-rank.md#no-short-recurrence-on-the-later-part-of-each-interval)
with $C$ in place of its order cap. All the arithmetic losses are
$O(C\log(C+2))=T^{o(1)}$ in base-$b$ logarithms.

Call a prime restricted if **some** admissible code $f_p$, phase
$u_p$ and affine space $A_p$ of dimension at most $d$ have fewer
than $\eta n$ exceptions. Fix these choices. Suppose that in the
initial segment of every interval **one** admissible code satisfies a
recurrence of order at most $B$ with nonzero end coefficients on
$(C+4)H+k$ consecutive positions. The code need not be the same
between intervals. Extend the coded sequence by its recurrence
in both directions.

The extension takes only values from the code alphabet. Indeed any
polynomial of total degree at most $a$ in finitely many shifts of
the extension obeys a recurrence of order at most $(B+1)^a$.
The recurrence state augmented by one has an invertible linear
transition of size at most $B+1$. Its tensor power of order $a$
realizes those polynomials by linear functionals, so Cayley–Hamilton
gives the claim in both directions. For order zero use just the
constant state. Apply this to the product of the linear factors
vanishing at all code values. The degree is at most $s$, so vanishing
on the given stretch implies vanishing everywhere.

Decode the current digit by interpolating on the code alphabet
with a polynomial of degree at most $s-1$. These predictions are
raw digits everywhere and agree with the original on the stretch.
Every other code $f_p$ applied to the predicted stream is a polynomial
of degree at most $k(b-1)$ in the last $k$ predicted digits, by
interpolation in each coordinate. Since $k(b-1)\le s$, its expression
in shifts of the initial extended code has degree at most $s^2$.
Hence the raw predictions and all re-encodings obey recurrences
of order at most $C$.

Mark the first failure of the raw predictions after the stretch,
necessarily by the
end of the second segment. It is also a failure of **each**
re-encoding since the current digit is recoverable. The $C+1$
preceding phase blocks and the positions before the mark in the
current block are predicted correctly, by the length and context
allowance above. Apply the [first-failure argument](20261228-aligned-rank.md#first-failures-detect-pivot-coordinates)
to the recoded predictions, discarding at most $\eta n$ intervals
per restricted prime. The log sum of the restricted primes is
at most $(1+\epsilon/8)d\log T$, proving the result by the prime
number theorem.

## If one initial segment has no such stretch

Suppose the restricted log sum exceeds $H/2$, since otherwise
the conclusion follows immediately. Regard codes as vectors in
$\mathbb R^s$. Among nonzero subspaces spanned by chosen codes,
choose $F$ maximizing
$$
     \frac{\sum_{p:\ f_p\in F}\log p}{\dim F},
$$
where throughout this argument the primes are restricted. Each
proper subspace of $F$ misses at least $H/(2s)$ of the log sum
inside $F$, by maximality applied to the span of the codes it
contains. Choose a basis of $F$ from the chosen codes and form a
vector-valued stream with their outputs as coordinates. Every code
in $F$ is now a linear projection of the stream.

Choose $X$ consecutive positions free of exceptions in the initial
segment, allowing $H$ extra positions on each end. Only a
polylogarithmic number of positions are excluded. Write $L=10B$.
In each disjoint piece of length $10CH$ select one vector word
of length $L+H$ whose core $[2B,8B)$ has no common scalar recurrence
of order at most $B$. Otherwise consecutive cores would agree with
one two-sided recurrent extension, by the product recurrence on
overlaps as in the [original proof](20261228-aligned-rank.md#small-dimension-forces-a-local-recurrence).
Each basis coordinate would then have the forbidden stretch.
We have $X^{1-o(1)}$ selected starts.

### Rank descent for several encodings

Use [the same output convention](20261228-aligned-rank.md#removing-the-first-pivots-by-a-common-filter)
on a retained list of these words. For a nonzero polynomial $R$ of
degree at most $B$, the vector rank $D$ is the dimension of the span
of the first $L-\deg R$ output entries of $R(E)$ on each word,
flattening all coordinates. This is positive since a zero output
would give a recurrence on the core. Taking a multiple of $R$
factors through this output and the same holds after scalar projection.

For $f_p\in F$ let $r_p$ be the scalar rank after projection by $f_p$
and a trial filter $Q_p$ in powers of $E^p$. Partition the starts
$t$ by $(u_p-t)\bmod p$. As in the
[pivot count](20261228-aligned-rank.md#pivots-of-a-list-of-words),
each pivot at index $j\ge p$ of the scalar output span occurs in at
most $d+1$ class spans. This uses only membership of the aligned
scalar blocks in the linear span of $A_p$. If $r_p>4H$ or the first
$p$ entries all vanish, there are at most $4(d+1)$ classes with
scalar rank greater than $r_p/2$ whenever $r_p>0$.

Start with $R=Q_p=1$. While $D>4sH$, primes with $r_p<D/s$
cannot supply a basis of $F$, since the ranks for any basis sum
to at least $D$. Thus primes with $r_p\ge D/s>4H$ carry log sum
at least $H/(2s)$. At these primes test if the classes of rank
greater than $r_p/2$ cover at least half the starts. If yes at
every tested prime, stop. Otherwise at a failing prime restrict to
a remaining class retaining a fraction at least $1/(2H)$. The vector
rank drops by at least $r_p/2$ by rank-nullity for the projection.
There are $O(s\log L)$ restrictions.

Once the unfiltered rank is at most $4sH$, maintain the current
$R$, initially 1. For each prime with $f_p\in F$ take a nonzero $Q_p$ divisible
by $R$ with exponents $pj$ for $0\le j\le \deg R+4sHp$, killing
the first $p$ scalar outputs on the list. There are enough coefficients
since divisibility costs at most $\deg R$ equations and vanishing
costs at most $4sHp$ by the unfiltered rank. The trial degrees
below ensure all these equations use the first $L$ positions.

* If the codes with $r_p<D/(2s)$ span $F$, choose a basis among
  them. Replace $R$ by the product of **their** trial filters.
  The new scalar rank for each basis member is at most its trial
  rank, so the new vector rank is less than $D/2$.
* Otherwise those primes with $r_p\ge D/(2s)$ have log sum at
  least $H/(2s)$. Test these for coverage as before. If all pass,
  stop. Otherwise restrict as before. The scalar trial projection
  factors through the vector $R$ output, so the drop in vector rank
  is at least $r_p/2\ge D/(4s)$.

Each restart shrinks the positive rank by a factor at most
$1-1/(4s)$. Starting with rank at most $4sH$ gives at most
$20s\log H$ restarts for large $H$. Even a product of $s$ trials
has degree plus one at most $H^6(1+\deg R)$, keeping all degrees
below $B$. The combined log loss in list size through both stages
is $O(s\log L\log H)=O(s^2(\log H)^3)=o(\log X)$.

There remain $X^{1-o(1)}$ starts. On primes of log sum at least
$H/(2s)$, at least half the starts occupy at most $4(d+1)$ residues
at each prime. The [pair-count sieve](20261228-growing-menus.md#disjoint-intervals-and-a-sieve)
bounds that log sum by $(16+o(1))(d+1)\log X<H/(2s)$, a contradiction.

The primes work for all encodings, but the independent blocks may
depend on the encoding. Merging different current digits into a
single value falls outside the argument. In particular it does
not establish occurrence of any prescribed digit.

## Bounded memory and almost all lengths

Here is a further uniformity statement. Fix $b,k,D_0$. For some
$c=c(b,k,D_0)>0$, of the integer lengths $2\le m\le T^c$ only
$T^{o(1)}$ can have **some** admissible code and phase of affine
dimension at most $D_0$ after fewer than $\eta n$ deletions, using
the same $n,\eta$ as above with $d=D_0$. In particular the code
and the phase can both be chosen after seeing the digits.

Write $H=\lfloor T^c\rfloor$ in this section only. Call these lengths
bad. For each distinct prime $p$ dividing some bad length choose one
witnessing length $m_p$, code and phase, with the corresponding affine
space. We show that the log sum of these primes is $O(\log T)$.
The [prime replacement argument](20261228-rank-sum.md#fixed-dimension-up-to-a-power-of-t)
then gives the conclusion.

Take $B=H^a$ with $a$ a sufficiently large integer depending only
on $s=b^k,D_0$, and $C=(B+1)^{s^2}$ as before. We will take $c$
small after $a$ is fixed. The same argument applies with alignment
and filter spacing $m_p$ at each prime, since a residue modulo
$m_p$ gives one modulo $p$. If the earlier stretches exist, the
first-failure bound gives the desired log sum. In their absence
repeat the vector-rank argument with the changes below. We may
assume the prime log sum exceeds $10(D_0+1)\log T$, so the qualifying
mass at each step is at least $10(D_0+1)(\log T)/s$.

Take a basis among the codes in $F$ greedily in nonincreasing order
of $m_p$. Restrict the initial list to the most frequent tuple of
start residues for these basis lengths, costing at most $H^s$.
The first $m_p$ entries projected by any $f_p\in F$ have linear
rank at most $U=2s(D_0+1)$ on this list. Indeed $f_p$ is a linear
combination of basis members of lengths at least $m_p$. For each of
them those entries use slices of at most two aligned blocks at fixed
offsets. The same holds on all sublists.

Use a constant unfiltered rank threshold $D_* = 16s^2 U$ in place
of $4sH$. When the vector rank $D>D_*$, any tested scalar rank
$r\ge D/s$ exceeds $4U$, and the same pivot count applies. At a
failed coverage test pick a class of scalar rank $r'\le r/2$
and mass fraction $w$ with
$$
     w\ge1/(4H),\qquad r'\le U+4(D_0+1)rw.
$$
Indeed classes still eligible after the mass cutoff carry at least
one quarter of the list. The sum of positive excesses of their ranks
over $U$ is at most $(D_0+1)r$ by the pivot count. Restrict to the
chosen class. The vector rank contracts by a fixed factor as before.

There are at most $s$ steps with $r'\le2U$. The selected functions
at such steps stay of rank at most $2U$ on later lists. Any element
of their span has rank at most $2sU$, so a subsequent tested function
of rank $r>D_*/s$ is independent of them. These steps together
cost at most $(4H)^s$.

For the remaining steps let $P$ be the minimum over bases from our
chosen functions in $F$ of $\prod_f(1+\operatorname{rank}(f))$, using
the unfiltered scalar ranks. We have $1\le P\le(1+10B)^s$ and $P$ never
increases. In a minimizing basis before restriction, the tested
function uses at least one member of rank at least $r/s$ in its
basis expansion, by subadditivity of rank. Replacing this member
by the tested function gives another basis. After restriction its
product bounds the new minimum $P'$ from above, giving
$$
      P'\le P\,\frac{1+r'}{1+r/s}.
$$
Thus when $r'>2U$, the choice of class gives
$1/w\le 8(D_0+1)r/r'\ll_{s,D_0} P/P'$.
The ratios telescope up to the omitted nonincreasing steps. Since
there are $O_s(\log B)$ restrictions, the total unfiltered loss
is $H^{O_{s,D_0,a}(1)}$.

With unfiltered rank at most $D_*$ the filter stage takes only
$O_{s,D_0}(1)$ restarts. Use $D_* m_p$ vanishing equations instead
of $4sHp$. Thus the degrees are bounded by $H^{O_{s,D_0}(1)}$,
which determines a sufficient $a$. All length requirements,
exception buffers and list losses are now polynomial in $H$ up to
polylogarithms in $T$. Choose $c$ small enough that the order cap
satisfies $C\log(C+2)=o(T)$, the initial clean interval fits, and
at least $\sqrt X$ starts remain. The same sieve contradicts the
qualifying prime mass. This proves the further statement.

### Weighting by dimension

In fact the lcm of all bad lengths is at most $T^{(1+\epsilon/8)D_0}$.
For every prime power $q=p^j$ dividing any bad length, choose a
witnessing multiple $m_q$ of least possible dimension $d_q\le D_0$
over all admissible codes, phases and allowed deletions. Dimension
zero is impossible, since constant encoded blocks would give constant
raw blocks by decoding. One interval would then have a periodic
second segment with period at most $H$, up to trimming $H$ digits at
each end, contradicting the same arithmetic estimate.

Give $q$ weight $(\log p)/d_q$ in the choice of $F$. We claim
$$
      \sum_q\frac{\log p}{d_q}\le(1+\epsilon/8)\log T.
$$
Both sieves still charge at most the log distance per pair, counting
$\log p$ for each prime power dividing the difference. In the
first-failure case the coefficient of $\log p$ in the pair count
after division by $n^2$ is at least
$((1-\eta)^2-d_q/n)/d_q\ge(1-3\eta)/d_q$. This proves the claim
since all positions are at most $T^{1+\eta}$.

In the vector case a larger sum would give qualifying weight above
$(\log T)/s$. At each qualifying $q$ at least half the $M\ge\sqrt X$
starts occupy at most $4(d_q+1)\le8d_q$ classes, by using the
individual dimension in the pivot count. Hence the qualifying
weight is at most
$32(\log X+\sum_{p^j\le H}(\log p)/M)$ by counting ordered pairs.
Take $c<1/(3000s)$ as well, so the error is negligible. This gives
the contradiction. Multiplication by $D_0$ bounds the logarithm
of the lcm as stated.
