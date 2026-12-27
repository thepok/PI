# Two local changes test the full gain at lag one

**Label** — `proof sketch`, using the rank-growth dichotomy of
[the fixed-lag argument](20261227-rank-gap.md). Write $d_n$ for the fractional decimal digits of
$\pi$. Let $R_k$ be the [fourth-pair rank](20261227-fourth-rank.md),
on starts $[k,5k)$, using $1$, the $k$ digits, their squares and
the $k-1$ adjacent products. The **full-gain alternative** means
that one fixed lag, squares or adjacent products, contributes all
its columns independently modulo the digits and constant throughout
arbitrarily late scale ranges $[K,rK]$ for every $1<r<4/3$.
This forces $R_k\ge2k$ there and at least four recurrent pairs.
Otherwise $R_k=k+c$ eventually for some constant $c$.

The following is sufficient for full gain.

* There are at least four recurrent pairs.
* No digit is eventually fixed along a whole arithmetic progression.
* For every $m\ge1$ there are two recurrent words of length $2m+1$
  agreeing everywhere except the central digit.

In fact bounded excess forces a stronger three-way alternative.

1. There are exactly three recurrent pairs.
2. A digit is eventually fixed along a whole arithmetic progression.
3. There are $m\ge1$ and a fixed nonconstant integer polynomial
   $D$ with $D(0)\ne0$ such that for any two recurrent words
   $x,y$ of the same length $n$ agreeing on their first and last
   $m$ digits,
   $$
                D(X)\mid\sum_{j=0}^{n-1}(x_j-y_j)X^{n-1-j}
                  \quad\text{over }\mathbb Q[X].       \tag{1}
   $$
   In particular the middle digit is uniquely determined by its
   $m$ neighbors on each side on a tail.

These are necessary alternatives for bounded excess. They need
not be mutually exclusive. Below we give an **equivalent** test
of full gain using just two word changes at each boundary length.
It can also detect gain in the absence of single-site changes.

A separate sufficient condition is arbitrarily long gaps in
**each** digit. In the bounded case the gap proof gives a fixed
finite state of context and phase whose successor is determined
unless the last digit is one fixed digit $a$. A block avoiding
$a$ longer than the number of states would repeat a deterministic
state and continue periodically forever. Thus $a$ has bounded gaps.
In particular arbitrarily long runs of two different digits suffice
for full gain.

## What survives a finite change

Write $u_0(n)=d_n^2$, $u_1(n)=d_nd_{n+1}$, and $E$ for forward
shift. In the bounded case the gap proof gives rational polynomials
$D\ne0,B_0,B_1$ with no common factor, and
$$
             D(E)u_h-B_h(E)d=v_h,\qquad h=0,1,            \tag{2}
$$
with $v_h$ eventually periodic. We may and do take integer
coefficients by clearing denominators. Write $q$ for a common
period. For sufficiently large fixed $m$ consider any pair as in
(1). Define three polynomials attached to an $n$-digit word $x$,
$$
 W(x)=\sum_{j=0}^{n-1}x_j X^{n-1-j},\quad
 S(x)=\sum_{j=0}^{n-1}x_j^2 X^{n-1-j},\quad
 A(x)=\sum_{j=0}^{n-2}x_jx_{j+1}X^{n-1-j}.
$$
Use $\Delta$ to denote subtraction of the evaluations on $x,y$.
Then
$$
             D\Delta S=B_0\Delta W,\qquad
             D\Delta A=B_1\Delta W.                     \tag{3}
$$
In particular (1) follows, including common irreducible factors
of $D$ with one of the $B_h$, by Bézout's identity for all three.

Indeed take occurrences on the periodic tail of the $v_h$. A
common prefix longer than $q+1+\max(\deg D,\deg B_0,\deg B_1)$
makes the $v_h$ agree there for $q$ consecutive indices, hence
throughout the two aligned words regardless of their starting
phases. The same length of common suffix ensures that the finite
differences, extended by zeros on both sides, satisfy the
homogeneous versions of (2) at every integer index. All evaluations
straddling a boundary use only zero differences. Encoding forward
shift by multiplication by $X$ gives (3).

We have $D(0)\ne0$. Indeed arbitrarily long repeated future
contexts must admit two preceding digits on the tail, even at the
same phase modulo $q$. Otherwise the finite state of phase and
context has a deterministic predecessor, making every infinite
tail periodic. If $D(0)=0$, one $B_h$ has nonzero constant term.
Comparing (2) at such a predecessor discrepancy with a sufficiently
long common future forces equality of the two digits. Likewise
comparison at equal pasts with two followers gives
$\deg B_h\le\deg D+h$.

Thus a single middle-digit change with arbitrarily long identical
surroundings forces $D$ constant. More generally the same holds
when at every boundary length the polynomials $\Delta W$ have
greatest common divisor a monomial, for example if two changes
have no common nonzero root.

## The constant-denominator case

Normalize $D=1$. By the degree bounds and the same two-follower
and two-predecessor comparisons, for some integers $s,L,R$,
$$
           d_n^2-sd_n,\qquad (d_n-L)(d_{n+1}-R)           \tag{4}
$$
are eventually periodic. Here $L,R$ are digits and $s$ is the sum
of two different digits. In detail the coefficient of $X$ in
$B_1$ is the digit preceding any branching choice, and its constant
coefficient the digit following any backward branching choice.
Their product contributes only a constant to the second expression.

Take a common period $q$. Each phase contains at most two recurrent
digits, by the first expression. Discard transient phase values.
Unless a digit is fixed on a progression, every phase $j$ has two
digits $s/2\pm r_j$ with $r_j>0$. Some phase has zero edge product
in (4). Otherwise the successor would be determined by the digit
and phase. At every such zero edge the source phase contains $L$
and the target phase contains $R$, since both phases have two
digits. Thus
$$
               A=|s/2-L|>0,\qquad B=|s/2-R|>0.
$$
Across **every** edge of phases, $r_{j+1}/r_j=B/A$. For a zero
edge this was just shown. For a nonzero edge the digits determine
each other, so the two realized pairs are $(x,y)$ and $(s-x,s-y)$.
Equality of their products gives
$$
   (s/2-R)(x-s/2)+(s/2-L)(y-s/2)=0
$$
and hence the same ratio. Around the period this forces $A=B$,
so either $L=R$ or $L+R=s$. All phases have the same two digits.
The source contains $L$ in each phase, forcing every edge product
to be zero. If $L\ne R$ the crossing $R\to L$ is forbidden, making
the tail eventually constant. Thus $L=R$ and the remaining digit
cannot repeat. This proves the claimed three-way alternative.

## An exact test with two changes

For $m\ge1$ put $H=10^{2m}$. Use pairs of distinct recurrent
words agreeing on their first and last $m$ digits, of lengths
either $H+1$ or $2H+1$. The vectors
$$
                  (\Delta W,\Delta S,\Delta A)
$$
are considered over $\mathbb Q(X)$. Then **full gain holds if
and only if at every $m$ there exist two such vectors which are
not proportional**. The two changes need not have the same length.
One may replace $10^{2m}$ throughout by the square of the number
of recurrent length-$m$ words.

For one direction use (3). For the converse suppose all vectors at
one $m$ are proportional. There is a nonzero vector at length $H+1$.
Indeed the number of recurrent words of length $n$ is at least $n+1$
by irrationality and strict growth, and there are at most $H$
possible boundaries. Denote the reference vector by $(D,B_0,B_1)$.
Its degrees are at most $H$ and $D\ne0$.
Proportionality gives (3) for all changes at length $2H+1$.
Form $v_h$ by (2). The first $H$ terms of each $v_h$ on such a
word depend only on its boundary. To see this, compare coefficients
of $X^{2H-j}$ in (3) for $0\le j<H$. All needed digits, including
the next digit in the adjacent product, lie in the word. There
are at most $H$ different recurrent $H$-blocks of the joint
stream $(v_0,v_1)$. It is finite-valued, so it must be eventually
periodic by the same strict growth argument. Equation (2) now
gives $R_k=k+O(1)$ as in the gap proof. This rules out full gain.

## A rational-relation height dichotomy

Write $x(B)=\sum_{n\ge0}d_n B^{-n-1}$ and
$y_h(B)=\sum_{n\ge0}u_h(n) B^{-n-1}$, so $x(10)=\pi-3$.
In the bounded case **both** $y_h(10)$ belong to
$\mathbb Q+\mathbb Q\pi$. Indeed summing (2) gives
$D(10)y_h(10)-B_h(10)x(10)\in\mathbb Q$. Coprimality and the
irrationality of $\pi$ exclude $D(10)=0$.

An equivalent test uses larger integer bases, keeping the
**decimal digits** in the series. Let $K_h(B)$ be the minimum
$\max(|p|,|q|)$ among integer relations
$$
                p x(B)+ q y_h(B)\in\mathbb Z,\qquad q\ne0,
$$
or infinity if none exists. In the bounded case both functions
are bounded by a fixed power of $B$ for large $B$. In the full-gain
case **one fixed lag** satisfies
$$
          K_h(B)>B^{\lfloor\log_{10} B\rfloor-6}
                          \qquad(B\ge10^7).               \tag{4a}
$$
The integral right side matters. In particular at $B=10^r$ the
lower bound is $10^{r(r-6)}$ for every $r\ge7$.

For the first assertion sum (2) at $B$. All finite initial terms
and periodic corrections give rational functions of $B$ over
$\mathbb Q$. Clearing their fixed polynomial denominators gives
the bound. Conversely suppose one lag has a relation at even
**one** such $B$ with $\max(|p|,|q|)\le B^{m-1}$, where
$m=\lfloor\log_{10} B\rfloor-5\ge2$. Define
$$
        z_n=\sum_{j\ge0}(p d_{n+j}+q u_h(n+j)) B^{-j-1}.
$$
The $z_n$ are integers by the relation at zero and the shift
identity. Equal length-$m$ words determine equal $z_n$, since
they determine the first $m-1$ summands and the remaining difference
is at most $90/(B-1)<1$. Write $w_n$ for that digit word and
$Z(w_n)=z_n/q$. Thus with $a=p/q$ every occurring transition
$w\to w'$ satisfies
$$
             u_h(w)+a d(w)=B Z(w)-Z(w'),                 \tag{5}
$$
using the first digit and initial observable of the word.

Here is why one cannot have such a small relation by accident.
The directed graph of these transitions has $S\le10^m\le B/10^5$
states. Choose one successor at every state. For each edge $e$
compare two infinite walks from its source, one always following
the chosen successors and the other taking $e$ first and then
following them. Let $F_e(t),G_e(t)$ be the differences of their
generating series for $d,u_h$ respectively, starting with power
zero. By telescoping (5),
$G_e(1/B)+a F_e(1/B)=0$. Thus $F_eG_{e'}-F_{e'}G_e$ vanishes
at $1/B$ for every two edges.

In fact every such determinant is identically zero. Each walk has
preperiod plus period at most $S+1$. For a signal taking values
in $[0,M]$ the generating series has denominator $1-t^j$ with
$1\le j\le S$ and numerator of degree at most $S$ and coefficients
bounded by $M$. A difference uses the product of the two denominators
and a numerator of degree at most $2S$ with coefficients at most
$4M$ in modulus. Use the same denominators for both signals.
The determinant numerator therefore has integer coefficients of
modulus at most $2(2S+1)(4\cdot9)(4\cdot81)<B$. A nonzero such
polynomial cannot vanish at $1/B$ by the rational root test.

There is an edge with $F_e\ne0$, since the nonperiodic digit stream
has a branching state and an alternative edge changes the digit at
offset $m$. Put $a(t)=-G_e(t)/F_e(t)$. Along every edge the series
for $u_h+a(t)d$ on the two walks now agree identically. Taking
$t=1/X$ and assigning to each state $t$ times this series on its
chosen walk solves (5) over $\mathbb Q(X)$ with $B$ replaced by $X$.
Clear polynomial denominators. In the resulting stream identity
substitute $X=E$, meaning that each coefficient stream of $X^j$ is
shifted forward $j$ places and then summed. The right side cancels
exactly, giving $D_h(E)u_h-B_h(E)d=0$ on all starts with $D_h\ne0$.
If both lags passed the small-relation test, even at different
bases, this would give bounded excess. Thus full gain forces (4a).
This does not prove rational independence at any particular base.

## A test using equal-length intervals alone

For a finite interval $I$ put $M(I)=\sum_{n\in I}(d_n,u_0(n),u_1(n))$.
In the bounded case there is a fixed nonzero integer vector $a$
such that all differences $M(I)-M(J)$ for $|I|=|J|$ lie within a
fixed distance of the line $\mathbb R a$. In particular the number
of distinct $M(I)$ at any one length is at most a fixed constant
times one plus their diameter.

Indeed take $a=(D(1),B_0(1),B_1(1))$, nonzero by coprimality.
For any two entries $P_i,P_j$ of $(D,B_0,B_1)$ and corresponding
streams $z_i,z_j$, $P_i(E)z_j-P_j(E)z_i$ is eventually periodic.
Applying $D(E)$ makes it eventually periodic by (2), and a
finite-alphabet sequence sent to a periodic one by a nonzero
filter is eventually periodic by the resulting fixed recurrence.
Summing on any interval allows replacing $E$ by 1 up to bounded
endpoint terms. Periodic sums differ by $O(1)$ at equal lengths.
Hence every two-coordinate determinant of $a,M(I)-M(J)$ is bounded,
as claimed. The count follows by covering a constant-radius tube
by unit cubes. No nonsingularity of $D(1)$ was assumed.

## Sharp controls

The [sparse integer Subspace Theorem control](20261227-sparse-subspace.md)
lets us prescribe allowed sites for free zero-one bits whenever the
longest gap below $N$ is $o(N)$. Here is a choice ensuring actual
ones in every residue class. In each band $[2^t,2^{t+1})$ use
positions congruent to $a_t$ modulo $tq_t$, leaving a margin $t$
at each end. Schedule every $(q,a)$, $q\ge1,0\le a<q$ infinitely
often as $(q_t,a_t)$ with $q_t\le t$. The gaps are $O((\log N)^2)$
and tend to infinity. Each sufficiently late band contains a one
by interval rank on the single digit column. Thus every progression
contains both digits infinitely often. Rational translations and
nonzero rational rescalings preserve the coefficient field.

* The control itself has just three recurrent pairs and admits
  single-site changes at arbitrary depths, using isolated ones
  and long zero gaps.
* Replace each one by a run of $r\ge2$ ones by multiplying the
  fractional part by $\sum_{j=0}^{r-1}10^{-j}$. Start with all
  allowed gaps above $r$. Exactly four pairs recur and both digits
  still occur on every progression. Yet the rank is eventually
  $k+r$. Indeed if $z$ is the original bit stream then $d$ and
  $u_1$ are sums of the last $r$ and $r-1$ bits respectively,
  including the current bit. The differences $d-u_1$ give the
  first $k-1$ of the $k+r-1$ original bit columns. For $k\ge r$
  the last $r$ digit columns then give the remaining bits one
  at a time. Interval rank gives the exact count.
* Instead allow sparse ones only at odd sites, for instance at
  $2j^2+1$. Add $.010101\ldots$ as in the
  [periodic tests](20261227-periodic-tests.md). There are four
  recurrent pairs and arbitrarily deep single-site changes, but
  every even digit is zero and the excess is bounded.

Thus none of the first three hypotheses can simply be dropped.
Conversely full gain can occur with only linear word complexity
and even with the equal-length interval test inconclusive.
Use sparse allowed sites of residues 1 and 3 modulo four in
alternating bands as above, and add the repeating digit string
$1000$. Both types of isolated changes $0\to1$ recur at every
depth. Their ratios $\Delta A/\Delta W$ are $X$ and $1$, from
the different neighboring digits. Hence there is full gain at
the adjacent lag, since squares equal the raw digits. At most
$4(n+1)$ words of length $n$ recur because each late word sees
at most one marker. Yet the count of adjacent $11$ differs from
the count of markers by $O(1)$ on any interval, and the number of
ones differs from the marker count by a quarter of the interval
length up to $O(1)$. Thus all equal-length moment differences
remain in a bounded tube around the line through $(1,1,1)$.
