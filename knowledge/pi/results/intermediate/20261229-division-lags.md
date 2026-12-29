# Fixed comparisons for digit counts and division by a constant

**Label — proof sketch.** Use any integer base $b\ge2$. Call a
positive lag $r$ good for a binary sequence $u$ if no nonconstant
Boolean mask on $(u_i,u_{i+r})$ is eventually periodic. All four
labels then recur, with the simultaneous comparisons for arbitrary
payoffs and arbitrary distinct offset laws from
[fixed lag comparisons](20261229-fixed-lag-comparisons.md).
The lag is independent of the prefix length.

For the digits of $x=\pi$ or $1/\pi$, take any digit whose
indicator $u$ is not eventually periodic. There are at least two
such digits by irrationality. Write $s_i$ for the parity of the
number of occurrences of this digit **before** position $i$.
The following holds also for any non-eventually-periodic binary $u$.

* Either $u$ has a good fixed lag, or **all but at most one**
  positive lag are good for $s$. In particular one of $r,2r$
  always works in the latter case.

There is also a result for the ordinary digits obtained by division.

* Either some binary labeling of the digits of $x$ has a good fixed
  lag, or for **each** integer $q\ge b$ prime to $b$, at least two
  individual digit indicators of $x/q$ have syndetic sets of good
  fixed lags. In particular one may fix $q=b+1$. In the first
  alternative four distinct ordered pairs of original digits recur
  at that lag.
* On an eventual two-digit alphabet the first alternative simply
  means a good lag for either letter. One may use any $q\ge2$
  prime to $b$ not dividing the absolute digit difference.

* Among **all** positive integers $q$ coprime to $b$, at most
  $\varphi(b)$ of the streams $x/q$ lack a good fixed lag for
  every binary labeling. This count is sharp for general irrational
  inputs. In decimal this gives at most four exceptions. Among
  distinct primes $q>b$ there is at most one exception. In fact,
  if one such prime fails, every other such prime gives two actual
  digit indicators with syndetic sets of good lags.

For example, one **common** $q\in\{11,13,17\}$ gives a fixed
good lag for some binary labeling of the decimal digits of
$\pi/q$ and another for $1/(q\pi)$. The labelings and lags
may differ. This is the union bound on the two exceptional primes.

These deductions use irrationality alone. They do not exclude both
$\pi$ and $1/\pi$ having no good lag in their original digits.

## How many sites can change in one phase?

Take two bi-infinite limits of a word along two sequences of centers
going to infinity in the same profinite phase, meaning the centers
eventually agree on a fixed residue modulo each positive integer.
Limits are coordinatewise. We claim that if a binary word has
**no** good lag, two such limits have at most one discrepancy of each direction (zero versus one, and one versus zero).

For the separated holes case of fixed lag comparisons this follows
immediately by using the period of the prescription with hole spacing
exceeding the distance between two proposed discrepancies. It also
holds trivially for eventually periodic words.

In the other case the tail is a periodic word $w$ of minimal
period $p$ changed at an infinite set $E$ of upper Banach density
zero, with all changes from zero to one after possibly interchanging
digits. No fixed positive multiple of $p$ recurs as a distance in
$E$, by the characterization in that note applied to this
period. Indeed simultaneous errors would change the $11$ mask
infinitely often, while the other three singleton masks already
fail periodicity on an active class. Call a residue modulo
$p$ active if it contains infinitely many errors. We show that
**only one residue is active**.

Fix any residue $t$ modulo $p$. For an active residue $a$ there
is at most one positive $r\equiv t\pmod p$ for which every
sufficiently late error $i\equiv a$ has $i+r\in E$. Two such
lags would produce a recurrent error distance divisible by $p$.
Thus choose $r$ in this class avoiding all these finitely many
exceptions. For each active $a$, at infinitely many starts the
background pair $(0,w_{a+t})$ changes to $(1,w_{a+t})$. Both
corresponding singleton masks fail eventual periodicity, since
their differences from the background indicators have zero density
but infinite support. If both values of $w_{a+t}$ occurred, $r$
would be good. Indeed periodicity of a coordinate or exclusive-or
would force eventual periodicity of $u$, and all other nonconstant
masks are singletons up to complement. Hence $w_{a+t}$ is independent
of the active $a$ for each $t$. Differences of active residues are
periods of $w$, proving the assertion.

Consequently the gaps in $E$ tend to infinity. In each of the two
limits the common periodic background can have at most one error.
This proves the claim about each direction. For a pair differing exactly once, proceed as follows.
Take centers at errors and pass to a common profinite limit phase.
Take new centers in that same phase with distance from $E$ tending
to infinity, possible by zero upper Banach density in each fixed
residue. The two limits differ exactly at zero.

Thus what we will use for a nonperiodic word is the existence of
a pair differing exactly once. In the separated holes case too,
such a pair exists. Some phase admits both central digits, since
otherwise finitely many fixed residue classes cover the compact
space of phases and the word is eventually periodic. Extract the
two limits in that phase with different central digits.

## Parity

Pass to limits of $s$ along the selected centers as well.
Since $s_{i+1}-s_i=u_i\pmod2$, the two parity limits agree on
one half-line and are complementary on the other. The parity word
is not eventually periodic. If $r$ is bad for it, some singleton
mask must be eventually periodic, hence identical in both limits.
On pairs wholly in the complementary half-line this excludes both
the singleton and its complement under flipping both bits. Therefore
$s_{i+r}-s_i$ is constant modulo two there. Differencing once
forces $u_{i+r}=u_i$ throughout that half-line in the limit.

In the separated holes case this is impossible. Every recurrent
word occurs on a whole arithmetic progression, so it occurs in
every sufficiently long interval, including in the limit. Some
recurrent word of length $r+1$ has different endpoint digits.

In the periodic background case this forces $p\mid r$. Write
$c$ for the sum modulo two of the **original** background over $r$
places. If $c=0$, then $s_{i+r}=s_i$ except within distance $r$
of the errors. Both crossings recur by nonperiodicity and are
therefore nonperiodic masks by zero density. The two loop masks
fail periodicity because the complementary parity limits differ
on them on the half-line away from the single defect. Thus $c=1$
is necessary, so $r/p$ is odd. If $r\ge3p$, take a sufficiently late isolated error
$e$. At the two starts $e-r+1$ and $e-r+1+p$, both length-$r$
sums include the single error and have even parity, so both pairs
are loops. Their initial bits are opposite because the first $p$
positions have no error and odd background parity. Each loop thus
recurs with zero density and fails eventual periodicity. The two
crossings fail periodicity by the complementary limits on the
half-line where the bits are flipped and the lagged bits differ.
So $r$ is good after all. Only $p$ can be bad.

## Division

Suppose no binary labeling of the original digits has a good lag.
Choose a phase permitting two central digits. Choose one sequence
of centers tending to this phase avoiding, to distances tending to
infinity, all the zero upper Banach density error sets in the
periodic background cases for the individual digit indicators.
Pass to a limit. Choose the second sequence in the same phase
with central digit different from the first and pass to another
limit. Each individual indicator differs at most once between
these two limits, since the first limit is free of sparse errors
and the other cases have the stronger property already proved.

If the limits of the original digits differed at two sites, the
two pairs of conflicting digits would use disjoint letters by
this observation. Label the two letters on the first side by one
and all others by zero. This yields two discrepancies in the same
direction, impossible by the claim. So the limits differ only at
the center, by a nonzero digit difference $h$.

Index fractional digits from zero. In division by $q$ take
$R_i=\lfloor b^i x\rfloor\bmod q$ in $[0,q)$, with input digits
$d_i$ and output digits $e_i$. Then
$$
                  bR_i+d_i=q e_i+R_{i+1}.
$$
Pass to simultaneous limits of remainders and output along the
two sequences of centers. Since $q\nmid h$ and multiplication by
$b$ modulo $q$ is invertible, on at least one of the half-lines
away from the central step the remainders are everywhere distinct.
On this half-line the inputs agree. In any $L$ consecutive steps
with $b^L\ge q$, equal outputs would multiply a nonzero remainder
difference by $b^L$, impossible. Thus the output limits disagree
with positive lower density there.

At least two output digit indicators therefore have discrepancies
of positive upper density between the two limits, by counting both
endpoints of every disagreement. For any indicator without syndetic
good lags this is impossible. Indeed the fixed lag alternatives give
periodic approximations of arbitrarily small upper Banach density
of errors. In both limits the approximating periodic word has the
same phase. The uniform error bound on all sufficiently long
intervals passes to the limits, so the discrepancies have zero
upper Banach density. This proves the division assertion.

## Sharp count over all divisors

Let $\mathcal Q$ consist of the exceptional $q$ coprime to $b$
in the last assertion. For each $q\in\mathcal Q$ take the two
input limits above for $x/q$, with central difference $h_q$,
$1\le |h_q|\le b-1$. For any positive integer $q'$ prime to
$b$ write $q/q'=A/B$ in lowest terms. Use output $x/q'$ and
integer states
$$
          R_i=A\lfloor b^i x/q\rfloor-B\lfloor b^i x/q'\rfloor
          \quad\text{in }(-A,B).
$$
They satisfy $bR_i+A d_i=B e_i+R_{i+1}$. If $B\nmid h_q$,
the two state limits are distinct modulo $B$ throughout one
half-line because $A,b$ are units modulo $B$. As before choose
$L$ with $b^L>A+B$. Every $L$ steps there give an output
disagreement, so two individual output digit indicators have
syndetic good lags.

Consequently $q'\mid q h_q$ for all $q,q'\in\mathcal Q$. If
nonempty this set is finite and for its least common multiple $M$,
the distinct integers $M/q$ all divide $|h_q|$ and are coprime
to $b$. There are at most $\varphi(b)$ such integers below $b$.

For sharpness let $M$ be the least common multiple of the
positive integers $d<b$ coprime to $b$, and put
$x=M\sum_{j\ge1} b^{-j^2}$. This is irrational by the diverging
gaps. For every such $d$, the quotient by $M/d$ has isolated
digits $d$ on a zero background with gaps tending to infinity.
No binary labeling has a good fixed lag, since for each fixed lag
the pair of two marked digits is eventually absent.
