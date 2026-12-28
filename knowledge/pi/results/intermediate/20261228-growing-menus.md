# Growing menus of aligned blocks

**Label** — `proof sketch`. All logarithms are natural. Fix
$0<\epsilon\le1$ and $\rho>0$. Use zero-based fractional positions
of $\pi$ in integer base $b\ge2$. For all sufficiently large integers $T$,
uniformly in $b$ and in integers $2\le r\le c_{\epsilon,\rho}\log T$,
put
$$
      H=\lfloor(1+\epsilon)(r-1)\log T\rfloor .
$$
For $\gg\epsilon H/\log H$ primes $r<p\le H$, every menu of $r$
digits in base $b^p$ has $\gg_{\epsilon,\rho}\log T$ exceptions
among the aligned $p$-blocks wholly in $[T,T^{1+\rho})$.
This holds simultaneously at every alignment, i.e. for starts in any
one residue class modulo $p$. Alignment zero gives base-$b^p$ digits.
In particular at least $r+1$ distinct blocks occur for each such
prime. This uses the same published irrationality measure and prime
number theorem as [the two-template result](20261228-power-windows.md).

* For fixed $r,\epsilon$ the same prime count with at least one
  exception holds in $[T,16^{\lceil40r/\epsilon\rceil}T)$.
  With the [one-term bound](20261227-shifted-blocks.md#separation)
  for fixed $b$ it holds in any $[T,(1+\gamma)T)$, $\gamma>0$,
  with the minimum number of exceptions tending to infinity on that
  many primes.
* Conditional on [Anderson's uniform estimate](20261227-common-multiplier.md#external-input-and-scope),
  both occurrences of $\log T$ in the range of $r$ and the exception
  count on the polynomial window can be replaced by
  $G(T)=(\log T)^{3/2}/\log\log T$, keeping $H$ as above.

The power may vary. This gives no increase in the known number of recurrent digits
at a fixed power. The optimal leading coefficient for $r>2$ is open.

## Disjoint intervals and a sieve

Put $\eta=\epsilon/40$. Suppose $2\le r\le(\log T)^2$. It suffices
to have $r/\eta\le n\le(\log T)^3$ disjoint intervals within the
window and within $[T,T^{1+\eta}]$. Each must have an initial
segment of length at least $T^{1/2}$, a subsequent segment with no
period $\le r$, and a final buffer of length $H$. We will force at
least $\eta n$ exceptions to every menu at the stated number of primes.

For the published bound take intervals $[P,16P)$ successively with
$P=T,16T,\ldots$, stopping before exceeding
$T^{1+\min(\rho,\eta)}$. Use $[P,2P)$ initially and $[2P,15P)$
for nonperiodicity. A period $d\le r$ would give an approximation
of denominator $(b^d-1)b^{2P}$ and error at most $b^{-15P}$,
impossible since $15P>7.104(2P+d)$. This gives
$n\gg_{\rho,\epsilon}\log T$, or use just $\lceil r/\eta\rceil$
intervals for the fixed-$r$ assertion. In a prescribed proportional
window the one-term estimate excludes small periods on every fixed
positive proportion by the same continuation argument as in the
two-template result. Thus $n$ can be any sufficiently large fixed
integer there, with the prime-count constant independent of $n$.

For Anderson take $N=\lfloor T^{1+\alpha}\rfloor$, $X=T^\alpha$,
$\alpha=\min(\rho,\eta)/2$, and the disjoint length-$24U$ intervals
in the [common-multiplier proof](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier).
They lie between $N/\sqrt X>T$ and $N$, with $U\gg N/X$. Use the
first $8U$ starts initially and the next $8U$ for nonperiodicity.
The latter cannot have period $d\le r$, by the estimate there with
multiplier $b^d-1$. Retain $n\asymp_{\epsilon,\rho}G(T)$ intervals.
In each growing range choose $c_{\epsilon,\rho}>0$ small enough
for $n\ge r/\eta$.

Call a prime $r<p\le H$ good if one can choose a phase $u_p$ and
a menu of $r$ blocks
with fewer than $\eta n$ exceptions. Fix the phase and menu at each good
prime. At that prime use only blocks starting at $u_p$ modulo $p$.
Write $S$ for the sum of their logarithms.

We use the elementary larger sieve. For $M$ distinct positions in an
interval of length $X_0$, suppose at each prime in a set at least
$(1-\tau)M$ of the positions occupy at most $D$ residue classes.
The retained positions can depend on the prime. Then
$$
    \big((1-\tau)^2-D/M\big)\sum_p\log p\le D\log X_0.       \tag{1}
$$
Indeed at least $(1-\tau)^2M^2/D-M$ ordered pairs of distinct
positions coincide modulo that prime. Each pair pays in total at
most the logarithm of its distance.

## Finding a long periodic segment

We may assume $S>H/2$, since otherwise the desired prime count
follows immediately by the prime number theorem. Put
$h=\lfloor H/4\rfloor$. The good primes $p\ge h$ have log sum at
least $H/5$ for large $T$.

In the initial segment of **each** of the $n$ intervals choose a
subinterval of length $\lfloor T^{1/1000}\rfloor$, with $H$ places
of buffer at both ends, meeting no exceptional block for any good
prime even in its buffers. This is possible by removing the
$O(nH)$ exceptional blocks of length at most $H$ across all good
primes, since $n,H$ are polylogarithmic.

We claim this subinterval contains a run of length $L=(r+3)H$ of
period at most $r$. Otherwise every consecutive piece of length
$L$ in it contains an $h$-word of least period $>h/3$. Indeed, if
all its $h$-words had periods at most $h/3$, consecutive ones would
extend to the same periodic sequence. Two periodic sequences of
periods $d,e$ agreeing on $d+e$ positions in a row coincide, since
the second respects period $d$ for a complete period $e$ and vice
versa. Thus the piece has least period $d\le h/3$. Take any good
prime $p\ge h$. The piece contains $r+1$ successive complete aligned
$p$-blocks. If $d>r$ their phases modulo $d$ are distinct since
$p$ is coprime to $d$, giving distinct blocks since $p>d$. This
contradicts the menu.

Using that same prime $p$, there are at most $pr^2$ possible
$h$-words by their start offsets and two successive templates.
Taking one high-period word per disjoint length-$L$ piece, some
word $W$ occurs at
$$
     M\gg T^{1/1000}/(LHr^2)\gg r
$$
distinct starts, with $M/r\to\infty$.

At **each** good prime $p\ge h$ these starts occupy at most $24r$
residues. Inside one template the occurrences of $W$ are spaced
by more than $h/3$, hence there are at most $1+3H/h\le16$.
For crossing occurrences write $k=1,\ldots,h-1$ for the split
between templates $A,B$, and choose one realizing pair for each
observed split. Partition the splits into at most four intervals
of diameter at most $h/3$. In each interval every split is either
the first using its $B$ or the last using its $A$. Otherwise a
split $k-d$ with the same $B$ gives period $d$ on $W[k-d,h)$,
and $k+e$ with the same $A$ gives period $e$ on $W[0,k+e)$.
The overlap has length $d+e$, so $W$ would have period at most
$h/3$. Thus there are at most $8r$ crossing residues.

Applying (1) with $\tau=0$, $D=24r$ and $X_0=T^{1/1000}$
bounds the log sum by $(0.024+o(1))r\log T<H/5$, a contradiction.
This proves the claim in every initial segment.

## A marker with at most r minus one residues

In each interval extend the periodic run just found to the right,
marking the first position $t$ at which its periodic continuation
fails. Such a failure occurs by the end of the nonperiodic segment.
Use the least period $d\le r$ of the run.

For each good prime $p$, discard intervals containing an exception
to its menu. Fewer than $\eta n$ intervals need be lost if we count
only blocks **wholly inside** each interval. The aligned $p$-block
containing $t$ and its $d$ preceding aligned blocks lie wholly inside,
by the length $L$ and the final buffer. The preceding $d$ blocks
sample every phase of the periodic continuation since $p>d$ is
prime. Hence the actual block containing $t$ and its hypothetical
periodic version are two distinct members of the menu. Their longest
common prefix has length exactly $(t-u_p)\bmod p$.

Among $r$ words there are at most $r-1$ distinct such lengths.
Each is the depth of a branching vertex of their prefix tree, and
the number of branching vertices is at most the number of leaves
minus one. Therefore (1) on the $n$ marks with $D=r-1$ gives
$$
       S\le \frac{1+\eta}{1-3\eta}(r-1)\log T
        \le (1+\epsilon/8)(r-1)\log T.
$$
This bound also holds when $S\le H/2$. By the prime number theorem
the log sum of all primes $r<p\le H$ is $(1+o(1))H$, uniformly over
the range considered. Thus the other primes have log sum at least
$(\epsilon/2)(r-1)\log T$, proving the count.
