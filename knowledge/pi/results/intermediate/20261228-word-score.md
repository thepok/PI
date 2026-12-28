# Mixed word differences at a prescribed power of five

**Label** — `proof sketch`. The two slopes from
[close tails](20261228-close-tails.md) and
[five images](20261228-five-images.md) give an exact integer test.
Write $d_i$ for fractional decimal digits starting at index zero,
$S_i$ for the **integer** represented by the $m+1$ digits starting at
$i$, and $T_i=S_{i+L}$ for a positive lag $L$. Use both labels
$$
       A_i=53S_i+T_i,\qquad B_i=S_i+17T_i .
$$
These sum the two integer words before incorporating any further
tail. For a nonzero difference $D$ of like labels put
$$
 s=v_5(D),\qquad R(D)=10^{-s}\min_{z\in\mathbb Z}|D-10^{s+1}z|.
$$

* If at most two digits recur, then for every sufficiently late pair
  and **all** $m,L$ either both differences vanish or they have equal
  $s$ and both scores are at least $1/2$.
* For $\pi$ the published irrationality measure gives many lags with
  two starts in $[N,8N)$ whose differences are both nonzero with common
  $s\in\{m,m+1\}$ and smaller score at most **2**. The lag estimate
  below allows any initial lag and prescribed residue class.
* The remaining factor four is sharp for this arithmetic input.
  The obstruction persists under the stronger integer Subspace Theorem
  subject to the specialization hypothesis in the linked construction.

Indeed suppose the late digits have gap $h$. If the two word pairs
differ, let $r$ be the length of their common suffix as pairs of words.
After division by $h10^r$ the differences of $S,T$ have units digits
$u,v\in\{-1,0,1\}$ in signed notation, not both zero. Neither
$53u+v$ nor $u+17v$ vanishes modulo five. Thus
$$
          v_5(A_i-A_j)=v_5(B_i-B_j)=r+v_5(h).
$$
For $h\ne5$ the scores are positive integers. For $h=5$ they are
positive multiples of $1/2$. Gap 5 with a single differing digit of $S$
attains $1/2$ for the $B$ label. Gap 2 forces **even** positive
integers for both labels. For example $x=2\sum_{j\ge1}10^{-2^j}$
has irrationality exponent at most three. For large $q$ truncate
at the least $j$ with $D=10^{2^j}>6q$. The truncation has reduced
denominator $D/2>q$ and the remaining tail is below $3/D^2$, so
$|x-p/q|\ge1/(2qD)\ge1/(72q^3)$. For the stronger control, double
the 0,1 example of
[the sparse construction](20261227-sparse-subspace.md) to obtain the
last assertion. Rational scaling preserves the generated field and
the irrationality exponent. No period representation of that example
is claimed.

## A quantitative statement about the original starts of $\pi$

Take integers $q,J,b,t\ge1$ and $m\ge0$. Use the lags
$b+jq$, $0\le j<J$, and set $M=10^{m+t(m+q)}$. Uniformly for
$M\le N/32$, all sufficiently large $N$ have at least
$$
             \big(J-\lceil4M/q\rceil\big)(4M)^{-1/t}          \tag{1}
$$
lags with the asserted pair. In particular for fixed $m,q$ and
$N,J\to\infty$ the lower proportion is at least $10^{-m-q}$,
by taking $t$ arbitrarily large after the limit inferior. Already
$t=1$ allows $2m+q\le\log_{10}(N/32)$. For instance take
$q=3^{a-1}$, $a\ge2$, and the residue of $L$ giving exact ternary
valuation $a$ for either $10^L+53$ or $17\cdot10^L+1$ as in the
linked notes. The two valuations cannot both exceed two at one lag
since the corresponding linear combination is 900.

Call a lag good if two starts in $[N,8N)$ differ in their first digit,
agree in their next $m$ digits, and have identical lagged words $T$.
Then the two differences are $53d10^m,d10^m$ with $1\le |d|\le9$.
For $|d|=5$ the second score is $1/2$. Otherwise
$\min(|53d|_{10},|d|_{10})\le2$, with centered residues modulo ten.
This proves the assertion once (1) holds for good lags.

For every other lag each digit at a start in $[N,8N)$ is determined
by its next $m$ digits and its lagged word. Suppose (1) fails.
Choose $t$ independent indices $j$ uniformly from
$\lceil4M/q\rceil\le j<J$. At each relative position $0\le r<4M$
consider their adjusted lags
$$
                    b+(j-\lfloor r/q\rfloor)q .
$$
The chance all $t$ adjusted lags are good is less than $1/(4M)$.
Choose the indices so that at every $r$ at least one is not good.
Fix these choices for the entire band.

For a word of length $4M$ starting at $i$ inside the band, record
the $m$ digits following the whole word and the $t$ words of length $m+q$ at
$i+b+jq$. This determines the whole word backwards. At $i+r$
the required lagged word begins at $i+b+jq+(r\bmod q)$ inside
one of the records. Hence at most $M$ distinct length-$4M$ words
occur wholly in the band.

In every $M+1$ consecutive such starts two give the same word.
Thus, if the starts begin at $u$, the core $[u+M,u+4M)$ agrees
with a periodic sequence of period $\le M$. Consecutive cores overlap
in $3M-1$ places, so their two-sided periodic extensions coincide.
Indeed, for periods $p,q'\le M$, equality on $p+q'$ consecutive
places makes $p$ a period of the second extension on a full set of
residues modulo $q'$, and then one period suffices to compare them.
The digits throughout $[N+M,8N-M)$ are therefore periodic with period
at most $M$. Continuing gives an approximation with denominator
$\le10^{N+2M}$ and error $\le10^{-(8N-M)}$. Since
$8N-M>7.104(N+2M)$ by a fixed proportional margin, this contradicts
the [irrationality measure for $\pi$](https://arxiv.org/abs/1912.06345).
This proves (1).

Under the [two-term separation bound](20261227-shifted-blocks.md#separation)
the same statement holds on $[N,(1+\gamma)N)$ for any fixed
$\gamma>0$ with $M\le\gamma N/8$. Indeed the periodic interior would
give $\|(10^{N+M+p}-10^{N+M})\pi\|\le10^{-\gamma N+3M+1}$
for some $1\le p\le M$, contradicting that bound.

## A falsifiable threshold

**Label** — `experiment`. Set $N=2^k$, $m=\lfloor\log_5(N/100)\rfloor$,
$a=3+\lfloor(k-13)/2\rfloor$ and let $L$ be the least positive
solution of $17\cdot10^L+1\equiv3^a\bmod 3^{a+1}$. On the tracked
decimal file, hold $i=N$ fixed and scan $j=i+1,\ldots,2N-1$.
Require either nonzero difference to have $s=m$ and $R(D)<1/2$.
For $k=13,\ldots,21$ the first successful offsets were
$$
       58,\ 907,\ 222,\ 475,\ 6585,\ 4038,\ 3681,\ 2823,\ 45083.
$$
Using the label at $j$ minus the label at $i$, their signed
centered residues modulo $10^{m+1}$ were respectively
$$
      -25,\ 250,\ 250,\ -3750,\ 1250,\ 1875,\ 25000,\ -3125,\ -484375 .
$$
These are exact integer-word comparisons. The experiment asks for
longer words, a fixed lag and a fixed first start. The open input
needed for three recurrent digits is only one score below $1/2$ at
arbitrarily late starts, with no such restrictions.

Run the [integer scan](../../../../workflows/experiments/pi_word_score.py)
from the repository root with Python 3.10 or later. It checks the input
checksum, scans both labels and reports the first success per level.

## Calibration at the growing word length

**Label** — `proof sketch`. For independent uniform decimal digits the
test succeeds with lower density at least $8/9$ almost surely.
The shifted and original words can overlap.

Put $w=m+1$ and use only the label $B$. Even after fixing all digits
from $j+w$ onwards, $B_j$ is uniform modulo $10^w$. For fixed future
digits the map from the $w$ digits at $j$ to that residue is bijective.
Recover the digits from right to left, since at each step the digit
in the lagged summand is strictly farther right. The same argument
applies to $B_j-B_{j'}$ for $j<j'$ since the subtracted terms are
also farther right.

Use the anchor $i=N$ and just the candidates
$j\in[N+L+w,2N)$. As $L\le3^{a-1}=o(N)$, the anchor is independent
of these candidates. Their differences $B_j-B_i$ modulo $10^w$
are pairwise independent uniform residues. Indeed conditionally
on the candidate data, subtracting $B_i$ gives a uniform common
translation. The difference $B_j-B_{j'}$ is itself uniform, giving
the uniform law on pairs after translation.

The allowed centered residues are $5^m z$ with $|z|<2^{m-1}$ and
$5\nmid z$. The success probability for one candidate is therefore
$(0.08+o(1))5^{-m}$. For the number $Z$ of successes among these
candidates, $\mathbb E Z\ge8-o(1)$ and
$\operatorname{Var} Z\le\mathbb E Z$. Cauchy–Schwarz gives
$\Pr(Z>0)\ge\mathbb E Z/(1+\mathbb E Z)\ge8/9-o(1)$.
Along either parity of $k$ the digit intervals used are eventually
disjoint. The strong law for independent bounded variables applied
to the success indicators on each parity proves the assertion.

**Label** — `conjecture`, calibrated after the experiment. For
$\pi$ the panel succeeds on a positive lower density of levels.
Every decimal supported eventually on two digits fails eventually.
The random calculation gives no distribution estimate for $\pi$.
