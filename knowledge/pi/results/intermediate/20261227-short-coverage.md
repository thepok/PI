# Short multipliers at one start per possible word

**Label** — `conjecture`. For each integer $k\ge3$ put
$$
 K=10^k,\quad L=\lfloor\sqrt k\rfloor,\quad M=10^L,
 \quad I=[K,2K),\quad \mathcal M=\{2\le m\le M:10\nmid m\}.
$$
At the $K$ consecutive starts of $I$, let $P_m$ count distinct
length-$k$ words of $mx$ and let $A$ count distinct length-$(k+L)$
words of $x$. Starts are zero-based after the decimal point. Count
overlaps and allow leading zeros. Test
$$
     p_k(x)=\frac{\sum_{m\in\mathcal M} P_m}{K|\mathcal M|}
                 \ \ge\ 5/8.                                      \tag{1}
$$
The conjecture is (1) at **every** $k\ge3$ for $x=\pi$.
The sample omits the original number and pure decimal shifts. A
failure at any single level refutes this version. Infinitely many
passes suffice for V1. The input missing for actual $\pi$ is
coverage at these short multipliers on this same moving window.
The existing [multiplier sampling](20261227-multiplier-sampling.md)
argument needs an exponentially large family in the number of
starts, and its control of relative frequencies stops short of
length $\log_{10}|I|$.

See also the [general coverage threshold](20261227-word-threshold.md)
for the reverse estimate when there are sufficiently many input words.

## What a pass forces on the original digits

**Label** — `proof sketch`. A fixed input word of length $k+L$
confines the starting tail to an interval of length $1/(KM)$.
After multiplication by $m\le M$ this covers at most two
length-$k$ cells on the circle. Hence $P_m\le2A$. If a word of
length $r$ is eventually absent then, by testing disjoint slots,
$$
  A\le KM(1-10^{-r})^{\lfloor(k+L)/r\rfloor}=o(K).
$$
Every eventual avoider fails (1) at all sufficiently large levels.

In fact for fixed $0<\delta<1/2$, simultaneously for every word $w$
of length $1\le r\le(1/2-\delta)\log_{10}k$, the number of its
occurrences in the **original** $x$ starting in $I$ is at least
$$
                      (p_k(x)-o(1))K10^{-r}.                        \tag{2}
$$
The error is uniform over all inputs. This retains the multiplier
coverage fraction without losing a factor two.

To prove this, in a uniformly random length-$b$ word, $b=k+L$, put
$W=10^r$ and divide the first $2BW$ possible starts of $w$ into
$2B$ chunks of $W$ consecutive starts, where
$B=\lfloor(b-r+1)/(2W)\rfloor$. The chunk counts $Z$ have mean one
and second moment at most $2+2/9$. Indeed disjoint pairs contribute
at most one and overlapping pairs at distance $j<r$ have probability
at most $10^{-r-j}$. Counts in every other chunk are independent
since $W\ge r$. For each parity and $0<t<1$, using
$e^{-sZ}\le1-sZ+s^2Z^2/2$ at $s=9t/20$ gives
$$
       \Pr\left(\sum Z\le(1-t)B\right)\le e^{-9t^2B/40}.
$$
Set $t=k^{-\delta/3}$. Then $t^2B\gg k^{1/2+\delta/3}\gg L$,
with ratio to $L$ tending to infinity. Thus only
$2KM\exp(-9t^2B/40)=o(K)$ input words have fewer than
$2(1-t)B=(1-o(1))b/W$ occurrences. They account for at most
$o(K)$ distinct outputs for any one multiplier. Choose an $m$ with
$P_m\ge Kp_k(x)$. At least $(p_k(x)-o(1))K$ starts have a good
input word. Add their internal counts. Each occurrence of $w$
is charged at most $b$ times, and removing the fewer than $b$
extra end positions is negligible. This gives (2). The bound
counts a particular word, so no union bound over words is needed.

Exactly the same transfer (2) holds for every fixed rational affine
image $y=(a x+c)/q$ with integers $a\ne0$, $q>0$ and $c$. Indeed
$10^i m x$ modulo one equals
$$
              (m q\{10^i y\}+j)/a\pmod1
$$
for some residue $j$ modulo $|a|$. A length-$b$ input word of $y$ thus
yields at most $|a|(1+\lceil q/|a|\rceil)$ possible length-$k$
output words of $mx$. This factor still leaves only $o(K)$ bad
outputs, uniformly even for $|a|+q\le M$ and arbitrary integer $c$.


There is a stronger consequence of passing at every sufficiently
large level. For any fixed word $w$ of length $r$, the lower frequency
of $w$ among **all** starts of every fixed rational affine image
is at least $(5/99)10^{-r}$. In fact set
$p=5/8$. The completed earlier windows contribute at least
$(p/9-o(1))K/W$ hits below K by geometric summation. At
$N=(1+u)K$ for $0\le u\le1$, at least
$(p+u-1-o(1))K$ good starts must occur before N in the current
window. The same charging argument, losing at most b end positions,
gives the lower frequency bound
$$
          \frac{p/9+\max(0,p+u-1)-o(1)}{(1+u)W}.
$$
Its minimum up to the error is at $u=1-p$, giving
$p/(9(2-p))=5/99$ times $1/W$. For $2K\le N<10K$ simply use all
completed windows through the current one. The resulting lower
bound for all fixed decimal cylinders also holds for any finite
union of intervals, with its total length in place of $1/W$, by
inner approximation.

## Calibration by independent digits

**Label** — `proof sketch`. Almost every $x$ satisfies
$P_m/K=1-e^{-1}+o(1)$ simultaneously for all $1\le m\le M$.
This motivates the rational cutoff $5/8<1-e^{-1}$.

For fixed $m$ the decimal digits of $mx$ are independent uniform
digits under Lebesgue measure on the unit interval. Take a uniform
length-$k$ target independently of that stream. Its chance of
appearing is $\mathbb E P_m/K$. For each fixed $j\ge1$ the sum
of joint occurrence probabilities over increasing $j$-tuples of
starts tends to $1/j!$. Disjoint tuples number $(1+o(1))K^j/j!$
and have probability $K^{-j}$. For a tuple with successive gaps
$g_i$, conditional on the target, the joint probability is at most
$K^{-1}\prod_i10^{-\min(g_i,k)}$. A specified gap $g<k$ also
requires period $g$ of the target, of probability $10^g/K$.
Summing costs at most $k/K$ for that gap, at most $1+1/9$ per
other gap and at most $K$ first starts. Including the initial
$K^{-1}$ gives $O_j(k/K)$ for all overlapping tuples.
Bonferroni truncations prove the mean limit.

Changing one digit alters $P_m$ by at most $k$. Revealing the
$K+k-1$ digits one at a time gives variance at most
$(K+k-1)k^2$ by orthogonality of successive conditional-mean
increments. Chebyshev and the union bound cost $O(M k^2/K)$
at each fixed positive relative tolerance, summable over $k$.
Borel-Cantelli and countably many tolerances give the assertion.

Even normality does not guarantee infinitely many passes. In
each $[10^k,10^{k+1})$ for $k\ge1$ repeat, truncating at the
right boundary, the concatenation of all length-$L$ decimal words
in lexicographic order. Put zeros in the initial positions.
For any fixed target length $r$ each complete period has the
correct frequencies up to $O(r/L)$ from joins. The incomplete
period costs at most $L10^L=o(K)$, uniformly even at intermediate
cutoffs, proving normality. But $A\le L10^L$ for large $k$, so
$p_k\to0$.

## Exact finite sample

**Label** — `experiment`. Run Python with NumPy from the repository
root. The quick run goes through $k=5$. The full run includes $k=6$.

    python workflows/experiments/pi_short_coverage.py
    python workflows/experiments/pi_short_coverage.py --full

The script checks the hash of the tracked 4,700,000 fractional
digits. Use `--digits` to override the file location. If the $k$-digit
prefix is $a$ and the following 16 digits encode $B$, the output word is
$(ma+\lfloor mB/G\rfloor)\bmod K$ with $G=10^{16}$, provided
$\lfloor mB/G\rfloor=\lfloor(mB+m-1)/G\rfloor$. This checks the
entire half-open guard interval at every start, including possible
terminating tails. All products fit in signed 64-bit integers.
The script also checks $P_m\le2A$ and direct single-window divisions.

For the two controls delete digits 9 from the same decimal
expansion whenever retaining them would complete the forbidden
word, respectively 9 and 99. Split the remaining stream into
successive chunks of lengths $1,2,4,\ldots$. After each chunk
insert the next nonempty allowed word in length-then-lexicographic
order, flanked by zeros. These density-zero insertions guarantee
the entire allowed language, independently of any unproved property
of $\pi$. Every allowed word occurs recurrently by extension.
Thus the controls have positive word entropy in natural units $\log 9$ and
$\log((9+\sqrt{117})/2)$ respectively, by the elementary recurrence
$C_n=9C_{n-1}+9C_{n-2}$ for avoidance of 99.

Here $S$ is the sum of $P_m$ over the whole range $1\le m\le M$.
The selected sum $T$ uses only $\mathcal M$, with 8 multipliers at
$k=3$ and 89 otherwise. The last column is $8T-5K|\mathcal M|$.

| Input | k | A | S | T | Surplus |
|---|---:|---:|---:|---:|---:|
| $\pi$ | 3 | 947 | 6276 | 5024 | 192 |
| $\pi$ | 4 | 9953 | 632073 | 562836 | 52688 |
| $\pi$ | 5 | 99503 | 6322369 | 5627178 | 517424 |
| $\pi$ | 6 | 994952 | 63208050 | 56255696 | 5045568 |
| Avoid 9 | 3 | 932 | 5919 | 4815 | -1480 |
| Avoid 9 | 4 | 9892 | 616037 | 554452 | -14384 |
| Avoid 9 | 5 | 99010 | 6109170 | 5514417 | -384664 |
| Avoid 9 | 6 | 988521 | 60439015 | 54742184 | -7062528 |
| Avoid 99 | 3 | 944 | 6268 | 5029 | 232 |
| Avoid 99 | 4 | 9949 | 630844 | 562143 | 47144 |
| Avoid 99 | 5 | 99469 | 6304089 | 5616617 | 432936 |
| Avoid 99 | 6 | 994620 | 63001453 | 56139026 | 4112208 |

The tracked digits pass all four tests. The avoid-9 control fails
all four even though at $k=6$ its distinct long-word count $A$
exceeds $98\%$ of $K$. The avoid-99 control passes every tested
level despite provable eventual failure. This distinguishes a
finite calibration from an unbounded claim. The output also
records the selected minimum and maximum. At $k=6$ the minimum
for $\pi$ is 631283 and the minimum for the avoid-99 control is
620657.
