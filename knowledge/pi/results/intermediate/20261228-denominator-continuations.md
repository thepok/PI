# Testing every continuation on the Salikhov denominator grid

**Label** — `proof sketch` for the counting and implication,
`conjecture` for the test on the actual coefficient sequence.
Use $D_n,F_n,u_n$ from the [denominator sieve](20261228-denominator-sieve.md#the-coefficient-and-the-lists).
Only the input from [its approximation argument](20261228-denominator-sieve.md#why-these-are-denominators-for-actual-pi)
is needed here. Logs with no subscript in the estimates below are
natural. Take
$$
 U=2^{\lceil\log_2 u_n\rceil},\quad F=F_n=D_n/4^n,\quad
 L=\lfloor5.86n\rfloor,\quad K=\lfloor\log_{10}(FU)\rfloor-h,
                    \qquad R=L-K .
$$
We compare the actual $u_n$ with integers $U/2<v\le U$. Use either
$h=\lceil\log_{10}n\rceil$ or $h=\lfloor n/50\rfloor$.
Here $\log_{10}U/n\to3.30667\ldots$ and
$\log_{10}F/n\to1.13511\ldots$, so the unknown suffix has
$R=(1.41821\ldots)n+h+o(n)$ digits.

## Test and missing input

Supply the integer part and just the first $K$ fractional digits
of $\pi$. For a given $v$ allow **every** $R$-digit continuation
for which the closed decimal cell of the resulting $L$-digit
prefix is within $10^{-L}$ of
$$
              r/(Fv),\qquad r\in\mathbb Z,\qquad
                   v/\gcd(v,r)\ge 10^n .                       \tag{1}
$$
This criterion uses no numerator of a Salikhov approximant.
Indeed there are $\asymp10^h$ possible integers $r$ before the
gcd restriction, by the width $10^{-K}$ of the prefix interval.
Each gives at most four cells, all found by integer division.
With logarithmic $h$ the number of grid points to inspect is
linear in $n$. The count of candidates includes the freedom
to change numerators, while the actual numerator is fixed.

The true continuation is allowed at $v=u_n$ for every sufficiently
large $n$. This uses the external asymptotics, the two-adic
divisibility and the irrationality exponent input from the linked
proof. In particular (1) is weaker than its lower bound for the
reduced denominator. No quantitative onset is known here.

**Conjecture (simultaneous continuation test).** With logarithmic
$h$ and $k=\max(1,\lfloor(\log_{10} n)/2\rfloor)$, at arbitrarily
large $n$ **all** continuations allowed at $v=u_n$ contain all
$10^k$ words of length $k$, including leading zeros.
This would imply V1 since $k\to\infty$ and in particular the
true continuation must pass. A separate test with linear $h$ asks
only for all ten digits and would give recurrence of each digit.

For any fixed prefix the exceptional fraction of $v$ failing the
first test is $\exp(-\Omega(\sqrt n))$ or smaller. For the second
test it is at most $10^{-0.04n}$ for all sufficiently large $n$.
**The exceptional set depends on the prefix.** In particular,
counting it does not bound how often the specific $u_n$ belongs
to it. The denominators and the supplied prefixes both come from
the same number. No independence assumption is justified.

## A bound for any family of bad suffixes

Fix an arbitrary prefix of length $K$ after the integer part 3.
Call a fraction $\eta$ of the $10^R$ possible suffixes bad, by
any rule fixed before choosing $v$. The proportion of $v$ admitting
at least one such suffix is
$$
                       O(10^{-n}+10^h\eta).                    \tag{2}
$$

To see this, reduce $r/v$ to $a/s$. A reduced fraction with
denominator $s$ accounts for at most $U/s$ choices of $v$.
In any interval of length $w$ the distinct reduced fractions of
denominators $S\le s\le T$ have
$$
                         \sum 1/s\le 1/S+Tw .
$$
In increasing order charge each term except the last to its
following gap, which is at least $1/(sT)$.

For $10^n\le s\le D_n$ apply this to the entire prefix, enlarged
on both sides by $10^{-L}$ and scaled by $F$. For larger $s$ use
each enlarged bad cell separately. Dividing by $U/2$ bounds the
exceptional fraction by
$$
 O\left(10^{-n}+D_n F 10^{-K}
       +\eta 10^R(1/D_n+UF10^{-L})\right).
$$
Here $\log_{10}D_n/n\to4\log_{10}e=1.73717\ldots$, so
$D_n F10^{-K}=o(10^{-n})$ and $10^R/D_n=o(1)$ in both cases.
Finally $UF10^{-K}<10^{h+1}$. This proves (2).

## Simultaneous lower counts

For any positive $k$ write $m=10^k$. For uniform random suffixes
and $R\ge6m$, all but a fraction at most
$$
                       m\exp(-R/(96m))
$$
contain **each** length-$k$ word at least $R/(24m)$ times,
counting overlaps. Indeed, fix a word and divide the suffix into
$\lfloor R/(2m)\rfloor\ge R/(3m)$ independent pieces of length
$2m$, ignoring the remainder. For the number $Z$ of occurrences
inside one piece, $\mu=\mathbb E Z=(2m-k+1)/m\ge1$. Two starts
at distance $1\le j<k$ have joint probability at most
$10^{-j}/m$ by revealing the extra digits. Disjoint starts give
the product. Thus
$$
 \mathbb E Z^2\le\mu^2+\mu(1+2/9)\le4\mu^2 .
$$
Cauchy–Schwarz gives hit probability at least $1/4$. The elementary
Chernoff bound for fewer than half the mean number of successful
pieces gives the displayed exponential after summing over words.

With logarithmic $h$, (2) now gives the claimed exceptional fraction
for $k$ in the conjecture. More generally, for every fixed $A>0$
and sufficiently small $c_A>0$, all but $O_A(n^{-A})$ of the $v$
as a proportion give this simultaneous lower count in **every**
allowed continuation for the largest $k$ with
$10^k\le c_A n/\log n$. Summing over extensions gives the same
lower bound $R/(24\cdot10^j)$ for shorter lengths $j$.
For the linear choice of $h$ and the single-digit test take
$\eta\le10(9/10)^R$ directly in (2). The bound follows since
$1/50+1.438\log_{10}(9/10)<-0.04$.

## An explicit exceptional sequence

A thin set can contain a distinguished denominator at every
tested scale. To illustrate this take
$$
                    x=3+\sum_{j\ge0}10^{-2\cdot4^j}
$$
and let $n$ run through powers of four. Keep the same sizes $U,D_n$
as before and use the actual prefix of $x$ instead. For either
choice of $h$, eventually $2n<K<L<8n-1$. The truncation
$y=A/10^{2n}$ at $2n$ digits has the same $L$-digit cell as $x$
and a suffix of all zeros. The numerator $A$ is coprime to ten.
Write $F y$ in lowest terms with denominator $s$. Then
$$
             s=\frac{4^n10^{2n}}{\gcd(D_n,4^n10^{2n})},
             \qquad 10^n\le s\le U/2
$$
for large $n$, since the gcd is polynomially bounded by the powers
of two and five in the lcm. Take $v=s\lfloor U/s\rfloor$.
It lies in the prescribed range and admits the all-zero continuation.
This control changes the prefix **and** the distinguished integer.
It demonstrates the limitation of the size bound without asserting
that a digit avoider has the Salikhov sequence of $\pi$.

## Exact finite checks

**Label** — `experiment`. Run
`python workflows/experiments/pi_denominator_continuations.py`.
The candidate test is given only the old prefix, obtained by Machin
bounds, and the denominator data. The code conservatively retains
even points that would fail the gcd cutoff. A separate computation
with tighter bounds checks whether some actual grid point has error
at most $10^{-L}$ from $\pi$ and passes the cutoff. The small-grid
enumeration is compared with brute force. The exceptional sequence
is also checked at $n=64$.

For $v=u_n$ the table gives the least count of any digit across
all the candidate suffixes. A cell is counted once per grid point.
The independent check in the last column is common to both modes.

| $n$ | Logarithmic $h$ cells | Minimum | Linear $h$ cells | Minimum | Grid accuracy and cutoff |
|---:|---:|---:|---:|---:|---|
| 50 | 1674 | 0 | 168 | 0 | fails accuracy |
| 75 | 990 | 1 | 99 | 2 | passes |
| 100 | 384 | 2 | 384 | 2 | passes |
| 125 | 5418 | 5 | 543 | 8 | passes |
| 150 | 8280 | 7 | 8280 | 7 | passes |
| 175 | 6006 | 9 | 6006 | 9 | passes |
| 200 | 2979 | 9 | 29787 | 8 | passes |

For instance the linear test at $n=200$ uses $K=887,L=1172$
and 9929 grid points. These lengths test only $k=1$ in the
conjecture. This is calibration, with no evidence of an asymptotic
rate from the finite checks alone.
