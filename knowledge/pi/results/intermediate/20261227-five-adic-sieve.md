# A five-adic sieve on multiples of π

**Label** — `proof sketch` for the implications and upper bounds. The proposed estimate would give three
recurrent decimal digits and therefore at least four recurrent adjacent
pairs. The last section gives parameters for a stronger word test.
The actual arithmetic estimate here saves an exponential factor in the
count. It is far from strong enough for either conclusion.

## Test

Let $A_n\subset\mathbf Z/5^n\mathbf Z$ contain the residues of all
decimal words of length $n$ using at most two different digits. Leading
zeros count. Equivalently, take the union over $0\le a<b\le9$ of
$$
 a\frac{10^n-1}{9}+(b-a)\left\{\sum_{j=0}^{n-1}e_j10^j:
                   e_j\in\{0,1\}\right\}\pmod{5^n}.
$$
Let $K_n=\lfloor(9/4)^n\rfloor$ and count
$$
 H_n(x)=\#\{1\le k\le K_n:
      \lfloor5^nkx\rfloor\bmod5^n\in A_n\}.
$$
The test uses the first $n$ base-five digits of **every** rotation
$\{kx\}$ in the range. Membership never inspects the integer part of
$kx$. It also forgets the decimal quotient modulo the complementary
power of two. For π this is a one-sided arc test on the powers of
$e^{2\pi i\pi}$ against arcs of length $5^{-n}$.

**Label** — `conjecture`. For $x=\pi$,
$$
 \liminf_{n\to\infty} H_n(x)/n < \log_{10}(9/8). \tag{1}
$$
A stronger conjecture is eventual vanishing. Both are open here.
Indeed, for uniform $x$ on a unit interval, the measure of even one hit
at $n$ is at most
$$
 K_n|A_n|5^{-n}\le45(9/10)^n
$$
by the union bound. Summing tails proves eventual vanishing almost
everywhere, with no pointwise conclusion for π.

## A forced family of hits

Suppose the decimal expansion of some fixed positive integral multiple
$Mx$ uses only two digits after its first $r$ fractional positions.
Then every
$$
 k=M2^n10^j,\qquad
 r\le j\le n\log_{10}(9/8)-\log_{10} M
$$
contributes to $H_n$. Indeed
$\lfloor5^nkx\rfloor=\lfloor10^{n+j}Mx\rfloor$, whose $n$ least
significant decimal digits form a permitted word. Reduction modulo
$5^n$ kills every higher decimal digit. These are distinct hits, so
$H_n(x)\ge n\log_{10}(9/8)-O_{M,r}(1)$, contradicting (1).

Thus (1) would give at least three recurrent digits for **every** fixed
positive integer multiple of π. An irrational with at least three
recurrent digits has at least four recurrent adjacent pairs. Each
recurrent digit needs an outgoing recurrent pair and equality at three
would force a deterministic, eventually periodic tail.

The test fails on every two-letter decimal tail, including the
[independent 11/12 block control](20261227-shifted-blocks.md#a-three-pair-control-for-the-full-repeated-coefficient-estimate). That control already satisfies
the repeated-coefficient bounds used below. It also fails on
$$
 y=3+\tfrac13\sum_{j\ge0}10^{-2^j}.
$$
In dividing the sparse sum by three, the remainder advances modulo
three at each marker, and stays unchanged in zero gaps. Thus digits
0, 3 and 6 occur in arbitrarily long runs and digit 7 occurs at every
third marker. Yet $3y$ uses just 0 and 1 after the decimal point.
This illustrates strict extra content beyond three recurrent digits
and four recurrent pairs for $y$.

## An upper bound for π

Use the one-term real-phase estimate in
[Darling's Theorem B](https://hexagonmath.org/2612.03455v1) as in
[shifted-block separation](20261227-shifted-blocks.md#separation).
For any fixed finite prime set $S$, write $c_S(u)$ for the positive part
of $|u|$ remaining after removal of all prime factors in $S$. For every
$\eta>0$ the input gives
$$
 \|u\pi\|\,c_S(u) > |u|^{-\eta}
$$
for all sufficiently large $|u|$, absorbing fixed height factors by
decreasing the initial exponent.

Put $B=9/4$. For fixed small $\epsilon>0$ take
$t=\lceil(\log_5 B+\epsilon)n\rceil<n$. No two different $k,k'\le K_n$
have equal residues of $\lfloor5^nk\pi\rfloor$ modulo $5^t$, for large
$n$. Otherwise, subtract the floors and divide by $5^t$. One gets
$$
 \|5^{n-t}(k-k')\pi\|<5^{-t}.
$$
The argument has integral multiplier $u=5^{n-t}(k-k')$ with
$5^{n-t}\le|u|\le (5B)^n$ and $c_{\{5\}}(u)\le B^n$. The external
input gives a contradiction for $\eta\log(5B)<\epsilon\log5$.
Reducing $A_n$ modulo $5^t$ leaves just $A_t$. Therefore
$$
 H_n(\pi)\le 45\cdot 2^t,\qquad
 \limsup_n \frac{\log(1+H_n(\pi))}{\log K_n}
 \le \frac{\log 2}{\log 5}.
$$
The bound controls collisions between different multipliers. It
permits the entire forced family $2^n10^j$ to survive in distinct
residue classes. Excluding that possibility requires new arithmetic
information about which classes occur. The almost-everywhere estimate
and the external input do not give (1).

## Experiment

**Label** — `experiment`. Run
[pi_five_adic_sieve.py](../../../../workflows/experiments/pi_five_adic_sieve.py)
with Python 3.8 or later. It uses rational Machin enclosures
and checks rounding separately for every $k$. For each alphabet it
enumerates the least significant $t=\min(9,n)$ decimal positions.
After fixing these, divide the remaining congruence by $5^t$.
The factor $2^t$ is invertible, and if $b-a=5$ a further factor of
five must first divide the residual. The remaining lookup is a binary
set in the smaller modulus. A direct enumeration verifies every
residue for $n=4,5,6$, and checks every admissible residue and every
tested multiplier for $10\le n\le14$. The sparse control
$3+\sum_{j\ge0}10^{-2^j}$ gives a checked hit at $k=2^n$ at each level.

| $n$ | $H_n(\pi)$ in order |
|---|---|
| 4–9 | 19, 18, 15, 18, 19, 12 |
| 10–15 | 7, 10, 9, 6, 7, 2 |
| 16–22 | 8, 9, 4, 2, 0, 5, 3 |

The first zero in the sweep, at 20, does not persist. At 21 the first witness is
$k=15008076$, with residue $145968098519865$. This falsifies vanishing
from level 20 onward. No finite sweep can falsify the unspecified
eventual cutoff or establish (1).

## Parameters for a prescribed word

For each length $\ell\ge1$ let $\lambda_\ell$ be the unique
positive solution of
$$
             1=9\sum_{j=1}^{\ell}\lambda_\ell^{-j}.
$$
Then $9\le\lambda_\ell<10$. For a fixed forbidden word let $C_n$
count length-$n$ words avoiding it. Classifying by the location of
the first mismatch with the forbidden prefix gives
$C_n\le9\sum_{j=1}^{\ell}C_{n-j}$ for $n\ge\ell$.
Indeed the $j$th digit has nine choices and the remaining suffix must
avoid the word. Equality holds for the all-zero forbidden word,
since the mismatching digit breaks the run of zeros. By induction
$C_n=O_\ell(\lambda_\ell^n)$. This also bounds the union over all
$10^\ell$ choices.

Put $\sigma=\log_2(10/\lambda_\ell)>0$, $h=\lceil\sigma n/4\rceil$,
$D_n=10^n/2^h$ and $K'_n=\lfloor2^{\sigma n/2}\rfloor$.
Use residues modulo $D_n$ of all length-$n$ decimal words missing
at least one length-$\ell$ word. Their number is at most
$O_\ell(10^n 2^{-\sigma n})$. Let $H'_{n,\ell}(x)$
count $1\le k\le K'_n$ with $\lfloor D_n kx\rfloor$ in this residue set.
The measure of any hit is $O_\ell(2^{-\sigma n/4})$.

If some length-$\ell$ word is missing after $r$ positions of $Mx$,
then $k=M2^h10^j$ contributes for every $j\ge r$ with $k\le K'_n$.
Thus the corresponding conjecture
$$
 \liminf_{n\to\infty}H'_{n,\ell}(\pi)/n
 < (\sigma/4)\log_{10}2
$$
would give every length-$\ell$ word recurrently in every positive
integer multiple. This is a more demanding extension. The modulus now
retains a large power of ten and the proposal is closer to a direct
digit test. The same collision argument with $S=\{2,5\}$ applies
modulo $10^t$ for
$t=\lceil((\sigma/2)\log_{10}2+\epsilon)n\rceil<n-h$.
Indeed $D_n/10^t$ is supported on $S$, and the surviving suffixes
still omit a word. This only gives
$$
 \limsup_n\frac{\log(1+H'_{n,\ell}(\pi))}{\log K'_n}
 \le 1-\sigma\log_{10}2=\log_{10}\lambda_\ell.
$$
Neither estimate supplies the conjectured linear threshold.
