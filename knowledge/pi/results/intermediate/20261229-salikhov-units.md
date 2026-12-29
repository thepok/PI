# Uniform odd parts and the end of the actual binary period

**Label** — `proof sketch`. Use the [binary precision note](20261228-salikhov-binary.md)
and write $y_n=-c_n/q_n=-a_n/b_n$ for the modified Salikhov approximant.
For a nonzero rational $x$ let $u(x)=2^{-v_2(x)}x$, viewed modulo any
power of two by inverting its odd denominator. Both original rational
coefficients matter here.

Take $n$ uniform on $[N,2N)$, $m=\lfloor(\log_2 N)/4\rfloor$,
$r=\lfloor 10^{-8}\log_2 N\rfloor$. The joint law of
$$
 U=(u(c_n),u(q_n))\bmod 2^r,\qquad
 D=(n\bmod 2^m,s(n),s(3n),v_2(c_n)-2n,v_2(q_n))
$$
is at total variation distance $o(1)$ from the product of the actual
law of $D$ and two independent uniform odd residues modulo $2^r$.
Here $s$ denotes binary digit sum. The linear coefficient in $r$ is
deliberately small. In fact for $e(t)=\exp(2\pi i t)$,
$$
 \sup_{\xi\in\mathbb R,\ |f|\le1}
 \left|\mathbb E\ e(\xi n)
   \left(f(D,U)-\underset{u}{\operatorname{avg}}\ f(D,u)\right)\right|
 =o(1),                                                        \tag{1}
$$
where the average is over pairs of odd units and $f$ may change with
$N$. In particular the statement holds with either prescribed sign of
the real approximation error. A uniform odd pair can equivalently be
parametrized by $u(y_n)=-u(c_n)/u(q_n)$ and $u(q_n)$.

Here is a real digit consequence. With probability tending to one
$V=v_2(y_n)=2n-(1+o(1))\log_2 n$ and the reduced denominator is odd.
Read the fractional binary expansion of $y_n$ to the end of its first
period. It ends in $0^{V-2}11$. The immediately preceding $r$ bits
end in a one and their other $r-1$ bits are asymptotically uniform
in total variation, even jointly with $D$ and the error sign as above.
These are words in the rational strings. Their location need not
belong to the prefix approximating $\pi$.

## Reduction to two factorials

Write $W(t)=u(t!)$, $O(t)=\prod_{1\le i\le t,\ i\ \mathrm{odd}}i$.
The identity $W(t)=O(t)W(\lfloor t/2\rfloor)$ will be used throughout.
We first show that, outside a set of probability $o(1)$,
$$
 u(c_n)\equiv G_1(n)W(n),\qquad
 u(q_n)\equiv G_2(n)W(3n)^{-1}\pmod {2^r},                     \tag{2}
$$
where the odd multipliers $G_i$ can be chosen as functions only of
$n\bmod 2^m$. On the same set the centered valuation $v_2(c_n)-2n$
and $v_2(q_n)$ are functions of $n\bmod 2^m$, $s(n),s(3n)$.

To check the first identity use the [analytic normalization of the
companion](20261228-salikhov-binary.md#the-companion-has-just-two-exceptional-two-adic-centers).
Its factorial factor has odd part
$$
  u\left(\frac{(2n)!^2}{(4n+1)!}\right)
       =W(n)\frac{O(2n)}{(4n+1)O(4n)} .
$$
Each $O$ is periodic modulo $2^r$ with period $2^r$ for $r\ge3$,
since the product of all odd units is one by inverse pairing
(the four self-inverse units multiply to one).
The other factors, apart from powers of two, are
$H(n)\gamma_n(-1-2i)^{4n}$, with
$\gamma_n=5(-1)^n 2^{6n}/(7-i)^{3n+1}$.
On each disc modulo 64 the analytic $H$ has bounded coefficients,
so two integers equal modulo $2^m$ have values differing by
$O(2^{-m})$ in two-adic norm. Its valuation is tight by the
cited note. For a change of $2d$ in $n$ the ratio of the remaining
factors after removing $2^{9d}$ is
$(2^3(-1-2i)^8/(7-i)^6)^d$. The base is a unit of
$\mathbb Q_2(i)$, hence congruent to one modulo $1+i$.
Repeated squaring shows the ratio is one modulo $2^{m-O(1)}$
when $2^{m-1}\mid d$. This proves the claimed locality of the
unit and centered valuation by the formula for $J_n$ there.

For the second identity let $n=2t+e_0$, $a=t+e_0$,
$d=3t+e_0=\lfloor 3n/2\rfloor$. By [the multiplier
normalization](20261228-salikhov-binary.md#a-measurable-normalization-of-the-multiplier)
$q_n=25^d\binom{2n}a F(n)$ and
$$
 u\binom{2n}a=\frac{O(2n)O(n)O(3n)}{u(t+1)^{e_0}W(3n)}.
$$
Here $25^d$ and the factors other than $W(3n)$ are determined
modulo $2^r$ by the low $m$ bits except when $v_2(t+1)>m/2$,
a negligible event. To see the same for $u(F)$ take
$K=\lfloor m/64\rfloor$ in formula (3) of that note. Apart from
probability $o(1)$ the tail beyond $K$ has valuation at least
$K/2$, the maximum of $v_2(a+i)$ for $1\le i\le K$ is below $K$,
and $|v_2(F)|<K/4$ by tightness. For $k\le K$, the product
$\prod_{i=1}^k(a+i)$ has valuation at most $k+K$ by counting
multiples of powers of two. In the other denominator of each
summand a binomial costs at most $2K+1$ and the remaining factors
are odd. Thus each truncated term is a quotient of integral
polynomials in $t$ with denominator valuation at most $4K+1$.
Changing $n$ within its class modulo $2^m$ preserves the truncated
values modulo $2^{m-1-2(4K+1)}$ on the good set. This suffices
for both the unit and valuation, including the correction in
formula (2) of the cited note.

## Cancellation for the two odd factorials

The low $3m$ bits of a uniform $n$ may be treated as independent fair
bits conditional on the high part, by discarding at most two partial
blocks of length $2^{3m}$. Freeze the first $m$ low bits and all
bits at positions $\ge3m$, numbering from zero. For any nontrivial
character $\chi$ of the pair of odd-unit groups modulo $2^r$, write
$s_0$ for its least conductor exponent. We bound
$$
 \mathbb E\, e(\xi n)\, f_0(s(n),s(3n))\,\chi(W(n),W(3n))       \tag{3}
$$
uniformly in the frozen bits and $|f_0|\le1$. First suppose
$s_0\ge16$, and abbreviate it to $s$. In this argument $s(n)$ still
means digit sum. Modulo $2^s$ each factorial is the product over
$j\ge0$ of $O(\lfloor n/2^j\rfloor)$ or its $3n$ version, so its
individual factors depend on windows of exactly $s$ bits.

Choose one of two types of low switch. If the second character
component has conductor exponent $s$, use $1\leftrightarrow2$ with
$k=2$. Otherwise use $13\leftrightarrow19$ with $k=4$.
In the first case the highest changed bit in these two numbers
is at position 1 and the highest changed bit after tripling is at
position 2. In the second case both highest changes are at position
4, since the triples are 39 and 57. Both switches preserve both
binary digit sums. For either type use $1\leftrightarrow2$ as the
high switch, whose lowest changed bit is at position zero before
and after tripling.

Split the $2m$ free bits into disjoint slabs of length $4s$, ignoring
any remainder. Measured from the start of each slab use anchors
$a=2+12j$, $0\le j<\lfloor s/16\rfloor$, with partner
$b=a+k+s-1$. Use positions $[a-2,a+5]$ for the low switch and
$[b-2,b+2]$ for the high switch. A slot is active if these two
strings equal the respective allowed numbers shifted to $a$ and $b$
with all padding bits zero. All slots are disjoint, and the total
number is at least $m/128$ for large $N$. Activity is independent
with probability $2^{-11}$. The two zeros below each anchor absorb
incoming carries in multiplication by three. More explicitly the
lower unused bits below position $a-2$ contribute less than
$3\cdot2^{a-2}<2^a$ after tripling, and the tripled choices still
fit inside their slots. The same holds at $b$. Thus the differences
described above persist in the full integers, and both digit sums
are fixed as the switches vary.

Condition on activity, inactive strings and all other bits. For
$h$ active slots the low and high choices range independently and
uniformly over $2^h$ possibilities each. The matrix of
$\chi(W(n),W(3n))$ indexed by these two lists has orthogonal
columns. Indeed compare two distinct high configurations, taking
the **first** high switch where they differ. Flip its partner low
switch. All later high differences have distance at least $s$ from
the highest changed low bit and cannot share a factor with it.
For the paired interaction the distance is $s-1$ in the second
factorial and, for the second type, also in the first. In the first
type the first factorial has no interaction.

In each interacting factorial there is exactly one common window.
The low change toggles its bottom bit and the high change toggles
its top bit. The multiplicative cross ratio contributed by $O$ is
$1+2^{s-1}$ modulo $2^s$, since $O(2v+1)/O(2v)=2v+1$.
A primitive component at this conductor sends this order-two
element to $-1$, while an imprimitive one sends it to one.
Thus in both types the flip negates the ratio of the columns.
This proves orthogonality. The additive character in (3) factors
into row and column phases and $f_0$ is constant. Cauchy–Schwarz
now bounds the conditional average by $2^{-h/2}$. Removing the
conditioning gives the uniform bound
$$
                (1-2^{-11}(1-2^{-1/2}))^{m/128}.                \tag{4}
$$

For the finitely many smaller conductors use isolated blocks of
fixed width. Work modulo $2^{15}$ and write
$L(t)=W(t)\prod_{j=1}^{14} O(2^j t)$. An isolated $t$ placed at
least 15 bits from the bottom contributes $L(t),L(3t)$ if all
other nonzero bits, also after tripling, are at distance at least
15. This follows by the same window product, and $L(2t)=L(t)$.
For the following choices $u,v$ the two digit sums agree before
and after tripling. The ratios $L(u)/L(v),L(3u)/L(3v)$ modulo 8 are
$$
\begin{array}{c|c}
 (u,v)&\text{ratios}\\ \hline
 (5,9)&(5,3)\\
 (5,17)&(5,7)\\
 (13,19)&(5,1)\\
 (15,51)&(7,1)
\end{array}
$$
by direct multiplication modulo 8. These generate all pairs modulo
8, hence the whole group modulo $2^{15}$. Indeed any proper subgroup
of the finite abelian two-group is killed by some nontrivial sign
character, and such a character factors modulo 8 since every unit
equal to one modulo 8 is a square (lift an odd square one bit at
a time). Choose a row where $\chi$ of the ratio is $w\ne1$.
Take disjoint 40-bit blocks, allowing the four choices
$u,v,2u,2v$ at offset 16 with all other bits zero. Condition as
before on which blocks have such a form. Each active block has
an average of modulus uniformly below one, since equality would
require both $wz=1$ and $wz^2=1$ for some unit complex number $z$
from the additive twist. Compactness gives a strict uniform bound.
The guards give independence of these factors and activity has
fixed positive probability. Hence (3) tends to zero exponentially
in $m$ for each of the finitely many small characters.

## Consequences

Use (2) to replace the units and centered valuations outside the
single negligible exceptional set, extending their low-bit functions
arbitrarily on unused classes. This costs $o(1)$ once, before taking
characters. Conditional on the frozen bits, expand $f$ in the unit
variables. Its coefficients are bounded by one and depend only
on the two digit sums and frozen bits. The trivial character is
removed in (1). Bound the other terms by (3), noting that inversion
of the second unit merely conjugates its character. The number of
large characters is at most $2^{2r}$ and this times (4) tends to
zero. This gives (1). By the [signed approximation asymptotic](20260906-salikhov-mod5-support.md#signed-asymptotic-for-the-actual-integral),
either sign restricts an irrational rotation to a half-circle up to
a set of density zero. Approximate that indicator in mean by a
fixed trigonometric polynomial and apply (1).

Finally let $T$ be the binary period of $y_n$ on the density-one
set where $n<V<2.1n$. The period satisfies
$$
      T\ge (5.87/\log_{10}2-o(1))n > V+r .
$$
Indeed $(2^T-1)y_n$ is integral. For $T=O(n)$ the
[tail estimate (3)](20261228-cauchy-rank.md#arithmetic-estimate-at-the-actual-tails)
in base two gives $\|(2^T-1)\pi\|\ge 2^{-o(n)}$ by subtracting
the two tails with an integer correction. Apply
$|\pi-y_n|<10^{-5.87n}$ from the
[approximation bound](20261228-grid-neighbors.md).
Since $\lfloor y_n\rfloor=3$,
$$
 \lfloor 2^T y_n\rfloor=(2^T-1)y_n+3
      \equiv 3-2^V u(y_n)\pmod {2^{V+r}} .
$$
This proves the binary assertion, with the preceding $r$-bit word
given as an integer by $-u(y_n)\bmod 2^r$.

## A decimal period carries a long original prefix and fresh binary bits

Take **any** integer $e$ with
$3\lceil\log_5(2N)\rceil\le e\le0.8N$. Outside a single exceptional
set of $o(N)$ indices, for every such $e$ the decimal expansion
after $e$ places is purely periodic. Put $T$ equal to its period.
The last $M=V+e+r$ decimal digits of this first period, read as
one integer $B$, satisfy
$$
      B\bmod 2^M
         =\lfloor 10^e\pi\rfloor + 2^{V+e} Z_e,
       \qquad Z_e=(-5^e u(y_n))\bmod 2^r .                       \tag{5}
$$
In particular for any one prescribed $e=e(N)$, even one selected as a
function of $D$ in the stated range, the upper $r$ bits
here are asymptotically uniform among odd words, with the same
independence from $D$ and the real sign. The lower $V+e$ bits
encode the actual integer prefix, whose decimal digits are not
assumed uniform. The words $Z_e$ at different shifts are related
by multiplication by five and are not claimed independent.

For the preperiod, write $l=\lceil\log_5(2N)\rceil$.
The [five-adic determinant proof](20261228-salikhov-density.md#from-a-determinant-to-almost-every-index)
also gives $v_5(b_n)\le(1+o(1))l$ in probability. Indeed
$v_5(a_n)\ge-l-O(1)$ by the [integrality of $R_n$](20261228-salikhov-gcd.md)
and $v_5(D_n)=\lfloor\log_5(4n)\rfloor$ in that notation. If $v_5(b_n)>(1+\epsilon)l$
on all three rows of a fixed admissible triple in that proof, each
determinant product using the shifted third column has valuation
at least
$$
       -l-O(1)+(1+\epsilon)l-l/2-O(l^{2/3})
$$
outside its density-zero exceptions. This contradicts the determinant
valuation $-l/2+O(l^{2/3})$. The identical finite-block selection
of triples shows that the upper exception has density zero.
Thus the reduced denominator has five-valuation at most
$(2+o(1))l$ and is odd on a density-one set. Shifting by $e$
removes its five-part.

For any $T=O(n)$, the [tail estimate (3)](20261228-cauchy-rank.md#arithmetic-estimate-at-the-actual-tails)
in base ten gives $\|(10^{T+e}-10^e)\pi\|\ge10^{-o(n)}$
by using the difference of the two tails with the nearest integer
correction. Thus $T\ge 5.87n-e-o(n)$ by the approximation bound
and integrality of $(10^T-1)10^e y_n$. Likewise $\|10^e\pi\|\ge10^{-o(n)}$ gives
$\lfloor10^e y_n\rfloor=\lfloor10^e\pi\rfloor$ simultaneously
for all these shifts. Thus $T>3n>M$ on the density-one set in use.
Reduce the identity
$$
 \lfloor10^{e+T} y_n\rfloor
       =\lfloor10^e y_n\rfloor + (10^T-1)10^e y_n
$$
modulo $2^M$. Since $\lfloor10^e\pi\rfloor<2^{V+e}$ by
$0.8\log_2 5<2$ and $V=2n+o(n)$, this gives exactly (5).
It supplies a modular law on a specified decimal suffix, leaving
the individual digits of the original prefix open.
