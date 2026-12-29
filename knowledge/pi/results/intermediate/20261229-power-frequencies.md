# Frequencies in the seven-digit alternatives

**Label** — proof sketch. Suppose only three adjacent decimal pairs
recur in $\pi$, the isolated digit has distinct positive differences
between its positions on a tail, and $\pi^2$ has only seven recurrent
digits. Use the [fixed phases](20261229-fixed-phases.md) and
[weighted slots](20261229-weighted-slots.md) results, including the
longer finite check. With $A$ the positions of the isolated digit
on the tail and $h$ its signed difference from the loop digit,
$$
 J(X)=|A\cap[1,X]|=O(X^\alpha),\quad \alpha=\log_2(1+1/(2m)),
 \qquad
 m=\begin{cases}1476042 & |h|=3,\\80031 & |h|=8.\end{cases}
$$
This note computes the resulting limiting frequencies.

In the nonzero phases of the fixed-phases table (loop digit 3 or 6), this forces
the following properties of the actual powers, without any extra
arithmetic hypothesis.

* For r=3, the cube agrees with **one fixed periodic word**,
  repeating 037 for loop 3 or 962 for loop 6, up to cyclic rotation,
  except at $O(X^{3\alpha})$ positions through X.
* For every $2\le r\le2046229$, every fixed finite decimal word has
  the frequency it has in the purely periodic expansion of
  $v^r/3^r$, where $v$ is as in the background formula below.
  In a length-X prefix the discrepancy in the count from X times
  this frequency is $O_r((k+1)X^{r\alpha})$ for words of length k.
  In particular **every 976298-digit word** has a positive frequency
  in $\pi^{2046229}$. That frequency is one of
  $\lfloor 3^{2046227}/10^{976298}\rfloor/3^{2046227}$ and
  $\lceil 3^{2046227}/10^{976298}\rceil/3^{2046227}$.

These are restrictions on the seven-digit alternatives. They do
not by themselves contradict the known rank theorems or exclude
any entry of the table.

## The periodic orbit in the nonzero phases

Write $\pi=v/(3\cdot10^L)+hT$, with $T=\sum_{a\in A}10^{-a}$,
$h=\pm3$, $3\nmid v$. In fact $v=3\lfloor10^L\pi\rfloor+\ell/3$
with loop digit $\ell=3$ or 6, for L chosen at the prefix cutoff.
Put $B=3^r$. Expanding
$$
                 B\cdot10^{rL}\pi^r=(v+3h\,10^L T)^r
$$
gives $v^r+\sum_{s\ge1}c_s10^{-s}$ with integer coefficients all
divisible by 9 apart from the constant. Up through Y, the sum of
their absolute values is $O_r((1+J(Y+L))^r)$, counting ordered
tuples with repetition. The implied constants may depend on the
fixed background.

At shift $i+rL$ keep terms with $s\le i$, reducing the scaled sum
modulo one. The resulting phase is $a_i/B$ with
$$
       1\le a_i<B,\qquad a_i\equiv v^r\pmod9 .
$$
It advances by multiplication by ten modulo B whenever $c_{i+1}=0$.
The sum over $0\le i\le X$ of the circle distances to the true
shifted values is $O_r(X^{r\alpha})$, by the geometric series on
each coefficient and summing the exponentially suppressed tail
$s>X$ using the same polynomial mass bound. Every phase has
distance at least $1/(10B)$ from the tenths grid. Thus digit errors
and phase interruptions together cost $O_r(X^{r\alpha})$ sites.

Powers of ten act transitively on the $3^{r-2}$ residues modulo B
congruent to $v^r$ modulo nine since $10^{3^j}-1$ has 3-adic order $2+j$
by cubing. These phases therefore give the stated periodic word and
the mesh $1/3^{r-2}$. Splitting into uninterrupted pieces loses
at most a period per piece in counting any word, plus at most k
starts per error or cut. This proves the claimed discrepancy.
The numerical endpoints use
$$
 \lfloor1/\alpha\rfloor=2046229,\ 110946
 \quad\text{respectively},\qquad
        10^{976298}<3^{2046227}<10^{976299}.
$$
Run `python workflows/experiments/pi_square_gaps.py` to check these
inequalities. The script uses the alternating bounds through degrees
two and three on $\log(1+1/(2m))$ and the series for
$\log 2=2\operatorname{arctanh}(1/3)$.

For the cube every nonconstant coefficient is divisible by 27,
so the phase never breaks. As $v^3\equiv1$ or $-1\bmod9$ according
to the loop, the cycle is the one stated. The phase shift is fixed
by v modulo 27.

For the terminating backgrounds the same expansion uses denominator
one. The fractional parts of the powers then concentrate at zero
on the circle, without a phase away from decimal boundaries.
For each fixed $r\le2046229$ at jump three or $r\le110946$ at jump eight,
all but $O_r((k+1)X^{r\alpha})$ length-k blocks are constant 0 or
constant 9. Indeed discard starts where any of the k shifted values
has circle distance at least $1/100$ from zero. On the remaining
starts, multiplication by ten cannot switch sides within that
neighborhood. For positive h the coefficients are nonnegative, so
only the zero block is needed, by the ordinary tail bound.
