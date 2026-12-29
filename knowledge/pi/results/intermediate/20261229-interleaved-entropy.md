# Entropy of two interleaved Salikhov streams

**Label** — `proof sketch`. Use the actual rational approximants
$y_n=-a_n/b_n$, cutoffs $m_n=\lfloor\omega n\rfloor$,
$\omega=5.87027448\ldots$, root ratio $\lambda$ and degree-six
polynomial $P=\sum_{i=0}^6 f_i X^i$, $F=P(1)>0$ from
[grid words](20261228-grid-words.md#why-the-threshold-is-exactly-seven).
Split the rational readings into disjoint parity classes
$$
 u_n=F^{-1}\sum_{i\ {\rm even}} f_i y_{n+i},\qquad
 v_n=F^{-1}\sum_{i\ {\rm odd}} f_i y_{n+i}.
$$
Choose $N\le n<2N$ and $0\le j<J$ uniformly, where
$J=\max(4,\lfloor(\log_{10}N)/20\rfloor)$ and
$k=\max(3,\lfloor\sqrt{\ln J}\rfloor)$. For $0\le t<k$ set
$p_t=m_{n+2t}+j$ and read two bits
$$
 A_t=\lfloor 2\cdot10^{p_t}u_{n+2t}+t/k\rfloor\bmod 2,\qquad
 B_t=\lfloor 2\cdot10^{p_t}v_{n+2t}\rfloor\bmod 2.
$$
Each side uses only its own approximants throughout the word. Let
$H_N$ be the Shannon entropy in **bits** of the paired word $(A,B)$.
Write $H_{N,\ell}$ for the entropy of the length-$\ell$ word on $\pi$
at a uniformly chosen zero-based position in $[m_N,m_{2N})$.
This is the empirical frequency entropy. The word entropy $h_\pi$
used in [cutoff words](20261229-cutoff-words.md) counts distinct
words without regard to their frequencies.

Each side individually approaches the uniform law on all $2^k$ words
in total variation. More strongly, with $c_0=1+1/(2\ln 2)=1.72134752\ldots$,
for every fixed $\ell\ge1$ we have
$$
 c_0-10^{-9}-o(1)\le H_N/k
 \le c_0+2\omega H_{N,\ell}/\ell+o(1).                  \tag{1}
$$
This gives an unconditional lower bound on the actual paired readings.
The extra entropy beyond $c_0$ measures an obstruction to low
**frequency** entropy, even for words having high support complexity.

## Uniformity despite the degree-six relation

Put $p=p_0$, $\Delta_t=p_t-p$, $U_t=\{10^{p_t}u_{n+2t}\}$ and
$V_t=\{10^{p_t}v_{n+2t}\}$. The pattern $\Delta$ has at most $k$
values, each an interval condition on $\{n\omega\}$.
By [grid words, (8)](20261228-grid-words.md#six-arbitrary-shifts-and-the-seventh),
$$
             U_t+V_t=10^{p_t}\pi+O(10^J/N)\pmod1.       \tag{2}
$$

For $D=10^{11}$ and arbitrary deterministic shifts $a_t$, the joint
law of $(p,\Delta,(\lfloor D\{U_t+a_t\}\rfloor)_t)$ differs in
total variation by $J^{-1/2+o(1)}$ or less from the same first two
coordinates followed by $k$ independent uniform symbols. The same
holds for $V$. In particular this gives the separate bit assertions.

To prove this fix a pattern and character vector $h$ with
$0<\|h\|_\infty\le J^2$. The polynomial in the signed oscillation
[of (9)](20261228-grid-words.md#from-the-oscillation-to-the-joint-laws) is
$$
 R_h(X)=F^{-1}\Big(\sum_{i\ {\rm even}} f_i X^i\Big)
               \sum_{t<k} h_t10^{\Delta_t}X^{2t}.
$$
The first factor does not vanish at $\lambda$, by minimality and
its missing odd terms. The odd version works as well. If the second
factor vanishes, let $r$ be the first nonzero index. In the 5-adics
$\lambda$ is a unit since the leading and constant coefficients of
$P$ are units. In the 2-adics choose a conjugate of nonnegative
valuation, possible by reciprocity. Divide the relation by
$10^{\Delta_r}\lambda^{2r}$ at each place, using the chosen conjugate.
As $\Delta_{r+1}-\Delta_r\ge11$, this gives $D\mid h_r$.
Thus **every** nontrivial resonant character has zero Fourier
coefficient for every product of the specified cells.

For the other characters $J^{-10-o(1)}\ll |R_h(\lambda)|\ll J^{2+o(1)}$.
Indeed a denominator $\exp(O(k))$ suffices for algebraic integrality,
and each of the other five conjugates is $O(J^2\exp(O(k)))$.
Hence the column square estimate
[of grid words](20261228-grid-words.md#all-words-at-the-same-absolute-place)
gives
$$
 \sum_p\left|\sum_{n\in E_p:\ \Delta\text{ fixed}}
                          e(h\cdot U)\right|^2\ll NJ,
 \quad E_p=\{n:0\le p-m_n<J\},
$$
using interior columns $m_N+J\le p<m_{2N}$. Indeed the added pattern
indicator after reindexing intersects the previous interval with
a translated interval, hence costs a bounded number of cuts.
The signed expansion costs $O(kJ^2 10^J/N)$ per sample since
$10^{\Delta_t}|\lambda|^{2t}\le10$. The off-diagonal sum after
reindexing is bounded by a constant times
$\sum_{j<J} j\min(1,(|R_h(\lambda)|10^j)^{-1/4})=O((\log J)^2)$.
The upper frequency cutoff of the oscillation estimate still holds.
By Cauchy the sum of absolute column errors divided by $NJ$ is
$O(J^{-1/2})$. End columns cost $O(J/N)$ of the total mass.

For clarity, convolve each circle cell with uniform noise on
$[-1/J,1/J]$. Nonzero Fourier coefficients are bounded by
$O(\min(1/|h|,J/h^2))$ and retain the same zeros. Products cost
$(C\log J)^k$ in absolute coefficient sum, with tail beyond $J^2$
at most $k(C\log J)^k/J$. The preceding estimates sum over all
$kD^k$ choices of patterns and words since their product with
$(C\log J)^k$ is $J^{o(1)}$. Removing the noise costs only samples
within $1/J$ of some cell boundary. For each scalar coordinate a
strip is majorized by its doubled strip convolved with the same noise,
and there are no scalar resonances. The same bound summed over the
$kD$ strips suffices. This proves the total variation assertion.
In particular for a scalar $U_t$ the mean discrepancy for a bounded
number of intervals, even with endpoints and bounded weights depending
on $p,\Delta$, is $o(1)$ uniformly in $t$. Indeed the same scalar
smoothing proof applies to arbitrary interval lengths since there
are no scalar resonances and the column errors are summed absolutely.

## Cost of the hidden decimal word

Use $x_t=\{10^{p_t}\pi\}$, $q_t=2\|x_t+t/(2k)\|$, and
$C_t=\mathbf1_{A_t=B_t}$. For a uniform $U_t$ with
$V_t=x_t-U_t$ modulo one, $A_t$ is fair and independent of $C_t$,
and $\Pr(C_t=1)=q_t$ by intersection of two half-circles.

For the lower bound couple the actual $D$-ary cells shifted by
$a_t=t/(2k)$ to the independent cells conditional on $p,\Delta$,
with failure probability $o(1)$ on average. Fill the ideal cells
uniformly and independently, undo their shifts, and use $x_t-U_t$
for their ideal partners. Conditional on $p,\Delta$ the ideal
paired entropy is $k+\sum_t h_2(q_t)$, with $h_2$ binary entropy.
Outside coupling failure the two $A$ bits agree since the cells
align with their half-circles. Replacing the actual $V_t$ by
$x_t-U_t$ changes $B_t$ with probability $o(1)$, by (2) and the
scalar estimate at the two moving endpoints. Then the actual and
ideal partner bits can differ only if the common cell contains
one of those two endpoints in its interior, apart from exact
endpoint hits of probability $o(1)$. This costs at most $2/D$ under
the ideal law. Encoding the two error bits separately costs at most
$h_2(2/D)+o(1)$ per site by subadditivity, with $h_2(2/D)<10^{-9}$.

The mean of $h_2(q_t)$ over samples and sites tends to $1/(2\ln 2)$.
Indeed translating $n$ by $2t$ costs $O(k/N)$, so take $x_0$ throughout
for these separate means. As $t/k$ traverses a grid of mesh $1/k$,
$h_2(2\|x_0+t/(2k)\|)$ averages to
$\int_0^1 h_2(q)\,dq+o(1)$ uniformly, by symmetry and continuity.

For the upper bound supply the pattern $\Delta$ and the word $W$
of length $L=\lceil2\omega k\rceil+\lceil\sqrt k\rceil$ on $\pi$
starting at $p$. These locate every $x_t$ up to $o(1)$ uniformly.
Encode $A$ in $k$ bits and then $C$ given $W,\Delta$. For fixed
$0<\eta<1/2$ predict each equality by the resulting approximation
to $q_t$ clipped to $[\eta,1-\eta]$. Its expected binary log loss
bounds the corresponding conditional entropy above. In computing
this loss one may replace the approximation by the clipped true
$q_t$ at cost $o_\eta(1)$. One may then replace the true equality
indicator by its uniform-circle mean $q_t$, again in the expectation
at cost $o_\eta(1)$ by the scalar interval estimate with moving
endpoints and (2). The resulting cross entropy is at most
$h_2(q_t)-\log_2(1-\eta)$ since each predicted probability is at
least $1-\eta$ times its true value. Letting $\eta$ decrease to zero
gives $H_N\le c_0 k+H(W)+\log_2 k+o(k)$.

The law of $p$ differs from uniform on $[m_N,m_{2N})$ by
$O(1/J+J/N)$ in total variation, by counting rows covering each column.
Split $W$ into fixed $\ell$-blocks and a remainder. Each block's
entropy is $H_{N,\ell}+o(1)$ uniformly, since translating that interval
by $O(k)$ costs $O(k/N)$ more. Subadditivity proves (1).

## A collision test

**Label** — `conjecture`. Let $T_N$ be the sum of squared counts of
the paired words, including self-pairs. For every integer $N\ge64$,
$$
               T_N^8\, 2^{15k} < (NJ)^{16}.                    \tag{3}
$$
This says the collision entropy per site exceeds $15/8$ bits.
Shannon entropy dominates it by Jensen. By (1), an eventual bound
(3) forces for each fixed $\ell$
$$
 \liminf_N H_{N,\ell}/\ell
    \ge (15/8-c_0)/(2\omega)>0.01308\quad\text{bits}.
$$
This bound also holds for uniform word starts throughout prefixes
by splitting backwards into halved index intervals and using concavity
(the integer roundings cost $O(\log N)$ positions). Thus even a
zero-frequency-entropy decimal with full word support fails this
conjecture when used as a common-term replacement. The arithmetic
input proves the separate uniform laws and the lower bound in (1).
The extra joint entropy required in (3) remains open.

**Label** — `experiment`. Every integer $64\le N\le512$ passes (3),
and the rounded square-marker control of
[grid words](20261228-grid-words.md#exact-finite-checks) fails every
one, retaining the same errors up to rounding.

| $N$ | $T_N$ | control |
|---:|---:|---:|
|64|1260|2742|
|128|4590|10562|
|256|17406|41156|
|512|67184|160976|

Run `python workflows/experiments/pi_interleaved.py` with assertions enabled.
Here $J=4,k=3$. The interval check certifies the floors for both
the actual rationals and the ideal common-term replacement.
