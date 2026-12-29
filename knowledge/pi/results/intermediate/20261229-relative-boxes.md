# Uniform word probabilities for rational differences and a joint entropy bound

**Label** — `proof sketch`. Use the actual rational approximants
$y_n=-a_n/b_n$, $m_n=\lfloor\omega n\rfloor$, $\omega=5.87027448\ldots$
and observations $D_n(M,d)=\lfloor M\{10^{m_n+d}y_n\}\rfloor$ of
[aligned cutoffs](20261229-aligned-cutoffs.md). Use natural logs.
Choose $n$ uniformly in $[N,2N)$ with
$$
 k\to\infty,\qquad 4000k\le\log_{10}N,\qquad 280k\le d\le292k
$$
for integer $k,d$. Fix any $M\ge2$ dividing $10^5$, including
$2$ and $100$. Let $D=(D_{n+j}(M,d))_{0\le j<k}$,
$\Delta_j=m_{n+j}-m_n$, and let $W$ be the word on $\pi$ at
zero-based position $m_n+d$ of length
$L=\lceil\omega k\rceil+\lceil\sqrt k\rceil$.
The bounds below hold uniformly at **every** stated offset.
Write $\epsilon_k=\exp(-c\sqrt k)$ for a sufficiently small $c>0$.

**Actual rational differences.** For any integer $r\ge1$ independent of
the sampled $n$, form the word with symbols
$$
 E_j=\lfloor M\{10^{m_{n+j}+d}(y_{n+j+r}-y_{n+j})\}\rfloor,
                    \qquad 0\le j<k.
$$
Uniformly in $r$, including $r=1$, **every** proposed word $v$ has
$$
                \Pr(E=v)=M^{-k}(1+O(\epsilon_k)).
$$
The difference is taken before the floor. Even jointly with $\Delta$
the law differs in total variation by $O(\epsilon_k)$ from that of
$\Delta$ followed by $k$ independent uniform symbols.

**Single rationals and actual decimal words.** For every $v,w$,
$$
 \Pr(D=v,W=w)\le M^{-k}(1+O(\epsilon_k)),\qquad
 H(D\mid W)+H(W)\ge k\log M-O(\epsilon_k).                       \tag{1}
$$
This compares empirical probabilities at matching positions and
requires no bound on the complexity of $\pi$. Thus $H(W)=o(k)$
forces $H(D\mid W,\Delta)=k\log M-o(k)$ since $\Delta$ has $O(k)$
possibilities. Zero word entropy of $\pi$ suffices for this hypothesis.
With at most three recurrent pairs there must be at least
$(M/\varphi^\omega)^{k-o(k)}$ different $D$ words when $M\ge100$,
where $\varphi=(1+\sqrt5)/2$, by the
[three-pair word count](20261229-cutoff-words.md).
A fractional entropy deficit on single rational observations
would imply a quantitative lower bound on decimal frequency entropy.
No such deficit is proved. The moving offsets remain essential.

## Comparing the errors to a torus

Fix one of the $O(k)$ intervals $I$ of $\{n\omega\}$ specifying
$\Delta$. Write $Z_j=10^{m_{n+j}+d}(\pi-y_{n+j})$ modulo one
and $R_h(X)=\sum_{j<k}h_j10^{\Delta_j}X^j$ for integer $h$.
Let $\mu_I$ be Haar probability on the closure in the $k$-torus of
$$
       \big(\Re(z10^{\Delta_j}\lambda^j)\big)_{j<k},\qquad
                   z\in\mathbb C,
$$
with $\lambda=\alpha/\Lambda$ as in
[grid words](20261228-grid-words.md#why-the-threshold-is-exactly-seven).
With $e(x)=\exp(2\pi i x)$, the character $e(h\cdot Z)$ has Haar mean
$\mathbf1_{R_h(\lambda)=0}$ by translation invariance.
Uniformly for $\|h\|_\infty\le10^{12k}$,
$$
 \mathbb E[\mathbf1_I e(h\cdot Z)]
 =\Pr(I)\int e(h\cdot z)\,d\mu_I(z)+O(10^{-24k}).                \tag{2}
$$

Indeed the [signed expansion and resultant estimate](20261229-aligned-cutoffs.md#a-small-frequency-test-for-a-long-vector)
apply with this larger frequency bound since the degree is now below
$k$. The phase error is $O(k10^{12k+d}/N)$, enough for resonances.
Otherwise
$$
 |R_h(\lambda)|^{-1}\le884736^k(10k\,10^{12k})^5 10^{6\omega k}
                     \le10^{102k}
$$
eventually, while $|R_h(\lambda)|\le10k\,10^{12k}$. Thus the
frequency $10^d|cR_h(\lambda)|$ with the fixed nonzero amplitude
$c$ is at least $10^{177k}$ and below $N^{1/10}$ eventually.
We use the same [oscillatory estimate](20261228-grid-words.md#a-uniform-oscillatory-estimate)
and hence the same curve-period irrationality exponent input as
that argument. The same comparison (2) holds if $Z_j$ is replaced
by the circle argument of $E_j$. Its main oscillation acquires the
factor $1-\lambda^r$, bounded above and away from zero in modulus.
The second approximation error at the earlier cutoff is
$O(10^d |\lambda|^r/(n+j+r))$, uniformly for all $r\ge1$.

If a nonzero resonant $h$ has its first nonzero index $j$ followed
by at least $s-1$ zeros before its next nonzero index, then $h_j$
is divisible by $10^{\lfloor\omega s\rfloor}$. In fact the reciprocal
minimal polynomial of $\lambda$ allows a conjugate of nonnegative
valuation at each of 2 and 5, separately. Evaluate $R_h$ there and
divide out the first $10^{\Delta_j}X^j$. Every later term has
valuation at least $\lfloor\omega s\rfloor$ at the chosen prime.
There is no resonance with a single nonzero coefficient.

Consequently under $\mu_I$, prescribe translated cells at an arbitrary
subset of indices. At index $j$ let the length be $1/b_j$, where
$b_j$ divides $10^{\lfloor\omega s\rfloor}$ for the distance $s$
to the next prescribed index, with no restriction at the last one.
The probability is **exactly** the product of the lengths.
Each nonconstant resonant term in the Fourier expansion has its first
nonconstant factor at a nonzero multiple of the corresponding $b_j$,
hence zero. To justify the expansion convolve each indicator with a
Fejér kernel and pass to the limit. Each marginal is uniform, so
boundaries have measure zero.

## A uniform estimate for translated boxes

Fix $I$. Let $B$ be the product of $k$ arbitrary translated cells
$C_j$ of length $1/M$ on the circle. Allow either endpoint to move
by at most $10^{-\sqrt k}$ in either direction, obtaining $B'$.
We claim that for $Z$ as in (2), and also for the rational differences,
$$
 \Pr(I,\ Z\in B')=
 \Pr(I) M^{-k}(1+O(\epsilon_k))+O(e^{-19k}).                     \tag{3}
$$
This is a relative estimate for individual boxes after summing over
the intervals. The translations may depend on $I$.

### A finite expansion in the interiors

Specify cells $C_j$ of length $1/M$ on any subset of the
coordinates. For each such cell $C$ use continuous functions
$$
 F_0=0,\qquad F_a(z)=\min(1,2^a M\operatorname{dist}(z,C^c)),\qquad
 g_a=F_a-F_{a-1}\quad (a\ge1).
$$
Here $g_1$ is a triangular tent of height one, and later $g_a$
are two tents of height $1/2$. Each has absolute Fourier coefficient
sum at most one, since a centered tent is a scaled convolution of two
identical centered interval indicators and has nonnegative coefficients
summing to its height. The tail beyond frequency $10^{12k}$ costs
$O(M2^a10^{-12k})$ by integration twice on the linear pieces,
since total variation of the slope is $O(M2^a)$.

Put $S=\lfloor\sqrt k/20\rfloor$. On a subset of the coordinates
sum the products of the corresponding $g_{a_j}$ over
$1\le a_j\le20S$, $\sum a_j\le162k$. The resulting $G$ is
nonnegative, at most the indicator of the prescribed cells, and
equals one inside them if the depths
$$
     b_j'=\Big\lceil-\log_2\big(M\operatorname{dist}
                  (z_j,\partial C_j)\big)\Big\rceil
$$
are at most $20S$ individually and sum to at most $162k$.
Indeed each individual sum telescopes to one by that depth.
The number of terms is at most $(162e)^k$ by counting compositions,
since for $u\le k$ coordinates there are $\binom{162k}u$ choices
before the cap. The empty product is allowed.

We sometimes multiply $G$ by two-endpoint tests on disjoint
additional coordinates. Each is the sum of two triangular tents
of height two, centered at the two original cell endpoints, each
with radius $2\cdot2^{-20s}/M$ for some $8\le s\le S$.
Call the product including any such tests $G'$. With $t\le k/8+1$ tests (as used below)
its individual terms have absolute Fourier coefficient sum at
most $4^t$. Truncate each factor at frequency $10^{12k}$.
The error per product is $O_M(k4^t2^{20S}10^{-12k})$ by the tail
bound and telescoping. Thus by (2),
$$
 \mathbb E[\mathbf1_I G'(Z)]
   =\Pr(I)\int G'\,d\mu_I+O(e^{-21k}).                            \tag{4}
$$
Indeed $12\log10-\log(162e)-(\log4)/8>21$.
This also holds for rational differences.

### Selecting exceptional coordinates

Use the original cells and the box $B^+$ enlarged on both sides
by $10^{-\sqrt k}$. For a point in $B^+$ count at each scale
$8\le s\le S$ the coordinates within $2^{-20s}/M$ of either endpoint.
Call the point exceptional if some count exceeds
$$
             k/s^3+\sqrt k\quad (s<S),\qquad 0\quad(s=S).
$$
A nonexceptional point is in all the original cells, even after
the maximum shrinking, since $2^{-20S}/M>10^{-\sqrt k}$ eventually.
Its depths sum to at most
$$
      160k+20\sum_{s=8}^{S-1}(k/s^3+\sqrt k)<162k ,
$$
by counting in groups of twenty levels. None exceeds $20S$.
Thus the full $G$ equals one there.

For an exceptional point take the first offending scale $s$.
Select the leftmost close coordinate and remove it and the following
$s-1$ coordinates, truncating at the end if necessary. Repeat from
the leftmost remaining close coordinate until none is left.
The number $t$ selected satisfies $st>k/s^3+\sqrt k$ for $s<S$
and $t\ge1$ for $s=S$. The retained coordinates are inside the
original cells and their depths satisfy the same budget by the
earlier counts, now with maximum $20s$. Hence $G$ on the retained
coordinates times the endpoint tests on the selected ones is at
least one. There is one such function per selection, since the
selection determines all removals.

Write $Q_s=10^{\lfloor\omega s\rfloor}$. At a selected index cover
each tent support by translated cells of length $1/Q_s$.
The next constrained position is at least $s$ later. The exact
Haar product rule therefore bounds the integral by $M^{-k}$
times, for each selected index, a factor at most
$$
  M^s\left(16\cdot2^{-20s}/M+4/Q_s\right)
                    \le 5\cdot10^{-3s/4}.
$$
Here $M\le10^5$, $\lfloor\omega s\rfloor\ge5s+3s/4$ for
$s\ge8$ (check $s=8$ directly), and the factor $M^s$ accounts
for all removed positions including the selected one.

For $s<S$ the number of choices is at most
$\binom kt\le(e s^4)^t$. Since $5e s^4 10^{-3s/4}\le e^{-0.3s}$
for $s\ge8$, the total saving is exponential in $\sqrt k$.
For $s=S$ use $(ek)^t$ choices and $\log k=o(S)$.
Summing in $s,t$ preserves that saving with a smaller exponent.
Thus the exceptional part of $B^+$ costs $O(M^{-k}\epsilon_k)$
under Haar. By (4) it costs
$O(\Pr(I) M^{-k}\epsilon_k+e^{-19k})$ on actual samples in $I$,
since there are at most $S2^k$ functions used.

The full $G$ lies below the indicator of $B$, and agrees with
both box indicators outside the exceptional part of $B^+$.
As $\mu_I(B)=M^{-k}$, applying (4) once more proves (3).

## Applying the comparison

For the differences take the cells specified by $v$. Summing (3)
over $I$ proves the relative estimate. Summing absolute errors also
over words gives the total variation bound since $M\le10^5$.

Given $W=w$ and $I$, the decimal value of $w$ with zero continuation
multiplied by $10^{\Delta_j}$ modulo one locates the actual shifted
tail within $10^{-\sqrt k}$ on the circle. Hence $D=v$ restricts
each error coordinate to a translated, reflected cell with this
enlargement. Apply (3) and sum over $I$ for this fixed $w,v$.
This gives (1) by the lower bound on entropy from the largest atom.

## Implication for the decimal frequencies

Let $H_{N,\ell}$ be the entropy of the length-$\ell$ word on $\pi$
starting uniformly in $[m_N,m_{2N})$. For every fixed $\ell$,
$$
                 H(W)/k\le\omega H_{N,\ell}/\ell+o(1).
$$
Indeed split $W$ into $\ell$-blocks and two remainders for each
of $\ell$ alignments, and average the subadditivity inequalities.
By concavity the mean block entropy is bounded by the entropy at
$m_n+d+i$ for an independent uniform $0\le i\le L-\ell$.
This position is within $O_\ell(1/L+k/N)$ in total variation of the
specified uniform law. Away from the ends, each position receives
$(L-\ell+1)/\omega+O(1)$ choices of $n$ by the floor formula.

By (1), a bound $H(D)\le(\log M-\delta)k$ along a sequence as
above would force
$$
      \inf_{\ell\ge1}\liminf H_{N,\ell}/\ell\ge\delta/\omega
$$
along it. A deficit in the logarithm of the number of different
observed words also suffices. The deficit is unproved.
The argument does not reach fixed offsets and also works after
replacing the common real by a low-entropy decimal and translating
the rationals to retain the signed asymptotic, as in
[second cutoff](20261229-second-cutoff.md).
