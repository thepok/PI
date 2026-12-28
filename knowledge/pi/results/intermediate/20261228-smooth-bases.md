# Smooth denominators force three recurrent digits in many bases

**Label** — `proof sketch`. This addresses part of
[MathOverflow 484996](https://mathoverflow.net/questions/484996/is-there-an-irrational-number-which-in-every-base-has-only-2-digits-appear-infi).
No classification of the digit stream is needed.

Let $x$ be irrational, let $S$ be a fixed finite set of primes, and call
$q$ smooth here if its prime factors belong to $S$. Suppose that for
infinitely many such positive integers
$$
\|qx\|<q^{-\varepsilon},\qquad \varepsilon>0.
$$
Fix any integer $J>1+1/\varepsilon$. For every sufficiently large $H$,
at least $\gg_{S,\varepsilon} H^{\varepsilon/(1+\varepsilon)}$ bases
$C\in[H/2,H]$ have a recurrent length-$(J+1)$ word of $x$ containing
at least three distinct digits.

Consequently, two recurrent digits in every sufficiently large base force
$\|qx\|\ge q^{-\varepsilon}$ eventually for every $S,\varepsilon$ as above.
In particular, in any base $b$, a fixed periodic pattern starting after
$n$ digits can persist for only $o(n)$ digits. Indeed, repetition with
period $r$ for $\ell$ digits gives
$\|(b^r-1)b^n x\|\le (b^r-1)b^{-\ell}$ by comparison with the periodic
continuation. For isolated exceptional positions $n_i$ in a constant
background this forces $n_{i+1}/n_i\to1$.

## A divisibility test at the end of a rational prefix

Write $C=DP$ with $D$ the $S$-part of $C$. Suppose there are infinitely
many reduced fractions $h/q$ with smooth $q\to\infty$ such that
$q\mid C^m$ for some $m$ and, for the least such $m$,
$$
C^m|x-h/q|\longrightarrow0.
$$
If $P^J\ge C$, the claimed length-$(J+1)$ word exists in base $C$.

Pass to one sign of the error and replace $x,h$ by $-x,-h$ if necessary.
This complements all digits of an irrational. For large $m$,
$$
C^m x=A+\theta,\quad A=h C^m/q\in\mathbb Z,\quad 0<\theta<1/C.
$$
Then $P^m\mid A$, while $C\nmid A$ by minimality and reduction.
The digit immediately after the cut at $m$ is zero and the preceding
digit is some $d\ne0$. If only these two digits occur among positions
$m-J+1,\ldots,m+1$, then
$$
A\equiv d(1+s_1C+\cdots+s_{J-1}C^{J-1})\pmod{C^J},
\qquad s_i\in\{0,1\}.
$$
The factor in parentheses is coprime to $P$. Thus $P^J\mid d$,
contrary to $1\le d<C\le P^J$. The cuts tend to infinity, so one such
word recurs.

## Counting the bases

Reduce the approximants first. This preserves the strict inequality for
the new denominator, and the reduced denominators are unbounded by
irrationality. Along a subsequence take limits
$$
w_p=\lim\frac{v_p(q)\log p}{\log q}\qquad(p\in S),
\qquad \sum w_p=1.
$$
For fixed $H$ put
$$
L=\frac{\log H}{1+\varepsilon}+1,\qquad
D=\prod_{p\in S}p^{\,1+\lceil Lw_p/\log p\rceil}.
$$
Then $\log D=L+O_S(1)$. For all sufficiently late $q$ of this subsequence
we have $q\mid D^{\lceil\log q/L\rceil}$, by the strict margin in
each exponent. Take every $C=DP\in[H/2,H]$ with $P$ coprime to all primes
of $S$. There are $\gg_S H/D$ choices, by counting complete residue
classes modulo $\prod_{p\in S}p$. For each of them
$$
C^m|x-h/q|\le H q^{(\log H)/L-1-\varepsilon}\to0
$$
with $H$ fixed. Also $\log P=\frac{\varepsilon}{1+\varepsilon}\log H
+O_S(1)$, so $P^J\ge C$ for large $H$. This proves the bound.

## Consecutive distinct digits for unbounded exponents

In the divisibility test, if $D^r\le C$ then a recurrent word has
$r+1$ **pairwise distinct consecutive digits**. Indeed the points
$\{A/C^j\}$ for $0\le j\le r$ lie on the grid of denominator $D^r$
when $m\ge r$. They are distinct. Some $p\mid C$ has
$v_p(A)<v_p(C)$, so the powers of $p$ in their reduced denominators
strictly increase. Their first base-$C$ digits therefore differ.
Adding $\theta/C^j$ preserves those digits since for $j\ge1$ the
distance to the next digit boundary is at least $C^{-j}$, and for
$j=0$ we have $\theta<1/C$.

If the approximation hypothesis holds for arbitrarily large
$\varepsilon$ with the same $S$, the divisibility test applies to every
fixed multiple $C$ of $\prod_{p\in S}p$, since $m=O(\log q)$.
For each fixed $r$, all but a density-zero subset of those multiples
have $D^r\le C$. Indeed the upper density of integers with $S$-part
exceeding $T$ is at most $\sum_{d>T,\ d\ \mathrm{smooth}}1/d\to0$
by the finite Euler product.

The smooth approximation hypothesis is essential to this argument.
It does not cover arbitrary Liouville approximants with varying prime
support, and it supplies no three-digit conclusion for $\pi$.
