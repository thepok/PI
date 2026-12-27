# Two base-five digits at a time

**Label** — `proof sketch` with a finite integer certificate.
Use the [vertex potentials of the five-adic sieve](20261227-sieve-potentials.md) and keep the same
notation. For $J_n$ take $r=4$ and $U=17/10$. Then
$$
\limsup_n n^{-1}\log_\varphi(1+J_n)
\le s-\frac{s-\beta\log_\varphi(17/10)}4
=0.5392628129\ldots.
$$
In particular $J_n\le1.297^n$ eventually. The bound is still exponential.

Group the base-five digits of each potential into consecutive pairs,
starting at the least significant digit. A final unused digit costs
$O(1)$ in entropy. At each step condition on the joint past.
The same carry correction and division by $2^i$, now modulo 25,
give two variables $z,u$ with sum
$\epsilon_{t+i}+10\epsilon_{t+i+1}$ modulo 25. With previous
bit zero the allowed sums are $0,1,10$, and with previous bit one
they are $0,10$. The new state is one precisely for sum 10.
Use state weights $w_0=1,w_1=2/3$.

For allowed sums put $B_{zu}=w_{\rm new}^{1/r}$, with other entries
zero. Write $\alpha=1-1/r$. We certify
$$
 F=\max_{p,q}\left(\sum_{zu}B_{zu}p_z^\alpha q_u^\alpha\right)^r
 \le U^2w_{\rm old},
$$
where each maximum ranges over probability vectors. As in the
one-digit entropy proof, the log-sum inequality gives
$$
 \mathcal F(z,u)+\mathbb E\log w_{\rm new}
 \le\log F\le2\log U+\log w_{\rm old}.
$$
The weights telescope, starting in state zero. This proves the claimed
exponent by the same edge count.

## A certificate on at most three variables

The following table gives bounds $F\le V$. Each row and column has
the indicated list $a_1,\ldots,a_d$ of positive entries raised to
the $r$th power. No two columns meet in more than one row and vice
versa, since the nonzero ordered differences of $0,1,10$ are distinct
modulo 25. The final three rows also apply to sums $0,1$ modulo five.

| $r$ | weights | $V$ | tested boxes | maximum subdivision depth |
|---:|:---|---:|---:|---:|
| 4 | $1,1,2/3$ | $289/100$ | 15320 | 9 |
| 4 | $1,2/3$ | $289/150$ | 168 | 5 |
| 7 | $1,500/831$ | $831/500$ | 1728 | 8 |
| 5 | $1,200/347$ | $347/200$ | 752 | 10 |
| 5 | $1,1$ | $21251/10000$ | 940 | 8 |

Suppose $F\ge V$. At a maximizing pair transpose if needed so that
$M=\max p\ge\max q$. By equality in Hölder,
$$
 Fq_j=\left(\sum_i B_{ij}p_i^\alpha\right)^r .
$$
We have $M\ge1/5$. This is automatic for five rows. For 25 rows
use $F\le d^3(\sum_j a_j)\sum_i p_i^3\le d^3(\sum_j a_j)M^2$
and the first two values of $V$.

The columns missing a row of mass $M$ contribute at most
$F(1-M)^{r-1}$ in total, by setting this mass to zero and rescaling.
For incident column $j$ let $m_j$ be the mass on its other rows.
These sets are disjoint, so we can enlarge the $m_j$ to sum to $1-M$.
Set $b_j=\sum_i a_i-a_j$. Hölder on the other rows gives
$$
 1-(1-M)^{r-1}\le\sum_j
 \min\left(M,\frac{(a_j^{1/r}M^\alpha+b_j^{1/r}m_j^\alpha)^r}{V}\right).
$$
Write $m_j=M y_j^r$, $z_j=y_j^{r-1}$ and $X=\sum y_j^r=1/M-1\le4$.
Use the cap $M$ on any chosen set $D$ of $k=0$ or $1$ terms,
and the other bound on all remaining terms. Multiplication by
$V/M^{r-1}$ gives
$$
 V R_k(X)\le \sum_{j\notin D}(a_j^{1/r}+b_j^{1/r}z_j)^r,
 \quad
 R_k(X)=(1+X)^{r-1}-X^{r-1}-k(1+X)^{r-2}.
$$

**Label** — `experiment`. The script [pi_sieve_blocks.py](../../../../workflows/experiments/pi_sieve_blocks.py) reverses this inequality strictly for
at least one such choice on each box. Cover $0\le y_j\le2$ by
unit boxes, skipping those whose lower corner has $X>4$.
The polynomial $R_k$ has nonnegative coefficients for both $k$
(in particular $R_1(X)=X[(1+X)^{r-2}-X^{r-2}]$),
so the left side is convex in $z$ because $X=\sum z_j^{r/(r-1)}$.
Take its tangent at the $z$ corresponding to the midpoint in $y$.
Round the right side's roots upward to denominator $10^6$.
Subtracting this enlarged right side from the tangent gives a sum
of concave one-variable functions plus a constant. Its minimum is
the sum of endpoint minima plus that constant. For $k=1$ use the
index whose omission increases this bound most. If neither bound
is positive, bisect every side and repeat. For a midpoint $c/t$ in the script and root denominator $H=10^6$,
the positive multiplier clearing the tangent and corner denominators is
$(r-1)\operatorname{den}(V)H^rt^{r(r-1)}$. All checks use integers.
The table records a complete run. The two one-digit weighted
certificates give $U=1.662$ at $r=7$ and $U=1.735$ at $r=5$.
