# The denominator bottleneck for a sharper digit-change count

**Label** — `proof sketch` conditional on [Anderson, v1, Lemma 3](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits) and an unproved denominator bound. Use the notation of pp. 5–8 with $x=\pi,\gamma=2i$, $b=10,D=1$, so $a=c=1$. The argument below removes the tail-counting losses in both determinant estimates. It does not prove a stronger digit bound without a denominator improvement.

Let $d$ be a large integer, $\nu=1+1/d$, $A=1-1/(4d)$ and
$$
 m=\lceil C d^2\rceil,\quad K=\lfloor A^{-m-1}\rfloor,
 \quad w_0=K,\quad v_0=1,\quad
 \theta^m\sim 1/(2K^2).
$$
Take $\theta$ rational with relative error $o(1/m)$ from the exact root, and $\sigma=1/(20(m+1))$. All three volume and fibre conditions of Lemma 3 hold. Use $m$ exceptional exponents $n_i$ as in Theorem 4, with successive ratio $10R$ from Lemma 3 and initial cutoff $10R(1+K)d^{10}$. Set $q_i=b^{n_i}$, $w_i=\lceil\log q_i\rceil$. For each tuple take arbitrarily large admissible auxiliary degrees $H$. There is a nonzero minor $\Delta$ with all $M$ rows. Write $h$ for the column exponent of $Y$, and $s$ for the row exponent of $t$.

For reference, the rows are $(j,s,\beta)$ with $0\le j<K$ and
$s+w\cdot\beta/\theta<H$, the columns $(h,\alpha)$ with
$w_0 h+w\cdot\alpha\le H$. The entry of the unscaled matrix is
$$
   [t^s u^\beta]\,(1+t)^h\prod_i
       (j\gamma p_i/q_i+\log(1+t)+u_i)^{\alpha_i}.
$$
Here $p_i$ is nearest to $q_i\pi$ and
$\|q_i\pi\|\le10^{-n_i/d}$. This is where the exponential
identity $e^{2\mathrm i\pi}=1$ enters the analytic estimate below.

## Sufficient condition, still open

Suppose there is an absolute $C_1$ such that for every sufficiently
large fixed $C$, every sufficiently large $d$ depending on $C$,
and every putative exceptional tuple, an unbounded sequence of
admissible $H$ admits nonzero full-row minors for which the logarithm of the least positive integer clearing the denominator of $\Delta$ away from primes over 10 is at most
$$
 (\log K)\sum s + C_1 MH/m
$$
with the same constant throughout. Fix $C$ sufficiently large compared with $C_1$, then $d$, then the tuple, before taking $H$ to infinity. The condition is imposed only on hypothetical exceptional tuples, so it is a target for a direct arithmetic estimate, not independent evidence for the digit bound.

Indeed there are $(2+o_d(1)+o_H(1))M$ available columns. By the centroid of the weighted simplex,
$$
 w_0\sum h\le(2+o_d(1)+o_H(1))MH/(m+2),\qquad
 \sum s\sim MH/(m+2).
$$
The first sum is over selected columns. All $H$ limits are taken at fixed tuple. Put $Z=\sum w\cdot\beta/(MH)$. Then $Z\to m\theta/(m+2)$. The jet truncation may be taken at $T_i=\lceil w_i/\theta\rceil$, since it preserves the rows up to a triangular change with diagonal one.

A useful counting rule is that if the number of labels of score $\le zH$ is asymptotic to $M(z/B)^{m+1}$ for fixed $z>0$, any $M$ distinct labels have sum of scores at least $(B(m+1)/(m+2)-o_H(1))MH$. Sum the smallest scores by simplex integration. It is harmless to count a larger label set than actually occurs.

* In the lower bound (8) use all $(j,r,\ell)$ with score $w\cdot r+w_0\ell$. Here $B=(\theta^m w_0/v_0)^{1/(m+1)}=A+O(1/m)$. Each surviving term permits a matching with $\ell\le h$ by expansion of the vector determinant. Thus $\sum w\cdot r\ge(A-O(1/m)-o_H(1))MH$. At the primes dividing 10 the jet denominators cost $o_d(1/m)MH$, since the per-coordinate logarithmic cost per occurrence there is $O(\log(2w_i))$, and $\sum_i w_i\alpha_i\le H$ in each column. Apply the same divisibility and undo column and row scalings as in Anderson. More explicitly, let $L_{10}$ denote the part of the refined
clearing integer below supported on 2 and 5, and let $a_*$ be the
minimum of $\sum_i n_i(\sum r_i-\sum\alpha_i)$ over surviving terms.
The binomial expansion gives valuation at least $a_*-v_p(L_{10})$
at each prime over $p=2,5$, with $v_p(p)=1$. Indeed the factors
$q^{r-\beta}$ in the scaled terms and the row factors cancel the
$\beta$ exponents when unscaled. Multiplying $\Delta$ by the
postulated denominator away from 10 and by $L_{10}10^{-a_*}$ now
gives a nonzero Gaussian integer. The lower bound is
$$
 (\log|\Delta|+(\log K)\sum s)/(MH)\ge A-1-O(1/m)-C_1/m-o_H(1).
$$
* In the analytic upper bound (9) use exact logarithms and substitute $t=e^z-1$, unipotent on the retained rows. Thus $\zeta_j=j\gamma x+z$. On $|z|=K$ the Cauchy bound for $[z^s]\,(\zeta_j/S_0)^p$ gives $K^{-s}2^{-p}$ with $S_0=4(1+|\gamma x|)K$. Use all $(r,p)$ with score $w\cdot r+p(\log2)/(2\nu)$. Here $B=(K\theta^m(\log2)/(2\nu v_0))^{1/(m+1)}=A+O(1/m)$. Half of $2^{-p}$ remains for absolute convergence. The factor $e^{S_0h}$ from Cauchy's bound on $|\zeta|=S_0$ costs $O(MH/m)$ over all columns. The other errors involving $\log K/\min w_i$ are negligible. Thus
$$
 (\log|\Delta|+(\log K)\sum s)/(MH)\le -\nu(A-\theta)+O(1/m)+o_H(1).
$$

Since $\theta=A^2+O(1/m)$, the gap before errors is $(1-A)(\nu A-1)=3/(16d^2)+O(d^{-3})$. This excludes the tuple for large $C$. The exceptional dyadic band count would be $O(d^2\log d)$, giving $\gg (\log N)^{3/2}/\sqrt{\log\log N}$ decimal changes by the usual packing if the premise holds for $D=9$ as well. A fixed $D$ costs $O(1/\min w_i)$ in normalized column heights. For $D=9$ take $q_i=9\cdot10^{n_i}$ and keep $w_i=\lceil n_i\log 10\rceil$.
The new power of nine in the denominator is already counted by
the proposed bound away from 10. The approximation error
$|p_i/q_i-\pi|$ is now at most $10^{-\nu n_i}/9$. For either $D$, take
$d=\lfloor c_0\sqrt{\log N/\log\log N}\rfloor$ with $c_0$ small
after $C$. The initial cutoff has logarithm $O_C(d)$ and even the
doubled exceptional intervals of the [common cover](20261227-common-multiplier.md#external-input-and-scope)
have total logarithmic length $O_C(d^2\log d)<(\log N)/8$.
In a constant run ending just before $T$ one has
$\|9\cdot10^j\pi\|\le9\cdot10^{j-T}$ at each start $j$ in it.
Thus every such $j$ with $T-j\ge j/d+1$ is exceptional. In the
range $[\sqrt N,N)$ the leftover part of each run has logarithmic
length at most $2/d$, including rounding. This gives the stated
conditional count of changes. For $D=1$ use zero runs instead to
get the same conditional lower bound on the number of nonzero
digits. Either would exceed the order in the
[sparse control](20261227-distinct-differences.md).

**Existing clearing does not suffice.** Even using the shortest jet cutoff $T_i=\lceil w_i/\theta\rceil$ and the refined clearing integer
$$
 \prod_i \operatorname{lcm}(1,\ldots,T_i-1)^{
 \sum_{\rm columns}\alpha_i-\sum_{\rm rows}\beta_i},
$$
the logarithm away from 10 is asymptotic to twice the leading term permitted above. The exponents are nonnegative by a nonzero matching. By the [prime number theorem](https://mathworld.wolfram.com/ChebyshevFunctions.html) the lcm logarithm away from 10 is uniformly $(1+o_d(1))w_i/\theta$. The selected columns have mean $w\cdot\alpha/H=1-O(1/m)$ after taking $H$ large since the full column simplex has mean deficit $2/(m+2)$ and at least a constant fraction of columns is retained. The rows have mean $Z=\theta+O(1/m)$. Thus the normalized clearing cost is $(1+o_d(1))(1-\theta)/\theta\sim1/(2d)$ whereas $(\log K)\sum s/(MH)\sim1/(4d)$. This proves the claimed order for the clearing integer only. The determinant itself may cancel.


## A check on saving by the typical Taylor order alone

Put $G_i=\sum_{1\le l<T_i}(-1)^{l-1}t^l/l$,
$k_i=\lfloor H/(dmw_i)\rfloor$, $k=\sum_i k_i$, and
$S_i=\sum_{j\ge i} k_j$. For any prime $T_i/2<p<T_i$ with
$p>T_{i-1}$ (take $T_0=1$), the coefficient
$$
           [t^{k+(p-1)S_i}]\prod_j G_j^{k_j}
$$
has $p$-valuation exactly $-S_i$. Indeed $l-1\ge(p-1)v_p(l)$
with equality only at $1,p$. To reach the minimum valuation all
factors with index $j\ge i$ must use $l=p$ and all earlier ones
must use $l=1$. There is just one such assignment.

All these orders are $O(H/(dm))$ by separation of the weights,
below the mean order $H/(m+2)$ for large $d$. Nevertheless the
common denominator of the coefficients at these orders has logarithm
$\gg \sum_i T_i k_i\gg H/d$ by the prime number theorem on the
disjoint shells. This tests the coefficient estimate. Cancellation
among different choices in a single full-row determinant is open.
