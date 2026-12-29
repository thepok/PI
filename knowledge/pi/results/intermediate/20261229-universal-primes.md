# Nearly minimal prime sets for all suffixes

**Label — proof sketch, conditional on GRH.** Fix an integer base
$b\ge2$ and $\epsilon>0$. Assume GRH for primitive nonprincipal
Dirichlet characters of conductors dividing $b^h$ for all large
integers $h$. Put $G=(\mathbb Z/b^h\mathbb Z)^\times$, $g=|G|$.
There is a constant $C=C(b,\epsilon)$ such that for every large $h$
one can select an even number
$$
              n\le (1+\epsilon)\log_2 g
$$
of **distinct** primes in $(Ch^2/2,Ch^2)$ so that **each unit** is
the product of exactly $n/2$ of the selected primes, used once each.
The same prime list works for every unit. The number of primes in
any such list must be at least $\log_2 g$ by counting subsets.
In particular each product uses factors of total sum $O_{b,\epsilon}(h^3)$.
For $0<\epsilon<1$ the list may even supply at least
$g^{\epsilon/4}$ different subsets per unit. The lower endpoint
of the prime interval can be replaced by $\kappa Ch^2$ for any
fixed $0<\kappa<1$, allowing $C$ to depend on $\kappa$.

## A small character average

Fix an arbitrarily small constant $0<\rho<1/10$ and put $x=Ch^2$.
There are probability weights on the primes in $(x/2,x)$ with
largest weight $O(\log x/x)$ and
$$
              \max_{\chi\ne1}\left|\sum_p w_p\chi(p)\right|
              \le \rho                                             \tag{1}
$$
for $C$ sufficiently large. This bound holds also after deleting
any $O_b(h)$ primes and renormalizing.

For clarity use a triangular weight in logarithmic coordinates.
Write $S(y,\psi)=\sum_{n\le y}\Lambda(n)\psi(n)\log(y/n)$.
For a primitive nonprincipal $\psi$ of conductor $f\mid b^h$,
[Lamzouri–Li–Soundararajan, Lemma 2.2, pp. 5–6](https://arxiv.org/pdf/1309.3595#page=5)
gives under GRH
$$
   S(y,\psi)=D_\psi\log y+
    O((\sqrt y+1)|\Re B(\psi)|+1+\log^2 y),\qquad y\ge2.
$$
Here $D_\psi$ is independent of $y$ and may be complex. The last
formula of [Lemma 2.3, p. 7](https://arxiv.org/pdf/1309.3595#page=7)
at a fixed argument such as $16$ gives $|\Re B(\psi)|\ll\log(2f)$,
since the denominator is bounded below by $(1-1/4)^2$.
Take $S(x,\psi)-2S(x/\sqrt2,\psi)+S(x/2,\psi)$.
The $D_\psi$ term cancels, leaving $O(\sqrt x\log(2f)+\log^2 x)$
for the sum with weight
$$
  W(u)=\max\{0,\min(\log(2u),\log(1/u))\},\qquad u=n/x.
$$
Prime powers of exponent at least two cost $O(\sqrt x\log x)$
by summing over primes at most $\sqrt x$. On the remaining primes
every nonprincipal character of $G$ agrees with its primitive
inducer for large $h$. Use weights proportional to $(\log p)W(p/x)$,
whose sum is $\gg x$ by the ordinary prime number theorem.
The normalized error is $O_b(C^{-1/2})+o(1)$ and the deleted mass
is $o(1)$. Choose the initial bound $\rho/2$ to leave room.
For the shorter interval replace $x/\sqrt2,x/2$ by
$x\sqrt\kappa,x\kappa$ and $\log(2u)$ by $\log(u/\kappa)$.

## Covering almost all units

Reduce to $0<\epsilon<1$. Choose the smallest even $m$ at least
$(1+\epsilon/3)\log_2 g$. First draw $m$ independent primes with
those weights. For that list let $\mu$ be the distribution of the
product over a uniformly chosen subset of $m/2$ positions. For
every nonprincipal character,
$$
 \mathbb E|\widehat\mu(\chi)|^2
 \le {m\choose m/2}^{-1}
         \sum_{j=0}^{m/2}{m/2\choose j}^{2}\rho^{2j}
 \le (m+1)((1+\rho)/2)^m .
$$
Indeed expand using two subsets. If each has $j$ positions outside
the other, independence gives the $2j$-th power of the modulus of
the average in (1). The sum of squares is bounded by the square of
the sum. Let $\delta$ be the fraction of $a\in G$ with
$\mu(a)<1/(2g)$. By Parseval this fraction is bounded by
$4g\sum_{a\in G}|\mu(a)-1/g|^2=4\sum_{\chi\ne1}|\widehat\mu(\chi)|^2$.
Thus $\mathbb E\delta\le g^{-c_\epsilon}$ with $c_\epsilon>0$ if
$\rho$ is sufficiently small. The probability of pairwise distinct
draws is at least
$$
 \prod_{i=0}^{m-1}(1-i\max_p w_p)
 \ge \exp(-O_b(m^2\log x/x))=g^{-o(1)} .
$$
There is therefore a distinct list with $\delta\le g^{-c_\epsilon/2}$.
Every element outside this bad set has at least
$\binom m{m/2}/(2g)\ge g^{\epsilon/4}$ representations for large $h$.

## Removing all holes at fixed cardinality

Start with $E$ the bad set above and maintain the same fixed
representation lower bound outside $E$. Write $\delta=|E|/g$.
Draw two primes $p,p'$ from
the remaining weights, independently at first. Appending them
and using exactly one of the two allows us to replace $E$ by
$pE\cap p'E$, since either translate of a good point is good.
With normalized counting measure on $G$, the expected new
fraction is
$$
   \left\|\sum_p w_p {\bf1}_{pE}\right\|_2^2
    \le\delta^2+\rho^2\delta
$$
by Parseval and (1) on the renormalized weights. Conditioning on
distinctness costs a factor at most two since the largest weight
is $o(1)$. Hence some distinct pair reduces the fraction by a
factor at most $4\rho^2$ once $\delta\le\rho^2$. Choose $\rho$
small enough also that $(4\rho^2)^{\epsilon/4}<1/2$.
After at most $\lceil(\epsilon/4)\log_2 g\rceil$ pairs, the
fraction is below $1/g$ and hence zero. The final length is
$m+2\lceil(\epsilon/4)\log_2 g\rceil$ or smaller, within the
claimed bound for large $h$. Every allowed product uses half the
list, and only $O_b(h)$ primes were removed from the sampling pool.

## What the extra uniformity gives

The [multilinear argument](20261229-multilinear-products.md)
reaches longer words unconditionally because it needs only an
interval hit. Here the prime list is common to **every exact unit
target**, and the chosen subsets always have the same size.
For instance in the transfer of
[polynomial products](20261229-polynomial-products.md) one may assign
one distinct split prime to each element of this common list.
Use its listed multiplicity if selected, and one otherwise, with the
fixed extra factor handled separately. Thus only the binary choices
vary across words for the multiplicities representing the unit.
With $U=\log N,V=\log U$ take $h=\lfloor c_0 U^{\beta/3}/V^{2/3}\rfloor$.
Then $\sum m_i\ll c_0^3 U^\beta/V^2+O(1)$, $h=o(\sqrt U)$
and $V=o(h)$. The same rotation, separation and error estimates
give the two word-count conclusions there with this length scale
under the stated GRH. There is no model asserted for $\pi$.
