# Repeated base-five blocks force growing divisibility

**Label** — `proof sketch`. Write $q_n=2^{2-\lfloor5n/2\rfloor}b_n$
for the [modified Salikhov multiplier](20261228-denominator-sieve.md#why-these-are-denominators-for-actual-pi).
We prove a deterministic bound from disjoint blocks of the **index**
$n$, read in base five starting at its units digit. For example
each disjoint three-digit block $d03$, with $d$ arbitrary, contributes
at least one to $v_5(b_n)=v_5(q_n)$.

The [earlier absorption argument](https://github.com/thepok/PI/blob/b95d2a18790675620c33bb087c45bcfc0b74e5d9/knowledge/pi/results/intermediate/20261016-salikhov-prime-power-absorption.md)
uses a common denominator at a prescribed precision. Here each
summand has its own two denominator powers. Charging both against its
valuation keeps the cost of a new digit bounded independently of
the precision already reached. We use a different local coordinate
so that no residue condition at infinity is needed.

## A square root at the pole

By the [single-pole coefficient formula](https://github.com/thepok/PI/blob/b95d2a18790675620c33bb087c45bcfc0b74e5d9/knowledge/pi/results/intermediate/20261017-salikhov-fixed-binary-sieve.md)
with $x=5\sqrt{1+w}$, put
$$
 T=1+w,\quad F=T(32+56w+25w^2)^2,\quad F_0=T(32+56w)^2.
$$
Then
$$
 2^{\lfloor5n/2\rfloor}q_n
 =[w^{3n}]T^{-1/2}F^n
 =[z^nw^{3n}]\frac{T^{-1/2}}{1-zF}.                               \tag{1}
$$
Indeed the rational differential $\mathcal R_n(x)\,dx$ of the integral
becomes $(-1)^{n+1}w^{-3n-1}T^{-1/2}F^n\,dw/2$. Its residue
is $-A_{n,0}$ in the notation of the denominator sieve.
All series at zero below have coefficients in $\mathbb Z_5$.

For a digit $d$ and current carry $c=0,1,2$ let $3d+c=5c'+e$,
$0\le e<5$. The section $\mathcal C_{d,e}$ selects coefficients
at indices $(5i+d,5j+e)$ as the new coefficients at $(i,j)$.
Thus the desired indices $(n,3n+c)$ pass to
$(\lfloor n/5\rfloor,3\lfloor n/5\rfloor+c')$. Start at carry zero
and finish by reading coefficient $(0,c)$ at the final carry.

## Tracking the cost of each summand

Write $Q=1-zF_0$ and use weight $\operatorname{wt}(z^i w^j)=j-3i$,
taking the maximum for a polynomial. At carry $c$ use summands
$$
 5^v\, S\,Q^{-m}T^{-k-1/2},\qquad
 m\ge1,\quad k,s\ge0,\quad\deg_z S<m,\quad
 \operatorname{wt} S\le k+c+s,                                   \tag{2}
$$
where $S$ is an integral polynomial over $\mathbb Z_5$.
Define the size $D=m-1+k+s$. Initially expand (1) geometrically in
$z(F-F_0)/Q$. At order $a$ take $m=1+a$, $k=0$, $s=2a$ and $v=2a$,
since $F-F_0$ has degree at most five and is divisible by 25.
Infinite sums here are finite at each fixed precision by the
explicit powers of five.

Set $h=\lceil m/5\rceil$, $l=\lceil(k-2)/5\rceil\ge0$.
Multiply the numerator by $Q^{5h-m}T^{5l+2-k}$. In the denominator
we now have $(Q^5)^h(T^5)^{l+1/2}$. Put
$$
 A=(Q^5-Q(z^5,w^5))/5,\qquad B=(T^5-T(w^5))/5.
$$
These are integral with $\deg_z A\le5$, $\operatorname{wt}A\le0$
and $\deg_w B\le4$. Expand both negative powers around the
substituted polynomials and take the section. The term of orders
$i,j\ge0$ has numerator, up to integral binomial factors,
$$
 5^{v+i+j}\mathcal C_{d,e}
       \big(S Q^{5h-m}T^{5l+2-k} A^i B^j\big),
$$
with new $m'=h+i,\ k'=l+j$. The binomial coefficients of
$-l-1/2$ are five-adically integral by approximation with
nonnegative integers. The substituted denominators pass through the
section with the original variables restored.

The numerator before section has $z$-degree at most $5(h+i)-1$
and weight at most $5l+2+c+s+4j$. On a selected monomial of weight
$u$ the new weight is $(u-c)/5+c'$, so we may take
$s'=\lfloor(s+2)/5\rfloor$. Thus $v'=v+i+j$ and
$$
 D'=\lfloor(m-1)/5\rfloor+\lfloor(k+2)/5\rfloor+
                   \lfloor(s+2)/5\rfloor+i+j.                      \tag{3}
$$
In particular $D'\le\max(0,D-1)+i+j$. The first step on an initial
summand has $D'\le 2a+i+j=v'$ by substituting $m-1=a,k=0,s=2a$.
The same reasoning applies after each section, requiring only
upper bounds for the sizes.

## One full power of five per block

After $r$ marked blocks maintain
$$
               v\ge r,\qquad D\le v-r+1.                           \tag{4}
$$
Any single digit restores the stronger bound $D'\le v'-r$ by (3),
including the first digit of the input by the initial calculation.
After such a digit the only terms still at $v=r$ have $D=0$.
They have $m=1,k=s=0$ and a polynomial numerator $P(w)$ of degree
at most $c$. While retaining this valuation only $i=j=0$ can
contribute. After dividing by $5^r$, the digit operation on these
numerators modulo five is
$$
      P\longmapsto \mathcal C_e\big(P(1+w)^{d+2}(2+w)^{2d}\big),
          \qquad e=3d+c-5c',                                      \tag{5}
$$
where $\mathcal C_e$ selects one residue class of powers of $w$.
Indeed $(-1)^d\binom4d\equiv1$ and the coefficient of $z^d$ in
$Q^4$ supplies the factor $F_0^d$. The new degree is at most $c'$.

If a word kills all inputs of (5), mark the block consisting of
**one arbitrary preceding digit** followed by that word. After
this block the sum of the $v=r$ numerators is divisible by five
and still has size zero. All other terms have $v\ge r+1$
and $D\le v-r$ by (3). This proves (4) with $r+1$.
Unmarked digits preserve the bounds. For example $03$ kills all
inputs. Digit zero gives a constant with carry zero. Digit three
then selects exponents $4\bmod5$ in $(1+w)^5(2+w)^6$,
which has no such terms modulo five.
This proves the stated deterministic gain for disjoint blocks.

## A positive linear rate on almost every index

Use all inputs $P$ **at the current carry**, starting with
the whole space of degree at most $c$. Advance by (5) until the
whole image is zero. Count one hit and consume one further digit
as a spacer, updating the carry but making no test. Restart with
the whole space at this new carry. At the very beginning no
spacer is needed. The only initial term at $v=0$ has size zero
and every initial term satisfies $D'\le v'$ after the first step.
The proof of (4) therefore bounds $v_5(b_n)$ below by the total
number of hits, including a hit on the last digit.

The following table has columns $d=0,\ldots,4$ and rows $0,\ldots,5$.
Start at row zero. An entry below six gives the next row. An entry
$6+c'$ registers a hit and goes to spacer state $6+c'$. From there
digit $d$ goes to $\lfloor(3d+c')/5\rfloor$ with no hit.
$$
\begin{pmatrix}
0&0&3&7&4\\
0&0&1&4&4\\
0&1&1&4&4\\
0&6&5&4&4\\
0&1&7&4&4\\
0&0&3&8&4
\end{pmatrix}.
$$
The [finite check](../../../../workflows/experiments/pi_salikhov_reset.py)
starts from each carry $c$ with its ordered monomial basis and
row $c$. It enumerates the closure of pairs of image lists and
rows under (5), checking for every digit that annihilation is
exactly the reported hit, with the stated output carry. After
a hit the basis is reinstated at that carry for this verification,
covering every possible restart. There are 391 such pairs.

Take $n$ uniform on $[0,5^L)$, using all $L$ digits with leading
zeros. With
$$
      f=(0,-125,-150,-5,-30,-5,-168,-173,-198)
$$
one checks in each state $i$ that the uniform digit average of
$648\cdot\mathrm{hit}+f(\mathrm{next})-f(i)$ is 88.
Thus $648$ times the cumulative hits plus the current potential
minus 88 times the number of digits read is a martingale with
bounded increments. Its variance is $O(L)$. In particular,
except for $O(5^L L^{-1/3})$ indices,
$$
                   v_5(b_n)\ge (11/81)L-O(L^{2/3}).                 \tag{6}
$$
This step does not use a distribution hypothesis on the coefficients.

**Label** — `experiment`. Run `python workflows/experiments/pi_salikhov_reset.py`.
The check compares the predictions with exact recurrence values through
$n=3124$. One cannot just skip the spacer in the carry-dependent version.
This would overpredict at eight indices in this range, starting at
$n=182$. The weaker half-count for unspaced disjoint hits follows
by retaining alternate hits. The [reduced-denominator argument](20261228-salikhov-density.md)
addresses cancellation with the rational companion. Nothing in
(6) alone places a decimal residue in a prescribed interval.
