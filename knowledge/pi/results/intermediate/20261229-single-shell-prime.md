# A single shell prime determines the small rational lift

**Label — proof sketch.** Use the [shell ratios](20261229-shell-ratios.md)
including the full normalization. Fix $0<\epsilon<1/2$. For sufficiently
small $c>0$ depending on $\epsilon$, all large rows $m$ with
$D_{m+1}=D_m$, and **every** prime $4m-c\log m<p<4m$, both
$z(m,p),z(m+1,p)$ are nonzero. Any nonzero rational representative
$s=r/t$ in lowest terms, $t>0$, of $z(m+1,p)/z(m,p)$ satisfying
$$
              |r|t\max(|r|,t)\le m^{1/2-\epsilon}                 \tag{1}
$$
equals the indicated rational $C_p U/V$ in that note, hence has
$v_2(s)\le-8$. This removes its one exceptional prime at height
$m^\alpha$ for $\alpha<1/6$ and includes asymmetric boxes.
Keep the two-prime argument there for larger symmetric heights.

In particular, for either row take the distance of $z(j,p)/p$ to
the nearest odd multiple of $2^{-u}$, with common integer $u\ge1$. Multiply
the two distances by $2^u p$ to give $X,Y$. Then
$$
                 XY\max(X,Y)>m^{1/2-\epsilon}.
$$
Indeed the two signed errors after scaling are odd integers and
their ratio represents the quotient. This uses the actual points
at multiplier one. These arcs still shrink with $m$.

## Ruling out wrap at one prime

Set $a=4m-p$, $c_i=3a+4i$ for $i=1,2$. By the
[reduction of the unknown units](20261229-shell-ratios.md#reducing-the-unknown-units),
$s/C_p=A/B$ in reduced form with $B>0$ satisfies
$$
             A V_1 V_2=B U + h p,\qquad h\in\mathbb Z .
$$
Here $U\mid 2m+1$, $V_i\mid 3m+i$, and $U,V_i$ are positive
and $O(\sqrt m)$. The height of $C_p$ is $\exp(O(a+1))$, so with
$L=|A|$ the choice of $c$ ensures
$$
                 LB\max(L,B)\le m^{1/2-\epsilon/2}.              \tag{2}
$$

Suppose $h\ne0$. Then $BU=o(m)$, $h$ has the sign of $A$,
$|h|\ll L$ and $V_1 V_2\asymp |h|m/L$. Hence
$V_i\gg |h|\sqrt m/L$, so both exits are present. Write
$q_i=(3m+i)/V_i$ for their primes, each above $\sqrt{3m}$.
The two integers
$$
      k_i=(3BU-hc_i)/V_i=3A V_{3-i}-4h q_i
$$
are nonzero. Otherwise $q_i$ divides $3A V_{3-i}$, impossible by
size and coprimality of consecutive integers $3m+1,3m+2$.
Since $|h|c_i=o(V_i)$, this also gives $k_i>0$ and
$$
          k_1 k_2\ll B^2 U^2 L/(|h|m).
$$

Now multiply the two identities $k_i V_i=3BU-hc_i$, multiply by
$A$ and reduce modulo $U$. Using $4m\equiv-2\bmod U$ gives
$$
    U\mid h\big(Ah c_1 c_2+(a+2)k_1 k_2\big).
$$
The parentheses are strictly positive. Moreover
$g=\gcd(h,U)$ divides $A$, since $\gcd(U,V_1 V_2)=1$.
Thus $g\mid k_i$ for both $i$ and $g\le\sqrt{k_1 k_2}$.
We obtain the contradiction
$$
  1\le \frac gU\big(Ah c_1 c_2+(a+2)k_1 k_2\big)
  \ll \frac{L^2B\log^2 m+LB^2\log m}{\sqrt m}=o(1).
$$
For the first term use $g\le\sqrt{k_1 k_2}$ and $|h|\ll L$.
For the second use $g\le|h|$ and $U\ll\sqrt m$.
This proves $h=0$.

The same argument also allows changes of $D$ provided neither
$4m+1$ nor $4m+3$ is a proper prime power, now with valuation
bound $-4$ for the representative. Indeed multiply $C_p$ by
$2^\nu\prod_{j}(a+j)$ where $\nu\in\{0,1\}$ records an entering
power of two and $j\in\{1,3\}$ runs over the slots with $4m+j$
prime. This costs only a polynomial in $\log m$ in height. Writing
$k=(a-1)/2$, the dyadic loss $e(k+2)-e(k)$ in the coefficient
quotient is exactly $2+v_2((a+1)(a+3))$. Thus even after the
extra factors the valuation is at most $-4-2+1+1=-4$.

Consequently for **every** sufficiently large prime $p$, in the
first $\lfloor(c/8)\log p\rfloor$ rows strictly after $p/4$ at
least a fraction $1/2-o(1)$ avoid the central arc of radius
$m^\alpha/(2p)$, for any fixed $\alpha<1/6$ with suitable $c$.
Apply the estimate with a slightly larger exponent to handle the
row shift. Only $o(\log p)$ steps change $D$, by the elementary
primorial argument of the shell-ratio note. No prime cluster is needed.

## A control with arbitrary observations on the whole three-row shell

For comparison, take the three rows $j=n,n+1,n+2$ of the
[rounded numerator test](20261229-shell-residues.md), with the
actual $g_j$. Every assignment of residues at all the indicated
row-prime coordinates is attained by some $r_j\in8\mathbb Z$ with
$$
               |g_j x-r_j|<10^{-1.17n}\quad\text{for all three rows},
$$
even inside **any** prescribed decimal prefix of $\lfloor .70n\rfloor$
places for $x\in[3,4]$, for all sufficiently large $n$.
In particular one can put every residue at $(p-1)/2$ on all
three rows. A single irrational control can do so along unbounded
scales by nesting open intervals and avoiding successive rationals.
This asserts no control of the full digit menu.

Here are details. Use decimal logs and the quantities of
[three successive tests](20261229-three-rows.md#three-successive-tests).
The positive rational gcd $d$ of the three $g_j$ (prime valuations
given by the coordinate minima) has $\log d=(T+o(1))n$.
The shortest nonzero integer relation on $g$ in maximum norm has
logarithmic length $(F+o(1))n$. Indeed the primitive direction of
$R\times g$ has this length. The maximum absolute minor has log
$(\sigma-\beta+o(1))n$ by the signed asymptotic on a triple,
and their rational gcd has log $(D_*-2\log 2+o(1))n$. Any integer
relation $l\cdot g=0$ off that direction has $l\cdot R\ne0$.
At each odd prime its valuation is at least $\delta_p-G_p$ by
multiplying by a $g_j$ of minimum valuation and using the minors.
Hence
$$
  10^{(D_*-G_*)n}\le |l\cdot R|
    =|l\cdot(R-\pi g)|\le \|l\|_\infty 10^{(-\beta+o(1))n},
$$
giving logarithmic length at least $(C+o(1))n$, with $C>F$.

Let $M$ be the product of the union of the shell primes, so
$\log M=(\log e+o(1))n$. Choose integer representatives $b_j$
modulo $M$ for the desired residues of $r_j/8$ by CRT. The orbit
$x g/(8M)$ modulo one has period $8M/d$, shorter than the prescribed
prefix interval since $T>1.135$. On any full period it comes
within $\rho=10^{-1.17n}/(8M)$ of $(b_j/M)_j$ in maximum norm.
Indeed integrate a product of three translates of a fixed nonnegative
smooth bump rescaled to radius $\rho$ and periodized, of total
integral one. The constant term gives one and the other surviving
frequencies satisfy $l\cdot g=0$. Their total absolute contribution
is $o(1)$ by rapid Fourier decay, since $F>1.613>1.17+\log e$.
Explicitly their spacing is at least $10^{(F+o(1))n}$, so packing
in dyadic shells suffices. Taking the bump supported in the open
box yields the stated rounding.

The cutoff for prescribing **every** array, away from equality,
is $F-\log e$ in the precision exponent, using $F$ at each $n$.
The same argument permits any exponent below this by a fixed
margin. Conversely let $M_-$ use only the common primes of the
three shells, still with $\log M_-=(\log e+o(1))n$. For the
primitive shortest relation $l$ prescribe
$l\cdot(r/8)\equiv(M_--1)/2\bmod M_-$, possible by primitivity.
Since $l\cdot g=0$, the maximum rounding error must be at least
$4(M_--1)/\|l\|_1$. This control uses the actual denominators
while discarding the polynomial formula for $R$.
