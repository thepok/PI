# Short repeated marker differences in the reciprocal pair

**Label — proof sketch.** Assume that $\pi$ and $1/\pi$ each have
only two recurrent decimal digits. In each stream choose either
recurrent digit as marker and the other as background. For three
recurrent adjacent pairs one may in particular choose the isolated
digit. Write $A,B$ for the respective marker positions
after fixed cutoffs, using fractional positions from one. Put
$$
 r_i=\#\{(a,b)\in A\times B:a+b=i\},\qquad
 R_S(d;N)=\#\{a,a+d\in S:1\le a\le N-d\}
$$
where $R_S$ counts choices of $a$. There is **no** upper bound
assumed on the $r_i$, or any spacing assumption on the markers.
Then
$$
                 \sum_{i\le X}r_i\ge (c-o(1))X,                 \tag{1}
$$
where one may always take $c=1$, and $c=34/9$ if both background digits
are prime to three. If both backgrounds are endpoints 0 or 9 and both
absolute jumps are 1, 2, 4, 5 or 8, take $c=9$.

For integer $H\ge\sqrt N$ with $N/H\to\infty$ we have
$$
 \max_{S=A,B}\sum_{1\le d<H}(1-d/H)R_S(d;N)
    \ge \left(\frac{c}{2\pi}-o(1)\right)H\log(N/H).             \tag{2}
$$
Logarithms are natural. In particular with $H=\lceil\sqrt N\rceil$
some positive distance below $H$ occurs at least
$(c/(2\pi)-o(1))\log N$ times in one stream. The pairs can be made
disjoint at the cost of a factor of two, since edges of one fixed
length on the integers form paths. **Both marker sets having bounded
multiplicities of positive differences is impossible**, even if
the bound is arbitrarily large. This also excludes two weak Sidon
tails, where sums of two distinct markers are unique, by the
[repeated differences observation](20261229-marker-alphabets.md#repeated-differences).
The stream providing (2) may depend on the scale. This does not
prove a fourth pair in either stream separately.

## The normalized carry and its phase

Let $h,k$ be the two nonzero signed digit jumps. Write $U,V$
for the indicator generating series of $A,B$ respectively, with
$$
   \pi=u+hU(1/10),\qquad 1/\pi=v+kV(1/10).
$$
Here $u,v$ are their rational backgrounds including the fixed
prefixes, with denominators dividing $9\cdot10^L$ for fixed $L$.
Divide the product equation by $hk$ and set
$$
 F(z)=U(z)V(z)+(v/k)U(z)+(u/h)V(z)+(uv-1)/(hk)
       =\sum f_i z^i,\qquad
 T_j=\sum_{i>j} f_i 10^{j-i}=-\sum_{i\le j}f_i10^{j-i}.
$$
To prove (1) it is enough to work on any sequence on which
$\sum_{i\le X}r_i=O(X)$. Then $A(X)+B(X)=o(X)$, writing
$S(X)=|S\cap[1,X]|$. Indeed at least $A((1-\eta)X)B(\eta X)$
pairs are counted, so $A((1-\eta)X)=o(X)$ at every fixed
$0<\eta<1$, and likewise for $B$. Let $\eta$ tend to zero.
Thus
$$
                  \#\{0\le j<X:T_j\le0\}=o(X).
$$
This is (4) of [reciprocal markers](20261229-reciprocal-markers.md#sparsity-and-the-locations-of-carries)
after clearing a fixed positive denominator. Its proof uses the
actual proportional-interval input for both numbers, not a
multiplicity hypothesis. Negative parts of $T_j$ are uniformly
bounded since $f_i$ are bounded below.

Consider the representative $\theta_j\in(0,1]$ of $T_j$ modulo one.
On a stretch without markers it advances by multiplication by ten
modulo one, since $T_{j+1}=10T_j-r_{j+1}$ there. Every denominator
initially divides $81\cdot10^{2L}|hk|$. After dropping a fixed
number of positions from the start of each gap, the remaining
denominator is of the form $q=3^a7^b$, $0\le a\le8$, $0\le b\le2$.
Thus the orbit is periodic with bounded period. Its mean satisfies
$$
                  \operatorname{mean}(9\theta_j)\ge1.          \tag{3}
$$
Indeed, if $b=2$, the powers of ten modulo $q$ contain a subgroup
of order seven acting by increments $1/7$ on the fractional
positions, so the mean of $\theta_j$ is at least $3/7$. Use
$10^{6\cdot3^8}$, equal to one modulo $3^a$ and modulo 7 but
not modulo 49, since $10^6-1$ is divisible just once by 7.
If $a\ge4$ and $b\le1$, use $10^{2\cdot3^{a-3}}$, equal to one
modulo $7^b$ and modulo $3^{a-1}$ but not $3^a$, by successive
cubing. This gives increments of $1/3$ and mean at least $1/3$.
For remaining denominators $q\mid189$, ten has order dividing
six. The complete finite check for (3) is
```python
for n in range(1, 190):
    assert sum(9 * ((n * 10**j - 1) % 189 + 1) for j in range(6)) >= 6 * 189
```
For the background digits prime to three, both $u$ and $v$ have
3-adic valuation $-2$. In the prefix expression for $T_j$ the
constant term has valuation $-4-v_3(hk)$, strictly smaller
than all others. Hence $a\ge4$ throughout.
When the power of seven is 49, $9\cdot3/7>34/9$ suffices.
For $a\ge5$ and $b\le1$ use $10^{2\cdot3^{a-4}}$ instead,
giving increments generating the subgroup of order nine and
mean of $\theta_j$ at least $4/9$. For $a=4$ and $b\le1$
the following calculation gives the minimum $34/9$ over the
combined possibilities (use denominator $567$ also for $81$).

~~~python
for n in range(1, 568):
    if n % 3:
        assert 81 * sum((n * 10**j) % 567 for j in range(18)) >= 34 * 18 * 567
~~~

Indeed the period divides 18. This proves the claimed stronger
bound. For the stated endpoint loops
and jumps the denominator is a product of powers of two and
five, giving $\theta_j=1$ after the fixed initial positions.

Discarding initial positions and incomplete periods in each
gap costs $o(X)$, because there are $o(X)$ gaps. Positive
$T_j$ are at least $\theta_j$. Consequently
$9\sum_{0\le j<X}T_j\ge cX-o(X)$. The linear terms in this sum
cost $o(X)$ by the geometric series and sparsity. For the
convolution each $r_i$, $i\le X$, has weight at most one,
while $r_{X+s}\le A(X)+s$ for $s\ge1$ has weight at most
$10^{1-s}$. This proves (1).

## From a lower bound at every scale to repeated differences

For $S=A,B$ let $w_S(j)$ count markers $a\in S\cap[1,N]$
with $a+1\le j\le a+H$. Write $L_S$ for the sum on the left
of (2) before the maximum. Sliding the window gives
$$
     \|w_S\|_2^2=H\big(S(N)+2L_S\big).
$$
The integer kernel $1/(i+j)$ for $i,j\ge1$ has operator norm
at most $\pi$. Indeed
$\sum_{j\ge1}j^{-1/2}/(i+j)\le\int_0^\infty t^{-1/2}/(i+t)\,dt
=\pi i^{-1/2}$ by monotonicity, and weighted Cauchy–Schwarz
with the same weights on both sides proves the bound. Therefore
$$
 \pi\|w_A\|_2\|w_B\|_2
 \ge\sum_{i,j\ge1}\frac{w_A(i)w_B(j)}{i+j}
 \ge H^2\sum_{s\le N}\frac{r_s}{s+2H}
 \ge(c-o(1))H^2\log(N/H).
$$
The last inequality is partial summation using (1) for
$H\le s\le N$.

We may assume $L_S=O(H\log(N/H))$ for both streams since
otherwise the desired lower bound already holds. As the
support has length at most $N+H$,
$$
       H^2S(N)^2\le(N+H)H(S(N)+2L_S).
$$
This gives $S(N)=O(N/H+\sqrt{N\log(N/H)})=o(H\log(N/H))$.
The norm formula now gives (2).

There is a useful asymmetric version. Take
$H=\lceil\sqrt N\log N\rceil$ and let $M_S$ be the maximum
of $R_S(d;N)$ for $1\le d<H$. Then
$$
     M_A M_B\ge \left(\frac{c^2}{4\pi^2}-o(1)\right)(\log N)^2.   \tag{4}
$$
In particular **if one marker set is Sidon, a distance in the other
stream occurs at least on the order of the square of the logarithm**.
The two maximizing distances in (4) need not agree.
Indeed $M_S\ge1$ eventually by any fixed pair and
$2L_S\le HM_S$. The support inequality gives
$S(N)=O(N/H+\sqrt{NM_S})=o(HM_S)$, so
$\|w_S\|_2^2\le(1+o(1))H^2M_S$. Substitute into the same
kernel bound.
