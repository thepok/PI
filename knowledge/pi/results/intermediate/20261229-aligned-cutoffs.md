# Diversity of consecutive observations on moving Salikhov cutoffs

**Label** — proof sketch. Use the actual rational approximants
$y_n=-a_n/b_n$, $\omega=5.87027448\ldots$ and $m_n=\lfloor n\omega\rfloor$
of [cutoff words](20261229-cutoff-words.md). Read one symbol from
each rational, at the same offset $d$ from **its own** cutoff,
$$
 D_n(M,d)=\lfloor M\{10^{m_n+d}y_n\}\rfloor.
$$
Write $P(M,d)$ for the number of different length-$k$ words on
these symbols starting at $N\le n<2N$. Take $k\to\infty$ with
$4000k\le\log_{10}N$ and the integer offsets
$$
                         280k\le d\le292k.
$$
For example the largest permitted $k$ makes each exponential lower
bound below a power of $N$. The conclusions are uniform.

* **Two digits.** All but at most six offsets in this interval give
  $P(100,d)\ge c3^k/\sqrt{k}$. In fact any two offsets in the same
  one of six explicit classes give product at least $c9^k/k$ for a constant $c>0$.
* **One bit.** All but at most 120 offsets give
  $P(2,d)\ge \exp(k/1300)$.
* **Every offset.** We have $P(10^6,d)\ge 1.25^k$.
  If at most three adjacent pairs recur in $\pi$, then
  $P(100,d)\ge 5.8^k$ at every offset for large $k$.
  If the word entropy of $\pi$ vanishes, then
  $P(100,d)\ge 99^k$ at every offset for large $k$.

The proof eliminates the common decimal by comparing two or three
observations made at aligned positions. For one offset it instead
charges the complexity of an actual short word of $\pi$.
It does not prove a lower bound at the original offsets $-2,-1$.
Indeed a real with only three recurrent pairs can give all the
unconditional conclusions after translating the rational strings
as in the [second cutoff comparison](20261229-second-cutoff.md).
That comparison does not have the original exact rational recurrence.

## A small-frequency test for a long vector

Write $e(t)=\exp(2\pi i t)$ and $\Delta_j=m_{n+j}-m_n$.
For any finite list of $O(k)$ shifts these increments are constant
on each of $O(k)$ intervals of $\{n\omega\}$. Restrict attention to
one such interval $I$. Let $B=10^{10}$ and consider a nonzero vector
of integers $|h_j|\le B$ supported on $0\le j\le l\le4k$. Then
$$
 R(X)=\sum_j h_j10^{\Delta_j}X^j,\qquad
                  10^{-45l-O(1)}\le |R(\lambda)|\le O(kB),          \tag{1}
$$
where $\lambda=\alpha/\Lambda$ is the nonreal root ratio in
[grid words](20261228-grid-words.md#why-the-threshold-is-exactly-seven).
The upper bound follows from $|\lambda|=10^{-\omega}$.

For the lower bound first rule out zero. Remove the initial monomial
$10^{\Delta_a}X^a$ with $a$ the first nonzero index, leaving an integer
polynomial $V$ whose $j$th coefficient is a multiple of $2^{5j}$.
If $R(\lambda)=0$, then $V=P Q$ for the primitive minimal polynomial
$P$ of that note and an **integer** polynomial $Q$. For a polynomial
$W$ put $\nu(W)=\min_j(v_2(W_j)-5j)$ on its coefficients. It is
additive on products, by substituting $X/32$ and reducing suitably
scaled polynomials modulo two. Since $P_4$ is odd, $\nu(P)\le-20$.
Thus $\nu(Q)\ge20$ and $2^{35}$ divides $h_a=P_0Q_0$, since
$v_2(884736)=15$. This contradicts the frequency bound.
In the nonzero integer resultant of $P,R$, the five other evaluations
include one more small root, two roots of modulus one and two of
modulus $10^\omega$. The product of these five is bounded by
$(10B(l+1))^5 10^{6\omega l}$. The leading coefficient factor is
at most $884736^l$. This proves (1), absorbing a polynomial into
the spare exponential factor.

For $d$ as above put
$$
          Z_j=10^{m_{n+j}+d}(\pi-y_{n+j}).
$$
For each $I$ as above,
$$
 \frac1N\sum_{N\le n<2N}\mathbf1_I(\{n\omega\})\,
                 e\left(\sum h_j Z_j\right)=O(10^{-24k}).          \tag{2}
$$
Indeed the signed asymptotic in
[grid words](20261228-grid-words.md#the-exact-input-and-its-limitation)
gives the phase
$$
 10^{d-\{n\omega\}}\Re\big(c\,e(n\tau)R(\lambda)\big)
                                      +O(kB10^d/N),\qquad c\ne0 .
$$
The frequency $10^d|cR(\lambda)|$ is $\gg10^{100k}$ and less
than $N^{1/10}$ eventually. Apply the
[uniform oscillatory bound](20261228-grid-words.md#a-uniform-oscillatory-estimate)
with exponent $-1/4$. We will also use (2) for
$10^{m_{n+j}+d}(y_{n+j+r}-y_{n+j})$ in place of $Z_j$, for a
common $1\le r=O(k)$. This merely inserts the factor $1-\lambda^r$,
of modulus bounded above and away from zero, in the main term.

## Counting words at every offset

For an arc of length $u$, enlarge by $\delta$ on each side and
convolve the indicator with the Fejér kernel of order $b$. Divide
by $1-1/(2b\delta)$. This majorizes the indicator since the kernel
is at most $1/(4b\|x\|^2)$ away from the origin. Its constant term
is at most $(u+2\delta)/(1-1/(2b\delta))$ and the sum of absolute
Fourier coefficients is at most $3b$ in all uses here.

Write $p(l)$ for the number of length-$l$ words on $\pi$. Given a
$D(M,d)$ word, the interval $I$ and the word of $\pi$ of length
$L=\lceil\omega k\rceil+10$ starting at zero-based position $m_n+d$,
each $Z_j$, $0\le j<k$, is restricted modulo one to an arc of
length at most $1/M+10^{-10}$. Use $b=B$, $\delta=10^{-8}$.
With $M=10^6$ the constant term is less than $1/970000$,
and for $M=100$ less than $1/99.4$.
By (2) the product of $k$ majorants has restricted average at most
the product of those constant terms plus $O((3B)^k 10^{-24k})$.
Thus summing over the words and $O(k)$ intervals gives
$$
     P(M,d)\,p(L)\gg \frac1k
     \begin{cases}
           970000^k & M=10^6,\\
           99.4^k & M=100.
     \end{cases}                                                \tag{3}
$$
In fact the word count on $\pi$ can be restricted to the sampled
starts. Now use $p(L)\le10^L$, or under three recurrent pairs
$p(L)=O(\varphi^L)$ with $\varphi=(1+\sqrt5)/2$, or
$p(L)=\exp(o(L))$ at zero entropy. This proves the every-offset claims.

## Two digits on each of two aligned streams

Partition the offsets by the integer part of $d\bmod\omega$ in
$[0,\omega)$. Take $d>d'$ in the same class and
$r=\lfloor d/\omega\rfloor-\lfloor d'/\omega\rfloor\ge1$.
For every $0\le j<k$ the positions
$$
       p_j=m_{n+j}+d,\qquad q_j=m_{n+j+r}+d'
$$
differ by at most one since $|d-d'-r\omega|<1$.
On each of the $O(k)$ intervals for the increments, knowing both
two-digit words at $n,n+r$ confines
$10^{\max(p_j,q_j)}(y_{n+j+r}-y_{n+j})$ modulo one to an arc of
length at most $11/100$. One of the two decimal cells may be
dilated by ten and the other is unchanged.

Take $b=10^7$ and $\delta=10^{-4}$. The majorant has constant
term below $1/9$. Multiplying its frequencies at any of the positions
by ten still gives allowable frequencies in the difference version
of (2). Thus the restricted proportion giving the two words is
$O(9^{-k})$ on any interval. Counting over both lists of words gives
$P(100,d)P(100,d')\gg9^k/k$, since only $O(k)$ starts need to be
omitted to keep both starting indices in $[N,2N)$. This proves
the asserted bound with at most one exception per class.

## Three aligned streams for a single bit

Partition $[0,\omega)$ into 60 equal parts for the residues.
For $d=d_0>d_1>d_2$ in one part let $r_i$ be the corresponding
differences of the integer quotients as above, with $r_0=0$.
Then $0<r_1<r_2<3k$ and $|d-d_i-r_i\omega|<1/10$.
For any $n$, at least $(0.8-o(1))k$ indices $0\le j<k$ satisfy
$$
          m_{n+j+r_i}+d_i=m_{n+j}+d\quad(i=1,2).                 \tag{4}
$$
Indeed it suffices to have $\{(n+j)\omega\}\in[0.1,0.9)$.
Irrational rotation by $\omega$ visits this interval with the
stated proportion uniformly in the initial point. Use the actual
matches (4), fixed on each interval $I$.

From the matches retain at least $0.11k$ indices so the integers
$$
      2\Delta_j+15(j+r_i),\qquad i=0,1,2
$$
are pairwise at distance at least seven. For fixed $j$ this is automatic.
For fixed $i$ the increment with $j$ is at least 25. Thus for each
of six ordered choices of distinct $i,i'$ at most one other $j'$
can conflict with $j$. Greedy deletion costs at most seven indices per
selection.

At a retained index write $v_i=10^{m_{n+j}+d}y_{n+j+r_i}$.
For fixed bits $b_i$, the three $v_i-b_i/2$ lie modulo one in
the same half-circle. Write $x,y$ for the differences of the last
two from the first, after translation. Put
$$
     f(x,y)=\cos(2\pi x)+\cos(2\pi y)+\cos(2\pi(x-y)).
$$
Then $1+f=4\cos(\pi x)\cos(\pi y)\cos(\pi(x-y))\ge0$ on this
event, using representatives in a common half-circle.
Everywhere $f\ge-3/2$ by expanding $|1+e(x)+e(y)|^2$.
A nonnegative majorant of the event is therefore
$$
       1+2(1+f)\cos^{12}(\pi(x-1/3))\cos^{12}(\pi(y-2/3)).
$$
It has absolute Fourier coefficient sum at most nine, frequencies
bounded by seven in each variable and mean
$1-(22/49)(231/1024)^2<0.978$. Indeed for $\cos^{12}(\pi x)$
the zeroth coefficient is $231/1024$, and each first coefficient
is $6/7$ of this by the binomial formula.

For each nonconstant term in the product expansion the common $\pi$
cancels, and the analogue of $R$ in (1) is
$$
       \sum_j 10^{\Delta_j} X^j
          \big(h_{j1}(1-X^{r_1})+h_{j2}(1-X^{r_2})\big),
               \qquad |h_{ji}|\le7 .
$$
Here a different nonvanishing argument is necessary. Extend $v_2$
to the splitting field so that $v_2(\lambda)=15/2$. Such a choice
exists by conjugacy and the Newton polygon of $P$, whose first side
joins $(0,15)$ to $(2,0)$ and has the index-one point at height 8
strictly above it. Before the integer multipliers, twice the valuations
are precisely the separated numbers above. Nonzero multipliers,
including $h_{j1}+h_{j2}$, have absolute value at most 14 and hence
twice their valuation at most six. There is a unique minimum among
all the terms that are present. This gives nonvanishing.

The resultant bound still works with $l=k-1+r_2<4k$, since
$\Delta_j\le\Delta_{j+r_i}$ and there are at most $3k$ terms.
The upper bound at $\lambda$ and the asymptotic error also persist.
Thus (2) applies with the same saving. On each interval the
proportion of starts producing three prescribed bit words is
$$
        \le 0.978^{0.11k}+O(9^k10^{-24k}).
$$
Allowing all intervals and dropping $O(k)$ boundary starts proves
$$
        \prod_{i=0}^2 P(2,d_i)\gg k^{-1}0.978^{-0.11k}.
$$
Since $-0.11\log(0.978)>3/1300$, at most two offsets per class
can fail the one-bit bound.

## How to interpret these lower bounds

For fixed $k$ one can take arbitrarily large $N$. The offsets in
the statement grow with $k$, and the result also holds jointly in
the displayed range. A bound for the *same* offsets independently
of $k$ would be very different. For instance, exponential complexity
of the original one-bit observations on some sequence of these
scales would imply positive word entropy on $\pi$ by
[the cutoff upper bound](20261229-cutoff-words.md#uniform-control-at-digit-boundaries).
The argument here spends a frequency factor $10^d$ in (2), and
cannot justify that conclusion.
