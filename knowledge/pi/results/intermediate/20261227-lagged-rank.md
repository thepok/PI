# Polynomial Hankel rank for quadratic digit differences

**Label** — `proof sketch`, under Anderson's Theorem 4 as used in the
[common-multiplier argument](20261227-common-multiplier.md).
Write $d_n$ for the fractional digits of $\pi$ in a fixed base $b$,
indexed from zero. Fix $0<\delta<\beta<1$ and $0<\theta<\beta$.
Set
$$
 L=\lceil N^\delta\rceil,\quad R=\lfloor N^\beta\rfloor,\quad
 D=\lfloor N^\theta\rfloor,\quad I=[L,N-R-D),\qquad
 G(N)=\frac{(\log N)^{3/2}}{\log\log N}.
$$
For every sufficiently large $N$ and every prescribed complex $h\ne0$
there are $\gg_{\delta,\theta,\beta}G(N)^2$ distinct lags $L\le r\le R$
such that, with $f(x,y)=(x-y)^2-h(x+y)$,
$$
 \operatorname{rank}_{\mathbb C}
 \left(f(d_{n+j},d_{n+j+r})\right)_{n\in I,\ 0\le j<D}
 \ >\ (D/241)^{1/3}.
 \tag{1}
$$
The lags may depend on $h$, which itself may vary with $N$. With
$h$ real the same bound holds over $\mathbb R$. On a three-pair
tail with loop $a$ and isolated digit $a+h$, the stream for $r=1$
would be the constant $-2ha$. This result concerns moving lags.

In particular there is **full column rank** at width
$k=\lceil(D/241)^{1/3}\rceil$ on these lags if the start interval
is enlarged to $[L,N-R-k)$. Indeed a dependence of those $k$
columns would translate to $D-k+1$ independent dependences among
the $D$ columns on $I$, by distinct leading offsets. This would give
rank at most $k-1$, impossible. Taking $\theta$ sufficiently close
to $\beta$ gives full rank at every width $N^\tau$ with fixed
$0<\tau<\beta/3$. Subtracting a fixed constant from $f$ costs at
most one in the rank bound (1).

## Extracting a geometric sequence

If a sequence $M(t)$ with $M(0)\ne0$ has a Hankel matrix
$(M(t+j))_{-D\le t<T+2D,\ 0\le j<D}$ of rank $\le m<D$, then
some linear combination of $M(t),\ldots,M(t+m-1)$ agrees with
$\lambda^t$ on $0\le t<T+D$, for some complex $\lambda\ne0$.
Indeed a dependence of the first $m+1$ columns, trimmed of initial
and final zeros, gives a recurrence of order $1\le p\le m$ with
both end coefficients nonzero on this interval. A one-term relation
is impossible since the range includes $M(0)$ in every column.
The recurrence extends the sequence to all integer times in both
directions, agreeing with the original on $[0,T+2D)$. On the span
of its translates the shift is invertible, and the first $p$
translates span by the recurrence. An eigenvector is a nonzero
geometric sequence. Rescale its initial value to one.

## Seven digit streams

Choose seven ordered origins $p_1<\cdots<p_7$ and use the streams
$d_{p_i+t}$, denoted in order by $X,Y,Z,A,B,C,E$. Suppose that

* $X$ has Hankel rank $D$ with $T$ starts $0\le t<T$ and $D$ columns,
* $A(0)\ne B(0)$ and $C(0)\ne E(0)$,
* for pairs of distinct streams, even after shifting each origin by
  any integer in $[0,D]$, their lags lie in $[L,R]$ and their earlier
  starts for $-D\le t<T+2D$ lie in $I$.

Suppose all these lags fail (1), and put $s=\lfloor(D/241)^{1/3}\rfloor$.
Thus each sequence $f(P,Q)$ from such a pair has Hankel rank
$\le s$ on these starts with $D$ columns. Ranks of pointwise sums
are subadditive and ranks of pointwise products submultiplicative,
by expanding each matrix in rank-one matrices.

Put $u=A-B$, $v=C-E$ and $M=uv$. The identity
$$
 -2(P-Q)(J-K)=f(P,J)-f(P,K)-f(Q,J)+f(Q,K)
$$
gives rank at most $4s$ for $M$. Shift the last four origins
together by any $0\le j<D$, keeping $X,Y,Z$ unchanged. With
$u_j(t)=u(t+j)$ and similarly for $v,M$, for any two distinct
$P,Q$ among $X,Y,Z$ we have
$$
 hM_j(P+Q)=[u_j(P-Q)][v_j(P-Q)]-M_j f(P,Q).
$$
The bracketed terms have ranks at most $4s$ by the same identity.
Consequently $M_j(P+Q)$ has rank at most $20s^2$. Combining
the three pair sums gives rank at most $60s^2$ for $M_j X$.
All these bounds apply on the smaller range $0\le t<T$ as well.

Since $M(0)\ne0$, the preceding geometric-sequence argument gives
rank at most $240s^3$ for $\lambda^t X(t)$ there. But multiplying
by $\lambda^t$ merely rescales the rows and columns of the Hankel
matrix by nonzero factors, so $D\le240s^3$, impossible.

## Many distinct lags

Take seven disjoint exponent ranges $(a_i,e_i)$ strictly between
$\max(\theta,\delta)$ and $\beta$, in increasing order and with
fixed positive spacings. In each apply the
[three-scale packing construction](20261227-many-lags.md#blocks-at-three-scales)
at endpoint $\lfloor N^{e_i}\rfloor$ and parameter $N^{e_i-a_i}$.
This supplies $\gg_{\delta,\theta,\beta}G(N)$ disjoint $24U$ intervals
in each range, with lengths $\gg N^{a_i}$, and affine span through
width $D$ on each interval. Keep every other interval to give gaps
$\gg N^{a_i}$ and retain the same number $H\gg G(N)$ in each range.
Choose one interval in each range. Use its left endpoint as origin,
except for $B,E$, where nonconstancy lets us choose a digit
different from the preceding partner. For $X$ take the whole first
interval of starts, so $T$ is its length.

The three conditions hold for all large $N$. Every seven-tuple
of intervals therefore supplies a successful lag between two of the
selected intervals, with the two origins adjusted by at most $D$.
For each fixed pair of ranges such a lag allows at most two pairs
of intervals.
Indeed different later intervals have gaps larger than the entire
earlier range plus $2D$. To ensure uniqueness for the earlier
interval as well, choose in advance two positions of different
digits in every interval, allowing only those two choices of origin
(the left endpoint and one other). In a fixed later interval with
a fixed origin choice, the earlier intervals have gaps greater
than $2D$, so at most one earlier interval can work. Thus a lag
accounts for at most $2\binom72 H^5$ tuples, giving (1).

## A common set of lags for one sign

For every fixed $0<\tau<\beta/(b^2+2b-3)$, there are
$\gg_{b,\delta,\beta,\tau}G(N)^2$ lags on each of which the
matrix in (1), at width $k=\lfloor N^\tau\rfloor$, has full rank
**simultaneously for all real $h>0$**. Another such set works for
all $h<0$, using minimum digits in place of maxima below. In that
case $f(x,m)$ is strictly increasing on $x\ge m$ and $f(m,m)$
is again the unique minimum on the restricted digit square.

Put $a=b(b+1)/2$ and choose
$\max(\theta,(2a+b-3)\tau)<\theta'<\beta$. In this proof use
$\theta'$ in place of $\theta$ in the definitions of $D,I$ and
in the packing. Full column rank on the shorter row interval
implies it on the original one. Use $2b+1$ exponent ranges as above. Pack
intervals of $32U$ at the same order of count and keep every other
one. In each interval take its central $24U$ starts and then enlarge
this block $b$ times by $\lfloor 3U/b\rfloor$ positions on each
side. At some step the maximum digit stays the same. Record this
digit $m$ and an occurrence before that enlargement. Thus its
neighborhood of radius $\lfloor 3U/b\rfloor$ has all digits $\le m$,
as does the central block. By pigeonholing within ranges and then
across ranges, three ranges have the same $m$ in $\gg_b G(N)$
intervals each.

For a triple of these intervals use $X$ on the first central
$T=24U$ starts and $A,B$ at the recorded origins of the other two.
The later neighborhoods contain all shifts from $-D$ to
$T+4D$ by separation of the scales. In the first interval use
only $0\le t<T-D$ when testing the rank of $X$, so its sampled
digits stay in the central block. These starts still give rank $D$
since the common-multiplier proof uses only the first $13U$ starts.

Suppose the lag between $A,B$ and each lag between $X$ and
$A_j(t)=A(t+j)$, $0\le j<D$, admit respective choices of $h>0$
with rank less than $k$. A dependence of the $k$ columns translates
to $D-k+1$ dependences on the sampled rows using $D$ columns,
since all origins have room for the extra $D$ shifts within $I$.
Thus each of these streams has rank $\le k$ there, including with
the longer start range $-D\le t<T+2D$ for the pair $A,B$.

For its own positive coefficient, $f(A,B)$ attains its unique
minimum over digits $\le m$ at $A=B=m$. Interpolating on at most
$a$ values makes $J=\mathbf1_{A=B=m}$ a polynomial of degree at
most $a-1$ in this stream. It has rank at most $a k^{a-1}$, and
$J(0)=1$. On $J(t+j)=1$, the value $X(t)$ is a polynomial of
degree at most $b-1$ in $f(X,A_j)$, since $x\mapsto f(x,m)$ is
strictly decreasing for $x\le m$ for every positive coefficient.
The polynomial may depend on $j$. Thus $J(t+j)X(t)$ has rank at
most $ab k^{a+b-2}$ for every such $j$. Extracting a geometric
sequence from $J$ as before gives
$$
 D\le a^2 b\, k^{2a+b-3}=o(D),
$$
impossible. The same count of triples per lag proves the result.

## Squared differences alone

For $h=0$ a different argument gives full rank at width
$k=\lfloor N^\tau\rfloor$ with $0<\tau<\min(\beta/2,1/b)$, using
the starts $[L,N-R-k)$. Again there are $\gg_{b,\delta,\beta,\tau}G(N)^2$
such lags. The argument also covers any fixed rational-valued function
$$
 f(x,y)=g(x)+h_0(y)+cxy,\qquad c\ne0,
$$
on the digit square, replacing $b$ in the exponent by the number
of possible values of $f$. In particular the unshifted product
$xy$ is allowed with that adjustment.

If full rank fails, the same trimmed recurrence on the interior
interval $[L+k,N-R-k)$ has order less than $k$. A one-term
dependence gives the zero sequence there. Otherwise extend by
the recurrence to both sides, over the rationals. If the alphabet
has $a$ values, the degree-$a$ polynomial vanishing on them gives
an identically zero sequence on this extension. Indeed the translates
of that polynomial in the sequence lie in a space of dimension at
most $(k+1)^a$ by expanding products of the translates. They therefore
satisfy a recurrence with nonzero end coefficients of order at most
$(k+1)^a=o(N)$. Their vanishing on the interior forces vanishing
everywhere. The extension stays on the finite alphabet, so repetition
of a recurrence state makes it periodic.

All such rational periodic sequences share **one** annihilating
polynomial $P$ of degree $O_\epsilon(k^{2+\epsilon})$, with nonzero
constant coefficient. Indeed the minimal recurrence divides a
polynomial $z^m-1$, and its rational irreducible factors are
cyclotomic polynomials of degree $\varphi(j)\le k$. Use the product
of all such cyclotomic polynomials. For every $\xi>0$ the product
formula gives $\varphi(j)\gg_\xi j^{1-\xi}$, since
$1-1/p\ge p^{-\xi}$ except for finitely many primes. Thus there
are $O_\epsilon(k^{1+\epsilon})$ possible orders.

Choose $\max(\delta,2\tau)<\lambda<\beta$ and $\epsilon$ small
so $\deg P+1<N^\lambda$. Pack three exponent ranges as above,
all above $\lambda$. In the first interval let $i$ vary over
every start. In the next two choose origins $j,j'$ with distinct
digits as before. If all lags $j-i,j'-i$ had deficient rank,
applying the common recurrence $P=\sum_l p_l z^l$ at start $i$
and subtracting would give, for every $i$ in the first interval,
$$
 0=\sum_l p_l\left(h_0(d_{j+l})-h_0(d_{j'+l})
               +c\,d_{i+l}(d_{j+l}-d_{j'+l})\right).
$$
All these starts lie in the interior, and the coefficient at
$d_i$ is nonzero. This contradicts affine span on the first
interval. The same counting with three ranges proves the claim.
