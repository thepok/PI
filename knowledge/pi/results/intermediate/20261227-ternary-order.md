# Primitive returns with the prescribed ternary factor

**Label** — `proof sketch`. Use the one-term estimate (3) of
[Multiplier sampling](20261227-multiplier-sampling.md) on the same
conditional basis. Let $N=2^k$, let $q$ be a positive power of three, and take
$J\ge2$ and $R\ge1$ integral with $(R,30)=1$ and
$\log(qJR)=o(N)$. Write $P=\operatorname{ord}_R(10)$, with $P=1$
when $R=1$.

At all sufficiently large scales there is a start $N\le n<2N$ with
$$
 |qm10^n\pi-p|<1/J,\qquad
 (p,qm)=1,\quad (m,30)=1,\quad
              T=\operatorname{ord}_m(10)\ll PJ.              \tag{1}
$$
In fact $m$ divides $R b$ for some $1\le b\ll J$, and one can insist
$m\ge\sqrt R$ with a change of absolute constant. In particular
the entire ternary factor survives reduction.

For the largest $q=3^a\le2k$, (1) with $R=1$ gives radius
$O(1/\sqrt k)$ while $T\le\sqrt k$, by choosing
$J=\lfloor c\sqrt k\rfloor$ with small absolute $c>0$.
Moreover for **every** prime $P>5$ with $P=o(\sqrt k)$ take
$R=(10^P-1)/9$ and $J=\lfloor c\sqrt k/P\rfloor$. Then
$$
    P\mid T,\qquad T\le\sqrt k,\qquad
    |qm10^n\pi-p|\ll P/\sqrt k .
$$
Indeed $R$ is prime to 30 and each of its prime factors has order
$P$, as order one would force the factor three. At least one survives.
For $P\asymp k^{1/4}$ this gives radius $O(k^{-1/4})$ with a prescribed
prime in the short order in addition to the ternary factor.
The period $q/9$ exceeds $T$ in both examples for large $k$.

## A unimodular pair at one start

Put $M=\lceil C J\rceil$ with $C$ a large absolute constant.
At some start in the interval, $y=qR10^n\pi$ satisfies
$$
             \min_{1\le h\le M}\|hy\|\ge1/(11M).
$$
Indeed the consecutive bad start calculation of
[Rotation spacing](20261227-rotation-spacing.md) would otherwise give
$\|h qR10^N\pi\|<10^{-(N-1)}/11$ for some $h\le M$, violating the
one-term estimate since $\log(MqR)=o(N)$.

Take consecutive continued fraction convergents $p_i/b_i$ to $y$
with $b_1\le M<b_2$. Then
$$
 |b_i y-p_i|<1/M,\qquad b_i\le11M,\qquad
                  |b_1p_2-b_2p_1|=1.
$$
The second bound uses $1/(11M)\le |b_1y-p_1|<1/b_2$.
There are two positive coefficient pairs $(s,t)$ of bounded size
with mutual determinant one in absolute value for which
$$
     b=sb_1+tb_2,\qquad p'=sp_1+tp_2,\qquad
                    (b,30)=1,\quad 3\nmid p'.
$$
Indeed take a first row $(b,p')=(b_1,p_1)+u(b_2,p_2)$.
Modulo each of $2,3,5$ the condition on $b$ forbids at most
one value of $u$ since the determinant is a unit. Modulo three
the condition on $p'$ forbids at most one more. Choose $1\le u\le30$
by the Chinese remainder theorem. Now take the second row to be
$(b_2,p_2)+v(b,p')$ with $1\le v\le30$ chosen by exactly the same
argument. These operations preserve the determinant.

Each of the two rows is primitive and the two integers $p'$ are
coprime by the determinant. Thus one has $(p',R)\le\sqrt R$.
For this row $|by-p'|<1/J$ by the choice of $C$. Set
$g=(p',R)$, $m=bR/g$, $p=p'/g$. This proves all assertions except
the order bound. The kernel of reduction from units modulo $Rb$ to
units modulo $R$ has size at most $b$ by counting lifts. Hence
$\operatorname{ord}_{Rb}(10)\le Pb$, proving (1).

## Keeping an entire long prime-period factor

For prime $P\to\infty$ and $R=(10^P-1)/9$ one can instead keep
**all** of $R$ while paying
$$
           m=Rb,\qquad b\ll JP/\log P,\qquad
                        T\ll JP^2/\log P.                     \tag{2}
$$
For instance $P\asymp k^{1/6}$ allows $J\asymp k^{1/6}\log k$
and $T\le\sqrt k$. Here and in (1) the numerator is primitive.

To prove (2), put $D=\lceil 3\sqrt{P/\log_{10}P}\rceil$ and use
$M=\lceil C JD\rceil$ in the same argument. Prescribe
$(b,p')\equiv(1,1)\bmod30$, so $(s,t)$ belongs to one pair of
residue classes, with no common prime divisor of 30. Among
$1\le s,t\le30D$ at least $D^2/2$ such pairs are coprime for
large $D$. Indeed the number lost to common primes $r\ge7$ is
at most $\sum_{r\le30D,\ r\ge7}(D/r+1)^2\le D^2/6+O(D\log D)$.
For two distinct remaining pairs the determinant is nonzero
and at most $900D^2<P$ for sufficiently large $P$. The transformed
rows have the same absolute determinant. Thus each prime divisor
of $R$, necessarily greater than $P$, divides at most one $p'$.
There are at most $P/\log_{10}P$ such primes. Some row therefore
has $(p',R)=1$, and $(b,p')=1$ by unimodularity. Its error is at
most $60D/M<1/J$ and $b\ll MD\ll JP/\log P$, proving (2).

## How much arithmetic input is needed?

For every irrational input and each fixed $q,R,J$ the construction
works at arbitrarily late starts by the same rotation argument.
A deadline is the extra conclusion for $\pi$. One can get many
timed returns using just
[Zeilberger and Zudilin's bound](https://arxiv.org/abs/1912.06345)
on the irrationality measure of $\pi$.

Specifically, take $q_k$ the largest power of three at most $2k$.
Given a large $k$, hold $J,R$ fixed over the indices
$k,k+1,k+2$, allowing $\log(JR)=o(2^k)$ as before.
At **one of those three indices** $l$, all the conclusions of
(1) hold with $q_l$ and $2^l\le n<2^{l+1}$. The same applies
to (2) in its stated range.

Indeed put $N=2^k$. For either choice of $M$ use $q_{k+2}$
in the well-spaced rotation step and work on $[N,8N)$.
Failure would give an integer $s=h q_{k+2}R10^N$ satisfying
$$
      \|s\pi\|<10^{1-7N}/11,\qquad s=10^{N+o(N)} .
$$
This contradicts $\|s\pi\|>s^{-6.104}$ for sufficiently large
$s$. At a successful start $n\in[2^l,2^{l+1})$ replace
$q_{k+2}$ by $q_l$. The ratio is one or three, so the minimum
distance for the new rotation is at least $1/(33M)$ by the
triangle inequality. This only changes $11M$ to $33M$ in the
bound for $b_2$. The remaining argument is unchanged up to
absolute constants. Each application chooses its own index $l$.

In particular the $R=1$ radius $O(1/\sqrt l)$ at order at most
$\sqrt l$ holds at least once in every three consecutive large
levels, independently of the one-term preprint input. Choose
$J=\lfloor c\sqrt k\rfloor$ with $c$ small enough to allow for
the larger absolute constant.

## Scope

The polynomial accuracy in (1) is far weaker than the unbounded
depth relative to the order cap required in the [period-depth test](20261227-period-depth.md).
For the examples above even the guaranteed length
$\log_{10}(qmJ)$, including the denominator gain, is at most
$O(P+\log k)=o(\sqrt k)$. No occurrence in the original decimal
is inferred. The arithmetic input only prevents an entire bad
interval for the well-spaced rotation.
