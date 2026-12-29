# Logarithmic prescription at the largest prime without GRH

**Label — proof sketch.** The $r=1$ conclusion of
[projected rows](20261229-projected-rows.md) holds unconditionally for
every $7/12<\theta\le1$. For any $\delta>0$ take
$L=\lfloor c\log N\rfloor$ with $c=c(\theta,\delta)>0$ small enough.
Every prescribed **pair** of length-$L$ strings, read across the rows
or both on the first row as in that note, occurs at $\ge N^{\theta-\delta}$
starts in $[N,N+N^\theta]$. The largest prime and both $D$ and its CRT
projector stay fixed across each block. One may require any residue
class of the start modulo $2^u B$ with $B$ odd, $B\le L$ and $0\le u\le L$.
This includes arbitrary binary suffixes of $L$ bits.

## Leaving out one prime

Put $H=400 L$. Use the auxiliary modulus
$$
 Q=4\cdot 2^{10H}B\prod_{3\le s\le C H,\ s\ {\rm prime}}s
$$
with a sufficiently large absolute $C$. Thus $\log Q\asymp_C H$.
By the zero-free region recalled just before
[Thorner–Zaman, Theorem 1.1](https://arxiv.org/pdf/2108.10878#page=1),
there is at most one real zero $\beta\ge1-1/(13\log(3Q))$ among
the Dirichlet functions modulo $Q$, with unique exceptional character.
If there is none put $q=Q$. Otherwise let $f$ be its primitive
conductor. The same zero belongs to the primitive function, and
the [effective case of (1.2)](https://arxiv.org/pdf/2108.10878#page=2)
at exponent $1/2$ gives $f\gg(\log Q)^2$. A real primitive
character has squarefree odd conductor part and two-part at most
8. Hence the product of primes of $f$ outside $2B$ is
$\ge f/(8B)\gg H$. By the prime number theorem one of these
primes $\ell$ is $\ge(\log H)/2$ for large $H$. Put $q=Q/\ell$.
The exceptional conductor no longer divides $q$.

In either case any Dirichlet zero for $q$ near 1 persists on
induction to $Q$, as the extra Euler factors have no zero there.
Thus any exceptional real zero for $q$ lies below
$1-1/(30\log q)$, since $\log q\sim\log Q$. This uniform constant
permits [Theorem 1.1 with Remark 1.3](https://arxiv.org/pdf/2108.10878#page=2),
with main factor 1 and threshold $7/12$.

## A reduced progression of primes

Let $v\in[0,B)$ be the prescribed class modulo $B$.
Choose $a=4v+s_0$ with $s_0$ prime and $.80H\le a\le .90H$,
possible by the prime number theorem. We seek $p=4m-a$ prime.
Use [the two dyadic prescriptions](20261229-projected-rows.md#separating-the-two-dyadic-prescriptions)
with one trial, starting from the required $u$ bits of $m$ and
fixing parity if necessary. The first exponent is $>H$ and the
last $<10H$, so the initial jump suffices even for $L$ digits
at once. Extend the resulting class arbitrarily to $2^{10H}$.

Require $m\equiv v$ modulo $B$ and all odd primes through
$\sqrt{2H}$ except the omitted $\ell$, if any. This preserves $p$
since $s_0$ exceeds $B$ and $\sqrt{2H}$. For odd offsets
$-4L\le a'<a$, $4m-a'$ is now composite whenever $|a'-4v|$
is composite with a non-omitted small prime divisor. The remaining
offsets number $O(H/\log H)$ with absolute constant. Indeed they
have absolute difference from $4v$ equal to 1, prime, or divisible
by the omitted $\ell\ge(\log H)/2$. Assign a separate prime
in $(2H,CH]$ different from $\ell$ to each remaining offset,
requiring $4m\equiv a'$ there. A large enough $C$ suffices by
the prime number theorem. These conditions preserve $p$, since
$0<a-a'<2H$. At all remaining prime powers in $q/4$ extend the
conditions to any class avoiding $4m\equiv a$ at that prime.
The result is one class modulo $q/4$ for $m$ and hence one
reduced class modulo $q$ for $p$.

## Short interval

Use the prime interval corresponding to $N<m\le N+N^\theta/2$,
with upper endpoint $x\asymp N$ and length $h\asymp N^\theta$.
Fix $\epsilon=(\theta-7/12)/3$. By decreasing $c$, ensure
$q\le N^\rho$ with arbitrarily small fixed
$0<\rho<\min(\epsilon,\delta/2)$. Then
$h/\phi(q)\ge x^{7/12+\epsilon}$ eventually. The relative error
in the cited theorem is
$$
 O_\epsilon\left(\exp\left[-\frac{c_\epsilon\log x}
 {\log q+o(\log x)}\right]\right).
$$
Choose $\rho$ small enough that this is below $1/2$ for large $N$.
Thus at least $\gg N^{\theta-\rho}/\log N$ starts work before
discarding the $O(L\sqrt N\log N)$ starts with a proper prime
power in $(4m,4(m+L)]$. This leaves the claimed count. The offset
conditions prevent any prime between $p$ and $4(m+L)$, so $D$
and the largest prime are both fixed throughout the block.

This removes GRH for one prime in this range. The projected
reading retains the integer multipliers of the earlier result.
It gives no prescribed digit of $\pi$ itself.
