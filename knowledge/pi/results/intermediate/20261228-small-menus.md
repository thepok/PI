# Few aligned blocks beyond the two-word cutoff

**Label** — `proof sketch`. Fix an integer base $b\ge2$. For an
irrational $x$ write $B(T,H)$ for the maximum, over $1\le m\le H$,
of the number of distinct length-$m$ blocks at aligned starts $jm\ge T$
in the fractional base-$b$ expansion, with zero-based starts. Count
the **entire tail**, including arbitrarily late blocks. Use natural
logarithms and round $H$ down.

For each of the following choices of fixed parameters there is a
single irrational of irrationality exponent two satisfying the stated
bound at every sufficiently large $T$.

* For an integer $r\ge2$ and $0<c<\log r$,
  $$
    H=\log T\left(1+\frac{c}{\log\log T}\right)
    \quad\Longrightarrow\quad B(T,H)\le r+1 .
  $$
  At $r=2$ this gives **three** blocks past the
  [two-block cutoff](20261228-power-cutoffs.md).
* For $C>1$ and $H=C\log T$,
  $$
                       B(T,H)\le(1+o(1))H^{1-1/C}.
  $$
* A single example works for the entire range
  $1\le H\le\exp((\log T)^{1/10})$, with
  $$
                       B(T,H)\le2+O(H/\log\log T) .
  $$
  In particular $B(T,H)\ll_A H/\log H$ for every fixed $A>1$
  and $H=(\log T)^A$.

Every fixed $m$ has just two recurrent blocks. One may require the
integer Subspace Theorem conclusion over $\mathbb Q(x)[i]$ at infinity,
or over $F(x)[i]$ under the specialization hypothesis in the
[sparse Subspace Theorem note](20261227-sparse-subspace.md) for a
fixed countable real curve-period subfield $F$. No curve-period
representation of $x$ is asserted. The estimates leave open whether
a bounded number of blocks suffices for $H=C\log T$ with fixed $C>1$.

## From allowed positions to words

Number digit positions from **one**, so that the block at start
$jm$ occupies positions $jm+1,\ldots,jm+m$. Use only digits 0 and 1.
In each sufficiently late band $[P,2P)$, $P=2^j$, divide the band into
$j$ equal real intervals. Select one allowed even marker position in
the middle third of each. The largest gap through $X$ is $o(X)$,
and gaps in the tail beyond $T$ are $\gg T/\log T$ by middle-third
spacing. In particular these gaps exceed $\exp((\log T)^{1/10})$. By the
[prescribed-site argument in base $b^2$](20261228-power-cutoffs.md#the-full-joint-estimates),
some choice of 0 or 1 at the allowed positions, with zeros elsewhere,
has all the stated arithmetic properties. A block under consideration
contains at most one marker. Its number of possible words is at most
one plus the number of residue classes of allowed positions beyond $T$
modulo $m$. In both constructions, the latter number is eventually
one for each fixed $m$. Irrationality ensures that both words recur.

## Random sets of residues at the logarithmic scale

For every odd prime $p$ independently choose a uniform subset
$S_p\subseteq\mathbb F_p$ of size $r_p$. For the first bound take
$r_p=\min(r,p)$. For the second put $\alpha=1-1/C$ and take
$$
 r_p=\min\left(p,\left\lceil p^\alpha
                      \exp((\log p)^{-1/2})\right\rceil\right).
$$
Distinguish one residue $a_p\in S_p$, say its least nonnegative
representative, and take $a_2=0$, $S_2=\{0\}$, $r_2=1$.

In the band $[P,2P)$ put $h=H(2P)$. Require a marker $n$ to satisfy
$$
 \begin{aligned}
   n&\equiv a_p\pmod {p^{\lfloor\log_p h\rfloor}}
                                      &&(p\le\sqrt h),\\
   n\bmod p&\in S_p                    &&(\sqrt h<p\le h).
 \end{aligned}                                                    \tag{1}
$$
The first line defines one progression of modulus $W$ with
$\log W=O(\sqrt h\log h)$. Conditions persist in later bands since
the distinguished residue belongs to its original set. For all
$n>T$ use (1) with $h=H(T)$. Each $m\le h$ has at most one prime
factor above $\sqrt h$, to exponent one. The number of residues
modulo $m$ is thus at most $\max_{p\le h}r_p$, giving the required
bounds if all the middle thirds eventually admit markers.

Condition on the small-prime choices. In a given middle third, the
first line leaves $K\gg P/(jW)$ consecutive terms of the progression.
Let $Y$ count those passing the second line, and put
$\rho=\prod_{\sqrt h<p\le h}r_p/p$. Then
$$
                    \mathbb EY=K\rho,\qquad
                    \operatorname{Var}Y\le K\rho.                \tag{2}
$$
Indeed for two indices at difference $d$ the joint probability is
$$
  \prod_{\sqrt h<p\le h}
  \left(u_p+v_p\,1_{p\mid d}\right),\qquad
  u_p=\frac{r_p(r_p-1)}{p(p-1)},\qquad v_p=r_p/p-u_p\ge0 ,
$$
since $W$ is invertible modulo these primes. Expand as a nonnegative
combination of $1_{D\mid d}$. Among distinct ordered indices,
at most $K^2/D$ pairs have $D\mid d$, by summing
$2\sum_{t\ge1}(K-tD)_+$ and bounding by an integral. Thus the
off-diagonal contribution is at most
$K^2\prod_p(u_p+v_p/p)=K^2\rho^2$. The diagonal gives (2).

Use the [prime number theorem with error term](https://cs.uwaterloo.ca/journals/JIS/VOL18/Deleglise/deleglise3.pdf#page=8)
in the form $\vartheta(h)=\sum_{p\le h}\log p=h+O(h/\log^2 h)$
and $\pi_{\rm pr}(h)\sim h/\log h$ for the prime count. In the first case
$$
   \log(K\rho)\ge(\log r-c+o(1))h/\log h.
$$
In the second, the logarithm is at least
$$
  \log P-C^{-1}\vartheta(h)+
  \frac{\pi_{\rm pr}(h)-\pi_{\rm pr}(\sqrt h)}{\sqrt{\log h}}
  -O(\sqrt h\log h+\log j)
  \ \gg_C h/(\log h)^{3/2}.
$$
Both bounds are uniform in the small-prime choices. By (2) the
failure probability in a middle third is at most $1/(K\rho)$.
The sum over $j$ and its $j$ middle thirds converges. Almost every
single system of sets therefore works in every late band.

## Nested cubic polynomials for longer ranges

The second construction makes the reduction modulo **each** large
prime small by composing integer polynomials. Choose independently
$$
    f_i(z)=z^3+a_i z^2+c_i z,\qquad
    0\le a_i,c_i<\lceil\exp(3^i)\rceil,\qquad
    F_s=f_1\circ\cdots\circ f_s ,
$$
with coefficients uniform. The image of
$F_{s+1}$ modulo any prime is contained in the image of $F_s$.

Here is the contraction estimate. For $S\subseteq\mathbb F_p$ of
size $u\ge2$ and coefficients uniform modulo $p$, count the unordered
colliding pairs from $S$ in one cubic. A pair $z\ne w$ collides on
the line
$$
               c+(z+w)a=-(z^2+zw+w^2).
$$
Different pairs give different lines, since the sum and the
right side determine the product and hence the pair. Two such
lines are disjoint or meet once, so the indicators have nonpositive
covariance. Their sum has mean $\binom u2/p$ and variance at most
that mean. Except with probability $O(p/u^2)$ at least half the
mean is realized. A fiber has at most three points, so the drop
in image size is at least two thirds the number of pairs. Thus
$$
                    |f_i(S)|\le u-u^2/(12p)                    \tag{3}
$$
outside that exception. The same failure bound, times at most four,
applies when each coefficient is uniform in an integer interval
of length at least $p$, by bounding its largest residue mass.

In the band $P=2^j$ take
$$
 s=\left\lfloor\frac{\log j}{3\log 3}\right\rfloor,\qquad
 h=\lfloor\exp((\log(2P))^{1/10})\rfloor,\qquad y=j^{1/4}.
$$
For $y<p\le h$ apply the polynomials from the inside out, beginning
with $f_s$ and stopping after $\lfloor s/2\rfloor$ steps. Each
coefficient range here has length at least $p$ for large $j$, as
$3^{s/2}\gg j^{1/6}>\log h$.
As long as the current image size exceeds $100p/s$, a step fails
(3) with conditional probability $O(s^2/p)$. Each success increases
the reciprocal size by at least $1/(12p)$. If the final image still
exceeds $100p/s$, there must have been at least $\lfloor s/4\rfloor$
failures. By conditioning successively and taking a union bound, this
has probability at most
$$
                     2^s (C_0 s^2/p)^{\lfloor s/4\rfloor}.
$$
The remaining outer maps cannot increase the size. Summing this
bound even over all integers $p>y$ gives
$O(2^s y(C_0s^2/y)^{\lfloor s/4\rfloor})$ by integral comparison,
summable over $j$.
Fix one realization for which every large band has
$|F_s(\mathbb F_p)|\le100p/s$ simultaneously for $y<p\le h$.

Take marker candidates $F_s(z)$ with $z$ a positive multiple of
$$
                    W=\prod_{p\le y}p^{\lfloor\log_p h\rfloor}.
$$
They are multiples of $W$ since all constant terms vanish. They
occur in every middle third for large $j$. Indeed $F_s$ is strictly
increasing on $[0,\infty)$ with nonnegative coefficients and degree
$d=3^s\le j^{1/3}$. Its coefficients' sum satisfies
$\log F_s(1)=O(d^2)$ by iterating
$\log f_i(z)\le3\log z+O(3^i)$ for $z\ge1$. If $F_s(z_0)$ is the left
edge of a middle third, then $\log z_0\gg j^{2/3}$, since
$F_s(z_0)\le F_s(1)z_0^d$ for $z_0\ge1$. Rounding $z_0$ up to a
multiple of $W$ increases the value by a factor at most
$(1+W/z_0)^d=1+o(1/j)$ as $\log W\le y\log h=O(j^{7/20})$.

For $T\in[P,2P)$ every later marker retains divisibility by $W$,
and its residue modulo $p$ lies in $F_s(\mathbb F_p)$ by nesting.
For $m\le H\le\exp((\log T)^{1/10})$ supported on primes at most $y$ this gives one
residue. Otherwise use any prime $p>y$ dividing $m$. The allowable
residues modulo $p$ lift to at most $(m/p)100p/s$ residues modulo
$m$. Thus $B(T,H)\le1+\max(1,100H/s)$ as claimed.
