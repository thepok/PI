# Decimal carries and mixed phases at a fixed lag

**Label** — `proof sketch`, using the cited arithmetic inputs. Put
$x_i=\{10^i\pi\}$, let $d_i$ be the fractional digits indexed from
zero and write $e(t)=\exp(2\pi it)$. For an integer table $f$ put
$$
 F_i(f)=\sum_{j\ge0}f(d_{i+j},\ldots,d_{i+j+D})10^{-j-1}.
$$
Thus the [squared jump](20261227-joint-jump.md) is $Y_i=F_i((a-b)^2)$.
Here $D$ counts the digits after the first one.

## One translation for all the boxes

Fix $\eta>0$ and $t\ge1$. Average over $m$ in any interval of
$M\ge10^{\eta i}$ consecutive integers. Choose integer tables
$g_1,\ldots,g_t$ of width $D+1$ such that $g_j(a,b,\ldots)$ modulo
ten is independent of $a$. Set
$$
 W_{j,i}=F_{i+r-1}(g_j),\qquad r\ge1 .
$$
This includes any integer block mask from start $i+r$, by ignoring
the first argument. In particular at $r=1$ the same list can include
$$
 5(Y_i-x_i),\qquad Y_{i+1},\qquad
 \sum_{n\ge0}\mathbf1_{(d_{i+1+n},d_{i+2+n})=(a,b)}10^{-n-1}
$$
for every pair $(a,b)$. Indeed $5((a-b)^2-a)\equiv5b\pmod {10}$.
Write $W_i=(W_{j,i})_{j=1}^t$, $B=\sum_j\|g_j\|_\infty$,
$\rho=\min(1,\eta)/8$ and
$$
 H=\left\lfloor\frac{\rho i}{32\cdot10^{D+r-1}(9+B)}\right\rfloor.
$$
The tables, $D,r$ may vary with $i$ subject to $H\ge4$.

For all sufficiently large $i$ there is **one** $p\in\{2,5\}$,
depending only on $i$ and these data, such that for every circle arc
$I$, every product $J$ of $t$ circle arcs and every integer $a$,
$$
 \mathbb E_m\big(\mathbf1_I(m x_i+a/p^r)-\mathbf1_I(m x_i)\big)
                       \mathbf1_J(mW_i)=O_t(1/H). \tag{1}
$$
Arcs are half-open. No assumption on the distribution of $mW_i$
is needed. For fixed tables and $r$ the error is $O(1/i)$.
Averaging over the translates gives, uniformly,
$$
 \mathbb E_m\mathbf1_I(m x_i)\mathbf1_J(mW_i)
 =\big(|I|+O(p^{-r})\big)\mathbb E_m\mathbf1_J(mW_i)+O_t(1/H).
$$
For fixed tables and $r=\lfloor\log_{20}i\rfloor$ the difference
from $|I|\mathbb E_m\mathbf1_J(mW_i)$ is
$O_{g,\eta}(i^{-\log_{20}2})$ in absolute value.

More precisely, for all integers $0<|\ell|\le H$ with $p^r\nmid\ell$
and $\|k\|_\infty\le H$ in $\mathbb Z^t$,
$$
 \|\ell x_i+k\cdot W_i\|>10^{-3\rho i},\qquad
 |\mathbb E_m e(m(\ell x_i+k\cdot W_i))|\le10^{-5\eta i/8}. \tag{2}
$$
For those $\ell$ we also have
$|\mathbb E_m e(\ell m x_i)\mathbf1_J(mW_i)|\ll_t1/H$.
At $r=1$ all $\ell$ coprime to ten up to $2H$ are covered directly
with $\|k\|_\infty\le2H$ and lower bound $10^{-\rho i}$.

## Reading the carries backwards

Suppose $a\mapsto f(a,b,\ldots)\bmod10$ is a permutation for
each fixed suffix. Write $C=\|f\|_\infty\ge1$. On a run of $L+1$
consecutive starts with $\|F_n(f)\|<1/11$, the nearest integers $c_n$
satisfy
$$
 c_{n+1}=10c_n-f(d_n,\ldots,d_{n+D}).
$$
Indeed the discrepancy is integral and has modulus less than one.
Each state $(c_{n+1},d_{n+1},\ldots,d_{n+D})$ determines $d_n$
by reduction modulo ten and then $c_n$ by division. Since
$|c_n|\le C/9+1/11$, there are at most
$S=2\cdot10^D C$ states. Index states by $j$ in the run, storing $c_j$ and the $D$ digits starting
at $j$ (none for $D=0$). If $L\ge S$, two of the last $S+1$ states
coincide. Running them backwards gives two equal digit blocks of
length $L-S$ at the first start and a translate by $1\le q\le S$.

In particular, uniformly when $10^D C\le\rho i/16$,
$$
 \|F_i(f)\|>10^{-\rho i}. \tag{3}
$$
Otherwise use $L=\lfloor\rho i/2\rfloor$ and $F_{n+1}\equiv10F_n$
modulo one. We would obtain equal blocks of length at least
$\lfloor\rho i/4\rfloor$ at two starts $\le2i$, contrary to
[Darling's first-repeat estimate](20261227-digit-codes.md).

## Selecting a single prime

First take $0<|\ell|\le2H$, $\|k\|_\infty\le2H$ with
$s=\max(v_2(\ell),v_5(\ell))<r$. Write $\ell=v u$ with $v>0$
supported on 2 and 5 and $u$ coprime to ten. Multiplying the phase by
the integer $10^s/v$ gives, modulo one,
$$
 u x_{i+s}+(10^s/v)\, k\cdot W_i.
$$
At $i+s$ this is a table with $D+r-1-s$ later digits and norm at most
$(10^s/v)(9+B)2H$. It is a permutation in the first digit because
each mask either ignores that digit or has residue independent of it.
Thus (3) applies and
$$
 \|\ell x_i+k\cdot W_i\|\ge (v/10^s)
       \|u x_{i+s}+(10^s/v)\,k\cdot W_i\|>10^{-2\rho i}
$$
for large $i$, since $s=O(\log i)$. If $s=0$ we get the sharper
bound $10^{-\rho i}$. For $k=0$ the same argument with the table
$u a$ works for all $0<|\ell|\le2H$ regardless of $s$.

If neither prime gives the first inequality of (2), there is a bad
mode with first frequency not divisible by $2^r$ and another with
first frequency not divisible by $5^r$. Each is divisible by the other
prime power by the bound just proved. Their **sum** is divisible by
neither, has coefficients bounded by $2H$ and has phase distance at
most $2\cdot10^{-3\rho i}$, a contradiction. This proves the first
bound of (2). The normalized geometric sum is at most the reciprocal of
twice $M$ times that distance, giving the second bound.

In fact one prime works at the common cutoff $H(i)$ throughout
$i\le n\le i+\lfloor\rho i/4\rfloor$ for the same $D,r$ and bound
$B$, even for different lists of tables of those sizes. If there are
two obstructing frequencies at $n_1\le n_2$, propagate the earlier
one to $n_2$ by multiplication by $10^{n_2-n_1}$. Its distance is
at most $10^{n_2-n_1-3\rho n_1}<10^{-2\rho n_2}/2$. Their sum uses
a combined table of norm at most $2H(i) B$ with the required residue
condition. The same contradiction applies.

## Why arcs are allowed

Here are details of the smoothing. On a circle variable $z$ whose
first $H$ nonzero harmonics have expectations bounded in modulus by
$\tau$, any arc indicator can be replaced in mean absolute error
$O(1/H+H\tau)$ by a trigonometric polynomial of degree $\le H$
between zero and one. Convolve with the mass-one multiple of
$(\sin(\pi n y)/\sin(\pi y))^4$, $n=\lfloor H/2\rfloor$.
The normalizing integral is $\asymp n^3$ by the elementary sine
bounds near zero and the bound $\min(n,1/(2\|y\|))^4$ elsewhere.
The normalized kernel has mass bounded below within $1/H$ and tail
$O((H s)^{-3})$ beyond $s$. Convolving the $1/H$ enlargement of
an arc therefore gives an upper bound up to a constant on its
indicator. Integrating gives mass $O(|I|+1/H+H\tau)$ on any arc $I$
since each Fourier coefficient is at most one. Sum the pointwise
error on the $1/H$ neighborhoods of the endpoints and successive
doublings of those neighborhoods, using the cubic tail.

Apply this to $m x_i$ and its translates using the $k=0$ bounds.
For each mask $w=W_{j,i}$ with $\|q w\|>M^{-1/2}$ throughout
$1\le q\le H$, apply it to $m w$ with $\tau=M^{-1/2}$ by the
geometric sum bound. The total error in the products is $O_t(1/H)$.
The difference of translated polynomials for the first variable
has zero Fourier coefficients at multiples of $p^r$.

For every remaining mask fix a reduced $b/q$ with $q\le H$ and
$|w-b/q|\le M^{-1/2}/q$. On each residue class modulo $q$, $m w$
moves in steps of signed size at most $M^{-1/2}$ on the circle.
Membership in its arc changes $O(1+M^{1/2}/q)$ times there.
Cut the full consecutive interval of $m$ at every such change
in any residue class of any remaining mask. This gives
$O_t(H+M^{1/2})$ consecutive pieces. On each, every remaining indicator
is a fixed function of $m\bmod q$, hence exactly
$\sum_{0\le k<q} c_k e(km b/q)$ with $|c_k|\le1$.

Expand all factors on each piece. Replacing some mask frequencies
$w$ by these rationals perturbs any phase in (2) by at most
$t M^{-1/2}$. Its distance is therefore at least
$10^{-3\rho i}/2$ for large $i$. The normalized contribution is
$$
 O_t\left((H+M^{1/2})H^{t+1}10^{3\rho i}/M\right)=o(1/H)
$$
by the geometric sum bound on each piece. This proves (1), and the
same proof with a single allowed exponential in the first variable
gives the claimed bound with $\mathbf1_J$.

## Fixed multipliers on separated windows

The [common multiplier bands](20261227-common-multiplier.md) give
a different quantifier. On **each** packed interval of $24U$ starts,
simultaneously for all permutation tables $f$ and integers $m\ge1$
with
$$
 m\,10^D\|f\|_\infty\le K/2,
$$
some start $n$ has $\|m F_n(f)\|\ge1/11$. The start can vary.
Indeed if every norm were smaller, the first, at $i$, would be below
$10^{-(24U-1)}/11$ by the same integer discrepancy argument.
Write $m=v u$ with $v$ supported on 2 and 5 and $u$ coprime to ten.
Multiply that initial error by the integer $10^s/v$, $s=\lfloor\log_2 m\rfloor$.
This gives $\|u F_{i+s}(f)\|<10^{s-(24U-1)}/11$.
Since $s=o(U)$, apply the carry argument to $u f$ with $L=12U$
and $S\le K\le U/20$. The equal blocks yield a period $q\le K$
on at least $8U$ digits, impossible on the unmarked band. This gives
$\gg G(X)$ disjoint intervals with the assertion, where $K\ge8N/X$
in the linked notation.

These estimates hold on three-pair controls satisfying the cited
arithmetic inputs. On a three-pair tail $9Y_i\equiv99h x_i$ modulo
one, so for $W_i=5(Y_i-x_i)$ we have
$9W_i\equiv45(11h-1)x_i$. The first frequency is a multiple of five.
For $W_i=Y_{i+1}$ the corresponding frequency is $990h$. Neither
(1) nor (2) proves J2 or a fourth recurrent pair.

## A translation in just two pair coordinates

**Label** — `proof sketch`. Keep $\eta,\rho,M,t$ and the box
convention of the mixed phase estimate, taking $t=100$. Put
$$
 X_{cd,n}=\sum_{j\ge0}\mathbf1_{(d_{n+j},d_{n+j+1})=(c,d)}10^{-j-1},
 \qquad Z_n=(x_n,(X_{cd,n})_{0\le c,d\le9}).
$$
Write $e_{cd}$ for the coordinate vector of the indicated pair
in $\mathbb R^{100}$. Set $L=\lfloor\rho i\rfloor$ and
$$
 H_* = \left\lfloor (\rho i/80)^{1/8}/18180\right\rfloor.
$$
For each large $i$ there are **two actual starts** in $[i,i+L)$
with digit pairs $ab,a'b$ where $a\ne a'$. Put
$$
 v=(a-a',e_{ab}-e_{a'b}).
$$
Simultaneously for all $h\in\mathbb Z^{101}$ with sup norm $\le H_*$,
$$
 10\nmid h\cdot v \quad\Longrightarrow\quad
 \|h\cdot Z_i\|>10^{-3\rho i}. \tag{4}
$$
Consequently for every integer $s$ and product $J$ of 101 circle arcs,
$$
 \mathbb E_m \mathbf1_J(m Z_i+s v/10)
 =\mathbb E_m \mathbf1_J(m Z_i)+O(1/H_*). \tag{5}
$$
Only two pair coordinates move, in opposite directions and in the
same column. The translation has order ten in the full torus.

In particular, fix any box on the **98 unaffected pair masks**.
For any digit $d$, the fraction of all samples satisfying that
condition and having first decimal digit $d$ in $\{mX_{ab,i}\}$
is one tenth of the fraction passing the condition, up to $O(1/H_*)$.
Indeed sum (5) over the ten shifts of that digit cell and leave
$x_i$ and $X_{a'b,i}$ unrestricted. This is independence for a
specific digit of a multiplied mask. The two pair labels are found
by the proof, and neither can be prescribed in advance.

### Eight integer combinations suffice

Call the frequencies in the box with
$\|h\cdot Z_i\|\le10^{-3\rho i}$ bad. We can choose eight integer
combinations $h_1,\ldots,h_8$ of bad rows such that for each of the
$10\binom{10}{2}=450$ possible differences $v$ up to sign,
$$
 10\mid h_j\cdot v\text{ for all }j
 \quad\Longrightarrow\quad 10\mid h\cdot v\text{ for every bad }h.
$$
Each combination has sum of absolute coefficients at most $909$.

Indeed for each $p=2,5$ choose a basis of the bad rows modulo $p$
from those rows, of size at most 101. Map each $v$ to the vector of
its pairings with this basis. There is a linear map to $\mathbb F_p^8$
preserving nonvanishing of every nonzero vector on this list. While
the dimension is at least nine, quotient by a line other than the
at most 450 lines through the listed nonzero vectors. Such a line
exists since $(p^9-1)/(p-1)>450$. Iterate and pad by zeros if needed.
Each output coordinate corresponds to a combination of the basis
rows. Combine the two primes coordinate by coordinate, using
coefficients $0,5$ on the basis for two and $0,\pm2,\pm4$ on the
basis for five. These give the required residues and the claimed
bound $101(5+4)$.

Throughout $i\le n\le i+L$, each $h_j\cdot Z_n$ is within
$909\cdot10^{-2\rho i}$ of its nearest integer $c_{j,n}$. Hence
$$
 c_{j,n+1}=10c_{j,n}-h_j\cdot(d_n,e_{d_n d_{n+1}})
$$
by integrality. The table on the right has modulus at most $9090H_*$
since $\|h_j\|_\infty\le909H_*$. Each carry has modulus at most
$9090H_*/9+1/11$. Store the digit $d_n$ and the eight carries. There
are at most $S=10(18180H_*)^8\le\rho i/8$ states.

Two of the last $S+1$ states coincide. Whenever their preceding digits
agree, the preceding states also coincide by the recurrence. Agreement
for $L-S$ steps would give two equal blocks of length $L-S$ at starts
in $[i,i+L]$, excluded by
[Darling's first-repeat estimate](20261227-digit-codes.md).
Thus we encounter distinct preceding digits $a,a'$ followed by equal
states with digit $b$. Subtracting the recurrences modulo ten gives
$10\mid h_j\cdot v$ for every $j$, proving (4).

### Arcs in every coordinate

Apply the smoothing proof above with $H_*$. Each coordinate $w$ of
$Z_i$ either permits smoothing or admits a reduced $c/q$, $q\le H_*$,
with $|\delta|=|w-c/q|\le M^{-1/2}/q$. In the latter case $q$ times
its coordinate vector is bad. Thus by (4) its translation $s v_j/10$
is on the grid of denominator $q$.

Cut the sampling interval at every change of **any** of the
functions $\mathbf1_{J_j}(a c/q+m\delta)$, $0\le a<q$,
testing every integer $m$ for each $a$. This costs
$O(q+M^{1/2})$ pieces per concentrated coordinate. On each common
piece each such indicator is a fixed function on the grid, evaluated
at $m c/q$ or $m c/q+s v_j/10$. Expand in frequencies $0\le k<q$.
Together with the smoothed coordinates the translation therefore
multiplies each coefficient by $e(s h\cdot v/10)$. All bad modes
cancel. Replacing the concentrated coordinates by their rationals
perturbs each remaining phase by at most $101M^{-1/2}$. The geometric
sum estimate on $O(H_*+M^{1/2})$ pieces gives total normalized error
$O((H_*+M^{1/2})H_*^{101}10^{3\rho i}/M)=o(1/H_*)$ in addition
to the smoothing cost. This proves (5).

## A prescribed word subject to simultaneous restrictions

The estimate can force a specified word in a **multiple** of $\pi$
while restricting several other phases. Let $I$ be the base-ten cell
of a word of length $k$, including leading zeros. Assume $2^r\ge10^k$.
Every grid of order $p^r$ has at least $\lfloor p^r/10^k\rfloor$
points in $I$. Consequently (1) gives
$$
 \mathbb E_m\mathbf1_I(m x_i)\mathbf1_J(mW_i)
 \ \ge\ \frac{1}{2\cdot10^k}\mathbb E_m\mathbf1_J(mW_i)-O_t(1/H).
 \tag{6}
$$
This has content even without any lower bound on the complexity
of the individual masks. For example take $1\le m\le M$ and require
every coordinate of $mW_i$ to have distance $<1/Q$ to an integer,
for an integer $Q\ge 3$. Partition $0,W_i,\ldots,MW_i$ into $Q^t$
half-open cubes of side $1/Q$ on the torus. By Cauchy–Schwarz at
least $((M+1)^2/Q^t-(M+1))/2$ unordered pairs lie in common cubes.
Each positive difference occurs at most $M+1$ times. Thus the
half-open box $[-1/Q,1/Q)^t$ has marginal mass at least
$1/(2Q^t)-1/(2M)$. This lower bound also holds in the open box.
For open arcs take limits from inside in (1).

At delay four this applies to any prescribed single digit and any
fixed list of masks and fixed $Q$. For fixed tables, let
$r=\lfloor\log_{20}i\rfloor$. Then $2^r,H\asymp i^{\log_{20}2}$.
Whenever $10^k Q^t=o(i^{\log_{20}2})$ it gives $\gg M/(10^k Q^t)$
hits of **each** word with the simultaneous restrictions, for
all large $i$. The word starts at offset $i$ in $m\pi$. This
does not select $m=1$.

## Both primes are needed

For each $h\in\{2,5\}$ use a decimal $x$ with digits 0 and $h$
and no consecutive $h$'s. Such examples satisfying the first-repeat
input can be obtained by multiplying the [sparse example](20261227-distinct-differences.md)
by $h$, omitting finitely many initial markers if necessary. Indeed
the nonzero differences of two powers in the separation estimate
just acquire the fixed coefficient $h$, and finite initial digits
do not affect sufficiently late shifts. These examples have three
recurrent pairs.

Take a delayed mask $W_i$ recording whether each digit is nonzero
from $i+r$ onward. Then
$$
 W_i\equiv (10^r/h)x_i\pmod1 .
$$
Here $x_i=\{10^i x\}$. Every sample has
$e(m((10^r/h)x_i-W_i))=1$. The first frequency is not divisible by
$h^r$. Thus $p=h$ cannot work in (2) for this input. The other
prime cannot be raised to exponent $r+1$ either. This also precludes
the corresponding uniform arc estimates with vanishing errors,
since approximation of a fixed continuous function by step functions
would imply invariance of this character.

## Finite translation and word checks

**Label** — `experiment`. Run
[pi_mask_translations.py](../../../../workflows/experiments/pi_mask_translations.py)
from the repository root with NumPy. Use $m=1,\ldots,100000$ at
eight offsets from 10 to 4600000 and two delayed masks, the nonzero
indicator and the squared digit jump. At delay one bin all three
phases into tenths. Compute total variation between the empirical
histogram and its translate in the first coordinate, using half
the $\ell^1$ distance. At delay four count each of the ten first
digits of $m x_i$ when each other phase lies in $[-.1,.1)$.

| Input | Translation by $1/2$ | Translation by $1/5$ | Delay-four counts per digit | Zero counts out of 80 |
|---|---:|---:|---:|---:|
| π | .00704–.08696 | .00597–.08235 | 214–597 | 0 |
| 0 or 2 | 1 | 0–1 | 0–20453 | 32 |
| 0 or 5 | 0–1 | 1 | 0–19999 | 13 |

In the finite controls put $h$ only at odd offsets where the
corresponding tracked digit is odd. The script certifies every
bin with integer arithmetic, bounding the scaled omitted tail by
$1$ for digits and indicators and by $9$ for squared differences.
It extends undecided prefixes. Variation one on the forbidden
translation is exact. The other translation can also fail at
this sample size. These checks do not certify an asymptotic cutoff.
