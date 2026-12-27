# Decimal words along short ranges of integer multiples of π

Status: `proof sketch`. The arithmetic input is
[Darling, Theorem B, version 1](https://hexagonmath.org/2612.03455v1).
No Lean replay or priority claim. All logarithms in word lengths below
are base ten. Probabilities on a finite interval of integers are uniform.

## What this gives

Fix $0<\epsilon<1$, $\eta>0$, $A>0$. For every sufficiently large
integer $N$, take **any** interval of $M\ge10^{\eta N}$ consecutive
integer multipliers. Apart from a fraction $O_{\epsilon,\eta,A}(N^{-A})$
of them, the following holds simultaneously for every
$1\le k\le(1-\epsilon)\log_{10}N$ and every decimal word $w$ of
length $k$, including leading zeros:
$$
 \left|\#\{0\le n<N:\{10^n m\pi\}\in I_w\}-N10^{-k}\right|
 \le N^{-\epsilon/4} N10^{-k}. \tag{1}
$$
Here $I_w$ is the usual half-open cylinder. Starts may overlap and
words may extend beyond the last start. The choice of $\eta$ can be
arbitrarily small **before** the limit. The exception set depends
on $N$. The assertion also holds with the same bound on the exception
fraction simultaneously for every translated window of $N$ starts
whose initial position is between $0$ and $CN$ for any fixed $C$.
The implicit constant can then depend on $C$.

For example, most $m$ in $[1,X]$ pass at length
$N=\lfloor D\log_{10}X\rfloor$ for any fixed $D>0$, including
arbitrarily large constants $D$. This statement about a moving family
does not show that any one fixed multiplier passes for infinitely many
$N$, much less that $m=1$ does. The final section gives a separator.

## Joint sampling at boundedly many shifts

Fix $t\ge1$ and $C>0$. Write $\lambda$ for uniform probability on the
circle. For any $0\le n_1,\ldots,n_t\le CN$ and any half-open arcs
$J_1,\ldots,J_t$, put
$$
 f(x)=\prod_{i=1}^t{\bf1}_{J_i}(10^{n_i}x\bmod1).
$$
We claim, uniformly even when some shifts coincide, that
$$
 \left|\mathbb E_m f(m\pi)-\int f(x)\,d\lambda(x)\right|
 \ll 10^{-cN} \tag{2}
$$
for some $c=c(t,C,\eta)>0$. The reference integral uses **one**
uniform starting point. In particular it retains all overlap relations.

Set $\rho=\min(1,\eta)$, $\sigma=\rho/(16t)$ and
$H=\lfloor10^{\sigma N}\rfloor$. For $|h_i|\le H$ put
$u=\sum_i h_i10^{n_i}$. If $u\ne0$, then for all large $N$,
$$
 \|u\pi\|_{\mathbb R/\mathbb Z}>10^{-\rho N/4}.\tag{3}
$$
Indeed, use the fixed list of coefficients $\pi$ repeated as needed
(omit zero terms), integer coordinates $h_i10^{n_i}$, nearest integer
$p$ to $u\pi$, and $S=\{2,5\}$ in Darling's linear forms theorem.
The form is nonzero and the product of prime-to-$S$ parts is at most
$H^t$. The height is at most $10^{(C+2)N}$ for large $N$. Choose the
exponent there to be $\rho/(16(C+2))$. For large heights this gives
a lower bound $10^{-\rho N/8}$. Bounded heights involve finitely
many nonzero forms and are harmless. This use of dependent repeated
coefficients is essential.

For $u\ne0$ the geometric sum over any interval of $M$ integers
thus has normalized absolute value at most
$1/(2M\|u\pi\|)\le 10^{-3\rho N/4}$. For $u=0$ the discrete
and reference integrals agree exactly. By expansion, the comparison
for products of $t$ trigonometric polynomials of degree less than $H$,
each bounded by one, costs at most $(2H+1)^t10^{-3\rho N/4}$.
Each Fourier coefficient is bounded by one.

For completeness let $K_H$ be the nonnegative mass-one Fejér kernel
of degree $H-1$. Its tail outside circular distance $s=H^{-1/2}$
is $O(1/(Hs))$ by the sine bound. Replace each arc indicator by its
convolution with $K_H$. The pointwise error is $O(H^{-1/2})$ except
within $s$ of an endpoint, where it is at most one. Under the reference
law each exceptional event has probability $O(s)$. Under the multiplier
law use the convolution of the indicator of the $2s$-neighborhood
of the endpoints with $K_H$. It is at least $1-O(H^{-1/2})$ on the
exceptional event and has integral at most $8s$. The one-factor
polynomial comparison gives the same $O(s)$ probability bound. Telescope
the product of factors in $[0,1]$ to obtain (2).

## Word counts

Fix $k,w$. Partition the $N$ starts by residue modulo $k$. Within a
class with $n$ starts the word indicators under $\lambda$ are independent
Bernoulli variables of parameter $p=10^{-k}$ because the digit blocks
are disjoint. Denote their sum by $X$. For each fixed integer $r\ge1$,
$$
 \mathbb E_\lambda(X-np)^{2r}\ll_r(np)^r\qquad(np\ge1).
$$
Indeed, terms with an index of multiplicity one vanish. There are at
most $r$ distinct indices in each remaining term, each contributing
at most $2p$ in absolute expectation. Under sampling of $m\pi$,
expanding the same moment and applying (2) to all subproducts changes
the expectation by at most $O_r(n^{2r}10^{-cN})$. Here $c>0$ may shrink
with $r$ and the window bound, but $r$ is fixed independently of $N$.

As $np\gg N^\epsilon/k$, the probability of deviation exceeding
$N^{-\epsilon/4}np$ is $O_r((kN^{-\epsilon/2})^r)$ by Markov's
inequality. Summing the allowed deviations over classes yields (1).
There are at most $O_C(N^2(\log N)^2)$ window, word and class choices.
Take $r>2(A+3)/\epsilon$ to absorb the union bound. This proves the
claim with translated windows as well.

## Why this cannot select the original digits

The same sampling and coverage conclusions hold for almost every
number with independent equiprobable two-digit blocks 11 and 12,
although such numbers have only three possible adjacent pairs.
Here are details to avoid assuming a general period theorem for that
control. Its law $\nu$ is Ahlfors regular of dimension
$d=\log 2/\log 100$ by the masses and lengths of the aligned cells.
For every nonzero integer $u$ and $0<v<1/4$,
$$
 \nu\{x:\|ux\|<v\}\ll v^d.
$$
Indeed the intervals about $j/|u|$ have radius $v/|u|$. For each that
meets the support choose a support point inside. These points are
separated by at least $1/(2|u|)$, so there are $O(|u|^d)$ by the
lower mass bound on disjoint smaller balls. Apply the upper mass bound
on each original interval.

Repeat the proof with $\sigma=d\rho/(16t)$. The probability that
(3) with $x$ replacing $\pi$ fails for some nonzero combination at
level $N$ is $O((CN+1)^t(2H+1)^t10^{-d\rho N/4})$, summable.
Borel–Cantelli and countable choices of positive rational $\eta$,
integer $C,t$ suffice for the whole family by monotonicity of the
domains. Hence the exceptional multipliers can include 1 at every
large scale. In particular one cannot answer the original question
by dropping the averaging over $m$.

## Testing the distinction at finite scales

Label — `experiment`. Run `python workflows/experiments/pi_multiplier_audit.py`
from the repository root with Python 3.10+ and NumPy. We multiply the
tracked decimal digits by each multiplier with integer arithmetic.
For the control, concatenate 11 and 12 according to the parity of the
same tracked digits. This gives a deterministic test sample. Start
at the first fractional digit and count all 100 two-digit words on
12,000 overlapping starts, with expected count 120 for each.

| Range of 2,048 multipliers | Input | All pairs seen | Every count between 60 and 180 | Pairs at first multiplier |
|---|---|---:|---:|---:|
| Starting at 1 | π | 2,048 | 2,048 | 100 |
| Starting at 1 | Blocks 11/12 | 0 | 0 | 3 |
| Starting at $10^{10}+1$ | π | 2,048 | 2,048 | 100 |
| Starting at $10^{10}+1$ | Blocks 11/12 | 0 | 0 | 5 |

For multiplier $m>0$ the carry from an unobserved suffix lies between
0 and $m-1$. The update for digit $d$ sends carry $c$ to
$\lfloor(md+c)/10\rfloor$ monotonically. Iterating from both endpoints
through the guard digits gives the same carry in every run. The code
also checks the word indexing against direct integer multiplication
on small inputs. None of the finite counts determines the asymptotic
exceptional set. In particular the asymptotic claim cannot be applied
with $M$ held at 2,048 while $N$ increases.

## Bounded sums still escape the test

At positions up to $CN$, all positive sums of at most 17 powers of
ten number at most $\binom{\lfloor CN\rfloor+18}{17}$ by counting
multisets with repetitions, including the empty one. This polynomial
count is smaller than the allowed exceptional budget $MN^{-A}$ for
every fixed $A$ when $N$ is large. More decisively, the controls in
[the shifted-block argument](20261227-shifted-blocks.md) pass the
arithmetic input to (2) for the repeated coefficient. The decimal
formed from 11 and 12 still misses the [nine-sum interval](20261227-nine-sums.md#a-sharp-five-digit-target-with-nine-summands)
after every cutoff. The square-position example in the same argument
misses a neighborhood of $1/3$ for **every** bounded number of signed
summands, with the size of the neighborhood depending on the bound.
