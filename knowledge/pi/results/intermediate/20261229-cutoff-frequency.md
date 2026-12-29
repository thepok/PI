# A small first cutoff harmonic and correlation at an irrational frequency

**Label** — proof sketch with an exact finite check. Use the actual
Salikhov observations $A_n=\lfloor 10^{m_n}y_n\rfloor\bmod100$ of
[cutoff rotations](20261229-cutoff-rotations.md) and its amplitude
bound sharpened in [cutoff score](20261229-cutoff-score.md). Put
$e(x)=\exp(2\pi i x)$, $m_n=\lfloor n\omega\rfloor$. For a finite
interval $I=[N,N+L)$ of nonnegative integer indices set
$$
   S_1(I)=\frac1L\sum_{n\in I}e(A_n/100),\qquad
   J=[m_N,m_{N+L}).
$$
Use one-based fractional digits $d_m$ of $\pi$, padded arbitrarily
before position one. Write
$$
   C_J(\xi)=\frac1{|J|}\sum_{m\in J}d_m e(m\xi).
$$

Here $\omega=\log_{10}(\Lambda/|\alpha|)$ and
$\tau=\arg(\alpha)/(2\pi)$ for the large real and upper half-plane
roots $\Lambda,\alpha$ in [grid words](20261228-grid-words.md).
The indices $j,k$ below are integers.

Suppose only three decimal pairs recur in $\pi$. On **every
sufficiently long** interval satisfying $|S_1(I)|\le 0.10$ one has
$$
    \max_{\substack{|j|<10^7,\ |k|\le8\\(j,k)\ne(0,0)}}
        \left|C_J\left(\frac{j+k\tau}{\omega}\right)\right|
                      >10^{-6}.                               \tag{1}
$$
All the listed frequencies are irrational. In particular along any
sequence of qualifying intervals of lengths tending to infinity one
can pass to a subsequence and use **one fixed frequency**.

On a further common subsequence there are two fixed distinct left
pair labels, two fixed distinct right pair labels, a positive
constant $\eta$ and a syndetic set of positive lags such that, for
**each fixed lag** in the set, all four links have limiting frequencies
at least $\eta$ among starts in $J$. Syndetic means bounded gaps.
The set, labels and constant may depend on the subsequence. There
is no uniform convergence assertion over all the lags.

Thus a small first harmonic alone forces either a fourth recurrent
pair or these two restrictions. By contrast the
[two-harmonic estimate](20261229-cutoff-score.md) can exclude three
pairs directly when both harmonics are small together. We do not
establish smallness at unbounded lengths, nor rule out the
irrational frequency in (1). In particular the individual-character
counterexamples of the score note do not contradict this result.

## Sampling the full decimal positions

Write the eventual digits as $a_0+\sigma h b_m$, with $\sigma=\pm1$,
$1\le h\le9$ and $b_m\in\{0,1\}$ indicating the isolated digit.
Thus $b_{m-1}b_m=0$ on a tail. Any fixed finite initial exceptions
cost $o(1)$ in the interval means below. Reflect for $\sigma=-1$,
so the loop digit becomes $a=9-a_0$ and the readings become
$\widetilde A_n=99-A_n$ in that case. Otherwise take $a=a_0$ and
$\widetilde A_n=A_n$. This preserves the modulus of the harmonic.

The [signed asymptotic](20260906-salikhov-mod5-support.md#signed-asymptotic-for-the-actual-integral)
gives $10^{m_n}(\pi-y_n)=H(n)+O(1/n)$ with
$$
    H(n)=K10^{-\{n\omega\}}\cos(2\pi(n\tau+\psi)),\qquad
    7<K<10.6,\quad 5<\omega<6,\quad 0<\tau<0.02 .
$$
We take the small root in the upper half-plane. The
[external Four Exponentials result](https://math.mit.edu/~drew/schanuel/#FourExponentials)
suffices for rational independence of $1,\omega,\tau$.
Indeed $\omega$ and $\tau$ are irrational as in
[grid words](20261228-grid-words.md#the-exact-input-and-its-limitation).
If $\omega$ were a rational affine expression in $\tau$, then
$e(\omega)$ would be algebraic since $e(\tau)$ is. Use the two
independent pairs $(1,\omega)$ and $(\log 10,2\pi i)$, noting that
$10^\omega$ is algebraic too. This proves the claimed independence
and also the irrationality assertion in (1).

Set $t=2\pi/100$, $u_m=\{-m/\omega\}$ and $v_m=\{m\tau/\omega\}$.
Then $m=m_n$ for some $n$ exactly when $u_m<1/\omega$, with
$n=m/\omega+u_m$. In that case $\{n\omega\}=\omega u_m$.
On the unit two-torus use the two functions
$$
   F_0(u,v)=\mathbf1_{[0,1/\omega)}(u),\qquad
   F_1(u,v)=F_0(u,v)
   \exp\big(-i\sigma tK10^{-\omega u}
              \cos(2\pi(v+\tau u+\psi))\big).
$$
For $m=m_n$ these take the values 1 and $\exp(-i\sigma tH(n))$.
The full sequence $(u_m,v_m)$ is uniformly distributed on intervals
as their lengths grow, uniformly in the initial position. This
follows by the geometric sum on each nonconstant character and then
approximation for Riemann integrable functions.

Put $r=|J|^{-1}\sum_{m\in J} b_m$. Suppose (1) fails on a sequence
of intervals with $L\to\infty$. For $l=0,1$ put
$W_l(n)=F_l(u_{m_n},v_{m_n})$. For every fixed shift $s\in\mathbb Z$
we will use
$$
 \limsup\left|\frac1L\sum_{n\in I}
              (b_{m_n+s}-r)W_l(n)\right|\le 216\cdot10^{-6}.
                                                               \tag{2}
$$
For intuition, if all the nonzero listed-type Fourier averages
vanish in the limit with no restriction on $j,k$, the left side
is zero. Indeed each nonconstant character of the two phases has
one of those frequencies, shifting the digit index changes only
the phase and a negligible endpoint error, and the constant term
cancels by centering. The following quantitative argument needs
only a finite list.

### An explicit approximation cost

For $F_1$ truncate the exponential in its real phase after degree
eight. The argument has absolute value below $0.67$, so the uniform
error is at most $0.67^9/9!<10^{-7}$ by integral Taylor remainder
on the real line. The truncated expression is a sum of terms with
$0\le n\le8$ of the form
$$
       c_{n,k}\,F_0(u,v)\,10^{-n\omega u}e(k\tau u+kv),
       \qquad |k|\le n,\qquad
       \sum_{n,k}|c_{n,k}|\le e^{0.67}<2 ,
$$
by expanding each power of the cosine. Here $e^{0.67}$ denotes
the real exponential. For $F_0$ alone just use the constant term.

The factor in $u$ of each term, without $c_{n,k}$, has total
variation at most $2+2\pi |k|\tau/\omega<2.21$ on the circle.
The initial jump, monotone decay and final jump contribute two
altogether. Its Fourier coefficient at zero has modulus at most
$1/\omega$, and the coefficient at $j\ne0$ has modulus at most
$2.21/(2\pi|j|)$ by integration by parts. Convolve in $u$ with
the Fejér kernel of order $D=10^7$, having multipliers
$(1-|j|/D)_+$. The resulting trigonometric polynomial has frequencies
$|j|<D$, $|k|\le8$ and coefficient absolute sum below
$$
       2(1/5+2.21(1+\log D)/\pi)<26 .
$$
Its $L^1$ error from the original function is below $10^{-5}$.
Indeed the truncated sum has variation below 5 in $u$ uniformly
in $v$. Translation by $z$ costs at most $5\|z\|$ in $L^1$.
The first absolute moment of the kernel is at most
$(1+\log D)/D$ by integrating
$\min(D,1/(4D\|z\|^2))$ against $\|z\|$.

Apply this approximation to the full average on $J$. The absolute
error is bounded by the orbit mean of the absolute approximation
error, since $|b_{m+s}-r|\le1$. This tends to its integral.
The constant coefficient gives $o(1)$. For every nonconstant
character, $b_{m+s}$ has mean against it of modulus at most
$10^{-6}/h+o(1)$ by the failure of (1), the affine digit formula
and the geometric sum. Centering costs $o(1)$ too. Multiplying
by $|J|/L\to\omega<6$ gives (2) from
$6(10^{-5}+26\cdot10^{-6})=216\cdot10^{-6}$. The sign of $j$
in the character of $u$ is immaterial.

## Projection using only the marker indicator

At $m=m_n$ put
$$
 T_m=10h b_{m-1}+h b_m,\qquad R_m=h\sum_{s\ge1}10^{-s} b_{m+s},
 \qquad \delta=10h/99 .
$$
The true two-digit integer with its fractional continuation,
after reflection as needed, is $11a+a/9+T_m+R_m$ modulo 100.
After subtracting $11a+a/9$ and adding $1/2$, the reading
$\widetilde A_n$ differs modulo 100 from
$T_m+R_m-\sigma H(n)$ by at most $1/2+O(1/n)$. Under reflection
the floor remainder becomes one minus the old remainder,
so the same bound holds even at integer boundaries.

The prohibition of consecutive markers gives the pointwise upper bound
$$
    R_m\le R_m^+=\delta(1-b_m)+(\delta/10)b_m .
$$
Put $\epsilon=216\cdot10^{-6}$. Along the sequence in (2), after
passing to a subsequence we may suppose $r$ tends to a limit
$r_*\in[0,1/2]$. Applying (2) with $l=0$ to each shifted marker
gives
$$
 \limsup\frac1L\sum_{n\in I}(R_{m_n}^+-R_{m_n})
       \le \delta(1-2r_*)+(0.9\delta+h/9)\epsilon .            \tag{3}
$$
Here $0.9\delta+h/9=2\delta$. For the infinite sum first truncate
at a fixed shift and then let it tend to infinity. The one-sided
bound is important. It makes the main error vanish at marker
density $1/2$.

Put $z_0=\exp(it\delta)$, $z_1=e(h/99)$, $z_2=e(10h/99)$.
For every late $m$,
$$
  \exp(it(T_m+R_m^+))
     =z_0+(z_1-z_0)b_m+(z_2-z_0)b_{m-1}.
$$
The uniform limiting mean of $W_1$ is real and equal to some
$\Phi\ge 1-t^2 K^2\cdot0.99/(8\log10)>0.976$ by symmetry and
$\cos x\ge1-x^2/2$. Apply (2) with $l=1$ to the last display.
The resulting mean, after weighting by $W_1$, differs from
$$
   \Phi\big((1-2r_*)z_0+2r_*\cos(\pi h/11)\exp(i\pi h/9)\big)
$$
by at most $(2+t(h-0.9\delta))\epsilon+o(1)$ in modulus.
The floor cost is at most $t/2+o(1)$. The replacement of $R_m$
by $R_m^+$ costs at most $t$ times (3). The combined coefficient
of $\epsilon$ is at most $2+t(h+h/9)<2.7$.

Project onto the angle $\phi$ specified in the check below. Both
endpoint projections before the error are positive. As the main
terms including the loss $t\delta(1-2r_*)$ are affine in $2r_*$,
we get
$$
 \begin{split}
 \liminf |S_1(I)|\ \ge\
    \min\{&0.976\cos(\phi-t\delta)-t\delta,\\
          &0.976\cos(\pi h/11)\cos(\pi h/9-\phi)\}
                    -t/2-2.7\epsilon >0.10 .
 \end{split}
$$
This contradicts the choice of intervals and proves (1). Only
the Fourier coefficients of single digits were used, with no
independence assumption on digit blocks.

For the following rational check use
$3.141592653589793<\pi<3.141592653589794$ and $\log10>2.302$.
These follow, for instance, from Machin's formula and the
arctanh series for $\log10=2\operatorname{arctanh}(9/11)$.
The Taylor error allowance includes the angle approximation. Run
with `python workflows/experiments/pi_cutoff_frequency.py`
and assertions enabled.


## From a fixed frequency to a syndetic set of lags

Take a subsequence with the same frequency $\xi$ in (1), possible
because the list is finite. On the compact two-sided decimal shift
with left shift $T$ take a further subsequence on which the empirical
probabilities
$$
                 \mu_J=\frac1{|J|}\sum_{m\in J}\delta_{T^m d}
$$
converge weakly to $\mu$. Here $d$ is the padded digit sequence, with
$(T^m d)_0=d_m$. Telescoping gives invariance. Every cylinder
frequency converges along this one subsequence, since cylinders
are clopen. The limit is supported on sequences using just the
three allowed edges. Each forbidden edge has zero frequency at
each fixed offset, and the set of offsets is countable.

The limit cannot be supported on periodic sequences. Indeed for
any fixed $p>0$, shifting the original Fourier sum through
$0,\ldots,p-1$ and applying the triangle inequality gives
$$
   10^{-6}\le \int
       \left|\frac1p\sum_{j=0}^{p-1}x_j e(j\xi)\right|\,d\mu(x).
$$
The endpoint error before the limit is $O(p/|J|)$. For each
periodic $x$ the integrand tends to zero as $p\to\infty$ by
irrationality of $\xi$, and it is always bounded by nine. Thus
nonperiodic sequences have measure at least $10^{-6}/9$.

By recurrence for a probability-preserving shift, almost every
sequence returns infinitely often to each cylinder containing it.
Every word on such a sequence recurs arbitrarily far to the right,
by using cylinders at all integer offsets. Almost surely each such
word has positive cylinder measure as well, by removing the
countable union of null cylinders. Choose a nonperiodic sequence
with these properties. Its right tail cannot be eventually
periodic, since any discrepancy from that period anywhere on the
two-sided sequence would recur on the right. All three pair labels
must occur. A proper subset of the two crossings and one loop
cannot carry a non-eventually-periodic tail.

By [fixed rectangles](20261229-fixed-rectangles.md), some positive
lag $s$ admits a rectangle on this sequence. Indeed, if only finitely
many lags admitted rectangles, the sequence would have a background
of period $p=1,2$ or $3$ except at clusters of bounded size with
separations tending to infinity, allowing changes of phase.
Positions of discrepancies from period $p$ would then be confined
to bounded neighborhoods of the clusters. If there are infinitely
many such positions, choose two of them on the right farther apart
than the bound on neighborhood diameter. Their joint finite pattern
could not recur arbitrarily far to the right. Finitely many such
positions would give eventual periodicity. This excludes all three
alternatives.

Let $E_i$, $1\le i\le4$, prescribe each of the four links at
positions $0,s$ on the two-sided shift, using the same two left
and two right labels. Each has positive $\mu$-measure by the
choice of sequence. Put $E=\prod_i E_i$, $\nu=\mu^{\otimes4}$,
$U=T^{\times4}$ and $\beta=\nu(E)>0$. The set
$$
      \mathcal R=\{t\ge0:\nu(E\cap U^{-t}E)>\beta^2/2\}
$$
is syndetic. Indeed any set of $m$ nonnegative integers whose
positive pairwise differences avoid $\mathcal R$ satisfies
$m^2\beta^2\le m\beta+m(m-1)\beta^2/2$ by applying Cauchy to
the sum of the corresponding translates of $\mathbf1_E$.
Thus there is a finite maximal such set. Every integer above its
maximum differs from one of its members by an element of
$\mathcal R$, giving bounded gaps.

For each $t\in\mathcal R$ the product of the four probabilities
$\mu(E_i\cap T^{-t}E_i)$ exceeds $\beta^2/2$, so each factor does.
The corresponding link with the same labels at lag $s+t$ contains
this intersection. Take $\eta=\beta^2/2$ and lags $s+\mathcal R$.
Cylinder convergence gives the claimed common limiting frequencies,
also when requiring the two pairs to lie inside $J$, since each lag
is fixed before taking the limit.
