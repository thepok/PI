# The total multiplicity of rectangles in every short lag interval

**Label** — proof sketch. Suppose π has just three recurrent adjacent
pairs in a fixed base. In a tail window of N digits starting at O(N),
use n and $F=N/n$ from [short lag intervals](20261229-short-lag-intervals.md). Here n is the first length
at which all contained factors are distinct. Write u for the relabeled
bits with isolated 1s, and P_i for the pair at i, with a=00,b=01,c=10.
For a rectangle at lag s count its multiplicity by the **least** of the
four link counts in the window. Write R_s for the maximum multiplicity,
zero if no rectangle occurs.

Let D be the smaller of the two mismatch counts at periods 2 and 3
inside the middle third of the window. Thus D measures departures from
both short periods. We have D ≫ F and F tends to infinity uniformly by
two-shift separation. In **every interval I of n+2 consecutive lags
in [5,N/16]** the following hold with absolute constants. Within
each assertion one can use a single rectangle type throughout the
interval, possibly different between assertions. Write H_s for the
multiplicity of that type at lag s.

* Its total multiplicity over I is ≫ F.
* For every integer 1 ≤ q ≤ cF, either ≫ log D distinct lags in I
  have H_s ≥ q, or the lags with H_s > 0 number ≫ D/q and have
  total multiplicity ≫ D. The type may depend on q.
* At ≫ log D distinct lags in I we have H_s ≥ max(1,c' D/n).

In particular, if both mismatch counts are proportional to N, one
gets ≫ log N lags each with ≫ F witnesses of every link, in **each**
short interval. Conversely a uniform cap $1\le q\le cF/2$ on the multiplicity at
every lag in I forces $\gg D/q$ distinct rectangular lags there,
by applying the dichotomy at $q+1$. On a
fixed proportional lag range inside $[5,N/16]$ the total multiplicity is ≫ F². This last
order is sharp even under full repeated-coefficient separation. On the
window [N,2N) in the [distinct-differences control](20261227-distinct-differences.md) for dyadic N there
are h markers spaced comparably to N/h, h tending to infinity. Thus
n is comparable to N/h by the zero runs and because a word with two
markers determines its start. Each rectangle uses a link with two
markers, so the total multiplicity is O(h²).

## A finite variation estimate

Only distinct length-n words are needed. Take symmetric rounded
subintervals B,C occupying the central seven eighths and three quarters
of the digits respectively. A count on such a subinterval uses objects
fully inside it, unless marked as a full-window count. Put
$V_i=u_i+u_{i+1}$, the indicator of a pair different from a.
For either binary sequence, agreement at period t over n+2 consecutive
comparisons is impossible. In the V case the differences of the two
bit strings would alternate in sign, hence be zero or give a forbidden
alternating string. In particular D ≫ F.

Put $\tau=10^{-5}F$. We use two orientation rules on C for either
sequence at all lags through N/8. Call counts ≤τ rare.

* Opposite crossings cannot both be rare, even at different lags s,t.
  Indeed, use all length s+t segments of C and rotate each by s,
  with steps s and −t. Each rotation has equally many rises and falls.
  Sum these equalities. Assuming s≥t, a comparison at the shorter
  step t away from the boundary enters s times, and any comparison
  at the longer step enters at most t times. Thus the nonrare-side
  count at t inside the central quarter would be at most 2τ.
  Together with the rare side this contradicts the preceding mismatch
  bound. Here s+t≤N/4 gives the necessary margin.
* Opposite loops cannot both be rare. Taking the two steps in the
  order forcing each starting bit to flip twice gives period s+t
  up to at most 4τ errors, again impossible.

There is an orientation, a choice of one of u,V and M ≫ D distinct
anchor starts z near the middle third such that for every 7≤s≤N/16,
putting r=max(R_s,R_{s−1},R_{s−2}), we have
$$
   r < \tau/2000 \quad\Longrightarrow\quad
   \min_{e=0,1}\#\{z:\text{the chosen bit at }z+s\ne e\}\le1000r.  \tag{1}
$$
Reversal preserves multiplicities up to relabeling and transposition.

Here are two useful facts for the proof. At lag s write joint bit
states as 00,01,10,11. A transition 10 to 01 is the link cb, and
01 to 10 is bc. Counts without a domain are full-window counts.

**Matching.** Suppose there are more than 100r occurrences of 11 in
B, and more than 100r of each of 01,10 in C. Either the counts of aa,bc,cb in B are all ≤10r,
or the following holds for t=s or t=s−1. At all but O(r) interior
markers p having next gap g different from 3, we have
$$
   g=2,\ u_{p+t}=1,\ u_{p+t+1}=0,
   \quad\text{or}\quad
   g=4,\ u_{p+t}=0,\ u_{p+t+1}=1,\ u_{p+t+2}=u_{p+t+3}=0.    \tag{2}
$$
Here and below interior for p includes the middle third, and 100r
exceptions suffice. If the next marker is far away only the first
five places are needed.

Indeed bb,cc have counts >100r. If both bc,cb in B have counts ≤10r,
the states 01,10 give >r of each ab,ac,ba,ca by looking one step
back and forward. The margins from C to B suffice. Thus aa has count ≤r, giving
the first alternative.

If cb occurs >10r times in B, take t=s. If bc occurs >10r times
there, take t=s−1: these links give aligned markers at t and the
old 11 states give cb at t. In either case both 11 and cb at t
have >10r interior witnesses. Since bb,cc,cb at t are frequent,
bc has count ≤r. The cb witnesses then supply >r of both ba and ac
by inspecting the preceding and following state. So ab,ca have
counts ≤r by the rectangles with bb,cb,ba or cc,cb,ac.
Thus the markers match with displacements zero or one, except at
≤2r transition errors: at t an interior 10 is followed by 01
and an interior 01 preceded by 10 outside those errors.

At t−1 interior 11 has count ≤r since it gives bc at t. The
aligned markers of t give cb at t−1. Its earlier cb witnesses
give ca,ab at t−1 except when one of the two exterior places
has a marker, each costing an interior 11 at t−1. Thus aa at
t−1 has count ≤r. For an interior marker p, the corresponding marker
in the shifted row at t−1 has displacement d=1 or 2. Away from the
errors, g−d is positive (zero would give 11) and at most two
(otherwise there are two consecutive joint zeros). In making these
local deductions discard p within five places of any of the at most
4r errors just listed in joint-row coordinates. This proves (2),
including the last two zeros by the matching.

## Choosing anchors

First suppose there is no lag through N/8 where all of aa,bc,cb
have counts ≤τ in B. Orient u so 01 is never rare on C. Use as z
positions of markers p in the middle third with one common next-gap
type 2, 4 or ≥5. At least cD are available: each period-3 mismatch
is within three positions of an end of a non-3 gap, with at most
bounded boundary losses. If (1) fails, the joint states 11,10
occur >1000r times on C, and 01 is not rare. Matching forces (2),
which fixes u_{p+s} for the common type, or rules out that type.
This contradicts failure of (1).

Otherwise some lag through N/8 has aa,bc,cb all rare on B. In the
central half at most 3τ marker gaps can be odd. In fact the indicator
of a nonzero joint state alternates except at those three links.
Between the start and end of an odd marker gap, both endpoints
are nonzero states, so each such gap costs one exception. This condition
is unchanged by reversal. There are ≫D markers p in the middle third
with gap at least 4, using the period-2 mismatch count and excluding
the rare odd gaps. Now orient V so 10 is never rare on C. Nor is
11 rare there, since 00 was rare at the indicated lag. Use anchors
z=p+1, so V_z=V_{z+1}=0. If (1) fails, at **both** lags l=s,s−1
the four V states occur >1000r times on C. Indeed V_{p+1+s}
is also the column at lag s−1 from p+2.

Suppose first that 11 in the original bits at s has count >100r
in B. The two V crossings give >100r original crossings with
a margin, because each V crossing yields the corresponding u crossing
at one of its two positions, at most twice. Apply matching.
Its first alternative is impossible since aa is frequent. In (2)
we must have g=4, and V_{p+1+s} is fixed, as claimed.

Thus u-state 11 has count ≤100r in B at s. We give the remaining
argument for either l=s,s−1 where this holds. Since V-state 11
is frequent, bc or cb must have count >r. They cannot both have
count >r. Indeed aa and these two links prohibit having both
ab,ca or both ac,ba above r. But both V crossings are frequent.
This would leave either both exits ab,ba from joint zero at most r
or both entrances ac,ca at most r. Total exits and entrances differ by
at most one. For r=0 even one of each of two different exits (or
entrances) already contradicts this balance.

If bc has count >r, either ac or ba has count ≤r. Consequently
at lag l−1 one of the u crossings is rare with count ≤101r
on C. For example a 01 there either gives ac one place earlier
at l or an aligned marker at l. A 10 there gives ba or an
aligned marker. If cb has count >r, the identical conclusion holds
at l+1 using ab,ca. The crossing with count ≤101r must be 01, since the V
crossing of the same orientation then has count ≤202r on C. At l=s the step s−1 is therefore impossible
by the two frequent V crossings there. So cb has count >r,
bc has count ≤r, giving a rare 01 at s+1. This also ensures
at most r aligned markers at s−1 in B. Repeat the argument at
l=s−1: the step s is impossible, so 01 is rare at s−2.
Each marker y in [N/2,5N/8] now forces markers at y−(s+1)
and y−(s−2), apart from ≤202r exceptions. There are at least
F/10 such y by the constant-run bound. This contradicts the
bound on gaps of length three. This proves (1).

## Counting

On any n consecutive columns after the first two lags of I,
the anchor words are distinct up to multiplicity at most two
(since V determines u once the initial bit is known). For q≤cF
with $c<10^{-5}/2000$ call a lag heavy if R_s≥q, and let h be the number of heavy lags
in I. At most 3h columns are within two places to the right of a
heavy lag, including itself. Elsewhere discard every row not having
the majority bit at each column. By (1) this loses at most
$$
                3000\sum_{s\in I,\ R_s<q} R_s
$$
rows. The survivors vary on at most 3h coordinates, hence number
at most $2\cdot 2^{3h}$. Thus either h ≫ log D or the sum here is ≫D, giving the
first dichotomy after pigeonholing the nine rectangle types.
In particular the sum of R_s is ≫F by taking q a small fixed
multiple of F. Taking q=max(1,ceil(c' D/n)) for a small constant
gives ≫ log D heavy lags, since otherwise fewer than half the rows
are discarded. This proves the claimed separate estimates by
pigeonhole.
