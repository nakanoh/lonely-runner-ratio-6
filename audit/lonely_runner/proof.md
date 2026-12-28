# Explicit log-lacunary bounds for the lonely runner problem

## Statement and relation to the fixed declaration

Let $k$ count the moving speeds relative to one fixed runner. Take positive real numbers $v_1<\cdots<v_k$ and arbitrary real phases $b_i$. Write $L=\log k$ for the natural logarithm. For **any one** row in this table, assume $v_{i+1}/v_i\ge 1+K/k$ for each $i<k$.

| Range | $K$ | Simpler sufficient $K$ | Delay parameter $s$ |
|---|---|---|---|
| $k\ge 1000$ | $19L/4+7$ | $5.77L$ | $1/2$ |
| $k\ge 10000$ | $19L/4+6$ | $5.41L$ | $1/4$ |
| $k\ge 10^{2000}$ | $19L/4$ | $4.75L$ | $0$ |

Then there exists $t\ge0$ with $\|tv_i+b_i\|_{\mathbb R/\mathbb Z}>1/(k+1)$ for every $i$. In fact the set of such times has positive lower asymptotic density.

In the fixed [LonelyRunnerConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/LonelyRunnerConjecture.lean), take $n=k+1$, a designated runner $r$, and the sorted absolute differences between the other speeds and its speed. The hypothesis applies if these $k$ values are distinct and meet the ratio bound. The phases are zero there. Negating a signed difference preserves distance to the origin. The result covers that runner, and applies separately to any runner meeting the hypothesis. It makes no claim about arbitrary speeds.

## Comparison

The [TruthMines project](https://github.com/tomato414941/truth-mines/pull/292) already reports the same degree-five polynomial, an eventual criterion with limiting coefficient near 4.748496, and an all-size exponent 7.4. Hence 14 and 11 are historical comparison points. The main comparison here is the [all-size power bound](all_k.md). The [public project initiated by Arthur Collé](https://mathematics.distributed.systems/problems/open-lonely-runner-frontiers.html) lists $14L$ and $11L$ for the first two cutoffs and $cL$ for any $c>2e$ eventually, for real speeds and arbitrary phases. Its description of verification is a project report. The [Wave 43C blueprint](https://github.com/manthedan/lonely-runner/blob/72ef57a65352ff03ba0a305393aad002138e5320/native/replays/wave43c/blueprint.md) already uses finite delay, counts intervals and derives the limiting polynomial. It states $c>100/21$ eventually for integer speeds with shifts. Its general argument also suggests further optimization of that coefficient. We compare the stated thresholds only. The specific contribution here is a uniform finite bound for every $k$ from the stated cutoffs, with a variable delay and a short certificate. No priority is asserted for the method or the asymptotic idea.

## 1. Bound the fraction excluded by a new speed

Put $q=1+K/k$, $a=(L+s)/K$ and $h=\lfloor ak\rfloor$. The estimates below give $1\le h<k$. On $[0,T]$ with $T>0$, write $S_i$ for the surviving fraction after requiring strict separation for speeds 1 through $i$. Set $S_0=1$. The bad times for speed $i$ form a periodic union of closed intervals of length $p/v_i$ with period $1/v_i$, where $p=2/(k+1)$.

On an interval of length $W$, the bad length is at most $pW+p/v_i$. Indeed, remove whole periods. Any remaining interval shorter than a period has bad length at most one period's bad length. Endpoints do not affect lengths.

For $j=\max(0,i-h)$, the fraction removed by speed $i$ from the survivors at $i-1$ is bounded by its bad length among the survivors at $j$, divided by $T$. Each earlier speed $v_\ell$ has at most $Tv_\ell+2$ bad intervals meeting $[0,T]$, by counting integer centers in an interval of length $Tv_\ell+p$. Deleting them gives at most $1+\sum_{\ell\le j}(Tv_\ell+2)$ surviving components. Thus
$$
 S_{i-1}-S_i\le \frac{2}{k}(S_j+E_T),\quad
 E_T=E+\frac{1+2k}{Tv_1},\quad E=\frac{q^{1-h}}{q-1}.
$$
Here $\sum_{\ell\le j}v_\ell/v_i\le\sum_{d\ge h}q^{-d}=E$. This bound is uniform in the phases.

## 2. A finite comparison that absorbs the component error

For $0\le m\le 5$ set
$$
 F_m(t)=1+\sum_{r=1}^m\frac{(-2)^r}{r!}\max(0,t-(r-1)a)^r,\qquad T_m=1-(5-m)a.
$$
The certificate below proves $F_m(T_m)>0$ for $1\le m\le5$. For $t>0$, $F_m'(t)=-2F_{m-1}(t-a)$ when $m\ge1$. Starting with $F_0=1$, induction proves $F_m$ positive and nonincreasing on $(-\infty,T_m]$, since $T_m-a=T_{m-1}$ and its value on $t\le0$ is 1. In particular $F=F_5$ satisfies $F'(t)\le-2F(t-a)$ on $(0,1]$ because its fifth added term is nonpositive.

Write $f_i=F(i/k)$ for $0\le i\le k$. On the interval from $(i-1)/k$ to $i/k$ one has $t-a\le(i-h)/k$. By monotonicity, including the constant history at negative times,
$$
 f_{i-1}-f_i\ge(2/k) f_j.
$$
Set $R_i=S_i+E_T$. Then $R_i\ge R_{i-1}-(2/k)R_j$. The sequence $R_i/f_i$ is nondecreasing. Indeed, assuming this through $i-1$, one has $R_j\le f_j R_{i-1}/f_{i-1}$, and substitution yields $R_i\ge f_i R_{i-1}/f_{i-1}$. All divisors are positive. Hence
$$
 S_k\ge(1+E_T)F(1)-E_T\ge F(1)-E_T.
$$
It suffices to show $F(1)>E$, since $E_T$ tends to $E$.

## 3. Uniform rational inequalities

Let $K=19L/4+B$, $A=4/19$, $d=AB-s$, and $u=A-a=d/K$. For all three rows $0\le u\le1/40$ and $ak>2$, using $2.30<\log10<2.31$. Every truncated term at $T_m$ for $1\le m\le5$ is active since $1-4a>0$. Expanding each $F_m(T_m)$ in $u$ gives the coefficient lists in certificate.json. For $m<5$, discard positive nonconstant terms and evaluate negative terms at $1/40$ to get a positive lower bound. For the fifth polynomial retain the linear term and bound the negative higher terms after factoring out one $u$. This gives
$$
 F(1)\ge \frac{721}{12380495}+\frac45u.
$$

Since $h-1\ge ak-2>0$ and $\log(1+x)\ge x-x^2/2$ for $x\ge0$, expansion gives
$$
 (h-1)\log q \ge L+s-\frac{K}{k}\left(2+\frac{L+s}{2}\right).
$$
For $k\ge 10^m$ the last subtracted expression is at most
$$
 \frac{(19U/4+B)(2+(U+s)/2)}{10^m},\qquad U=2.31m.
$$
Indeed, $e^{-L}$ times any polynomial in $L$ of degree at most two with nonnegative coefficients decreases for $L>2$. Apply this at $m\log10$ and then increase just the numerator. The last display is strictly below $b$ in the next table. Therefore $K E=kq^{1-h}<\exp(b-s)$.

| $m$ | $B$ | $b$ | Strict upper bound for $K E$ | Lower bound for $K F(1)$ |
|---|---|---|---|---|
| 3 | 7 | $6/25$ | $5000/6469$ | $386897271/495219800$ |
| 4 | 6 | $9/250$ | $500000/618449$ | $100705507/123804950$ |
| 2000 | 0 | $1/100$ | $100/99$ | $165830/130321$ |

The fourth column uses $e^z\ge1+z+\max(0,z)^2/2$ with $z=s-b$. The fifth uses $K\ge(19/4)(2.30m)+B$. The fifth column exceeds the fourth in every row. This completes the proof.

## Replay and scope

Run `python3 verify.py` in this directory. The checker reconstructs the polynomial identities by rational interpolation, checks the entire parameter intervals and certifies the numerical comparisons using rational bounds on the exponential. Its log is verification.log. The measure and induction arguments are mathematical proofs above, outside the scope of the numerical checker. No Lean build was run.
