# A uniform exponent 6 for shifted lacunary speeds

Let $k\ge1$, $n=k+1$. For arbitrary real phases $b_i$ and increasing positive real speeds satisfying
$$ v_{i+1}/v_i\ge q=n^{6/n}\quad (1\le i<k), $$
there exists $t>0$ such that $\|t v_i+b_i\|_{\mathbb R/\mathbb Z}\ge1/n$ for all $i$. For $k\ge2$ the simultaneous strict inequalities hold on a set of positive lower density in $[0,\infty)$. For $k=1$ choose a positive time with phase $1/2$ modulo one.

The [TruthMines statement](https://github.com/tomato414941/truth-mines/blob/377f7682d00d5ebce51a18e9f2c459a2bd738b92/TruthMines/Results/LonelyRunnerShiftedLacunary/Statement.lean) and [PR 292](https://github.com/tomato414941/truth-mines/pull/292) use $n^{(37/5)/n}$ uniformly and a degree-five delay test asymptotically. Replacing $37/5$ by 6 reduces the uniform exponent by $7/37$. This statement compares one formula for all $k$. Other sufficient hypotheses can be better in individual ranges. For example, the reported shifted $1.99$ bound applies at $k\ge6$, and the TruthMines asymptotic constant is smaller. At $k=100$, the new threshold is about 1.3154 versus about 1.4023 from the older uniform exponent. No improvement of the asymptotic delay root is claimed.

## Proof for the infinite range

For $k\ge1000$, the first row in [the analytic note](proof.md) applies because
$$q\ge1+6\log(k+1)/(k+1)>1+5.77\log k/k.$$
Indeed $6k/(k+1)>5.77$ for $k\ge1000$. The other two rows in that note are supplementary.

## Finite range with a variable prefix

Let $2\le k\le999$, $p=2/n$. Use the notation $S_i(T)$ of the analytic note for the surviving fraction on $[0,T]$. On any interval of length $W$ a single speed $v_i$ removes length at most
$$pW+p(1-p)/v_i.$$
After deleting whole periods, the leftover length in units of one period is $z\in[0,1)$, and the excess is at most $\min(p,z)-pz\le p(1-p)$. For each step $i$ we can compare to **any** earlier prefix $0\le j_i<i$. Using its at most $1+\sum_{\ell\le j_i}(Tv_\ell+2)$ components, we obtain
$$S_i(T)\ge S_{i-1}(T)-p S_{j_i}(T)
 -p(1-p)\sum_{d=i-j_i}^{i-1}q^{-d}
 -\frac{p(1-p)(1+2k)}{Tv_1}.$$
The sum is zero for $j_i=0$. The removed fraction is bounded by measuring hits in a superset of the previous survivors. The formula needs neither commensurable speeds nor aligned phases.

Choose a sequence tending to infinity on which $S_k(T)$ tends to its liminf. Pass to a subsequence on which every $S_i(T)$ converges, using compactness of $[0,1]^{k+1}$. The limiting fractions $s_i$ satisfy the displayed recurrence without the last term.

A sufficient certificate is $f_0=1$, $f_i>0$ and
$$f_i\le f_{i-1}-p f_{j_i}-p(1-p)\sum_{d=i-j_i}^{i-1}q^{-d}.$$
Indeed the ratios $s_i/f_i$ are nondecreasing. If the previous ratio is $R\ge1$, then $s_{j_i}\le R f_{j_i}$ by induction. The nonnegative error subtracted at step $i$ is at most $R$ times itself, giving $s_i\ge R f_i$. This proves positive lower density. Merely substituting lower bounds into the negative term would not justify this conclusion.

## Reproducible certificate

Each row in prefixes.json contains $k$, $u$, and a string of hexadecimal digits encoding successive increments of $j_i$, starting at zero. The integer check $n^6 u^n\ge2^{30n}$ proves $u/2^{30}\ge q^{-1}$. The independent verifier builds upper bounds for $q^{-d}$ in units of $10^{-12}$ by rounding up after multiplication by $u/2^{30}$. It sums these bounds and rounds up the entire subtracted cost in the same units. This yields the required sequence $f_i$. Every one of the 499,499 steps has positive value. The smallest certified final value is $1894109591/10^{12}$, for $k=16$.

Run check_prefixes.py to replay the finite range and verify.py to replay the infinite-range scalar bounds. Both require Python 3.9 or later with assertions on. The schedule discovery script design.py uses floating point only for choosing the prefixes. The proof does not require them to be optimal. The integer check never imports that script.
