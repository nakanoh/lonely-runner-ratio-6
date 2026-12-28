# A uniform exponent of 6 for shifted lacunary lonely runners

For **every** integer $k\ge 1$, put $n=k+1$. Let $v_1,\ldots,v_k$ be positive real relative speeds and let $b_1,\ldots,b_k$ be arbitrary real phases. Suppose that

$$
\frac{v_{i+1}}{v_i}\ge n^{6/n}\qquad(1\le i<k).
$$

There exists a real $t>0$ for which every $tv_i+b_i$ is at distance at least $1/n$ from the nearest integer. For $k\ge2$ the times with **strict** separation have **positive lower density**. More precisely, some $c>0$ and $T_0$ satisfy

$$
\operatorname{vol}\{t\in(0,T) : \forall i,\ d_{\mathbb R/\mathbb Z}(tv_i+b_i,0)>1/n\}\ge cT
\qquad(T\ge T_0).
$$

For $k=1$ a positive time at an antipode gives equality. Strict separation by more than $1/2$ is impossible on a unit circle.

## Scope and comparison

[TruthMines PR 292](https://github.com/tomato414941/truth-mines/pull/292) gives the all-size exponent $37/5=7.4$ for arbitrary shifts. Its [pinned statement](https://github.com/tomato414941/truth-mines/blob/377f7682d00d5ebce51a18e9f2c459a2bd738b92/TruthMines/Results/LonelyRunnerShiftedLacunary/Statement.lean) uses multiplication by a positive speed and distance to the nearest integer. The division and unit-circle formulations here are equivalent. For the same family $n^{C/n}$, the exponent decreases by $7/5$, a relative reduction of $7/37\approx18.92\%$. The percentage concerns $C$. The change in the actual adjacent-speed threshold depends on $n$.

| Relative speeds $k$ | PR 292, $C=7.4$ | This proof, $C=6$ | Additional logarithmic criterion |
|---:|---:|---:|---:|
| 6 | 7.823289 | 5.301146 | — |
| 100 | 1.402333 | 1.315433 | — |
| 1,000 | 1.052400 | 1.042281 | 1.039812 |
| 10,000 | 1.006838 | 1.005541 | 1.004975 |

The table rounds for display. Use the exact formulas in the theorems. The two further sufficient thresholds are $1+((19/4)\log k+B)/k$, with natural logarithms and $B=7$ for $k\ge1000$ or $B=6$ for $k\ge10000$. Both imply the strict-density conclusion.

The all-size comparison is specific to that common formula. For example, the [shifted 1.99 project result](https://mathematics.distributed.systems/problems/open-lonely-runner-frontiers.html) is stronger at $k=6$. The [Wave 43C blueprint](https://github.com/manthedan/lonely-runner/blob/72ef57a65352ff03ba0a305393aad002138e5320/native/replays/wave43c/blueprint.md) already uses finite delay and interval counts for integer speeds. TruthMines uses the degree-five delay polynomial and gives asymptotic criteria with a limiting coefficient near 4.748496. The present argument uses that delay framework with explicit finite thresholds and a variable prefix for small sizes. It makes no priority claim, no claim to improve the limiting root, and no claim that 6 is optimal.

## Public statements

All names below are in namespace `LonelyRunnerRatio`. The [Challenge](Challenge.lean) imports only Mathlib. The [Solution](Solution.lean) supplies the proofs.

| Declaration | Statement |
|---|---|
| `shifted` | Positive time and weak separation for every $k\ge1$ under the exponent-6 hypothesis |
| `strict_density` | Eventual linear lower bound on the volume of strict times for every $k\ge2$ |
| `density_from_1000` | Strict density with the logarithmic threshold and $B=7$ |
| `density_from_10000` | Strict density with the logarithmic threshold and $B=6$ |
| `designated` | Conditional designated-runner case of the fixed Formal Conjectures statement |

The last theorem uses the speed embedding, `lonely_def` predicate, nonnegative time and `UnitAddCircle` distance of [Formal Conjectures at d3dbc6f](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/LonelyRunnerConjecture.lean), with $n=k+1$. For a given runner $r$ it requires a list of $k$ positive speeds satisfying the ratio bound and covering every $|\mathrm{speed}(r)-\mathrm{speed}(r')|$ for $r'\ne r$. Repeated absolute differences may share an index. The predicate uses the common starting point, so the proof specializes the shifts to zero. Taking absolute values preserves circle distance. The result leaves the unrestricted conjecture open.

## Proof guide

1. **Removal of closed arcs.** For $p=2/(k+1)$ a speed $v$ excludes at most $pW+p(1-p)/v$ on any interval of length $W$. [MeasureIntervals](Ratio/MeasureIntervals.lean) proves this by summing clamped lengths of periodic cells. [MeasureComponents](Ratio/MeasureComponents.lean) deletes a finite collection of closed intervals and charges at most one extra discrepancy per deletion, even if intervals overlap.
2. **Comparison with a delayed prefix.** [Base](Ratio/Base.lean) defines the common comparison condition. At step $i$ one may choose any $0\le j<i$. A positive comparison sequence with $f_0=1$ must satisfy

   $$f_i\le f_{i-1}-p f_j-p(1-p)\sum_{d=i-j}^{i-1}q^{-d}.$$

   [Measure](Ratio/Measure.lean) adds $(2k+1)(1-p)/v_1$ to every surviving length, including the initial length $T$. The adjusted lengths divided by $f_i$ are nondecreasing. This controls the negative delayed term in the correct direction and yields a lower bound of $Tf_k$ minus the fixed adjustment. Taking $c=f_k/2$ suffices for all large windows. This direct argument replaces the subsequence passage in the original note.
3. **Finite certificates.** For $2\le k\le999$, [generate_rows.py](scripts/generate_rows.py) packs the prefix increments in [prefixes.json](audit/lonely_runner/prefixes.json) low bit first. The 32 `Rows` modules contain 998 witnesses and use `decide +kernel` for 499,499 steps. [IntCheck](Ratio/IntCheck.lean) verifies $(2^{30})^n\le n^6 u^n$ and computes upward-rounded costs. [Schedule](Ratio/Schedule.lean) propagates bounds on the reciprocal power and geometric sum with a single rounded update per step. [Packed](Ratio/Packed.lean) proves the base-$(10^{12}+1)$ history invariant. [Sound](Ratio/Sound.lean) turns a successful run into a real comparison sequence. [Finite](Ratio/Finite.lean) joins the certified ranges without gaps. Python is outside the proof. The two original Python checks use different rounding schedules, so their printed final values are diagnostics rather than numerical claims of the Lean theorems.
4. **Infinite range.** [AnalyticPoly](Ratio/AnalyticPoly.lean) proves the endpoint bounds, differentiability at the knots and the mean-value estimate for the truncated powers. [AnalyticLog](Ratio/AnalyticLog.lean) bounds the floor delay, logarithm and exponential errors. [Analytic](Ratio/Analytic.lean) uses $h=\lfloor ak\rfloor$, $E=q^{1-h}/(q-1)$ and $f_i=(F(i/k)-E)/(1-E)$. Positivity follows from $F(1)>E$. The theorem `Ratio.power_ge7` compares the uniform threshold to the first logarithmic threshold. [Uniform](Ratio/Uniform.lean) combines the two ranges and [Bridge](Ratio/Bridge.lean) relates real distance estimates to the circle.

The [Batch 9 notes and independent scripts](audit/lonely_runner/) are retained as historical inputs. Their earlier verification comments describe that stage. The supplementary $k\ge10^{2000}$ row in the notes is outside the five Lean statements. The Lean proofs reconstruct the needed inequalities without importing any Python results.

## Build and replay

Use Linux, Lean **4.36.0** via elan, Python 3.9 or newer and the pinned [Mathlib commit](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Keep the supplied manifest. The full default Comparator command also requires working bubblewrap namespaces.

```sh
sha256sum --check SHA256SUMS
export LEAN_NUM_THREADS=2
lake exe cache get
lake --wfail build
python3 scripts/audit.py --replay --comparator
```

For a source-only check use `python3 scripts/audit.py --source-only`. Running `python3 scripts/audit.py` also replays the Python checks, builds the default target, enumerates every proof declaration, runs `#print axioms` and verifies the dependency sets with `Lean.collectAxioms`. The `--replay` flag adds a separate sequential `leanchecker` process per module. The `--comparator` flag calls `lake comparator` with the root [configuration](comparator.json). The supplied [CI workflow](.github/workflows/ci.yml) requests both checks.

## Local verification

Local run on 2026-12-28, with the full output in [audit_log.txt](audit_log.txt). Wall times are observations from one host. Some checks ran concurrently.

| Check | Result |
|---|---|
| Fresh project build with Mathlib dependencies cached | Passed in 1 min 52 s, 49 proof modules, zero warnings |
| File policy | 50 Lean files, 3,032 lines in total, maximum 193 lines per file. Challenge has 53 lines and 2,541 bytes |
| Prohibited constructs in proof sources | Zero matches. Only the separate Challenge has five allowed statement holes |
| Axioms | 2,212 declarations including private and generated names checked. Each public theorem depends on exactly `propext`, `Classical.choice`, and `Quot.sound` |
| Python checks and complete audit with sequential replays | Passed in 3 min 55 s, 49 of 49 modules accepted |
| Lean 4.36.0 Comparator with the default Lean kernel | All five statements and proofs accepted in 5 min 17 s under the local isolation arrangement below |

The full inventory includes Lean-generated names such as `Ratio.run._unsafe_rec`. Lean generates this auxiliary for compiled recursion. The source defines `run` by structural recursion, and the proof of each integer computation uses kernel reduction. The auxiliary itself has no axiom dependencies.

**Comparator environment.** This host lacks the expected mount points and denies creation of a network namespace loopback socket. The standard nested bubblewrap launch failed before checking the proofs. For the successful local run, an outer bubblewrap process isolated the filesystem and process IDs, exposed the sources read-only and allowed writes to the project cache. Inside it, `lake comparator --inadvisably-no-sandbox` rebuilt or replayed both targets, exported them with its bundled exporter, compared their types, checked the axiom policy and replayed the solution in Lean's default kernel. This disables Lake's own sandbox and its trust guarantee. The outer isolation does not reproduce the built-in network sandbox. The warning is preserved in the log. The normal sandboxed command remains the CI default. No hosted CI run, independent external kernel result, registry acceptance or publication is claimed.

## Attribution and license

The Batch 9 material and Lean development were prepared with AI assistance. The mathematical references above supply background and comparison. The project uses the Apache License 2.0, see [LICENSE](LICENSE). See [formalization.yaml](formalization.yaml) for scope, attribution and review status.
