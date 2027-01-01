# Deterministic Time-Invariant Finite-Memory Two-Armed Bandit Theory

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25640334.svg)](https://doi.org/10.5281/zenodo.25640334)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked **Lean 4.37.1 + Mathlib v4.37.1** formalization establishing general non-unichain finite-size converse bounds, a universal strict randomization gap, the exact two-state dichotomy, and existential achievability bounds for the **Robbins (1956)** and **Cover–Hellman (1970)** **deterministic time-invariant finite-memory two-armed bandit problem (TABP)** across the entire open parameter triangle $0 < q < p < 1$ — without any `unichain`, `irreducible`, or `aperiodic` restriction on the deterministic $S$-state transition graph.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Companion Formalization:** [`PALOMAR-2026-12-21-000016` (`v1`)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000016&version=1) (*Unconditional Converse for Deterministic Finite-Memory Binary Hypothesis Testing*)
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Trust Surface:** `Challenge.lean` imports **only** `Mathlib.Analysis.SpecialFunctions.Log.Basic` and `Mathlib.Analysis.SpecialFunctions.Sqrt`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` unresolved `sorry`s in proof modules)
- **License:** Apache-2.0

---

## Mathematical Background, Prior Work & Regimes Settled vs. Unresolved

In **Herbert Robbins's** 1956 paper *A Sequential Decision Problem with a Finite Memory* (*PNAS* 42(12):920–923) and **Thomas M. Cover and Martin E. Hellman's** 1970 paper *The Two-Armed-Bandit Problem with Time-Invariant Finite Memory* (*IEEE Trans. Inf. Theory* 16(2):185–195), an $S$-state finite-memory learner sequentially pulls one of two independent Bernoulli arms (`A` and `B`) with unknown reward biases $(p, q)$ or $(q, p)$ ($0 < q < p < 1$) under uniform prior $(1/2, 1/2)$, seeking to minimize the Cesàro time-averaged probability $R_\infty$ of pulling the inferior arm.

- **Prior randomized benchmark:** Cover and Hellman (1970, Theorem 3, Eq. (51)) proved a general $S$-state converse and matching infimum over **randomized** $S$-state machines,

  $$R_{\mathrm{TAB,rand}}(S; p, q) = \frac{1}{\bar{l}^{\,S-1} + 1}, \qquad \bar{l}(p, q) = \max\!\left(\frac{p}{q},\, \frac{1-q}{1-p}\right),$$

  achieving the **two-coin exponent** $E_{\mathrm{TAB,rand}}(p, q) = \ln \bar{l}(p, q)$, which strictly exceeds the passive **single-coin hypothesis-testing exponent**

  $$E_{\mathrm{HT,rand}}(p, q) = \frac{1}{2}\ln\gamma(p, q), \qquad \gamma(p, q) = \frac{p(1-q)}{q(1-p)},$$

  whenever $p + q \neq 1$ (*"Two coins are better than one"*).
- **Comparison with cited deterministic results:** Robbins (1956) and **Mikhail L. Tsetlin** (1961, *Avtomatika i Telemekhanika* 22:1345–1354) analyzed specific deterministic run-length and linear-tactic automata $L_{2N,2}$ (including the $2$-state Win-Stay Lose-Shift regret $(1-p)/(2-p-q)$ and exponential decay in the high-reward regime $1/2 < q < p < 1$). Cover & Hellman (1970, Sections III–IV) evaluated specific deterministic Tsetlin-type machines against their randomized benchmark, while Hellman & Cover (1970, 1971) and Hellman (1972) analyzed randomization savings in passive hypothesis testing and specific small-state schemes, without establishing an arbitrary-graph finite-$S$ converse across all deterministic $S$-state bandit rules $(f, e, s_0)$ (including reducible, periodic, absorbing, and multi-recurrent transition graphs).
- **What this formalization settles vs. leaves unresolved:**
  - **Settled here:** (i) general non-unichain finite-$S$ converse bounds for all deterministic $S$-state bandits across all $0 < q < p < 1$, proving both the single-coin ceiling $E_{\mathrm{HT,rand}}(p, q)$ ($S \ge 2$) and the universal strict exponent gap $E_{\mathrm{TAB,rand}}(p, q) - \eta_{\mathrm{TAB}}(p, q) < E_{\mathrm{TAB,rand}}(p, q)$ ($S \ge 1$, including $p + q = 1$); (ii) the exact $S = 2$ deterministic minimum regret $(1-p)/(2-p-q)$ over all $2$-state deterministic bandits and the exact threshold $1 \le p + q$ for matching $R_{\mathrm{TAB,rand}}(2; p, q)$; and (iii) the exact even-state ($S = 2N$) asymptotic deterministic regret exponent $E_{\mathrm{HT,rand}}(p, q)$ on both outer triangles $\frac{1}{2} < q < p < 1$ ($N \ge 1$) and $0 < q < p < \frac{1}{2}$ ($N \ge 2$).
  - **Bounded inclusively (unresolved at exact equality here):** inside the straddling region $0 < q \le \frac{1}{2} \le p < 1$, the theorems proved here establish **inclusive** bounds on the optimal even-state deterministic exponent — at least $\frac{1}{2}\ln\frac{1-q}{1-p}$ (`universal_irreducible_achievability`) and at most $\min(E_{\mathrm{HT,rand}}(p, q),\, E_{\mathrm{TAB,rand}}(p, q) - \eta_{\mathrm{TAB}}(p, q))$ (`universal_gauge_converse` and `universal_strict_randomization_gap`, allowing equality at either endpoint) — while exact matching of the optimal deterministic exponent inside $0 < q \le \frac{1}{2} \le p < 1$ and exact finite-size odd-$S$ prefactors for $S \ge 3$ are left unresolved here.

### Six Machine-Checked Theorems (`Challenge.lean` / `Solution.lean`)

1. **`CoverHellmanBandit.eta_TAB_pos_and_two_coin_gap`**:
   Defines explicit closed-form elementary functions $\eta_{\mathrm{TAB}}(p, q) = (E_{\mathrm{TAB,rand}}(p, q) - E_{\mathrm{HT,rand}}(p, q)) + \eta_{\mathrm{wedge}}(p, q)$ and $c_{\mathrm{TAB}}(p, q)$ and proves across all $0 < q < p < 1$:
   $$0 < \eta_{\mathrm{TAB}}(p, q) < E_{\mathrm{TAB,rand}}(p, q), \qquad c_{\mathrm{TAB}}(p, q) > 0, \qquad E_{\mathrm{HT,rand}}(p, q) \le E_{\mathrm{TAB,rand}}(p, q)$$
   with $E_{\mathrm{HT,rand}}(p, q) < E_{\mathrm{TAB,rand}}(p, q) \iff p + q \neq 1$ (while $\eta_{\mathrm{wedge}}(p, q) > 0$ throughout the symmetric wedge $\sigma_{\mathrm{mid}}(p, q) < \frac{1}{8}E_{\mathrm{HT,rand}}(p, q)$ containing $p + q = 1$).

2. **`CoverHellmanBandit.universal_gauge_converse` (*Collapse of Cover & Hellman's Two-Coin Advantage*)**:
   For **every** $S \ge 2$ and **every** deterministic $S$-state bandit $(f, e, s_0)$ (with no unichain, irreducibility, or aperiodicity assumption), the Cesàro regret converges as $M \to \infty$ to an exact limit $R_\infty$ satisfying the polynomial-loss-free finite-size bound
   $$R_\infty \;\ge\; \frac{1}{1 + \ell_T(p, q)\,\gamma(p, q)^{(S-2)/2}} \;\ge\; \frac{1}{2}\exp\!\bigl(-E_{\mathrm{HT,rand}}(p, q)\, S\bigr), \qquad \ell_T(p, q) = \frac{1-q}{1-p}.$$
   Consequently, Cover and Hellman's two-coin exponent advantage $E_{\mathrm{TAB,rand}} > E_{\mathrm{HT,rand}}$ completely vanishes without randomization.

3. **`CoverHellmanBandit.robbins_two_state_dichotomy` (*Exact $S = 2$ Solution & Randomization Threshold*)**:
   At $S = 2$, every deterministic $2$-state bandit $(f, e, s_0)$ has asymptotic Cesàro regret $R_\infty \ge \frac{1 - p}{2 - p - q} = \frac{1}{\ell_T(p, q) + 1}$, there **exists** an irreducible (`IsIrreducible f`) $2$-state deterministic bandit attaining $\frac{1 - p}{2 - p - q}$ (witnessed in `CoverHellmanBandit/Achievability.lean` by Robbins's 1956 Win-Stay Lose-Shift rule), and this optimum equals Cover & Hellman's randomized $2$-state infimum $R_{\mathrm{TAB,rand}}(2; p, q) = \frac{1}{\bar{l} + 1}$ **if and only if** $1 \le p + q$.

4. **`CoverHellmanBandit.universal_strict_randomization_gap` (*Universal Strict Asymptotic Regret-Exponent Gap*)**:
   For **every** $S \ge 1$ and **every** deterministic $S$-state bandit $(f, e, s_0)$ across the entire open triangle $0 < q < p < 1$ (including the symmetric diagonal $p + q = 1$ and arbitrary multi-recurrent graphs),
   $$R_\infty \;\ge\; \frac{c_{\mathrm{TAB}}(p, q)}{S^2}\exp\!\bigl(-(E_{\mathrm{TAB,rand}}(p, q) - \eta_{\mathrm{TAB}}(p, q))\, S\bigr),$$
   and equivalently $-\frac{\ln R_\infty}{S} \le E_{\mathrm{TAB,rand}}(p, q) - \eta_{\mathrm{TAB}}(p, q) + \frac{2\ln S - \ln c_{\mathrm{TAB}}(p, q)}{S}$, establishing an asymptotic regret-exponent ceiling strictly below $E_{\mathrm{TAB,rand}}(p, q)$ everywhere in $0 < q < p < 1$.

5. **`CoverHellmanBandit.outer_triangles_exact_capacity` (*Outer-Triangle Existence Achieving $E_{\mathrm{HT,rand}}(p, q)$ for $S = 2N$*)**:
   - **High-reward triangle $\frac{1}{2} < q < p < 1$ ($N \ge 1$):** there **exists** an irreducible (`IsIrreducible f`) $2N$-state deterministic bandit achieving $R_\infty \le \frac{p}{2q - 1}\exp(-E_{\mathrm{HT,rand}}(p, q)\cdot 2N)$ (witnessed in `CoverHellmanBandit/Achievability.lean` by Tsetlin's linear-tactic automaton).
   - **Low-reward triangle $0 < q < p < \frac{1}{2}$ ($N \ge 2$):** there **exists** a $2N$-state deterministic bandit (with no structural predicate imposed in the compared statement; witnessed in `CoverHellmanBandit/Achievability.lean` by a two-absorber **Double Tsetlin Trap**) achieving $R_\infty \le \frac{\gamma(p, q)(1 - p)}{1 - 2p}\exp(-E_{\mathrm{HT,rand}}(p, q)\cdot 2N)$.

   Together with `universal_gauge_converse`, these existence theorems pin down the exact deterministic bandit exponent $E_{\mathrm{HT,rand}}(p, q)$ along even state counts $S = 2N$ throughout both outer triangles $(p - \frac{1}{2})(q - \frac{1}{2}) > 0$.

6. **`CoverHellmanBandit.universal_irreducible_achievability` (*Universal Strongly Connected Existence Bound*)**:
   For **every** $0 < q < p < 1$ and **every** $N \ge 1$, there **exists** an irreducible (`IsIrreducible f`) $2N$-state deterministic bandit (witnessed in `CoverHellmanBandit/Achievability.lean` by a **Run-of-Tails Reset** automaton) achieving exponential regret decay
   $$R_\infty \;\le\; \frac{p}{q}\exp\!\left(-\frac{1}{2}\ln\frac{1 - q}{1 - p}\cdot 2N\right).$$

---

## Key Proof Ideas & Witness Constructions

- **Gauge-Transformed Cut-Flux Identity (`GaugeCutLoss.lean`, `CoreBound.lean`):**
  In an active bandit, the state-transition matrices under $H_0$ and $H_1$ pull different coins depending on $e(i) \in \{A, B\}$, destroying naive likelihood-ratio monotonicity. Introducing the arm-dependent **gauge-tilted likelihood ratio**
  $$\tilde{\lambda}_i = \frac{w_i^{(0)}}{w_i^{(1)}} \left(\frac{\ell_H}{\ell_T}\right)^{\mathbf{1}_{e(i)=A}}$$
  restores universal arrow bounds $1/\ell_T \le \alpha_{i,b}^{(0)}/\alpha_{i,b}^{(1)} \le \ell_H$ across **both** arms simultaneously, yielding an exact finite-unrolling Abel $\delta$-restart gauge sandwich with zero `tsum` overhead and eliminating the $1/S^2$ factor in `universal_gauge_converse`.
- **Exact Zero-Drift Cancellation on Mixed Arm Cuts (`GaugeCutLoss.lean`):**
  For the midpoint log-potential $\Psi_{\mathrm{mid}}(i) = \frac{1}{2}\ln(w_i^{(0)} w_i^{(1)})$ inside the symmetric wedge near $p + q = 1$, mixed-arm regular gauge cuts $(e(u), e(v)) \in \{(A, B), (B, A)\}$ cancel the single-step drift **identically to zero** (up to concentration $O(\delta)$), while same-arm cuts $(A, A)$ and $(B, B)$ drift by at most $2\sigma_{\mathrm{mid}}(p, q)$, enabling a unified transport bound across $p + q = 1$ without case splits around $1/2$.
- **General Non-Unichain Reduction & Explicit Proof Witnesses (`MarkovChain.lean`, `GeneralConverse.lean`, `Achievability.lean`):**
  Arbitrary reducible and multi-recurrent deterministic bandits are decomposed via Bolzano–Weierstrass Cesàro convergence and finite-horizon $(T+2)$-state Green-reset invariance on $\mathrm{Tr} \oplus \mathrm{Bool}$. In `Achievability.lean`, the existential claims in `Challenge.lean` are proved by constructing four explicit automaton witnesses: Robbins's 2-state Win-Stay Lose-Shift (`wslsTrans`/`wslsArm`), Tsetlin's irreducible $2N$-state linear-tactic automaton (`tsetlinTrans`/`halfArm`), the two-absorber $2N$-state Double Tsetlin Trap (`trapTrans`/`halfArm`, analyzed via a discrete harmonic potential on $\{0, \dots, 2N-1\}$), and the irreducible $2N$-state Run-of-Tails Reset automaton (`resetTrans`/`halfArm`).

### Module Layout

- `Challenge.lean` — small, self-contained statement surface (imports only real `log` and `sqrt` from Mathlib).
- `Solution.lean` — connects all six advertised theorems in `comparator.json` to their complete proofs.
- `CoverHellmanBandit/Defs.lean` — shared model definitions and closed-form constants.
- `CoverHellmanBandit/Constants.lean` — constant positivity, two-coin gap, Robbins $S = 2$ threshold equivalence, and exponential concentration estimates.
- `CoverHellmanBandit/MarkovChain.lean` — finite state-dependent Markov decomposition, finite Green potentials, hitting probabilities, 6-line uniqueness on irreducible classes, and Bolzano–Weierstrass Cesàro convergence.
- `CoverHellmanBandit/GaugeCutLoss.lean` — arrow normalization, gauge sorting, gauge cut-flux sandwich, canonical gauge cut loss telescoping, regular-cut concentration, 4-arm-pair midpoint drift bound, and out-degree-2 fiber block bound.
- `CoverHellmanBandit/CoreBound.lean` — finite-unrolling Abel $\delta$-restart proof of `universal_gauge_converse`, balanced $\lambda$-state selection, global midpoint transport, and irreducible / two-absorber wedge core bounds.
- `CoverHellmanBandit/GeneralConverse.lean` — general non-unichain $(T+2)$-state Green-reset synthesis and proof of `universal_strict_randomization_gap`.
- `CoverHellmanBandit/Achievability.lean` — explicit witness constructions (`wslsTrans`, `tsetlinTrans`, `trapTrans`, `resetTrans`) proving `robbins_two_state_dichotomy`, `universal_irreducible_achievability`, and `outer_triangles_exact_capacity`.
- `comparator.json` — `lake comparator` verification contract for all six theorems under `["propext", "Quot.sound", "Classical.choice"]`.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.
- `docbuild/` — nested `doc-gen4` API documentation project.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

The Linux CI workflow (`.github/workflows/ci.yml`) runs `check-lean-sources.py`, `validate-formalization.rb`, `lake build`, `doc-gen4`, and sandboxed `lake comparator` (`Lean` `v4.37.1`, `con-ron`, and `NanoDa`). Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
