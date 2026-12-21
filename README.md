# Deterministic Time-Invariant Finite-Memory Two-Armed Bandit Theory

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked **Lean 4.37.1 + Mathlib v4.37.1** formalization resolving the finite-size converse, strict randomization gap, two-state dichotomy, and outer-triangle exponent capacity for the **Robbins (1956)** and **Cover–Hellman (1970)** **deterministic time-invariant finite-memory two-armed bandit problem (TABP)** across the entire open parameter triangle $0 < q < p < 1$ — without any `unichain`, `irreducible`, or `aperiodic` restriction on the deterministic $S$-state transition graph.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Companion Formalization:** [`PALOMAR-2026-12-21-000016` (`v1`)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000016&version=1) (*Unconditional Converse for Deterministic Finite-Memory Binary Hypothesis Testing*)
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Trust Surface:** `Challenge.lean` (`283` lines) imports **only** `Mathlib.Analysis.SpecialFunctions.Log.Basic` and `Mathlib.Analysis.SpecialFunctions.Sqrt`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` unresolved `sorry`s in proof modules)
- **License:** Apache-2.0

---

## Mathematical Background & Principal Results

In **Herbert Robbins's** foundational 1956 paper *A Sequential Decision Problem with a Finite Memory* (*PNAS* 42(12):920–923) and **Thomas M. Cover and Martin E. Hellman's** 1970 paper *The Two-Armed-Bandit Problem with Time-Invariant Finite Memory* (*IEEE Trans. Inf. Theory* 16(2):185–195), an $S$-state finite-memory learner sequentially pulls one of two independent Bernoulli arms (`A` and `B`) with unknown reward biases $(p, q)$ or $(q, p)$ ($0 < q < p < 1$) under uniform prior $(1/2, 1/2)$, seeking to minimize the Cesàro time-averaged probability $R_\infty$ of pulling the inferior arm.

For **randomized** $S$-state machines, Cover and Hellman (1970, Theorem 3, Eq. (51)) proved that the infimum asymptotic regret is

$$R_{\mathrm{TAB,rand}}(S; p, q) = \frac{1}{\bar{l}^{\,S-1} + 1}, \qquad \bar{l}(p, q) = \max\!\left(\frac{p}{q},\, \frac{1-q}{1-p}\right),$$

achieving the **two-coin exponent** $E_{\mathrm{TAB,rand}}(p, q) = \ln \bar{l}(p, q)$, which strictly exceeds the passive **single-coin hypothesis-testing exponent**

$$E_{\mathrm{HT,rand}}(p, q) = \frac{1}{2}\ln\gamma(p, q), \qquad \gamma(p, q) = \frac{p(1-q)}{q(1-p)},$$

whenever $p + q \neq 1$ (*"Two coins are better than one"*). By contrast, the general theory of **deterministic** (zero-randomization) time-invariant $S$-state bandit machines $(f, e, s_0)$ — where $f : \mathrm{Fin}\, S \to \mathrm{Bool} \to \mathrm{Fin}\, S$ updates memory solely from the binary reward and $e : \mathrm{Fin}\, S \to \mathrm{Bool}$ selects the arm deterministically — remained open across general transition topologies (including reducible, periodic, absorbing, and multi-recurrent chains).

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
   At $S = 2$, the exact minimum asymptotic regret over all $128$ deterministic $2$-state bandits $(f, e, s_0)$ is Robbins's (1956) Win-Stay Lose-Shift value
   $$\min_{(f, e, s_0)} R_\infty = \frac{1 - p}{2 - p - q} = \frac{1}{\ell_T(p, q) + 1},$$
   attained by an irreducible $2$-state machine, which equals Cover & Hellman's randomized $2$-state infimum $R_{\mathrm{TAB,rand}}(2; p, q) = \frac{1}{\bar{l} + 1}$ **if and only if** $1 \le p + q$ (and is strictly worse whenever $p + q < 1$).

4. **`CoverHellmanBandit.universal_strict_randomization_gap` (*Universal Strict Asymptotic Regret-Exponent Gap*)**:
   For **every** $S \ge 1$ and **every** deterministic $S$-state bandit $(f, e, s_0)$ across the entire open triangle $0 < q < p < 1$ (including the symmetric diagonal $p + q = 1$ and arbitrary multi-recurrent graphs),
   $$R_\infty \;\ge\; \frac{c_{\mathrm{TAB}}(p, q)}{S^2}\exp\!\bigl(-(E_{\mathrm{TAB,rand}}(p, q) - \eta_{\mathrm{TAB}}(p, q))\, S\bigr),$$
   and equivalently $-\frac{\ln R_\infty}{S} \le E_{\mathrm{TAB,rand}}(p, q) - \eta_{\mathrm{TAB}}(p, q) + \frac{2\ln S - \ln c_{\mathrm{TAB}}(p, q)}{S}$, establishing a strict asymptotic regret-exponent ceiling strictly below $E_{\mathrm{TAB,rand}}(p, q)$ everywhere in $0 < q < p < 1$.

5. **`CoverHellmanBandit.outer_triangles_exact_capacity` (*Exact Outer-Triangle Exponent $E_{\mathrm{HT,rand}}(p, q)$ for $S = 2N$*)**:
   - **High-reward triangle $\frac{1}{2} < q < p < 1$ ($N \ge 1$):** an explicit **irreducible** $2N$-state Tsetlin bandit achieves $R_\infty \le \frac{p}{2q - 1}\exp(-E_{\mathrm{HT,rand}}(p, q)\cdot 2N)$.
   - **Low-reward triangle $0 < q < p < \frac{1}{2}$ ($N \ge 2$):** an explicit $2N$-state two-absorber **Double Tsetlin Trap** bandit achieves $R_\infty \le \frac{\gamma(p, q)(1 - p)}{1 - 2p}\exp(-E_{\mathrm{HT,rand}}(p, q)\cdot 2N)$.

   Together with `universal_gauge_converse`, these constructions pin down the exact deterministic bandit exponent $E_{\mathrm{det}}^*(p, q) = E_{\mathrm{HT,rand}}(p, q)$ along even state counts $S = 2N$ (and up to a constant factor for odd $S$ by dummy-state padding) throughout both outer triangles $(p - \frac{1}{2})(q - \frac{1}{2}) > 0$.

6. **`CoverHellmanBandit.universal_irreducible_achievability` (*Universal Strongly Connected Achievability*)**:
   For **every** $0 < q < p < 1$ and **every** $N \ge 1$, an explicit strongly connected $2N$-state **Run-of-Tails Reset** bandit achieves exponential regret decay
   $$R_\infty \;\le\; \frac{p}{q}\exp\!\left(-\frac{1}{2}\ln\frac{1 - q}{1 - p}\cdot 2N\right).$$

---

## Key Proof Ideas & Repository Map

- **Gauge-Transformed Cut-Flux Identity (`GaugeCutLoss.lean`, `CoreBound.lean`):**
  In an active bandit, the state-transition matrices under $H_0$ and $H_1$ pull different coins depending on $e(i) \in \{A, B\}$, destroying naive likelihood-ratio monotonicity. Introducing the arm-dependent **gauge-tilted likelihood ratio**
  $$\tilde{\lambda}_i = \frac{w_i^{(0)}}{w_i^{(1)}} \left(\frac{\ell_H}{\ell_T}\right)^{\mathbf{1}_{e(i)=A}}$$
  restores universal arrow bounds $1/\ell_T \le \alpha_{i,b}^{(0)}/\alpha_{i,b}^{(1)} \le \ell_H$ across **both** arms simultaneously, yielding an exact finite-unrolling Abel $\delta$-restart gauge sandwich with zero `tsum` overhead and eliminating the $1/S^2$ factor in `universal_gauge_converse`.
- **Exact Zero-Drift Cancellation on Mixed Arm Cuts (`GaugeCutLoss.lean`):**
  For the midpoint log-potential $\Psi_{\mathrm{mid}}(i) = \frac{1}{2}\ln(w_i^{(0)} w_i^{(1)})$ inside the symmetric wedge near $p + q = 1$, mixed-arm regular gauge cuts $(e(u), e(v)) \in \{(A, B), (B, A)\}$ cancel the single-step drift **identically to zero** (up to concentration $O(\delta)$), while same-arm cuts $(A, A)$ and $(B, B)$ drift by at most $2\sigma_{\mathrm{mid}}(p, q)$, enabling a unified transport bound across $p + q = 1$ without case splits around $1/2$.
- **General Non-Unichain Reduction & Harmonic Trap Martingale (`MarkovChain.lean`, `GeneralConverse.lean`, `Achievability.lean`):**
  Arbitrary reducible and multi-recurrent deterministic bandits are decomposed via Bolzano–Weierstrass Cesàro convergence and finite-horizon $(T+2)$-state Green-reset invariance on $\mathrm{Tr} \oplus \mathrm{Bool}$. Conversely, for $0 < q < p < 1/2$, where any strongly connected single-exit cycle suffers low-Heads blockage, the $2N$-state **Double Tsetlin Trap** uses symmetric absorbing commitments evaluated via an exact discrete harmonic potential on $\{0, \dots, 2N-1\}$.

### Module Layout

- `Challenge.lean` — small, self-contained statement surface (`283` lines; imports only real `log` and `sqrt` from Mathlib).
- `Solution.lean` — connects all six advertised theorems in `comparator.json` to their complete proofs.
- `CoverHellmanBandit/Defs.lean` — shared model definitions and closed-form constants.
- `CoverHellmanBandit/Constants.lean` — constant positivity, two-coin gap, Robbins $S = 2$ threshold equivalence, and exponential concentration estimates.
- `CoverHellmanBandit/MarkovChain.lean` — finite state-dependent Markov decomposition, finite Green potentials, hitting probabilities, 6-line uniqueness on irreducible classes, and Bolzano–Weierstrass Cesàro convergence.
- `CoverHellmanBandit/GaugeCutLoss.lean` — arrow normalization, gauge sorting, gauge cut-flux sandwich, canonical gauge cut loss telescoping, regular-cut concentration, 4-arm-pair midpoint drift bound, and out-degree-2 fiber block bound.
- `CoverHellmanBandit/CoreBound.lean` — finite-unrolling Abel $\delta$-restart proof of `universal_gauge_converse`, balanced $\lambda$-state selection, global midpoint transport, and irreducible / two-absorber wedge core bounds.
- `CoverHellmanBandit/GeneralConverse.lean` — general non-unichain $(T+2)$-state Green-reset synthesis and proof of `universal_strict_randomization_gap`.
- `CoverHellmanBandit/Achievability.lean` — constructive proofs of `robbins_two_state_dichotomy`, `universal_irreducible_achievability` (Run-of-Tails Reset), and `outer_triangles_exact_capacity` (irreducible Tsetlin + Double Tsetlin Trap).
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

The Linux CI workflow (`.github/workflows/ci.yml`) runs `check-lean-sources.py`, `validate-formalization.rb`, `lake build`, `doc-gen4`, and sandboxed `lake comparator` (including the bundled `nanoda_bin` and `con-ron` independent proof kernels). Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
