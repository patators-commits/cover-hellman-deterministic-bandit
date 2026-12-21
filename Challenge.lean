module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Deterministic Time-Invariant Finite-Memory Two-Armed Bandit Theory

Human-auditable statement surface resolving the finite-size converse, randomization
penalty, two-state dichotomy, and outer-regime exponent capacity for the
Robbins (1956) and Cover–Hellman (1970) deterministic time-invariant finite-memory
two-armed bandit problem across the entire open parameter triangle `0 < q < p < 1`.

## Mathematical Setting

Two independent Bernoulli arms `A` (`true`) and `B` (`false`) have unknown reward
probabilities `(p, q)` or `(q, p)` with `0 < q < p < 1` under uniform prior `(1/2, 1/2)`
(Cover & Hellman, *IEEE Trans. Inf. Theory* 16(2):185–195, 1970, Sections I, III):
- under `H₀`, Arm `A ~ Bern(p)` and Arm `B ~ Bern(q)` (Arm `A` is superior);
- under `H₁`, Arm `A ~ Bern(q)` and Arm `B ~ Bern(p)` (Arm `B` is superior).

An `S`-state **deterministic** time-invariant bandit automaton `(f, e, s₀)` consists of:
- `f : Fin S → Bool → Fin S`, the deterministic state-transition function upon observing
  the pulled arm's binary reward (`true` = Heads/`1`, `false` = Tails/`0`);
- `e : Fin S → Bool`, the deterministic arm-selection rule (`true` = Arm `A`, `false` = Arm `B`);
- `s₀ : Fin S`, the initial memory state at `t = 0`;
- `cesaroRegret f e p q s₀ M`, the Cesàro time-averaged probability of pulling the
  inferior arm over the first `M` steps (`1 - r` in Cover & Hellman 1970, Eqs. (22)–(24)).

For **randomized** `S`-state machines, Cover and Hellman (1970, Theorem 3, Eq. (51))
proved that the infimum asymptotic regret is `R_TAB_rand(S; p, q) = 1 / (l̄^{S-1} + 1)`
with `l̄ = max(p/q, (1-q)/(1-p))`, achieving the two-coin exponent `E_TAB_rand = ln l̄`,
which strictly exceeds the passive single-coin exponent
`E_HT_rand = (1/2) ln ((p(1-q)) / (q(1-p)))` whenever `p + q ≠ 1`.

## Principal Results Advertised Here

Without any `unichain`, `irreducible`, or `aperiodic` assumption on `f`:
1. `eta_TAB_pos_and_two_coin_gap`: `0 < eta_TAB(p, q) < E_TAB_rand(p, q)`, `c_TAB(p, q) > 0`,
   and `E_HT_rand(p, q) ≤ E_TAB_rand(p, q)` with strict inequality iff `p + q ≠ 1`;
2. `universal_gauge_converse`: for every `S ≥ 2` and every deterministic `S`-state bandit,
   `cesaroRegret` converges to an exact limit `R_inf ≥ 1 / (1 + ℓ_T γ^{(S-2)/2}) ≥ (1/2) e^{-E_HT_rand S}`,
   proving that Cover & Hellman's two-coin exponent advantage completely vanishes without
   randomization;
3. `robbins_two_state_dichotomy`: for `S = 2`, the exact minimum asymptotic regret over all
   deterministic bandits is `(1 - p) / (2 - p - q)`, with existence of an irreducible 2-state
   achiever (witnessed in the proof by Robbins's 1956 Win-Stay Lose-Shift rule), matching
   `R_TAB_rand 2 p q` if and only if `1 ≤ p + q`;
4. `universal_strict_randomization_gap`: for every `S ≥ 1` and every deterministic `S`-state
   bandit across all `0 < q < p < 1` (including `p + q = 1` and arbitrary multi-recurrent graphs),
   `R_inf ≥ (c_TAB(p, q) / S²) exp(-(E_TAB_rand(p, q) - eta_TAB(p, q)) S)`;
5. `outer_triangles_exact_capacity`: existence of `2N`-state deterministic bandits achieving
   exponent `E_HT_rand(p, q)` — an irreducible `2N`-state machine for `1/2 < q < p < 1` (`N ≥ 1`,
   witnessed in the proof by Tsetlin's linear-tactic automaton) and an unrestricted `2N`-state
   machine for `0 < q < p < 1/2` (`N ≥ 2`, witnessed in the proof by a two-absorber Double Tsetlin
   Trap) — matching `universal_gauge_converse`;
6. `universal_irreducible_achievability`: existence of an irreducible `2N`-state deterministic
   bandit (witnessed in the proof by a Run-of-Tails Reset machine) achieving exponential regret
   decay `(p/q) exp(-(1/2) ln((1-q)/(1-p)) * 2N)` throughout all `0 < q < p < 1`.
-/

namespace CoverHellmanBandit

/-- A deterministic `S`-state finite-memory transition function updating the current
state in `Fin S` upon observing the binary reward (`true` = Heads/`1`, `false` = Tails/`0`)
of the pulled arm. -/
abbrev TransRule (S : ℕ) : Type := Fin S → Bool → Fin S

/-- A deterministic `S`-state arm-selection rule (`true` = Arm `A`, `false` = Arm `B`). -/
abbrev ArmRule (S : ℕ) : Type := Fin S → Bool

/-- Initial point-mass state distribution concentrated at `s₀`. -/
noncomputable def initDist {S : ℕ} (s₀ : Fin S) : Fin S → ℝ :=
  fun i => if i = s₀ then 1 else 0

/-- Effective Heads probability at state `i` under hypothesis `H₀`
(Arm `A ~ Bern(p)`, Arm `B ~ Bern(q)`; Arm `A` is superior). -/
noncomputable def armBias0 {S : ℕ} (p q : ℝ) (e : ArmRule S) (i : Fin S) : ℝ :=
  if e i then p else q

/-- Effective Heads probability at state `i` under hypothesis `H₁`
(Arm `A ~ Bern(q)`, Arm `B ~ Bern(p)`; Arm `B` is superior). -/
noncomputable def armBias1 {S : ℕ} (p q : ℝ) (e : ArmRule S) (i : Fin S) : ℝ :=
  if e i then q else p

/-- One-step Markov state-distribution operator under state-dependent Heads
probabilities `θ : Fin S → ℝ`. -/
noncomputable def banditStep {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (μ : Fin S → ℝ) :
    Fin S → ℝ :=
  fun j => ∑ i : Fin S, μ i *
    ((if f i true = j then θ i else 0) + (if f i false = j then 1 - θ i else 0))

/-- Instantaneous inferior-arm selection probability (bandit regret, Cover & Hellman
1970, Eqs. (22)–(24)) at step `t` under uniform prior `(1/2, 1/2)`. -/
noncomputable def stepRegret {S : ℕ} (f : TransRule S) (e : ArmRule S)
    (p q : ℝ) (s₀ : Fin S) (t : ℕ) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ i : Fin S, if e i = false then (banditStep f (armBias0 p q e))^[t] (initDist s₀) i else 0) +
     (∑ i : Fin S, if e i = true then (banditStep f (armBias1 p q e))^[t] (initDist s₀) i else 0))

/-- Cesàro time-averaged inferior-arm selection proportion over the first `M` steps
(Robbins 1956; Cover & Hellman, *IEEE Trans. Inf. Theory* 1970, Section III). -/
noncomputable def cesaroRegret {S : ℕ} (f : TransRule S) (e : ArmRule S)
    (p q : ℝ) (s₀ : Fin S) (M : ℕ) : ℝ :=
  (1 / (M : ℝ)) * ∑ t ∈ Finset.range M, stepRegret f e p q s₀ t

/-- Directed state reachability in the deterministic transition graph `f`. -/
def Reach {S : ℕ} (f : TransRule S) : Fin S → Fin S → Prop :=
  Relation.ReflTransGen (fun u v => f u true = v ∨ f u false = v)

/-- Strong connectivity (irreducibility) of the deterministic transition graph `f`. -/
def IsIrreducible {S : ℕ} (f : TransRule S) : Prop :=
  ∀ u v : Fin S, Reach f u v

/-- Heads likelihood ratio `ℓ_H(p, q) = p / q > 1` for `0 < q < p < 1`. -/
noncomputable def ell_H (p q : ℝ) : ℝ := p / q

/-- Tails likelihood ratio `ℓ_T(p, q) = (1 - q) / (1 - p) > 1` for `0 < q < p < 1`. -/
noncomputable def ell_T (p q : ℝ) : ℝ := (1 - q) / (1 - p)

/-- Maximum single-observation likelihood ratio `l̄(p, q) = max(p/q, (1-q)/(1-p))`
governing Cover & Hellman's (1970, Theorem 3) optimal randomized bandit. -/
noncomputable def l_bar (p q : ℝ) : ℝ := max (ell_H p q) (ell_T p q)

/-- Full single-coin odds-ratio multiplier `γ(p, q) = (p(1 - q)) / (q(1 - p))`. -/
noncomputable def gammaParam (p q : ℝ) : ℝ := (p * (1 - q)) / (q * (1 - p))

/-- Cover & Hellman's (1970, Theorem 3, Eq. (51)) infimum asymptotic regret over all
randomized `S`-state finite-memory two-armed bandit machines: `1 / (l̄^{S-1} + 1)`. -/
noncomputable def R_TAB_rand (S : ℕ) (p q : ℝ) : ℝ :=
  1 / (l_bar p q ^ (S - 1) + 1)

/-- Cover & Hellman's (1970) optimal randomized two-armed bandit exponent `ln l̄(p, q)`. -/
noncomputable def E_TAB_rand (p q : ℝ) : ℝ := Real.log (l_bar p q)

/-- Hellman & Cover's (1970) optimal randomized passive single-coin hypothesis-testing
exponent `(1/2) ln ((p(1 - q)) / (q(1 - p)))`. -/
noncomputable def E_HT_rand (p q : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (gammaParam p q)

/-- Midpoint log-drift asymmetry `σ_mid(p, q) = (1/2) |ln (pq / ((1-p)(1-q)))|`
(vanishing if and only if `p + q = 1`). -/
noncomputable def sigma_mid (p q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * |Real.log ((p * q) / ((1 - p) * (1 - q)))|

/-- Minimum single-step transition probability `m(p, q) = min(p, 1-p, q, 1-q)`. -/
noncomputable def minParam (p q : ℝ) : ℝ :=
  min (min p (1 - p)) (min q (1 - q))

/-- Explicit gauge-cut concentration tolerance `ε₀(p, q)`. -/
noncomputable def eps0 (p q : ℝ) : ℝ :=
  min (1 / 5 : ℝ) (min (minParam p q / 2) ((2 * E_HT_rand p q) / 32))

/-- Explicit good gauge-cut loss threshold `τ(p, q) > 0`. -/
noncomputable def tau (p q : ℝ) : ℝ :=
  min (1 / 2 : ℝ)
    (min ((2 * E_HT_rand p q) / 16)
      (((1 - Real.exp (-(3 / 2 : ℝ) * E_HT_rand p q)) / 2) * eps0 p q))

/-- Continuous symmetric-wedge exponent penalty `η_wedge(p, q) ≥ 0` active near `p + q = 1`. -/
noncomputable def eta_wedge (p q : ℝ) : ℝ :=
  max 0 ((1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q) /
    (1 + 12 * (-Real.log (minParam p q)) / tau p q)

/-- Universal strict deterministic bandit exponent gap `η_TAB(p, q) > 0` separating
deterministic finite-memory bandits from Cover & Hellman's randomized optimum `E_TAB_rand`
throughout the entire open triangle `0 < q < p < 1`. -/
noncomputable def eta_TAB (p q : ℝ) : ℝ :=
  (E_TAB_rand p q - E_HT_rand p q) + eta_wedge p q

/-- Explicit additive log-prefactor constant `K_wedge(p, q)` in the symmetric wedge. -/
noncomputable def K_wedge (p q : ℝ) : ℝ :=
  (7 * (2 * E_HT_rand p q) + (8 + 12 * (2 * E_HT_rand p q) / tau p q) *
      (-Real.log (minParam p q))) /
    (2 * (1 + 12 * (-Real.log (minParam p q)) / tau p q))

/-- Explicit irreducible / two-absorber prefactor `c₀_TAB(p, q) = e^{-K_wedge(p, q)} / 2`. -/
noncomputable def c0_TAB (p q : ℝ) : ℝ :=
  Real.exp (-K_wedge p q) / 2

/-- Explicit universal general-machine prefactor `c_TAB(p, q) > 0`. -/
noncomputable def c_TAB (p q : ℝ) : ℝ :=
  min (c0_TAB p q) (2 * c0_TAB p q ^ 2 * Real.exp (-(E_TAB_rand p q - eta_TAB p q)))

/-- Exact positivity and strict separation of `η_TAB(p, q)` and `c_TAB(p, q)`, together
with Cover & Hellman's two-coin inequality `E_HT_rand ≤ E_TAB_rand` (strict iff `p + q ≠ 1`). -/
theorem eta_TAB_pos_and_two_coin_gap (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < eta_TAB p q ∧ eta_TAB p q < E_TAB_rand p q ∧ 0 < c_TAB p q ∧
      E_HT_rand p q ≤ E_TAB_rand p q ∧
      (E_HT_rand p q < E_TAB_rand p q ↔ p + q ≠ 1) := by
  sorry

/-- **Collapse of Cover & Hellman's Two-Coin Advantage (Exact Finite-Size Gauge Converse)**:
For every `0 < q < p < 1`, every `S ≥ 2`, and every deterministic `S`-state bandit
`(f, e, s₀)` (with no `unichain`, `irreducible`, or `aperiodic` assumption), the Cesàro
regret converges to an exact limit `R_inf` bounded below by
`1 / (1 + ℓ_T(p, q) * γ(p, q)^{(S-2)/2})` (and `(1/2) exp(-E_HT_rand(p, q) * S)`),
eliminating the `1/S²` polynomial prefactor and capping the deterministic bandit exponent
at the single-coin rate `E_HT_rand(p, q)`. -/
theorem universal_gauge_converse (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (S : ℕ) (hS : 2 ≤ S)
    (f : TransRule S) (e : ArmRule S) (s₀ : Fin S) :
    ∃ R_inf : ℝ,
      Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop (nhds R_inf) ∧
      1 / (1 + ell_T p q * Real.sqrt (gammaParam p q ^ (S - 2))) ≤ R_inf ∧
      (1 / 2 : ℝ) * Real.exp (-E_HT_rand p q * (S : ℝ)) ≤ R_inf := by
  sorry

/-- **Exact `S = 2` Robbins (1956) Solution and Randomization Dichotomy**:
Across all `0 < q < p < 1`, every 2-state deterministic bandit has asymptotic Cesàro regret
at least `(1 - p) / (2 - p - q)`, there exists an irreducible 2-state deterministic bandit
attaining `(1 - p) / (2 - p - q)` (witnessed in the proof by Robbins's Win-Stay Lose-Shift
rule), and `(1 - p) / (2 - p - q)` equals Cover & Hellman's 2-state randomized infimum
`R_TAB_rand 2 p q = 1 / (l̄ + 1)` if and only if `1 ≤ p + q`. -/
theorem robbins_two_state_dichotomy (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    (∀ (f : TransRule 2) (e : ArmRule 2) (s₀ : Fin 2),
      ∃ R_inf : ℝ,
        Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop (nhds R_inf) ∧
        (1 - p) / (2 - p - q) ≤ R_inf) ∧
    (∃ (f : TransRule 2) (e : ArmRule 2) (s₀ : Fin 2),
      IsIrreducible f ∧
      Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop
        (nhds ((1 - p) / (2 - p - q)))) ∧
    ((1 - p) / (2 - p - q) = R_TAB_rand 2 p q ↔ 1 ≤ p + q) := by
  sorry

/-- **Universal Unconditional Strict Regret-Exponent Gap Across All `0 < q < p < 1`**:
For every `S ≥ 1` and every deterministic `S`-state bandit `(f, e, s₀)` (including
reducible, periodic, absorbing, and multi-recurrent graphs, and including the symmetric
diagonal `p + q = 1`), `cesaroRegret` converges to an exact limit `R_inf` obeying the
explicit finite-size lower bound `(c_TAB(p, q) / S²) exp(-(E_TAB_rand(p, q) - η_TAB(p, q)) S)`
and the strict asymptotic regret-exponent ceiling `E_TAB_rand(p, q) - η_TAB(p, q) < E_TAB_rand(p, q)`. -/
theorem universal_strict_randomization_gap (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (S : ℕ) (hS : 1 ≤ S)
    (f : TransRule S) (e : ArmRule S) (s₀ : Fin S) :
    ∃ R_inf : ℝ,
      Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop (nhds R_inf) ∧
      (c_TAB p q / (S : ℝ) ^ 2) *
        Real.exp (-(E_TAB_rand p q - eta_TAB p q) * (S : ℝ)) ≤ R_inf ∧
      -Real.log R_inf / (S : ℝ) ≤
        E_TAB_rand p q - eta_TAB p q +
          (2 * Real.log (S : ℝ) - Real.log (c_TAB p q)) / (S : ℝ) := by
  sorry

/-- **Exact Outer-Triangle Deterministic Bandit Exponent `E_HT_rand(p, q)` (`S = 2N`)**:
(1) For `1/2 < q < p < 1` and every `N ≥ 1`, there exists an irreducible `2N`-state
    deterministic bandit achieving asymptotic regret `≤ (p / (2q - 1)) exp(-E_HT_rand(p, q) * 2N)`
    (witnessed in the proof by Tsetlin's linear-tactic automaton).
(2) For `0 < q < p < 1/2` and every `N ≥ 2`, there exists a `2N`-state deterministic bandit
    (with no structural condition imposed in the statement; witnessed in the proof by a
    two-absorber Double Tsetlin Trap) achieving asymptotic regret
    `≤ (γ(p, q)(1 - p) / (1 - 2p)) exp(-E_HT_rand(p, q) * 2N)`.
Combined with `universal_gauge_converse`, these existence bounds match the single-coin
exponent `E_HT_rand(p, q) < E_TAB_rand(p, q)` throughout `(p - 1/2)(q - 1/2) > 0`. -/
theorem outer_triangles_exact_capacity (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    (1 / 2 < q → ∀ N : ℕ, 1 ≤ N →
      ∃ (f : TransRule (2 * N)) (e : ArmRule (2 * N)) (s₀ : Fin (2 * N)) (R_inf : ℝ),
        IsIrreducible f ∧
        Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop (nhds R_inf) ∧
        R_inf ≤ (p / (2 * q - 1)) *
          Real.exp (-E_HT_rand p q * ((2 * N : ℕ) : ℝ))) ∧
    (p < 1 / 2 → ∀ N : ℕ, 2 ≤ N →
      ∃ (f : TransRule (2 * N)) (e : ArmRule (2 * N)) (s₀ : Fin (2 * N)) (R_inf : ℝ),
        Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop (nhds R_inf) ∧
        R_inf ≤ (gammaParam p q * (1 - p) / (1 - 2 * p)) *
          Real.exp (-E_HT_rand p q * ((2 * N : ℕ) : ℝ))) := by
  sorry

/-- **Universal Strongly Connected Deterministic Bandit Achievability Across All `0 < q < p < 1`**:
For every `0 < q < p < 1` and every `N ≥ 1`, there exists an irreducible `2N`-state
deterministic bandit (witnessed in the proof by a Run-of-Tails Reset automaton) achieving
exponential regret decay `R_inf ≤ (p / q) exp(-(1/2) ln((1 - q)/(1 - p)) * 2N)`. -/
theorem universal_irreducible_achievability (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ (f : TransRule (2 * N)) (e : ArmRule (2 * N)) (s₀ : Fin (2 * N)) (R_inf : ℝ),
      IsIrreducible f ∧
      Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop (nhds R_inf) ∧
      R_inf ≤ (p / q) *
        Real.exp (-(1 / 2 : ℝ) * Real.log (ell_T p q) * ((2 * N : ℕ) : ℝ)) := by
  sorry

end CoverHellmanBandit
