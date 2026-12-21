module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Definitions for Deterministic Finite-Memory Two-Armed Bandits

Shared definitions of the Robbins (1956) / Cover–Hellman (1970) deterministic
time-invariant finite-memory two-armed bandit model and explicit closed-form
constants, matching `Challenge.lean` definitionally (`rfl`).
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

/-- Stationary probability distribution predicate for `(f, θ)`. -/
def IsStationary {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (μ : Fin S → ℝ) : Prop :=
  (∀ i : Fin S, 0 ≤ μ i) ∧ (∑ i : Fin S, μ i = 1) ∧ banditStep f θ μ = μ

/-- Optimal stationary overlap `(1/2) ∑ᵢ min(μ₀ i, μ₁ i)`. -/
noncomputable def optStatError {S : ℕ} (μ0 μ1 : Fin S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin S, min (μ0 i) (μ1 i)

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

/-- Maximum single-observation likelihood ratio `l̄(p, q) = max(p/q, (1-q)/(1-p))`. -/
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

/-- Midpoint log-drift asymmetry `σ_mid(p, q) = (1/2) |ln (pq / ((1-p)(1-q)))|`. -/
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

/-- Universal strict deterministic bandit exponent gap `η_TAB(p, q) > 0`. -/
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

end CoverHellmanBandit
