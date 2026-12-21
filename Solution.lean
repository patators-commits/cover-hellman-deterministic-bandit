module

public import CoverHellmanBandit

@[expose] public section

/-!
# Proved Solution Surface

Connects every theorem advertised in `Challenge.lean` to its complete
machine-checked proof in `CoverHellmanBandit`, using only the standard axioms
`propext`, `Quot.sound`, and `Classical.choice`.
-/

namespace CoverHellmanBandit

theorem eta_TAB_pos_and_two_coin_gap (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < eta_TAB p q ∧ eta_TAB p q < E_TAB_rand p q ∧ 0 < c_TAB p q ∧
      E_HT_rand p q ≤ E_TAB_rand p q ∧
      (E_HT_rand p q < E_TAB_rand p q ↔ p + q ≠ 1) :=
  eta_TAB_pos_and_two_coin_gap_proof p q hq0 hqp hp1

theorem universal_gauge_converse (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (S : ℕ) (hS : 2 ≤ S)
    (f : TransRule S) (e : ArmRule S) (s₀ : Fin S) :
    ∃ R_inf : ℝ,
      Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop (nhds R_inf) ∧
      1 / (1 + ell_T p q * Real.sqrt (gammaParam p q ^ (S - 2))) ≤ R_inf ∧
      (1 / 2 : ℝ) * Real.exp (-E_HT_rand p q * (S : ℝ)) ≤ R_inf :=
  universal_gauge_converse_proof p q hq0 hqp hp1 S hS f e s₀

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
    ((1 - p) / (2 - p - q) = R_TAB_rand 2 p q ↔ 1 ≤ p + q) :=
  robbins_two_state_dichotomy_proof p q hq0 hqp hp1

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
          (2 * Real.log (S : ℝ) - Real.log (c_TAB p q)) / (S : ℝ) :=
  universal_strict_randomization_gap_proof p q hq0 hqp hp1 S hS f e s₀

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
          Real.exp (-E_HT_rand p q * ((2 * N : ℕ) : ℝ))) :=
  outer_triangles_exact_capacity_proof p q hq0 hqp hp1

theorem universal_irreducible_achievability (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ (f : TransRule (2 * N)) (e : ArmRule (2 * N)) (s₀ : Fin (2 * N)) (R_inf : ℝ),
      IsIrreducible f ∧
      Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop (nhds R_inf) ∧
      R_inf ≤ (p / q) *
        Real.exp (-(1 / 2 : ℝ) * Real.log (ell_T p q) * ((2 * N : ℕ) : ℝ)) :=
  universal_irreducible_achievability_proof p q hq0 hqp hp1 N hN

end CoverHellmanBandit
