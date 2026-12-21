module

public import CoverHellmanBandit.Defs
public import Mathlib.Tactic

@[expose] public section

/-!
# Explicit Constant Bounds, Two-Coin Inequality, and Concentration Tolerances

Proves strict positivity, strict randomized-vs-deterministic gap
`0 < eta_TAB(p, q) < E_TAB_rand(p, q)`, Cover & Hellman's two-coin inequality
`E_HT_rand(p, q) ≤ E_TAB_rand(p, q)` (strict iff `p + q ≠ 1`), Robbins's `S = 2`
threshold equivalence `(1 - p)/(2 - p - q) = R_TAB_rand 2 p q ↔ 1 ≤ p + q`, and
regular gauge-cut concentration inequalities (`eps1Val`, `eps2Val`, `deltaVal`).
-/

namespace CoverHellmanBandit

/-- Upward gauge-cut concentration residual `ε₁(p, q)`. -/
noncomputable def eps1Val (p q : ℝ) : ℝ :=
  (1 - Real.exp (-tau p q)) / (1 - Real.exp (tau p q - 2 * E_HT_rand p q))

/-- Downward gauge-cut concentration residual `ε₂(p, q)`. -/
noncomputable def eps2Val (p q : ℝ) : ℝ :=
  (Real.exp (tau p q) - 1) / (Real.exp (2 * E_HT_rand p q - tau p q) - 1)

/-- Logarithmic step-drift residual `δ(p, q) ≤ E_HT_rand(p, q) / 4` on regular gauge cuts. -/
noncomputable def deltaVal (p q : ℝ) : ℝ :=
  tau p q + max (-Real.log (1 - eps1Val p q)) (-Real.log (1 - eps2Val p q))

lemma ell_H_gt_one {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) : 1 < ell_H p q := by
  unfold ell_H
  rwa [one_lt_div hq0]

lemma ell_H_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) : 0 < ell_H p q :=
  lt_trans zero_lt_one (ell_H_gt_one hq0 hqp)

lemma ell_T_gt_one {p q : ℝ} (hqp : q < p) (hp1 : p < 1) : 1 < ell_T p q := by
  unfold ell_T
  have h1p : 0 < 1 - p := by linarith
  rw [one_lt_div h1p]
  linarith

lemma ell_T_pos {p q : ℝ} (hqp : q < p) (hp1 : p < 1) : 0 < ell_T p q :=
  lt_trans zero_lt_one (ell_T_gt_one hqp hp1)

lemma l_bar_gt_one {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) : 1 < l_bar p q :=
  lt_of_lt_of_le (ell_H_gt_one hq0 hqp) (le_max_left _ _)

lemma l_bar_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) : 0 < l_bar p q :=
  lt_trans zero_lt_one (l_bar_gt_one hq0 hqp)

lemma gammaParam_eq_mul (p q : ℝ) : gammaParam p q = ell_H p q * ell_T p q := by
  unfold gammaParam ell_H ell_T
  exact mul_div_mul_comm p (1 - q) q (1 - p)

lemma gammaParam_gt_one {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    1 < gammaParam p q := by
  rw [gammaParam_eq_mul]
  have hH := ell_H_gt_one hq0 hqp
  have hT := ell_T_gt_one hqp hp1
  nlinarith

lemma gammaParam_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < gammaParam p q :=
  lt_trans zero_lt_one (gammaParam_gt_one hq0 hqp hp1)

lemma two_mul_E_HT_eq_log_gamma (p q : ℝ) :
    2 * E_HT_rand p q = Real.log (gammaParam p q) := by
  unfold E_HT_rand
  ring

lemma exp_two_mul_E_HT {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    Real.exp (2 * E_HT_rand p q) = gammaParam p q := by
  rw [two_mul_E_HT_eq_log_gamma, Real.exp_log (gammaParam_pos hq0 hqp hp1)]

lemma E_HT_rand_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < E_HT_rand p q := by
  unfold E_HT_rand
  have hlog : 0 < Real.log (gammaParam p q) := Real.log_pos (gammaParam_gt_one hq0 hqp hp1)
  linarith

lemma E_TAB_rand_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) :
    0 < E_TAB_rand p q :=
  Real.log_pos (l_bar_gt_one hq0 hqp)

lemma minParam_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < minParam p q := by
  unfold minParam
  have hp0 : 0 < p := lt_trans hq0 hqp
  exact lt_min (lt_min hp0 (by linarith)) (lt_min hq0 (by linarith))

lemma minParam_le_half (p q : ℝ) : minParam p q ≤ 1 / 2 := by
  unfold minParam
  have h1 : min p (1 - p) ≤ 1 / 2 := by
    rcases le_total p (1 / 2) with h | h
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)
  exact le_trans (min_le_left _ _) h1

lemma minParam_lt_one (p q : ℝ) : minParam p q < 1 :=
  lt_of_le_of_lt (minParam_le_half p q) (by norm_num)

lemma neg_log_minParam_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < -Real.log (minParam p q) := by
  have hlog : Real.log (minParam p q) < 0 :=
    Real.log_neg (minParam_pos hq0 hqp hp1) (minParam_lt_one p q)
  linarith

lemma eps0_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < eps0 p q := by
  unfold eps0
  have hm := minParam_pos hq0 hqp hp1
  have he := E_HT_rand_pos hq0 hqp hp1
  exact lt_min (by norm_num) (lt_min (by linarith) (by linarith))

lemma tau_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < tau p q := by
  unfold tau
  have he := E_HT_rand_pos hq0 hqp hp1
  have heps := eps0_pos hq0 hqp hp1
  have hexp : Real.exp (-(3 / 2 : ℝ) * E_HT_rand p q) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  exact lt_min (by norm_num) (lt_min (by linarith) (mul_pos (by linarith) heps))

lemma ell_H_eq_ell_T_iff {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    ell_H p q = ell_T p q ↔ p + q = 1 := by
  unfold ell_H ell_T
  have h1p : 0 < 1 - p := by linarith
  rw [div_eq_div_iff (ne_of_gt hq0) (ne_of_gt h1p)]
  constructor
  · intro h
    have hfac : (p - q) * (1 - p - q) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hpq | hsum
    · linarith
    · linarith
  · intro h
    nlinarith

lemma ell_H_le_ell_T_iff {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    ell_H p q ≤ ell_T p q ↔ 1 ≤ p + q := by
  unfold ell_H ell_T
  have h1p : 0 < 1 - p := by linarith
  rw [div_le_div_iff₀ hq0 h1p]
  have hident : q * (1 - q) - p * (1 - p) = (p - q) * (p + q - 1) := by ring
  constructor
  · intro h
    have hnn : 0 ≤ (p - q) * (p + q - 1) := by linarith
    have hpq_pos : 0 < p - q := by linarith
    have h2 : 0 ≤ p + q - 1 := nonneg_of_mul_nonneg_right hnn hpq_pos
    linarith
  · intro h
    nlinarith

lemma E_HT_le_and_lt_E_TAB {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    E_HT_rand p q ≤ E_TAB_rand p q ∧
      (E_HT_rand p q < E_TAB_rand p q ↔ p + q ≠ 1) := by
  have hH_pos := ell_H_pos hq0 hqp
  have hT_pos := ell_T_pos hqp hp1
  have hlog_gam : Real.log (gammaParam p q) = Real.log (ell_H p q) + Real.log (ell_T p q) := by
    rw [gammaParam_eq_mul, Real.log_mul (ne_of_gt hH_pos) (ne_of_gt hT_pos)]
  have hHT_eq : E_HT_rand p q = (1 / 2 : ℝ) * (Real.log (ell_H p q) + Real.log (ell_T p q)) := by
    unfold E_HT_rand; rw [hlog_gam]
  unfold E_TAB_rand l_bar
  rcases max_cases (ell_H p q) (ell_T p q) with ⟨hmax, hle⟩ | ⟨hmax, hlt⟩
  · rw [hmax, hHT_eq]
    have hlog_le : Real.log (ell_T p q) ≤ Real.log (ell_H p q) := Real.log_le_log hT_pos hle
    refine ⟨by linarith, ?_⟩
    constructor
    · intro hlt_log hsum1
      have heq := (ell_H_eq_ell_T_iff hq0 hqp hp1).mpr hsum1
      rw [heq] at hlt_log
      linarith
    · intro hne
      have hne_ell : ell_T p q ≠ ell_H p q := fun h =>
        hne ((ell_H_eq_ell_T_iff hq0 hqp hp1).mp h.symm)
      have hlt_ell : ell_T p q < ell_H p q := lt_of_le_of_ne hle hne_ell
      have hlog_lt : Real.log (ell_T p q) < Real.log (ell_H p q) := Real.log_lt_log hT_pos hlt_ell
      linarith
  · rw [hmax, hHT_eq]
    have hlog_lt : Real.log (ell_H p q) < Real.log (ell_T p q) := Real.log_lt_log hH_pos hlt
    refine ⟨by linarith, ?_⟩
    constructor
    · intro _ hsum1
      have heq := (ell_H_eq_ell_T_iff hq0 hqp hp1).mpr hsum1
      linarith
    · intro _
      linarith

lemma sigma_mid_nonneg (p q : ℝ) : 0 ≤ sigma_mid p q := by
  unfold sigma_mid
  positivity

lemma sigma_mid_eq_zero_of_symm {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hsym : p + q = 1) :
    sigma_mid p q = 0 := by
  unfold sigma_mid
  have hp_eq : p = 1 - q := by linarith
  have h1p_eq : 1 - p = q := by linarith
  have hp0 : 0 < p := lt_trans hq0 hqp
  have hrat : (p * q) / ((1 - p) * (1 - q)) = 1 := by
    rw [h1p_eq, ← hp_eq, mul_comm q p]
    exact div_self (ne_of_gt (mul_pos hp0 hq0))
  rw [hrat, Real.log_one, abs_zero, mul_zero]

lemma eta_wedge_bounds {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 ≤ eta_wedge p q ∧ eta_wedge p q ≤ (1 / 4 : ℝ) * E_HT_rand p q := by
  unfold eta_wedge
  have hC := neg_log_minParam_pos hq0 hqp hp1
  have htau := tau_pos hq0 hqp hp1
  have he := E_HT_rand_pos hq0 hqp hp1
  have hsig := sigma_mid_nonneg p q
  have hden1 : 1 < 1 + 12 * (-Real.log (minParam p q)) / tau p q := by
    have : 0 < 12 * (-Real.log (minParam p q)) / tau p q := by positivity
    linarith
  have hden_pos : 0 < 1 + 12 * (-Real.log (minParam p q)) / tau p q := lt_trans zero_lt_one hden1
  have hmax_nn : 0 ≤ max 0 ((1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q) := le_max_left _ _
  have hmax_le : max 0 ((1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q) ≤
      (1 / 4 : ℝ) * E_HT_rand p q :=
    max_le (by linarith) (by linarith)
  constructor
  · exact div_nonneg hmax_nn (le_of_lt hden_pos)
  · rw [div_le_iff₀ hden_pos]
    nlinarith

lemma K_wedge_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < K_wedge p q := by
  unfold K_wedge
  have he := E_HT_rand_pos hq0 hqp hp1
  have hC := neg_log_minParam_pos hq0 hqp hp1
  have htau := tau_pos hq0 hqp hp1
  positivity

lemma c0_TAB_pos (p q : ℝ) : 0 < c0_TAB p q := by
  unfold c0_TAB
  positivity

lemma c0_TAB_lt_half {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    c0_TAB p q < 1 / 2 := by
  unfold c0_TAB
  have hK := K_wedge_pos hq0 hqp hp1
  have hexp : Real.exp (-K_wedge p q) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  linarith

lemma c_TAB_pos (p q : ℝ) : 0 < c_TAB p q := by
  unfold c_TAB
  have hc0 := c0_TAB_pos p q
  exact lt_min hc0 (by positivity)

theorem eta_TAB_pos_and_two_coin_gap_proof (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < eta_TAB p q ∧ eta_TAB p q < E_TAB_rand p q ∧ 0 < c_TAB p q ∧
      E_HT_rand p q ≤ E_TAB_rand p q ∧
      (E_HT_rand p q < E_TAB_rand p q ↔ p + q ≠ 1) := by
  obtain ⟨hHT_le, hHT_lt_iff⟩ := E_HT_le_and_lt_E_TAB hq0 hqp hp1
  obtain ⟨hw_nn, hw_le⟩ := eta_wedge_bounds hq0 hqp hp1
  have he_ht := E_HT_rand_pos hq0 hqp hp1
  have heta_pos : 0 < eta_TAB p q := by
    unfold eta_TAB
    by_cases hsym : p + q = 1
    · have hsig0 := sigma_mid_eq_zero_of_symm hq0 hqp hsym
      have hw_pos : 0 < eta_wedge p q := by
        unfold eta_wedge
        rw [hsig0, mul_zero, sub_zero, max_eq_right (by linarith)]
        have hC := neg_log_minParam_pos hq0 hqp hp1
        have htau := tau_pos hq0 hqp hp1
        positivity
      linarith
    · have hlt := hHT_lt_iff.mpr hsym
      linarith
  have heta_lt : eta_TAB p q < E_TAB_rand p q := by
    unfold eta_TAB
    linarith
  exact ⟨heta_pos, heta_lt, c_TAB_pos p q, hHT_le, hHT_lt_iff⟩

lemma robbins_threshold_iff {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    (1 - p) / (2 - p - q) = R_TAB_rand 2 p q ↔ 1 ≤ p + q := by
  have h1p : 0 < 1 - p := by linarith
  have h2pq : 0 < 2 - p - q := by linarith
  have hT_pos := ell_T_pos hqp hp1
  have hbar_pos := l_bar_pos hq0 hqp
  have hT1 : 0 < ell_T p q + 1 := by linarith
  have hB1 : 0 < l_bar p q + 1 := by linarith
  have hlhs : (1 - p) / (2 - p - q) = 1 / (ell_T p q + 1) := by
    rw [div_eq_div_iff (ne_of_gt h2pq) (ne_of_gt hT1)]
    unfold ell_T
    have h1p_ne : 1 - p ≠ 0 := ne_of_gt h1p
    calc (1 - p) * ((1 - q) / (1 - p) + 1)
        = (1 - p) * ((1 - q) / (1 - p)) + (1 - p) := by ring
      _ = (1 - q) + (1 - p) := by rw [mul_div_cancel₀ _ h1p_ne]
      _ = 1 * (2 - p - q) := by ring
  have hrhs : R_TAB_rand 2 p q = 1 / (l_bar p q + 1) := by
    unfold R_TAB_rand
    norm_num
  rw [hlhs, hrhs]
  rw [div_eq_div_iff (ne_of_gt hT1) (ne_of_gt hB1), one_mul, one_mul]
  have hmax_iff : l_bar p q = ell_T p q ↔ ell_H p q ≤ ell_T p q := max_eq_right_iff
  rw [add_left_inj, hmax_iff]
  exact ell_H_le_ell_T_iff hq0 hqp hp1

/-! ### Elementary Exponential/Logarithmic Concentration Estimates -/

lemma one_sub_exp_neg_le {t : ℝ} : 1 - Real.exp (-t) ≤ t := by
  have h := Real.add_one_le_exp (-t)
  linarith

lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have h := Real.add_one_le_exp (-t); linarith
  have hmul : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t
        ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos t))
      _ = Real.exp (-t + t) := (Real.exp_add (-t) t).symm
      _ = 1 := by simp
  have hexp_le : Real.exp t ≤ 2 := by nlinarith [Real.exp_pos t]
  nlinarith

lemma neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have h1x : 0 < 1 - x := by linarith
  have hdiv_le : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ h1x]; nlinarith
  have hexp : 1 / (1 - x) ≤ Real.exp (2 * x) := by
    have hident : 1 / (1 - x) = x / (1 - x) + 1 := by
      field_simp [ne_of_gt h1x]; ring
    rw [hident]
    exact le_trans (Real.add_one_le_exp (x / (1 - x))) (Real.exp_le_exp.mpr hdiv_le)
  have hlog := Real.log_le_log (div_pos one_pos h1x) hexp
  rw [Real.log_div one_ne_zero (ne_of_gt h1x), Real.log_one, zero_sub, Real.log_exp] at hlog
  exact hlog

lemma one_sub_exp_neg_lt_exp_sub_one {y : ℝ} :
    1 - Real.exp (-y) ≤ Real.exp y - 1 := by
  have h1 : Real.exp (-y) * Real.exp y = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsq : 0 ≤ (Real.exp y - 1) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ Real.exp (-y) * (Real.exp y - 1) ^ 2 :=
    mul_nonneg (le_of_lt (Real.exp_pos (-y))) hsq
  nlinarith

lemma eps1Val_bounds {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 ≤ eps1Val p q ∧ eps1Val p q ≤ eps0 p q := by
  unfold eps1Val
  have htau_pos := tau_pos hq0 hqp hp1
  have htau_le_g : tau p q ≤ (2 * E_HT_rand p q) / 16 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have htau_le_eps : tau p q ≤ ((1 - Real.exp (-(3 / 2 : ℝ) * E_HT_rand p q)) / 2) * eps0 p q :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have he := E_HT_rand_pos hq0 hqp hp1
  have hexp_le : Real.exp (tau p q - 2 * E_HT_rand p q) ≤
      Real.exp (-(3 / 2 : ℝ) * E_HT_rand p q) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp32_lt : Real.exp (-(3 / 2 : ℝ) * E_HT_rand p q) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hden0 : 0 < 1 - Real.exp (-(3 / 2 : ℝ) * E_HT_rand p q) := by linarith
  have hden_pos : 0 < 1 - Real.exp (tau p q - 2 * E_HT_rand p q) := by linarith
  have hnum_nonneg : 0 ≤ 1 - Real.exp (-tau p q) := by
    have hlt : Real.exp (-tau p q) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    linarith
  constructor
  · exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
  · rw [div_le_iff₀ hden_pos]
    have hnum_le : 1 - Real.exp (-tau p q) ≤ tau p q := one_sub_exp_neg_le
    nlinarith [eps0_pos hq0 hqp hp1]

lemma eps2Val_bounds {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 ≤ eps2Val p q ∧ eps2Val p q ≤ eps0 p q := by
  unfold eps2Val
  have htau_pos := tau_pos hq0 hqp hp1
  have htau_le_half : tau p q ≤ 1 / 2 := min_le_left _ _
  have htau_le_g : tau p q ≤ (2 * E_HT_rand p q) / 16 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have htau_le_eps : tau p q ≤ ((1 - Real.exp (-(3 / 2 : ℝ) * E_HT_rand p q)) / 2) * eps0 p q :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have he := E_HT_rand_pos hq0 hqp hp1
  have hexp_ge : Real.exp ((3 / 2 : ℝ) * E_HT_rand p q) ≤
      Real.exp (2 * E_HT_rand p q - tau p q) :=
    Real.exp_le_exp.mpr (by linarith)
  have hcmp := one_sub_exp_neg_lt_exp_sub_one (y := (3 / 2 : ℝ) * E_HT_rand p q)
  have hneg_eq : -((3 / 2 : ℝ) * E_HT_rand p q) = -(3 / 2 : ℝ) * E_HT_rand p q := by ring
  rw [hneg_eq] at hcmp
  have hexp32_lt : Real.exp (-(3 / 2 : ℝ) * E_HT_rand p q) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hden0 : 0 < 1 - Real.exp (-(3 / 2 : ℝ) * E_HT_rand p q) := by linarith
  have hden_pos : 0 < Real.exp (2 * E_HT_rand p q - tau p q) - 1 := by linarith
  have hnum_nonneg : 0 ≤ Real.exp (tau p q) - 1 := by
    have h1 : 1 ≤ Real.exp (tau p q) := by rw [Real.one_le_exp_iff]; linarith
    linarith
  constructor
  · exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
  · rw [div_le_iff₀ hden_pos]
    have hnum_le : Real.exp (tau p q) - 1 ≤ 2 * tau p q :=
      exp_sub_one_le_two_mul (le_of_lt htau_pos) htau_le_half
    nlinarith [eps0_pos hq0 hqp hp1]

lemma max_epsVal_lt {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    max (eps1Val p q) (eps2Val p q) < min (1 / 4 : ℝ) (minParam p q) := by
  have h1 := (eps1Val_bounds hq0 hqp hp1).2
  have h2 := (eps2Val_bounds hq0 hqp hp1).2
  have hmax : max (eps1Val p q) (eps2Val p q) ≤ eps0 p q := max_le h1 h2
  have heps_15 : eps0 p q ≤ 1 / 5 := min_le_left _ _
  have heps_m : eps0 p q ≤ minParam p q / 2 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hm_pos := minParam_pos hq0 hqp hp1
  exact lt_of_le_of_lt hmax (lt_min (by linarith) (by linarith))

lemma deltaVal_bounds {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 ≤ deltaVal p q ∧ deltaVal p q ≤ (2 * E_HT_rand p q) / 8 := by
  unfold deltaVal
  obtain ⟨he1_0, he1_le⟩ := eps1Val_bounds hq0 hqp hp1
  obtain ⟨he2_0, he2_le⟩ := eps2Val_bounds hq0 hqp hp1
  have heps_15 : eps0 p q ≤ 1 / 5 := min_le_left _ _
  have heps_g : eps0 p q ≤ (2 * E_HT_rand p q) / 32 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have htau_pos := tau_pos hq0 hqp hp1
  have htau_le_g : tau p q ≤ (2 * E_HT_rand p q) / 16 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hl1 : -Real.log (1 - eps1Val p q) ≤ 2 * eps1Val p q :=
    neg_log_one_sub_le_two_mul he1_0 (by linarith)
  have hl2 : -Real.log (1 - eps2Val p q) ≤ 2 * eps2Val p q :=
    neg_log_one_sub_le_two_mul he2_0 (by linarith)
  have hnn1 : 0 ≤ -Real.log (1 - eps1Val p q) := by
    have hlog : Real.log (1 - eps1Val p q) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    linarith
  have hmax_nn : 0 ≤ max (-Real.log (1 - eps1Val p q)) (-Real.log (1 - eps2Val p q)) :=
    le_trans hnn1 (le_max_left _ _)
  have hmax_le : max (-Real.log (1 - eps1Val p q)) (-Real.log (1 - eps2Val p q)) ≤
      2 * eps0 p q :=
    max_le (by linarith) (by linarith)
  constructor <;> linarith

end CoverHellmanBandit
