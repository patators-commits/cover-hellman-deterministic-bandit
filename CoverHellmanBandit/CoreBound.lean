module

public import CoverHellmanBandit.GaugeCutLoss

@[expose] public section

/-!
# Universal Gauge Converse (`T2`) and Symmetric-Wedge Core Bounds (`T4`)

Proves:
1. **Universal Finite-Size Gauge Converse (`universal_gauge_converse_proof`)** across all
   `0 < q < p < 1`, all `S ≥ 2`, and all deterministic `S`-state bandits `(f, e, s₀)`
   (with no `unichain`, `irreducible`, or `aperiodic` restriction), using `0-tsum`
   finite-unrolling Abel `δ`-restart invariance, Finset gauge-ratio growth on reachable
   states, odds-ratio completion of the square, and finite summation-by-parts:
   `1 / (1 + ℓ_T(p, q) * √(γ(p, q)^{S-2})) ≤ R_inf` and
   `(1 / 2) * exp(-E_HT_rand(p, q) * S) ≤ R_inf`.
2. **Midpoint-Potential Global Block Transport (`psiMid_global_transport`)** and unified
   symmetric-wedge core bounds for both irreducible stationary classes (`irreducible_wedge_core`)
   and two-absorber Green-reset machines (`absorbing_wedge_core`).
-/

namespace CoverHellmanBandit

set_option maxHeartbeats 600000

/-! ### Graph Exit Helper -/

lemma exists_pred_exit {n : ℕ} (f : TransRule n) (P : Fin n → Prop)
    {u v : Fin n} (hreach : Reach f u v) (hu : P u) (hv : ¬ P v) :
    ∃ x y : Fin n, P x ∧ ¬ P y ∧ (f x true = y ∨ f x false = y) := by
  induction hreach with
  | refl => exact absurd hu hv
  | @tail mid c _ hstep ih =>
    by_cases hmid : P mid
    · exact ⟨mid, c, hmid, hv, hstep⟩
    · exact ih hmid

/-! ## Part I: Universal Finite-Size Gauge Converse via `0-tsum` Abel `δ`-Restart -/

noncomputable def abelStep {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (s₀ : Fin S)
    (δ : ℝ) (μ : Fin S → ℝ) : Fin S → ℝ :=
  fun j => (1 - δ) * banditStep f θ μ j + δ * initDist s₀ j

lemma abelStep_nonneg {S : ℕ} (f : TransRule S) {θ : Fin S → ℝ}
    (hθ0 : ∀ i, 0 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1)
    (s₀ : Fin S) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {μ : Fin S → ℝ} (hμ : ∀ i, 0 ≤ μ i) (j : Fin S) :
    0 ≤ abelStep f θ s₀ δ μ j := by
  unfold abelStep
  have hb := banditStep_nonneg f hθ0 hθ1 hμ j
  have hi : 0 ≤ initDist s₀ j := by unfold initDist; split_ifs <;> norm_num
  nlinarith

lemma abelStep_sum_one {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (s₀ : Fin S)
    (δ : ℝ) {μ : Fin S → ℝ} (hsum : ∑ i : Fin S, μ i = 1) :
    ∑ j : Fin S, abelStep f θ s₀ δ μ j = 1 := by
  unfold abelStep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    banditStep_sum, hsum]
  have hi : ∑ j : Fin S, initDist s₀ j = 1 := distAt_sum_one f θ s₀ 0
  rw [hi]; ring

lemma exists_abelStep_fixed_point {S : ℕ} (f : TransRule S) {θ : Fin S → ℝ}
    (hθ0 : ∀ i, 0 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1)
    (s₀ : Fin S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ ν : Fin S → ℝ, (∀ i, 0 ≤ ν i) ∧ (∑ i : Fin S, ν i = 1) ∧
      abelStep f θ s₀ δ ν = ν := by
  have hd0 := le_of_lt hδ0
  have hd1 := le_of_lt hδ1
  let orb : ℕ → Fin S → ℝ := fun t => (abelStep f θ s₀ δ)^[t] (initDist s₀)
  have horb_prop : ∀ t : ℕ, (∀ i, 0 ≤ orb t i) ∧ ∑ i : Fin S, orb t i = 1 := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun i => by dsimp [orb]; unfold initDist; split_ifs <;> norm_num,
        distAt_sum_one f θ s₀ 0⟩
    | succ m ih =>
      have hsucc : orb (m + 1) = abelStep f θ s₀ δ (orb m) :=
        Function.iterate_succ_apply' (abelStep f θ s₀ δ) m (initDist s₀)
      rw [hsucc]
      exact ⟨abelStep_nonneg f hθ0 hθ1 s₀ hd0 hd1 ih.1,
        abelStep_sum_one f θ s₀ δ ih.2⟩
  have horb_le1 : ∀ t i, orb t i ≤ 1 := fun t i => by
    have hs := (horb_prop t).2
    have hsingle := Finset.single_le_sum (fun j _ => (horb_prop t).1 j) (Finset.mem_univ i)
    linarith
  let ces : ℕ → Fin S → ℝ :=
    fun n i => (1 / ((n + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (n + 1), orb t i
  have hces_bdd : ∀ n i, 0 ≤ ces n i ∧ ces n i ≤ 1 := by
    intro n i
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp [ces]
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg (fun t _ => (horb_prop t).1 i)), ?_⟩
    have hle : ∑ t ∈ Finset.range (n + 1), orb t i ≤ ((n + 1 : ℕ) : ℝ) := by
      calc ∑ t ∈ Finset.range (n + 1), orb t i
          ≤ ∑ _t ∈ Finset.range (n + 1), (1 : ℝ) :=
            Finset.sum_le_sum (fun t _ => horb_le1 t i)
        _ = ((n + 1 : ℕ) : ℝ) := by simp
    calc (1 / ((n + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (n + 1), orb t i
        ≤ (1 / ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := one_div_mul_cancel (ne_of_gt hpos)
  have hces_sum : ∀ n, ∑ i : Fin S, ces n i = 1 := by
    intro n
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp [ces]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [(horb_prop _).2]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact one_div_mul_cancel (ne_of_gt hpos)
  have hces_tel : ∀ n j, abelStep f θ s₀ δ (ces n) j - ces n j =
      (1 / ((n + 1 : ℕ) : ℝ)) * (orb (n + 1) j - orb 0 j) := by
    intro n j
    set M := n + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hlin : abelStep f θ s₀ δ (ces n) j =
        (1 / (M : ℝ)) * ∑ t ∈ Finset.range M, orb (t + 1) j := by
      have hsucc : ∀ t, orb (t + 1) j = abelStep f θ s₀ δ (orb t) j := fun t =>
        congr_fun (Function.iterate_succ_apply' (abelStep f θ s₀ δ) t (initDist s₀)) j
      simp_rw [hsucc]
      unfold abelStep banditStep
      dsimp [ces]
      change (1 - δ) * (∑ i : Fin S, ((1 / (M : ℝ)) * ∑ t ∈ Finset.range M, orb t i) * _) +
        δ * initDist s₀ j = _
      rw [Finset.sum_add_distrib, mul_add]
      congr 1
      · simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun i _ => by ring))
      · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [ne_of_gt hM_pos]
    have htel : (∑ t ∈ Finset.range M, orb (t + 1) j) - (∑ t ∈ Finset.range M, orb t j) =
        orb M j - orb 0 j := by
      clear hM_pos hlin
      induction M with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
    rw [hlin]
    change (1 / (M : ℝ)) * (∑ t ∈ Finset.range M, orb (t + 1) j) -
      (1 / (M : ℝ)) * (∑ t ∈ Finset.range M, orb t j) = _
    rw [← mul_sub, htel]
  obtain ⟨φ, hφ, ν, hν_tend⟩ := exists_subseq_tendsto_cube hces_bdd
  have hν_nn : ∀ i, 0 ≤ ν i := fun i =>
    ge_of_tendsto (hν_tend i) (Filter.Eventually.of_forall (fun k => (hces_bdd (φ k) i).1))
  have hν_sum : ∑ i : Fin S, ν i = 1 := by
    have h1 := tendsto_sum_finset Finset.univ (fun i _ => hν_tend i)
    have h2 : Filter.Tendsto (fun k => ∑ i : Fin S, ces (φ k) i) Filter.atTop (nhds 1) := by
      simp_rw [hces_sum]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hν_fix : abelStep f θ s₀ δ ν = ν := by
    ext j
    have hstep_tend : Filter.Tendsto (fun k => abelStep f θ s₀ δ (ces (φ k)) j)
        Filter.atTop (nhds (abelStep f θ s₀ δ ν j)) := by
      unfold abelStep banditStep
      refine ((tendsto_sum_finset _ (fun i _ => (hν_tend i).mul_const _)).const_mul _).add
        tendsto_const_nhds
    have hφ1 : StrictMono (fun k => φ k + 1) := fun a b hab => Nat.add_lt_add_right (hφ hab) 1
    have hdiff0 : Filter.Tendsto (fun k => abelStep f θ s₀ δ (ces (φ k)) j - ces (φ k) j)
        Filter.atTop (nhds 0) := by
      have hup : Filter.Tendsto (fun k : ℕ => (2 : ℝ) * (1 / ((φ k + 1 : ℕ) : ℝ)))
          Filter.atTop (nhds 0) := by
        have ht := (tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_one_div_atTop_nhds_zero_nat.comp hφ1.tendsto_atTop)
        rwa [mul_zero] at ht
      refine squeeze_zero_norm (fun k => ?_) hup
      rw [Real.norm_eq_abs, hces_tel (φ k) j, abs_mul]
      have hpos : (0 : ℝ) < ((φ k + 1 : ℕ) : ℝ) := by positivity
      rw [abs_of_pos (div_pos one_pos hpos)]
      have h2 : |orb (φ k + 1) j - orb 0 j| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [(horb_prop (φ k + 1)).1 j, horb_le1 (φ k + 1) j,
          (horb_prop 0).1 j, horb_le1 0 j]
      calc (1 / ((φ k + 1 : ℕ) : ℝ)) * |orb (φ k + 1) j - orb 0 j|
          ≤ (1 / ((φ k + 1 : ℕ) : ℝ)) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * (1 / ((φ k + 1 : ℕ) : ℝ)) := mul_comm _ _
    have h0 := tendsto_nhds_unique (hstep_tend.sub (hν_tend j)) hdiff0
    linarith
  exact ⟨ν, hν_nn, hν_sum, hν_fix⟩

lemma banditStep_smul {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (c : ℝ)
    (μ : Fin S → ℝ) :
    banditStep f θ (fun i => c * μ i) = fun j => c * banditStep f θ μ j := by
  ext j; unfold banditStep
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma banditStep_iter_smul {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (c : ℝ) :
    ∀ (k : ℕ) (μ : Fin S → ℝ),
      (banditStep f θ)^[k] (fun i => c * μ i) = fun j => c * (banditStep f θ)^[k] μ j := by
  intro k
  induction k with
  | zero => intro μ; rfl
  | succ m ih =>
    intro μ
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, banditStep_smul]

lemma abel_fixed_point_unroll {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (s₀ : Fin S)
    (δ : ℝ) {ν : Fin S → ℝ} (hfix : abelStep f θ s₀ δ ν = ν) :
    ∀ (K : ℕ) (i : Fin S),
      ν i = δ * (∑ t ∈ Finset.range K, (1 - δ) ^ t * distAt f θ s₀ t i) +
        (1 - δ) ^ K * ((banditStep f θ)^[K] ν i) := by
  intro K
  induction K with
  | zero =>
    intro i; simp
  | succ m ih =>
    intro i
    rw [Finset.sum_range_succ, ih i]
    have hnu_eq : ν = fun x => (1 - δ) * banditStep f θ ν x + δ * initDist s₀ x := hfix.symm
    have hiter : (banditStep f θ)^[m] ν i =
        (1 - δ) * (banditStep f θ)^[m + 1] ν i + δ * distAt f θ s₀ m i := by
      conv_lhs => rw [hnu_eq]
      rw [banditStep_linear_split, banditStep_iter_smul, banditStep_iter_smul]
      have hcomp : (banditStep f θ)^[m] (banditStep f θ ν) i = (banditStep f θ)^[m + 1] ν i := by
        rw [Function.iterate_succ_apply]
      dsimp only
      rw [hcomp]; rfl
    rw [hiter, pow_succ]
    ring

lemma pow_decay_mul_linear_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ ε > 0, ∃ K : ℕ, (1 + (K : ℝ)) * (1 - δ) ^ K ≤ ε := by
  set r := 1 / (1 - δ)
  have h1d_pos : 0 < 1 - δ := by linarith
  have hr_gt1 : 1 < r := (one_lt_div h1d_pos).mpr (by linarith)
  set η := r - 1
  have hη_pos : 0 < η := by linarith
  have hbinom : ∀ K : ℕ, 2 ≤ K → ((K : ℝ) * ((K : ℝ) - 1) / 2) * η ^ 2 ≤ r ^ K := by
    intro K
    suffices hfull : ∀ m : ℕ,
        1 + (m : ℝ) * η + ((m : ℝ) * ((m : ℝ) - 1) / 2) * η ^ 2 ≤ (1 + η) ^ m by
      intro _
      have hm := hfull K
      have hr_eq : 1 + η = r := by dsimp [η]; ring
      rw [hr_eq] at hm
      nlinarith
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (1 + η) k]
      push_cast
      have hkk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
        cases k with
        | zero => simp
        | succ l => push_cast; ring_nf; positivity
      have hη3 : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * (η ^ 2 * η) :=
        mul_nonneg (div_nonneg hkk (by norm_num)) (mul_nonneg (sq_nonneg η) (le_of_lt hη_pos))
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + η)
      have hexp_lhs : (1 + (k : ℝ) * η + (k : ℝ) * ((k : ℝ) - 1) / 2 * η ^ 2) * (1 + η) =
          1 + ((k : ℝ) + 1) * η + ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 * η ^ 2 +
            ((k : ℝ) * ((k : ℝ) - 1) / 2) * (η ^ 2 * η) := by ring
      linarith
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max 3 (8 / (ε * η ^ 2) + 2))
  refine ⟨K₀, ?_⟩
  have hK3_real : (3 : ℝ) < (K₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK₀
  have hK2 : 2 ≤ K₀ := by
    have : 3 < K₀ := by exact_mod_cast hK3_real
    omega
  have hK_gt : 8 / (ε * η ^ 2) + 2 < (K₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK₀
  have hbin := hbinom K₀ hK2
  have hrK_pos : 0 < r ^ K₀ := pow_pos (lt_trans zero_lt_one hr_gt1) K₀
  have hpow_inv : (1 - δ) ^ K₀ = 1 / r ^ K₀ := by
    dsimp [r]; rw [one_div_pow, one_div_one_div]
  rw [hpow_inv, mul_one_div, div_le_iff₀ hrK_pos]
  have h1 : 1 + (K₀ : ℝ) ≤ 2 * ((K₀ : ℝ) - 1) := by linarith
  have h2 : 4 < ((K₀ : ℝ) * (ε * η ^ 2)) / 2 := by
    have hmul := (div_lt_iff₀ (mul_pos hε (sq_pos_of_pos hη_pos))).mp (by linarith : 8 / (ε * η ^ 2) < (K₀ : ℝ) - 2)
    have hpos_prod : 0 < ε * η ^ 2 := mul_pos hε (sq_pos_of_pos hη_pos)
    nlinarith
  have h3 : 1 + (K₀ : ℝ) ≤ ε * (((K₀ : ℝ) * ((K₀ : ℝ) - 1) / 2) * η ^ 2) := by
    have hkm1_pos : 0 < (K₀ : ℝ) - 1 := by linarith
    nlinarith
  exact le_trans h3 (mul_le_mul_of_nonneg_left hbin (le_of_lt hε))

lemma abel_fixed_point_support {S : ℕ} (f : TransRule S) {θ : Fin S → ℝ} {m : ℝ}
    (hm_pos : 0 < m) (hm_lo : ∀ i, m ≤ θ i) (hm_hi : ∀ i, m ≤ 1 - θ i)
    (s₀ : Fin S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ν : Fin S → ℝ} (hν_nn : ∀ i, 0 ≤ ν i) (hν_sum : ∑ i : Fin S, ν i = 1)
    (hfix : abelStep f θ s₀ δ ν = ν) (i : Fin S) :
    (0 < ν i ↔ Reach f s₀ i) ∧ (¬ Reach f s₀ i → ν i = 0) := by
  have hm0 : 0 ≤ m := le_of_lt hm_pos
  have h0_le : ∀ j, 0 ≤ θ j := fun j => le_trans hm0 (hm_lo j)
  have h1_le : ∀ j, θ j ≤ 1 := fun j => by linarith [hm0, hm_hi j]
  have hiter_bdd : ∀ K : ℕ, (∀ j, 0 ≤ (banditStep f θ)^[K] ν j) ∧
      ∑ j : Fin S, (banditStep f θ)^[K] ν j = 1 := by
    intro K; induction K with
    | zero => exact ⟨hν_nn, hν_sum⟩
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨banditStep_nonneg f h0_le h1_le ih.1, (banditStep_sum f θ _).trans ih.2⟩
  have hnot_zero : ¬ Reach f s₀ i → ν i = 0 := by
    intro hnr
    by_contra hne
    have hpos : 0 < ν i := lt_of_le_of_ne (hν_nn i) (Ne.symm hne)
    obtain ⟨K, hK⟩ := pow_decay_mul_linear_le hδ0 hδ1 (ν i / 2) (by linarith)
    have hunr := abel_fixed_point_unroll f θ s₀ δ hfix K i
    have hsum0 : ∑ t ∈ Finset.range K, (1 - δ) ^ t * distAt f θ s₀ t i = 0 :=
      Finset.sum_eq_zero (fun t _ => by rw [distAt_eq_zero_of_not_reach f θ s₀ t hnr, mul_zero])
    rw [hsum0, mul_zero, zero_add] at hunr
    have hiter_le1 : (banditStep f θ)^[K] ν i ≤ 1 := by
      have hs := (hiter_bdd K).2
      have hsingle := Finset.single_le_sum (fun j _ => (hiter_bdd K).1 j) (Finset.mem_univ i)
      linarith
    have h1d_nn : 0 ≤ (1 - δ) ^ K := pow_nonneg (by linarith) K
    have hnu_le : ν i ≤ (1 - δ) ^ K := by
      rw [hunr]; exact le_trans (mul_le_mul_of_nonneg_left hiter_le1 h1d_nn) (by linarith)
    have h1_le_1K : (1 - δ) ^ K ≤ (1 + (K : ℝ)) * (1 - δ) ^ K := by
      have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith
    linarith
  refine ⟨⟨fun hpos => Classical.byContradiction (fun hnr => by linarith [hnot_zero hnr]),
    fun hr => ?_⟩, hnot_zero⟩
  obtain ⟨bs, hbs⟩ := (reach_iff_exists_runBits f s₀ i).mp hr
  set L := bs.length
  have hunr := abel_fixed_point_unroll f θ s₀ δ hfix (L + 1) i
  have hrem_nn : 0 ≤ (1 - δ) ^ (L + 1) * ((banditStep f θ)^[L + 1] ν i) :=
    mul_nonneg (pow_nonneg (by linarith) _) ((hiter_bdd (L + 1)).1 i)
  have hinit_nn : ∀ j, 0 ≤ initDist s₀ j := by
    intro j; unfold initDist; split_ifs <;> norm_num
  have hpath := iterate_banditStep_runBits_lower f hm0 hm_lo hm_hi bs s₀ (initDist s₀) hinit_nn
  have hs0_1 : initDist s₀ s₀ = 1 := by simp [initDist]
  rw [hs0_1, mul_one, hbs] at hpath
  change m ^ L ≤ distAt f θ s₀ L i at hpath
  have hmem : L ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.lt_succ_self L)
  have hterm_nn : ∀ t ∈ Finset.range (L + 1),
      0 ≤ (1 - δ) ^ t * distAt f θ s₀ t i := fun t _ =>
    mul_nonneg (pow_nonneg (by linarith) t) (distAt_nonneg f h0_le h1_le s₀ t i)
  have hsingle := Finset.single_le_sum hterm_nn hmem
  have hterm_pos : 0 < (1 - δ) ^ L * distAt f θ s₀ L i :=
    mul_pos (pow_pos (by linarith) L) (lt_of_lt_of_le (pow_pos hm_pos L) hpath)
  rw [hunr]
  nlinarith

lemma abel_gauge_spread_bound {S : ℕ} (f : TransRule S) (e : ArmRule S)
    {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (s₀ : Fin S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ν0 ν1 : Fin S → ℝ}
    (h0_nn : ∀ i, 0 ≤ ν0 i) (h0_sum : ∑ i : Fin S, ν0 i = 1)
    (h0_fix : abelStep f (armBias0 p q e) s₀ δ ν0 = ν0)
    (h1_nn : ∀ i, 0 ≤ ν1 i) (h1_sum : ∑ i : Fin S, ν1 i = 1)
    (h1_fix : abelStep f (armBias1 p q e) s₀ δ ν1 = ν1) :
    ∀ i j : Fin S, Reach f s₀ i → Reach f s₀ j →
      gaugeLamVec p q e ν0 ν1 i ≤
        gammaParam p q ^ (S - 1) * gaugeLamVec p q e ν0 ν1 j := by
  classical
  have hm_pos := minParam_pos hq0 hqp hp1
  have hsupp0 := abel_fixed_point_support f hm_pos
    (fun x => (armBias0_bounds hq0 hqp hp1 e x).1)
    (fun x => (armBias0_bounds hq0 hqp hp1 e x).2.1)
    s₀ hδ0 hδ1 h0_nn h0_sum h0_fix
  have hsupp1 := abel_fixed_point_support f hm_pos
    (fun x => (armBias1_bounds hq0 hqp hp1 e x).1)
    (fun x => (armBias1_bounds hq0 hqp hp1 e x).2.1)
    s₀ hδ0 hδ1 h1_nn h1_sum h1_fix
  set V : Finset (Fin S) := Finset.univ.filter (fun x => decide (Reach f s₀ x))
  have hmem_V : ∀ x : Fin S, x ∈ V ↔ Reach f s₀ x := by intro x; simp [V]
  have hs0_V : s₀ ∈ V := (hmem_V s₀).mpr Relation.ReflTransGen.refl
  have hV_ne : V.Nonempty := ⟨s₀, hs0_V⟩
  have hV_card_le : V.card ≤ S := le_trans (Finset.card_le_univ V) (by simp)
  set z := gaugeLamVec p q e ν0 ν1
  have hz_pos : ∀ x ∈ V, 0 < z x := by
    intro x hx
    have hr := (hmem_V x).mp hx
    have hp0_x : 0 < ν0 x := (hsupp0 x).1.mpr hr
    have hp1_x : 0 < ν1 x := (hsupp1 x).1.mpr hr
    unfold z gaugeLamVec
    have hH := ell_H_pos hq0 hqp
    have hT := ell_T_pos hqp hp1
    cases e x <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    · exact div_pos hp0_x hp1_x
    · exact mul_pos (div_pos hp0_x hp1_x) (div_pos hH hT)

  -- Nontrivial cut step on V: min_{y ∈ V \ U} z y ≤ γ * max_{x ∈ U} z x
  have hcut_step : ∀ U : Finset (Fin S), U ⊆ V →
      ∀ M_U : ℝ, 0 < M_U → (∀ x ∈ U, z x ≤ M_U) →
      U.Nonempty → (V \ U).Nonempty →
      ∃ y ∈ V \ U, z y ≤ gammaParam p q * M_U := by
    intro U hUV M_U hMU_pos hz_U hU_ne hVU_ne
    obtain ⟨y_min, hy_min_mem, hy_min_le⟩ :=
      Finset.exists_min_image (V \ U) z hVU_ne
    refine ⟨y_min, hy_min_mem, ?_⟩
    set m_VU := z y_min
    have hm_VU_pos : 0 < m_VU := hz_pos y_min (Finset.sdiff_subset hy_min_mem)
    -- Express abelStep via arrow-normalized kernel g := normTrans f e
    set g := normTrans f e
    set α0 := normBias0 p q e
    set α1 := normBias1 p q e
    let K_ker : (Fin S → ℝ) → Fin S → Fin S → ℝ := fun α x y =>
      (1 - δ) * ((if g x true = y then α x else 0) + (if g x false = y then 1 - α x else 0)) +
      δ * (if y = s₀ then 1 else 0)
    have hK_sum1 : ∀ (α : Fin S → ℝ) (x : Fin S), ∑ y : Fin S, K_ker α x y = 1 := by
      intro α x
      dsimp [K_ker]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
      have ht : (∑ y : Fin S, if g x true = y then α x else 0) = α x := by
        rw [Finset.sum_eq_single (g x true)] <;> simp
      have hf : (∑ y : Fin S, if g x false = y then 1 - α x else 0) = 1 - α x := by
        rw [Finset.sum_eq_single (g x false)] <;> simp
      have hs : (∑ y : Fin S, if y = s₀ then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single s₀] <;> simp
      rw [ht, hf, hs]; ring
    have hK_inv : ∀ (α : Fin S → ℝ) (ν : Fin S → ℝ),
        (∀ x ∉ V, ν x = 0) →
        (∀ y, (1 - δ) * banditStep g α ν y + δ * initDist s₀ y = ν y) →
        (∑ x : Fin S, ν x = 1) →
        ∀ y : Fin S, ∑ x ∈ V, ν x * K_ker α x y = ν y := by
      intro α ν hzero hfix_g hsum1 y
      have hfull : ∑ x : Fin S, ν x * K_ker α x y =
          (1 - δ) * banditStep g α ν y + δ * initDist s₀ y := by
        dsimp [K_ker]; unfold banditStep initDist
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => by ring)
        · have : ∑ x : Fin S, ν x * (δ * if y = s₀ then 1 else 0) =
              (∑ x : Fin S, ν x) * (δ * if y = s₀ then 1 else 0) :=
            (Finset.sum_mul _ _ _).symm
          rw [this, hsum1, one_mul]
      rw [← hfix_g y, ← hfull, ← Finset.sum_subset (Finset.subset_univ V)]
      intro x _ hx; rw [hzero x hx, zero_mul]

    have h0_zero : ∀ x ∉ V, ν0 x = 0 := fun x hx => (hsupp0 x).2 (fun hr => hx ((hmem_V x).mpr hr))
    have h1_zero : ∀ x ∉ V, ν1 x = 0 := fun x hx => (hsupp1 x).2 (fun hr => hx ((hmem_V x).mpr hr))
    have h0_fix_g : ∀ y, (1 - δ) * banditStep g α0 ν0 y + δ * initDist s₀ y = ν0 y := by
      intro y; rw [banditStep_normTrans0]; exact congr_fun h0_fix y
    have h1_fix_g : ∀ y, (1 - δ) * banditStep g α1 ν1 y + δ * initDist s₀ y = ν1 y := by
      intro y; rw [banditStep_normTrans1]; exact congr_fun h1_fix y
    have hK_closed : ∀ (α : Fin S → ℝ) (x : Fin S), x ∈ V →
        ∑ y ∈ V, K_ker α x y = 1 := by
      intro α x hx
      rw [← hK_sum1 α x, Finset.sum_subset (Finset.subset_univ V)]
      intro y _ hy
      have hnr_y : ¬ Reach f s₀ y := fun hr => hy ((hmem_V y).mpr hr)
      have hx_r : Reach g s₀ x := (reach_normTrans_iff f e s₀ x).mpr ((hmem_V x).mp hx)
      have hnr_g : ¬ Reach g s₀ y := fun hr => hnr_y ((reach_normTrans_iff f e s₀ y).mp hr)
      have hne_t : g x true ≠ y := fun h => hnr_g (Relation.ReflTransGen.tail hx_r (Or.inl h))
      have hne_f : g x false ≠ y := fun h => hnr_g (Relation.ReflTransGen.tail hx_r (Or.inr h))
      have hne_s0 : y ≠ s₀ := fun h => hy (h ▸ hs0_V)
      dsimp [K_ker]; simp [hne_t, hne_f, hne_s0]

    -- Cut flux balance on V = U ⊔ (V \ U):
    have hbalance : ∀ (α : Fin S → ℝ) (ν : Fin S → ℝ),
        (∀ y, ∑ x ∈ V, ν x * K_ker α x y = ν y) →
        ∑ x ∈ U, ∑ y ∈ V \ U, ν x * K_ker α x y =
          ∑ x ∈ V \ U, ∑ y ∈ U, ν x * K_ker α x y := by
      intro α ν hinvV
      have hdisj : Disjoint U (V \ U) := Finset.disjoint_sdiff
      have hunion : U ∪ (V \ U) = V := Finset.union_sdiff_of_subset hUV
      have hU_mass : ∑ y ∈ U, ν y =
          (∑ x ∈ U, ∑ y ∈ U, ν x * K_ker α x y) +
          (∑ x ∈ V \ U, ∑ y ∈ U, ν x * K_ker α x y) := by
        conv_lhs => arg 2; ext y; rw [← hinvV y]
        rw [Finset.sum_comm]
        conv_lhs => rw [← hunion, Finset.sum_union hdisj]
      have hU_out : ∑ x ∈ U, ν x =
          (∑ x ∈ U, ∑ y ∈ U, ν x * K_ker α x y) +
          (∑ x ∈ U, ∑ y ∈ V \ U, ν x * K_ker α x y) := by
        have h1 : ∀ x ∈ U, ν x = ∑ y ∈ V, ν x * K_ker α x y := by
          intro x hx; rw [← Finset.mul_sum, hK_closed α x (hUV hx), mul_one]
        calc ∑ x ∈ U, ν x = ∑ x ∈ U, ∑ y ∈ V, ν x * K_ker α x y := Finset.sum_congr rfl h1
          _ = ∑ x ∈ U, ((∑ y ∈ U, ν x * K_ker α x y) + (∑ y ∈ V \ U, ν x * K_ker α x y)) :=
              Finset.sum_congr rfl (fun x _ => by conv_lhs => rw [← hunion, Finset.sum_union hdisj])
          _ = _ := Finset.sum_add_distrib
      linarith

    have hbal0 := hbalance α0 ν0 (hK_inv α0 ν0 h0_zero h0_fix_g h0_sum)
    have hbal1 := hbalance α1 ν1 (hK_inv α1 ν1 h1_zero h1_fix_g h1_sum)

    -- Pointwise kernel sandwich on V:
    have hH_gt1 := ell_H_gt_one hq0 hqp
    have hT_gt1 := ell_T_gt_one hqp hp1
    have hH_pos := ell_H_pos hq0 hqp
    have hT_pos := ell_T_pos hqp hp1
    have hinvH_le_T : 1 / ell_H p q ≤ ell_T p q := by
      have h1 : 1 / ell_H p q ≤ 1 := div_le_one_of_le₀ (le_of_lt hH_gt1) (le_of_lt hH_pos)
      linarith
    have hK_nn : ∀ x y, 0 ≤ K_ker α1 x y := by
      intro x y; dsimp [K_ker]
      obtain ⟨_, _, ha0, ha1⟩ := normBias1_bounds hq0 hqp hp1 e x
      have a1 : 0 ≤ if g x true = y then α1 x else 0 := by split_ifs <;> linarith
      have a2 : 0 ≤ if g x false = y then 1 - α1 x else 0 := by split_ifs <;> linarith
      have a3 : 0 ≤ if y = s₀ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      nlinarith
    have hker_sand : ∀ x ∈ V, ∀ y : Fin S,
        (1 / ell_H p q) * z x * (ν1 x * K_ker α1 x y) ≤ ν0 x * K_ker α0 x y ∧
        ν0 x * K_ker α0 x y ≤ ell_T p q * z x * (ν1 x * K_ker α1 x y) := by
      intro x hx y
      have hr_x := (hmem_V x).mp hx
      have hp1_x : 0 < ν1 x := (hsupp1 x).1.mpr hr_x
      have hzx_pos := hz_pos x hx
      have ht_eq : ν0 x * α0 x = ell_T p q * z x * (ν1 x * α1 x) := by
        have h1p : 0 < 1 - p := by linarith
        have h1q : 0 < 1 - q := by linarith
        dsimp [z, α0, α1]; unfold normBias0 normBias1 gaugeLamVec ell_H ell_T
        cases e x <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        · field_simp [ne_of_gt h1p, ne_of_gt hp1_x]
        · field_simp [ne_of_gt hq0, ne_of_gt h1p, ne_of_gt h1q, ne_of_gt hp1_x]
      have hf_eq : ν0 x * (1 - α0 x) = (1 / ell_H p q) * z x * (ν1 x * (1 - α1 x)) := by
        have hp0 : 0 < p := lt_trans hq0 hqp
        have h1p : 0 < 1 - p := by linarith
        have h1q : 0 < 1 - q := by linarith
        dsimp [z, α0, α1]; unfold normBias0 normBias1 gaugeLamVec ell_H ell_T
        cases e x <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        · field_simp [ne_of_gt hp0, ne_of_gt hq0, ne_of_gt hp1_x]; ring
        · field_simp [ne_of_gt hp0, ne_of_gt hq0, ne_of_gt h1p, ne_of_gt h1q, ne_of_gt hp1_x]
      have hrst_bounds : (1 / ell_H p q) * z x * ν1 x ≤ ν0 x ∧
          ν0 x ≤ ell_T p q * z x * ν1 x := by
        dsimp [z]; unfold gaugeLamVec
        cases e x <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        · have hdiv : (ν0 x / ν1 x) * ν1 x = ν0 x := div_mul_cancel₀ _ (ne_of_gt hp1_x)
          have h1 : 1 / ell_H p q ≤ 1 := div_le_one_of_le₀ (le_of_lt hH_gt1) (le_of_lt hH_pos)
          constructor
          · calc (1 / ell_H p q) * (ν0 x / ν1 x) * ν1 x
                = (1 / ell_H p q) * ((ν0 x / ν1 x) * ν1 x) := by ring
              _ = (1 / ell_H p q) * ν0 x := by rw [hdiv]
              _ ≤ 1 * ν0 x := mul_le_mul_of_nonneg_right h1 (h0_nn x)
              _ = ν0 x := one_mul _
          · calc ν0 x = 1 * ((ν0 x / ν1 x) * ν1 x) := by rw [hdiv, one_mul]
              _ ≤ ell_T p q * ((ν0 x / ν1 x) * ν1 x) :=
                  mul_le_mul_of_nonneg_right (le_of_lt hT_gt1) (by linarith [h0_nn x, hdiv])
              _ = ell_T p q * (ν0 x / ν1 x) * ν1 x := by ring
        · have h1 : (1 / ell_H p q) * ((ν0 x / ν1 x) * (ell_H p q / ell_T p q)) * ν1 x =
              (1 / ell_T p q) * ν0 x := by
            field_simp [ne_of_gt hH_pos, ne_of_gt hT_pos, ne_of_gt hp1_x]
          have h2 : ell_T p q * ((ν0 x / ν1 x) * (ell_H p q / ell_T p q)) * ν1 x =
              ell_H p q * ν0 x := by
            field_simp [ne_of_gt hT_pos, ne_of_gt hp1_x]
          have h1T : 1 / ell_T p q ≤ 1 := div_le_one_of_le₀ (le_of_lt hT_gt1) (le_of_lt hT_pos)
          rw [h1, h2]
          exact ⟨le_trans (mul_le_mul_of_nonneg_right h1T (h0_nn x)) (by ring_nf; linarith),
                 le_trans (by linarith : ν0 x ≤ 1 * ν0 x)
                   (mul_le_mul_of_nonneg_right (le_of_lt hH_gt1) (h0_nn x))⟩
      obtain ⟨_, _, ha1_0, ha1_1⟩ := normBias1_bounds hq0 hqp hp1 e x
      have hw1_t : 0 ≤ ν1 x * α1 x := mul_nonneg (le_of_lt hp1_x) (le_of_lt ha1_0)
      have hw1_f : 0 ≤ ν1 x * (1 - α1 x) := mul_nonneg (le_of_lt hp1_x) (by linarith)
      have hd1 : 0 ≤ 1 - δ := by linarith
      have hd0 : 0 ≤ δ := le_of_lt hδ0
      have ht_lo : (1 / ell_H p q) * z x * (ν1 x * α1 x) ≤ ν0 x * α0 x := by
        rw [ht_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hinvH_le_T (le_of_lt hzx_pos)) hw1_t
      have hf_hi : ν0 x * (1 - α0 x) ≤ ell_T p q * z x * (ν1 x * (1 - α1 x)) := by
        rw [hf_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hinvH_le_T (le_of_lt hzx_pos)) hw1_f
      dsimp [K_ker]
      have hexp0 : ν0 x * ((1 - δ) * ((if g x true = y then α0 x else 0) +
          (if g x false = y then 1 - α0 x else 0)) + δ * (if y = s₀ then 1 else 0)) =
          (1 - δ) * ((if g x true = y then ν0 x * α0 x else 0) +
            (if g x false = y then ν0 x * (1 - α0 x) else 0)) +
          δ * (if y = s₀ then ν0 x else 0) := by split_ifs <;> ring
      have hexp1 : ∀ c : ℝ, c * (ν1 x * ((1 - δ) * ((if g x true = y then α1 x else 0) +
          (if g x false = y then 1 - α1 x else 0)) + δ * (if y = s₀ then 1 else 0))) =
          (1 - δ) * ((if g x true = y then c * (ν1 x * α1 x) else 0) +
            (if g x false = y then c * (ν1 x * (1 - α1 x)) else 0)) +
          δ * (if y = s₀ then c * ν1 x else 0) := by intro c; split_ifs <;> ring
      rw [hexp0, hexp1 ((1 / ell_H p q) * z x), hexp1 (ell_T p q * z x)]
      constructor
      · have p1 : (if g x true = y then (1 / ell_H p q) * z x * (ν1 x * α1 x) else 0) ≤
            (if g x true = y then ν0 x * α0 x else 0) := by split_ifs <;> linarith
        have p2 : (if g x false = y then (1 / ell_H p q) * z x * (ν1 x * (1 - α1 x)) else 0) ≤
            (if g x false = y then ν0 x * (1 - α0 x) else 0) := by
          split_ifs <;> linarith [hf_eq]
        have p3 : (if y = s₀ then (1 / ell_H p q) * z x * ν1 x else 0) ≤
            (if y = s₀ then ν0 x else 0) := by split_ifs <;> linarith [hrst_bounds.1]
        nlinarith
      · have p1 : (if g x true = y then ν0 x * α0 x else 0) ≤
            (if g x true = y then ell_T p q * z x * (ν1 x * α1 x) else 0) := by
          split_ifs <;> linarith [ht_eq]
        have p2 : (if g x false = y then ν0 x * (1 - α0 x) else 0) ≤
            (if g x false = y then ell_T p q * z x * (ν1 x * (1 - α1 x)) else 0) := by
          split_ifs <;> linarith
        have p3 : (if y = s₀ then ν0 x else 0) ≤
            (if y = s₀ then ell_T p q * z x * ν1 x else 0) := by
          split_ifs <;> linarith [hrst_bounds.2]
        nlinarith

    -- Positivity of F1 := ∑ x ∈ U, ∑ y ∈ V \ U, ν1 x * K_ker α1 x y:
    set F1 := ∑ x ∈ U, ∑ y ∈ V \ U, ν1 x * K_ker α1 x y
    have hF1_pos : 0 < F1 := by
      have hterm_nn : ∀ x ∈ U, 0 ≤ ∑ y ∈ V \ U, ν1 x * K_ker α1 x y := fun x _ =>
        Finset.sum_nonneg (fun y _ => mul_nonneg (h1_nn x) (hK_nn x y))
      by_cases hs0_in : s₀ ∈ U
      · obtain ⟨v, hv_mem⟩ := hVU_ne
        have hv_V : v ∈ V := (Finset.mem_sdiff.mp hv_mem).1
        have hv_notU : v ∉ U := (Finset.mem_sdiff.mp hv_mem).2
        have hreach_g : Reach g s₀ v :=
          (reach_normTrans_iff f e s₀ v).mpr ((hmem_V v).mp hv_V)
        obtain ⟨x, y, hxU, hy_notU, hedge⟩ :=
          exists_pred_exit g (fun u => u ∈ U) hreach_g hs0_in hv_notU
        have hx_V : x ∈ V := hUV hxU
        have hy_V : y ∈ V := by
          have hrx : Reach f s₀ x := (hmem_V x).mp hx_V
          have hxy_g : Reach g x y := Relation.ReflTransGen.single hedge
          exact (hmem_V y).mpr (hrx.trans ((reach_normTrans_iff f e x y).mp hxy_g))
        have hy_VU : y ∈ V \ U := Finset.mem_sdiff.mpr ⟨hy_V, hy_notU⟩
        have hs1 := Finset.single_le_sum hterm_nn hxU
        have hs2 := Finset.single_le_sum (fun w _ => mul_nonneg (h1_nn x) (hK_nn x w)) hy_VU
        have hx_pos : 0 < ν1 x := (hsupp1 x).1.mpr ((hmem_V x).mp hx_V)
        obtain ⟨_, _, ha0, ha1⟩ := normBias1_bounds hq0 hqp hp1 e x
        have hK_pos : 0 < K_ker α1 x y := by
          dsimp [K_ker]
          have a3 : 0 ≤ if y = s₀ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          rcases hedge with ht | hf
          · simp only [ht, ↓reduceIte]
            have a2 : 0 ≤ if g x false = y then 1 - α1 x else 0 := by split_ifs <;> linarith
            nlinarith
          · simp only [hf, ↓reduceIte]
            have a1 : 0 ≤ if g x true = y then α1 x else 0 := by split_ifs <;> linarith
            nlinarith
        exact lt_of_lt_of_le (mul_pos hx_pos hK_pos) (le_trans hs2 hs1)
      · have hs0_VU : s₀ ∈ V \ U := Finset.mem_sdiff.mpr ⟨hs0_V, hs0_in⟩
        obtain ⟨x, hxU⟩ := hU_ne
        have hs1 := Finset.single_le_sum hterm_nn hxU
        have hs2 := Finset.single_le_sum (fun w _ => mul_nonneg (h1_nn x) (hK_nn x w)) hs0_VU
        have hx_pos : 0 < ν1 x := (hsupp1 x).1.mpr ((hmem_V x).mp (hUV hxU))
        have hK_pos : 0 < K_ker α1 x s₀ := by
          dsimp [K_ker]; simp only [↓reduceIte]
          obtain ⟨_, _, ha0, ha1⟩ := normBias1_bounds hq0 hqp hp1 e x
          have a1 : 0 ≤ if g x true = s₀ then α1 x else 0 := by split_ifs <;> linarith
          have a2 : 0 ≤ if g x false = s₀ then 1 - α1 x else 0 := by split_ifs <;> linarith
          nlinarith
        exact lt_of_lt_of_le (mul_pos hx_pos hK_pos) (le_trans hs2 hs1)

    -- Compare H0 outward flux (≤ ell_T * M_U * F1) with H0 inward flux (≥ (1/ell_H) * m_VU * F1):
    have hF0_up : ∑ x ∈ U, ∑ y ∈ V \ U, ν0 x * K_ker α0 x y ≤
        ell_T p q * M_U * F1 := by
      dsimp [F1]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun x hx => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun y _ => ?_)
      have hk := (hker_sand x (hUV hx) y).2
      have hzx : z x ≤ M_U := hz_U x hx
      have hfac : ell_T p q * z x ≤ ell_T p q * M_U :=
        mul_le_mul_of_nonneg_left hzx (le_of_lt hT_pos)
      exact le_trans hk (mul_le_mul_of_nonneg_right hfac (mul_nonneg (h1_nn x) (hK_nn x y)))
    have hF0_dn : (1 / ell_H p q) * m_VU * F1 ≤
        ∑ x ∈ V \ U, ∑ y ∈ U, ν0 x * K_ker α0 x y := by
      have hF1_eq : F1 = ∑ x ∈ V \ U, ∑ y ∈ U, ν1 x * K_ker α1 x y := hbal1
      rw [hF1_eq, Finset.mul_sum]
      refine Finset.sum_le_sum (fun x hx => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun y _ => ?_)
      have hk := (hker_sand x (Finset.sdiff_subset hx) y).1
      have hzx : m_VU ≤ z x := hy_min_le x hx
      have hfac : (1 / ell_H p q) * m_VU ≤ (1 / ell_H p q) * z x :=
        mul_le_mul_of_nonneg_left hzx (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_right hfac (mul_nonneg (h1_nn x) (hK_nn x y))) hk
    rw [hbal0] at hF0_up
    have hcancel := le_of_mul_le_mul_right (le_trans hF0_dn hF0_up) hF1_pos
    have hmul_H := mul_le_mul_of_nonneg_left hcancel (le_of_lt hH_pos)
    have h1 : ell_H p q * ((1 / ell_H p q) * m_VU) = m_VU := by
      field_simp [ne_of_gt hH_pos]
    have h2 : ell_H p q * (ell_T p q * M_U) = gammaParam p q * M_U := by
      rw [gammaParam_eq_mul]; ring
    linarith

  -- Grow U from {j} in at most V.card - 1 steps until U = V:
  intro i j hi_r hj_r
  have hi_V : i ∈ V := (hmem_V i).mpr hi_r
  have hj_V : j ∈ V := (hmem_V j).mpr hj_r
  have hgam_gt1 := gammaParam_gt_one hq0 hqp hp1
  have hgam_pos := gammaParam_pos hq0 hqp hp1
  have hzj_pos := hz_pos j hj_V
  suffices hgrow : ∀ k : ℕ, ∃ U : Finset (Fin S), U ⊆ V ∧ j ∈ U ∧
      min V.card (k + 1) ≤ U.card ∧ ∀ x ∈ U, z x ≤ gammaParam p q ^ k * z j by
    obtain ⟨U, hUV, _, hcard, hzU⟩ := hgrow (V.card - 1)
    have hmin_eq : min V.card (V.card - 1 + 1) = V.card := by
      have h1 : 1 ≤ V.card := Finset.card_pos.mpr hV_ne
      have : V.card - 1 + 1 = V.card := by omega
      rw [this, min_self]
    rw [hmin_eq] at hcard
    have hU_eq : U = V := Finset.eq_of_subset_of_card_le hUV hcard
    have hi_U : i ∈ U := hU_eq ▸ hi_V
    have hpow_le : gammaParam p q ^ (V.card - 1) ≤ gammaParam p q ^ (S - 1) :=
      pow_le_pow_right₀ (le_of_lt hgam_gt1) (by omega)
    exact le_trans (hzU i hi_U) (mul_le_mul_of_nonneg_right hpow_le (le_of_lt hzj_pos))
  intro k
  induction k with
  | zero =>
    refine ⟨{j}, Finset.singleton_subset_iff.mpr hj_V, Finset.mem_singleton_self j, ?_, ?_⟩
    · simp
    · intro x hx; rw [Finset.mem_singleton.mp hx, pow_zero, one_mul]
  | succ m ih =>
    obtain ⟨U, hUV, hjU, hcard, hzU⟩ := ih
    by_cases hfull : (V \ U).Nonempty
    · obtain ⟨y, hy_VU, hy_z⟩ := hcut_step U hUV (gammaParam p q ^ m * z j)
        (mul_pos (pow_pos hgam_pos m) hzj_pos) hzU ⟨j, hjU⟩ hfull
      have hy_V : y ∈ V := (Finset.mem_sdiff.mp hy_VU).1
      have hy_notU : y ∉ U := (Finset.mem_sdiff.mp hy_VU).2
      refine ⟨insert y U, Finset.insert_subset_iff.mpr ⟨hy_V, hUV⟩,
        Finset.mem_insert_of_mem hjU, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hy_notU]
        have hlt_V : U.card < V.card :=
          Finset.card_lt_card ⟨hUV, fun hsub => hy_notU (hsub hy_V)⟩
        omega
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · calc z x ≤ gammaParam p q * (gammaParam p q ^ m * z j) := hy_z
            _ = gammaParam p q ^ (m + 1) * z j := by rw [pow_succ']; ring
        · calc z x ≤ gammaParam p q ^ m * z j := hzU x hxU
            _ ≤ gammaParam p q ^ (m + 1) * z j :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (le_of_lt hgam_gt1) (Nat.le_succ m)) (le_of_lt hzj_pos)
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hfull
      have hU_eq : U = V := Finset.Subset.antisymm hUV hfull
      refine ⟨U, hUV, hjU, ?_, ?_⟩
      · rw [hU_eq]; exact min_le_left _ _
      · intro x hx
        calc z x ≤ gammaParam p q ^ m * z j := hzU x hx
          _ ≤ gammaParam p q ^ (m + 1) * z j :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (le_of_lt hgam_gt1) (Nat.le_succ m)) (le_of_lt hzj_pos)

lemma odds_ratio_to_regret_lower {x y M : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hM1 : 1 ≤ M)
    (hodds : (1 - x) * (1 - y) ≤ M ^ 2 * (x * y)) :
    1 / (1 + M) ≤ (1 / 2 : ℝ) * (x + y) := by
  set R := (1 / 2 : ℝ) * (x + y)
  have h1M_pos : 0 < 1 + M := by linarith
  by_cases hR_half : 1 / 2 ≤ R
  · have hle : 1 / (1 + M) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h1M_pos (by norm_num)]; linarith
    exact le_trans hle hR_half
  · have hxy_le : x * y ≤ R ^ 2 := by
      dsimp [R]; have : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y); nlinarith
    have hM2 : 0 ≤ M ^ 2 - 1 := by nlinarith
    have hsq : (1 - R) ^ 2 ≤ (M * R) ^ 2 := by
      have h1 : 1 - 2 * R + x * y = (1 - x) * (1 - y) := by dsimp [R]; ring
      nlinarith
    have hR_nn : 0 ≤ R := by dsimp [R]; linarith
    have hMR_nn : 0 ≤ M * R := mul_nonneg (by linarith) hR_nn
    have h1R_pos : 0 ≤ 1 - R := by linarith
    have habs : |1 - R| ≤ |M * R| := sq_le_sq.mp hsq
    rw [abs_of_nonneg h1R_pos, abs_of_nonneg hMR_nn] at habs
    rw [div_le_iff₀ h1M_pos]
    linarith

lemma abel_regret_lower {S : ℕ} (hS : 2 ≤ S)
    (f : TransRule S) (e : ArmRule S)
    {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (s₀ : Fin S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ν0 ν1 : Fin S → ℝ}
    (h0_nn : ∀ i, 0 ≤ ν0 i) (h0_sum : ∑ i : Fin S, ν0 i = 1)
    (h0_fix : abelStep f (armBias0 p q e) s₀ δ ν0 = ν0)
    (h1_nn : ∀ i, 0 ≤ ν1 i) (h1_sum : ∑ i : Fin S, ν1 i = 1)
    (h1_fix : abelStep f (armBias1 p q e) s₀ δ ν1 = ν1) :
    1 / (1 + ell_T p q * Real.sqrt (gammaParam p q ^ (S - 2))) ≤
      (1 / 2 : ℝ) *
        ((∑ i : Fin S, if e i = false then ν0 i else 0) +
         (∑ i : Fin S, if e i = true then ν1 i else 0)) := by
  have hm_pos := minParam_pos hq0 hqp hp1
  have hsupp0 := abel_fixed_point_support f hm_pos
    (fun x => (armBias0_bounds hq0 hqp hp1 e x).1)
    (fun x => (armBias0_bounds hq0 hqp hp1 e x).2.1)
    s₀ hδ0 hδ1 h0_nn h0_sum h0_fix
  have hsupp1 := abel_fixed_point_support f hm_pos
    (fun x => (armBias1_bounds hq0 hqp hp1 e x).1)
    (fun x => (armBias1_bounds hq0 hqp hp1 e x).2.1)
    s₀ hδ0 hδ1 h1_nn h1_sum h1_fix
  have hspread := abel_gauge_spread_bound f e hq0 hqp hp1 s₀ hδ0 hδ1
    h0_nn h0_sum h0_fix h1_nn h1_sum h1_fix
  set x := ∑ i : Fin S, if e i = false then ν0 i else 0
  set y := ∑ i : Fin S, if e i = true then ν1 i else 0
  set M := ell_T p q * Real.sqrt (gammaParam p q ^ (S - 2))
  have hH_pos := ell_H_pos hq0 hqp
  have hT_gt1 := ell_T_gt_one hqp hp1
  have hT_pos := ell_T_pos hqp hp1
  have hgam_gt1 := gammaParam_gt_one hq0 hqp hp1
  have hgam_pos := gammaParam_pos hq0 hqp hp1
  have hM1 : 1 ≤ M := by
    dsimp [M]
    have hpow1 : 1 ≤ gammaParam p q ^ (S - 2) := one_le_pow₀ (le_of_lt hgam_gt1)
    have hsqrt1 : 1 ≤ Real.sqrt (gammaParam p q ^ (S - 2)) :=
      (Real.le_sqrt zero_le_one (by linarith)).mpr (by simpa using hpow1)
    nlinarith
  have hM_sq : M ^ 2 = (ell_T p q / ell_H p q) * gammaParam p q ^ (S - 1) := by
    dsimp [M]
    rw [mul_pow, Real.sq_sqrt (pow_nonneg (le_of_lt hgam_pos) _)]
    have hSm1 : S - 1 = (S - 2) + 1 := by omega
    rw [hSm1, pow_succ', gammaParam_eq_mul]
    field_simp [ne_of_gt hH_pos]; ring
  have h1x : 1 - x = ∑ i : Fin S, if e i = true then ν0 i else 0 := by
    have hsplit : (∑ i : Fin S, if e i = false then ν0 i else 0) +
        (∑ i : Fin S, if e i = true then ν0 i else 0) = ∑ i : Fin S, ν0 i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      cases e i <;> simp
    linarith
  have h1y : 1 - y = ∑ j : Fin S, if e j = false then ν1 j else 0 := by
    have hsplit : (∑ j : Fin S, if e j = false then ν1 j else 0) +
        (∑ j : Fin S, if e j = true then ν1 j else 0) = ∑ j : Fin S, ν1 j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      cases e j <;> simp
    linarith
  have hx0 : 0 ≤ x := Finset.sum_nonneg (fun i _ => by split_ifs <;> linarith [h0_nn i])
  have hy0 : 0 ≤ y := Finset.sum_nonneg (fun i _ => by split_ifs <;> linarith [h1_nn i])
  refine odds_ratio_to_regret_lower hx0 hy0 hM1 ?_
  rw [h1x, h1y, Finset.sum_mul]
  have hrhs : M ^ 2 * (x * y) =
      ∑ i : Fin S, ∑ j : Fin S,
        M ^ 2 * ((if e i = true then ν1 i else 0) * (if e j = false then ν0 j else 0)) := by
    dsimp [x, y]
    rw [mul_comm (∑ i : Fin S, if e i = false then ν0 i else 0) _,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hrhs]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hei : e i = true
  · by_cases hej : e j = false
    · simp only [hei, hej, ↓reduceIte]
      by_cases hri : Reach f s₀ i
      · by_cases hrj : Reach f s₀ j
        · have hp1_i : 0 < ν1 i := (hsupp1 i).1.mpr hri
          have hp1_j : 0 < ν1 j := (hsupp1 j).1.mpr hrj
          have hsp := hspread i j hri hrj
          unfold gaugeLamVec at hsp
          simp only [hei, hej, Bool.false_eq_true, ↓reduceIte, mul_one] at hsp
          -- Direct clean clearing of denominators:
          have hclear : ν0 i * ν1 j ≤
              ((ell_T p q / ell_H p q) * gammaParam p q ^ (S - 1)) * (ν1 i * ν0 j) := by
            have h1 := mul_le_mul_of_nonneg_right hsp (mul_nonneg (le_of_lt hp1_i) (le_of_lt hp1_j))
            have hl : (ν0 i / ν1 i) * (ell_H p q / ell_T p q) * (ν1 i * ν1 j) =
                (ell_H p q / ell_T p q) * (ν0 i * ν1 j) := by
              field_simp [ne_of_gt hp1_i]
            have hr : gammaParam p q ^ (S - 1) * (ν0 j / ν1 j) * (ν1 i * ν1 j) =
                gammaParam p q ^ (S - 1) * (ν1 i * ν0 j) := by
              field_simp [ne_of_gt hp1_j]
            rw [hl, hr] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos hT_pos hH_pos))
            have hc : (ell_T p q / ell_H p q) * ((ell_H p q / ell_T p q) * (ν0 i * ν1 j)) =
                ν0 i * ν1 j := by
              field_simp [ne_of_gt hH_pos, ne_of_gt hT_pos]
            rw [hc] at h2
            linarith
          rw [hM_sq]; exact hclear
        · rw [(hsupp0 j).2 hrj, (hsupp1 j).2 hrj]; simp
      · rw [(hsupp0 i).2 hri, (hsupp1 i).2 hri]; simp
    · simp [hej]
  · simp [hei]

lemma summation_by_parts_abel {r : ℕ → ℝ} (δ : ℝ) :
    ∀ K : ℕ,
      δ * (∑ t ∈ Finset.range K, (1 - δ) ^ t * r t) =
        δ * (1 - δ) ^ K * (∑ s ∈ Finset.range K, r s) +
        δ ^ 2 * ∑ t ∈ Finset.range K, (1 - δ) ^ t * (∑ s ∈ Finset.range (t + 1), r s) := by
  intro K
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ (f := fun t => (1 - δ) ^ t * _),
      Finset.sum_range_succ (f := r), pow_succ]
    ring

theorem universal_gauge_converse_proof (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (S : ℕ) (hS : 2 ≤ S)
    (f : TransRule S) (e : ArmRule S) (s₀ : Fin S) :
    ∃ R_inf : ℝ,
      Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop (nhds R_inf) ∧
      1 / (1 + ell_T p q * Real.sqrt (gammaParam p q ^ (S - 2))) ≤ R_inf ∧
      (1 / 2 : ℝ) * Real.exp (-E_HT_rand p q * (S : ℝ)) ≤ R_inf := by
  have hS1 : 1 ≤ S := by omega
  have hm_pos := minParam_pos hq0 hqp hp1
  obtain ⟨μ0, htend0, hstat0, _, _, _⟩ := exists_unique_cesaroDist_limit hS1 f hm_pos
    (fun i => (armBias0_bounds hq0 hqp hp1 e i).1)
    (fun i => (armBias0_bounds hq0 hqp hp1 e i).2.1) s₀
  obtain ⟨μ1, htend1, hstat1, _, _, _⟩ := exists_unique_cesaroDist_limit hS1 f hm_pos
    (fun i => (armBias1_bounds hq0 hqp hp1 e i).1)
    (fun i => (armBias1_bounds hq0 hqp hp1 e i).2.1) s₀
  set R_inf : ℝ := (1 / 2 : ℝ) *
    ((∑ i : Fin S, if e i = false then μ0 i else 0) +
     (∑ i : Fin S, if e i = true then μ1 i else 0))
  have htend_R : Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop (nhds R_inf) := by
    have hfun : cesaroRegret f e p q s₀ = fun M =>
        (1 / 2 : ℝ) *
          ((∑ i : Fin S, if e i = false then cesaroDist f (armBias0 p q e) s₀ M i else 0) +
           (∑ i : Fin S, if e i = true then cesaroDist f (armBias1 p q e) s₀ M i else 0)) := by
      ext M; exact cesaroRegret_eq_cesaroDist f e p q s₀ M
    rw [hfun]
    have hs0 : Filter.Tendsto
        (fun M => ∑ i : Fin S, if e i = false then cesaroDist f (armBias0 p q e) s₀ M i else 0)
        Filter.atTop (nhds (∑ i : Fin S, if e i = false then μ0 i else 0)) :=
      tendsto_sum_finset _ (fun i _ => by
        by_cases h : e i = false <;> simp [h, htend0 i])
    have hs1 : Filter.Tendsto
        (fun M => ∑ i : Fin S, if e i = true then cesaroDist f (armBias1 p q e) s₀ M i else 0)
        Filter.atTop (nhds (∑ i : Fin S, if e i = true then μ1 i else 0)) :=
      tendsto_sum_finset _ (fun i _ => by
        by_cases h : e i = true <;> simp [h, htend1 i])
    exact (hs0.add hs1).const_mul (1 / 2 : ℝ)

  set B_gauge := 1 / (1 + ell_T p q * Real.sqrt (gammaParam p q ^ (S - 2)))
  have hB_le_R : B_gauge ≤ R_inf := by
    by_contra hnot
    have hlt : R_inf < B_gauge := lt_of_not_ge hnot
    set ε := B_gauge - R_inf
    have hε : 0 < ε := by linarith
    have hR_nn : 0 ≤ R_inf := by
      dsimp [R_inf]
      have a0 : 0 ≤ ∑ i : Fin S, if e i = false then μ0 i else 0 :=
        Finset.sum_nonneg (fun i _ => by split_ifs <;> linarith [hstat0.1 i])
      have a1 : 0 ≤ ∑ i : Fin S, if e i = true then μ1 i else 0 :=
        Finset.sum_nonneg (fun i _ => by split_ifs <;> linarith [hstat1.1 i])
      linarith
    have hr_bounds : ∀ t : ℕ, 0 ≤ stepRegret f e p q s₀ t ∧ stepRegret f e p q s₀ t ≤ 1 := by
      intro t
      unfold stepRegret
      have h0_lo : ∀ i, 0 ≤ armBias0 p q e i :=
        fun i => le_of_lt (armBias0_bounds hq0 hqp hp1 e i).2.2.1
      have h0_hi : ∀ i, armBias0 p q e i ≤ 1 :=
        fun i => le_of_lt (armBias0_bounds hq0 hqp hp1 e i).2.2.2
      have h1_lo : ∀ i, 0 ≤ armBias1 p q e i :=
        fun i => le_of_lt (armBias1_bounds hq0 hqp hp1 e i).2.2.1
      have h1_hi : ∀ i, armBias1 p q e i ≤ 1 :=
        fun i => le_of_lt (armBias1_bounds hq0 hqp hp1 e i).2.2.2
      have s0_nn : 0 ≤ ∑ i : Fin S, if e i = false then
          distAt f (armBias0 p q e) s₀ t i else 0 :=
        Finset.sum_nonneg (fun i _ => by
          split_ifs <;> linarith [distAt_nonneg f h0_lo h0_hi s₀ t i])
      have s1_nn : 0 ≤ ∑ i : Fin S, if e i = true then
          distAt f (armBias1 p q e) s₀ t i else 0 :=
        Finset.sum_nonneg (fun i _ => by
          split_ifs <;> linarith [distAt_nonneg f h1_lo h1_hi s₀ t i])
      have s0_le : (∑ i : Fin S, if e i = false then
          distAt f (armBias0 p q e) s₀ t i else 0) ≤ 1 := by
        calc _ ≤ ∑ i : Fin S, distAt f (armBias0 p q e) s₀ t i :=
              Finset.sum_le_sum (fun i _ => by
                split_ifs <;> linarith [distAt_nonneg f h0_lo h0_hi s₀ t i])
          _ = 1 := distAt_sum_one f _ s₀ t
      have s1_le : (∑ i : Fin S, if e i = true then
          distAt f (armBias1 p q e) s₀ t i else 0) ≤ 1 := by
        calc _ ≤ ∑ i : Fin S, distAt f (armBias1 p q e) s₀ t i :=
              Finset.sum_le_sum (fun i _ => by
                split_ifs <;> linarith [distAt_nonneg f h1_lo h1_hi s₀ t i])
          _ = 1 := distAt_sum_one f _ s₀ t
      unfold distAt at s0_nn s1_nn s0_le s1_le
      constructor <;> linarith
    have htend_m := Metric.tendsto_atTop.mp htend_R (ε / 4) (by linarith)
    obtain ⟨M₀, hM₀⟩ := htend_m
    have hpart_le : ∀ M : ℕ,
        ∑ t ∈ Finset.range M, stepRegret f e p q s₀ t ≤
          (M₀ : ℝ) + (R_inf + ε / 4) * (M : ℝ) := by
      intro M
      by_cases hM : M₀ ≤ M
      · by_cases hM0 : M = 0
        · subst hM0; simp
        · have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
          have hd := hM₀ M hM
          rw [Real.dist_eq] at hd
          have hces_le : cesaroRegret f e p q s₀ M ≤ R_inf + ε / 4 := by
            have := (abs_lt.mp hd).2; linarith
          unfold cesaroRegret at hces_le
          have hmul := mul_le_mul_of_nonneg_left hces_le (le_of_lt hM_pos)
          have hlhs : (M : ℝ) * ((1 / (M : ℝ)) * ∑ t ∈ Finset.range M, stepRegret f e p q s₀ t) =
              ∑ t ∈ Finset.range M, stepRegret f e p q s₀ t := by
            field_simp [ne_of_gt hM_pos]
          rw [hlhs] at hmul
          have hM0_nn : (0 : ℝ) ≤ (M₀ : ℝ) := Nat.cast_nonneg M₀
          nlinarith
      · have hlt_M0 : M < M₀ := lt_of_not_ge hM
        have hsum_M : ∑ t ∈ Finset.range M, stepRegret f e p q s₀ t ≤ (M : ℝ) := by
          calc ∑ t ∈ Finset.range M, stepRegret f e p q s₀ t
              ≤ ∑ _t ∈ Finset.range M, (1 : ℝ) := Finset.sum_le_sum (fun t _ => (hr_bounds t).2)
            _ = (M : ℝ) := by simp
        have hM_le : (M : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (le_of_lt hlt_M0)
        have h2 : 0 ≤ (R_inf + ε / 4) * (M : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg M)
        linarith
    set δ := min (1 / 2 : ℝ) ((ε / 4) / ((M₀ : ℝ) + 1))
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨ν0, h0_nn, h0_sum, h0_fix⟩ := exists_abelStep_fixed_point f
      (fun i => le_of_lt (armBias0_bounds hq0 hqp hp1 e i).2.2.1)
      (fun i => le_of_lt (armBias0_bounds hq0 hqp hp1 e i).2.2.2)
      s₀ hδ0 hδ1
    obtain ⟨ν1, h1_nn, h1_sum, h1_fix⟩ := exists_abelStep_fixed_point f
      (fun i => le_of_lt (armBias1_bounds hq0 hqp hp1 e i).2.2.1)
      (fun i => le_of_lt (armBias1_bounds hq0 hqp hp1 e i).2.2.2)
      s₀ hδ0 hδ1
    have habel_low := abel_regret_lower hS f e hq0 hqp hp1 s₀ hδ0 hδ1
      h0_nn h0_sum h0_fix h1_nn h1_sum h1_fix
    change B_gauge ≤ _ at habel_low
    obtain ⟨K, hK⟩ := pow_decay_mul_linear_le hδ0 hδ1 (ε / 4) (by linarith)
    -- Unroll ν0 and ν1 to horizon K:
    have hiter_le1 : ∀ (θ : Fin S → ℝ), (∀ i, 0 ≤ θ i) → (∀ i, θ i ≤ 1) →
        ∀ (ν : Fin S → ℝ), (∀ i, 0 ≤ ν i) → (∑ i, ν i = 1) →
        ∀ (P_sel : Fin S → Bool),
        (∑ i : Fin S, if P_sel i then (banditStep f θ)^[K] ν i else 0) ≤ 1 := by
      intro θ ha0 ha1 ν hv0 hv1 P_sel
      have hiter : ∀ k : ℕ, (∀ j, 0 ≤ (banditStep f θ)^[k] ν j) ∧
          ∑ j : Fin S, (banditStep f θ)^[k] ν j = 1 := by
        intro k; induction k with
        | zero => exact ⟨hv0, hv1⟩
        | succ l ih =>
          rw [Function.iterate_succ_apply']
          exact ⟨banditStep_nonneg f ha0 ha1 ih.1, (banditStep_sum f θ _).trans ih.2⟩
      calc (∑ i : Fin S, if P_sel i then (banditStep f θ)^[K] ν i else 0)
          ≤ ∑ i : Fin S, (banditStep f θ)^[K] ν i :=
            Finset.sum_le_sum (fun i _ => by split_ifs <;> linarith [(hiter K).1 i])
        _ = 1 := (hiter K).2
    have hRδ_unroll :
        (1 / 2 : ℝ) *
          ((∑ i : Fin S, if e i = false then ν0 i else 0) +
           (∑ i : Fin S, if e i = true then ν1 i else 0)) ≤
        δ * (∑ t ∈ Finset.range K, (1 - δ) ^ t * stepRegret f e p q s₀ t) +
          (1 - δ) ^ K := by
      have hu0 : (∑ i : Fin S, if e i = false then ν0 i else 0) ≤
          δ * (∑ t ∈ Finset.range K, (1 - δ) ^ t *
            (∑ i : Fin S, if e i = false then distAt f (armBias0 p q e) s₀ t i else 0)) +
          (1 - δ) ^ K := by
        conv_lhs =>
          arg 2; ext i; rw [abel_fixed_point_unroll f (armBias0 p q e) s₀ δ h0_fix K i]
        have hsplit : (∑ i : Fin S, if e i = false then
            (δ * ∑ t ∈ Finset.range K, (1 - δ) ^ t * distAt f (armBias0 p q e) s₀ t i) +
              (1 - δ) ^ K * (banditStep f (armBias0 p q e))^[K] ν0 i else 0) =
            δ * (∑ t ∈ Finset.range K, (1 - δ) ^ t *
              (∑ i : Fin S, if e i = false then distAt f (armBias0 p q e) s₀ t i else 0)) +
            (1 - δ) ^ K * (∑ i : Fin S, if e i = false then
              (banditStep f (armBias0 p q e))^[K] ν0 i else 0) := by
          have hs : ∀ i : Fin S, (if e i = false then
              (δ * ∑ t ∈ Finset.range K, (1 - δ) ^ t * distAt f (armBias0 p q e) s₀ t i) +
                (1 - δ) ^ K * (banditStep f (armBias0 p q e))^[K] ν0 i else 0) =
              (δ * ∑ t ∈ Finset.range K, (1 - δ) ^ t *
                (if e i = false then distAt f (armBias0 p q e) s₀ t i else 0)) +
              (1 - δ) ^ K * (if e i = false then
                (banditStep f (armBias0 p q e))^[K] ν0 i else 0) := by
            intro i; split_ifs <;> simp [Finset.mul_sum]
          simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
        rw [hsplit]
        have hb1 := hiter_le1 (armBias0 p q e)
          (fun i => le_of_lt (armBias0_bounds hq0 hqp hp1 e i).2.2.1)
          (fun i => le_of_lt (armBias0_bounds hq0 hqp hp1 e i).2.2.2)
          ν0 h0_nn h0_sum (fun i => e i == false)
        have hb1' : (∑ i : Fin S, if e i = false then
            (banditStep f (armBias0 p q e))^[K] ν0 i else 0) ≤ 1 := by
          simpa using hb1
        have h1d_nn : 0 ≤ (1 - δ) ^ K := pow_nonneg (by linarith) K
        nlinarith
      have hu1 : (∑ i : Fin S, if e i = true then ν1 i else 0) ≤
          δ * (∑ t ∈ Finset.range K, (1 - δ) ^ t *
            (∑ i : Fin S, if e i = true then distAt f (armBias1 p q e) s₀ t i else 0)) +
          (1 - δ) ^ K := by
        conv_lhs =>
          arg 2; ext i; rw [abel_fixed_point_unroll f (armBias1 p q e) s₀ δ h1_fix K i]
        have hs : ∀ i : Fin S, (if e i = true then
            (δ * ∑ t ∈ Finset.range K, (1 - δ) ^ t * distAt f (armBias1 p q e) s₀ t i) +
              (1 - δ) ^ K * (banditStep f (armBias1 p q e))^[K] ν1 i else 0) =
            (δ * ∑ t ∈ Finset.range K, (1 - δ) ^ t *
              (if e i = true then distAt f (armBias1 p q e) s₀ t i else 0)) +
            (1 - δ) ^ K * (if e i = true then
              (banditStep f (armBias1 p q e))^[K] ν1 i else 0) := by
          intro i; split_ifs <;> simp [Finset.mul_sum]
        simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hcomm : (∑ i : Fin S, ∑ t ∈ Finset.range K, (1 - δ) ^ t *
            (if e i = true then distAt f (armBias1 p q e) s₀ t i else 0)) =
            ∑ t ∈ Finset.range K, (1 - δ) ^ t *
              (∑ i : Fin S, if e i = true then distAt f (armBias1 p q e) s₀ t i else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
        rw [hcomm]
        have hb1 := hiter_le1 (armBias1 p q e)
          (fun i => le_of_lt (armBias1_bounds hq0 hqp hp1 e i).2.2.1)
          (fun i => le_of_lt (armBias1_bounds hq0 hqp hp1 e i).2.2.2)
          ν1 h1_nn h1_sum (fun i => e i == true)
        have hb1' : (∑ i : Fin S, if e i = true then
            (banditStep f (armBias1 p q e))^[K] ν1 i else 0) ≤ 1 := by
          simpa using hb1
        have h1d_nn : 0 ≤ (1 - δ) ^ K := pow_nonneg (by linarith) K
        nlinarith
      have hcomb : δ * (∑ t ∈ Finset.range K, (1 - δ) ^ t *
            (∑ i : Fin S, if e i = false then distAt f (armBias0 p q e) s₀ t i else 0)) +
          δ * (∑ t ∈ Finset.range K, (1 - δ) ^ t *
            (∑ i : Fin S, if e i = true then distAt f (armBias1 p q e) s₀ t i else 0)) =
          2 * (δ * ∑ t ∈ Finset.range K, (1 - δ) ^ t * stepRegret f e p q s₀ t) := by
        unfold stepRegret distAt
        rw [← mul_add, ← Finset.sum_add_distrib, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => by ring)
      linarith

    -- Summation-by-parts upper bound on δ * ∑_{t < K} (1 - δ)^t * stepRegret t:
    have hsbp := summation_by_parts_abel (r := stepRegret f e p q s₀) δ K
    have hsbp1 := summation_by_parts_abel (r := fun _ => (1 : ℝ)) δ K
    simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsbp1
    have hgeom_le1 : δ * ∑ t ∈ Finset.range K, (1 - δ) ^ t ≤ 1 := by
      have hne : 1 - δ ≠ 1 := by linarith
      rw [geom_sum_eq hne]
      have h1 : δ * (((1 - δ) ^ K - 1) / (1 - δ - 1)) = 1 - (1 - δ) ^ K := by
        field_simp [ne_of_gt hδ0]; ring
      rw [h1]
      have : 0 ≤ (1 - δ) ^ K := pow_nonneg (by linarith) K
      linarith
    have hlin_sum_le1 : δ ^ 2 * ∑ t ∈ Finset.range K, (1 - δ) ^ t * ((t + 1 : ℕ) : ℝ) ≤ 1 := by
      have hnn : 0 ≤ δ * (1 - δ) ^ K * (K : ℝ) := by positivity
      linarith
    have hgeom_M0 : δ ^ 2 * ∑ t ∈ Finset.range K, (1 - δ) ^ t * (M₀ : ℝ) ≤ ε / 4 := by
      have h1 : δ ^ 2 * ∑ t ∈ Finset.range K, (1 - δ) ^ t * (M₀ : ℝ) =
          (δ * (M₀ : ℝ)) * (δ * ∑ t ∈ Finset.range K, (1 - δ) ^ t) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun t _ => by ring)
      rw [h1]
      have hd_M0 : δ * (M₀ : ℝ) ≤ ε / 4 := by
        have hd_le : δ ≤ (ε / 4) / ((M₀ : ℝ) + 1) := min_le_right _ _
        have hpos : 0 < (M₀ : ℝ) + 1 := by positivity
        have := (le_div_iff₀ hpos).mp hd_le
        have : (0 : ℝ) ≤ δ := le_of_lt hδ0
        nlinarith
      have hnn : 0 ≤ δ * ∑ t ∈ Finset.range K, (1 - δ) ^ t :=
        mul_nonneg (le_of_lt hδ0) (Finset.sum_nonneg (fun t _ => pow_nonneg (by linarith) t))
      nlinarith
    have hSK_le : ∑ s ∈ Finset.range K, stepRegret f e p q s₀ s ≤ (K : ℝ) := by
      calc ∑ s ∈ Finset.range K, stepRegret f e p q s₀ s
          ≤ ∑ _s ∈ Finset.range K, (1 : ℝ) := Finset.sum_le_sum (fun s _ => (hr_bounds s).2)
        _ = (K : ℝ) := by simp
    have htail_le : δ * (1 - δ) ^ K * (∑ s ∈ Finset.range K, stepRegret f e p q s₀ s) +
        (1 - δ) ^ K ≤ ε / 4 := by
      have h1d_nn : 0 ≤ (1 - δ) ^ K := pow_nonneg (by linarith) K
      have h1 : δ * (1 - δ) ^ K * (∑ s ∈ Finset.range K, stepRegret f e p q s₀ s) ≤
          (K : ℝ) * (1 - δ) ^ K := by
        calc δ * (1 - δ) ^ K * (∑ s ∈ Finset.range K, stepRegret f e p q s₀ s)
            ≤ δ * (1 - δ) ^ K * (K : ℝ) :=
              mul_le_mul_of_nonneg_left hSK_le (mul_nonneg (le_of_lt hδ0) h1d_nn)
          _ ≤ 1 * (1 - δ) ^ K * (K : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_of_lt hδ1) h1d_nn) (Nat.cast_nonneg K)
          _ = (K : ℝ) * (1 - δ) ^ K := by ring
      have h2 : (K : ℝ) * (1 - δ) ^ K + (1 - δ) ^ K = (1 + (K : ℝ)) * (1 - δ) ^ K := by ring
      linarith
    have hmid_le : δ ^ 2 * ∑ t ∈ Finset.range K, (1 - δ) ^ t *
        (∑ s ∈ Finset.range (t + 1), stepRegret f e p q s₀ s) ≤
        ε / 4 + (R_inf + ε / 4) := by
      have h1 : δ ^ 2 * ∑ t ∈ Finset.range K, (1 - δ) ^ t *
          (∑ s ∈ Finset.range (t + 1), stepRegret f e p q s₀ s) ≤
          δ ^ 2 * ∑ t ∈ Finset.range K, (1 - δ) ^ t *
            ((M₀ : ℝ) + (R_inf + ε / 4) * ((t + 1 : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ =>
          mul_le_mul_of_nonneg_left (hpart_le (t + 1)) (pow_nonneg (by linarith) t)))
          (sq_nonneg δ)
      have h2 : δ ^ 2 * ∑ t ∈ Finset.range K, (1 - δ) ^ t *
          ((M₀ : ℝ) + (R_inf + ε / 4) * ((t + 1 : ℕ) : ℝ)) =
          (δ ^ 2 * ∑ t ∈ Finset.range K, (1 - δ) ^ t * (M₀ : ℝ)) +
          (R_inf + ε / 4) * (δ ^ 2 * ∑ t ∈ Finset.range K, (1 - δ) ^ t * ((t + 1 : ℕ) : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun t _ => by ring)
      have hRε_nn : 0 ≤ R_inf + ε / 4 := by linarith
      nlinarith
    -- Assemble contradiction B_gauge ≤ R_inf + (3/4) * ε < B_gauge:
    linarith

  -- Second conjunct: (1/2) exp(-E_HT_rand * S) ≤ B_gauge ≤ R_inf
  have hexp_le_B : (1 / 2 : ℝ) * Real.exp (-E_HT_rand p q * (S : ℝ)) ≤ B_gauge := by
    have hH_gt1 := ell_H_gt_one hq0 hqp
    have hgam_gt1 := gammaParam_gt_one hq0 hqp hp1
    have hgam_pos := gammaParam_pos hq0 hqp hp1
    have hT_pos := ell_T_pos hqp hp1
    have hexp_pos : 0 < Real.exp (E_HT_rand p q * (S : ℝ)) := Real.exp_pos _
    have hexp_sq : Real.exp (E_HT_rand p q * (S : ℝ)) ^ 2 = gammaParam p q ^ S := by
      calc Real.exp (E_HT_rand p q * (S : ℝ)) ^ 2
          = Real.exp (E_HT_rand p q * (S : ℝ)) * Real.exp (E_HT_rand p q * (S : ℝ)) := sq _
        _ = Real.exp ((S : ℝ) * (2 * E_HT_rand p q)) := by rw [← Real.exp_add]; congr 1; ring
        _ = Real.exp (2 * E_HT_rand p q) ^ S := Real.exp_natCast_mul S (2 * E_HT_rand p q)
        _ = gammaParam p q ^ S := by rw [exp_two_mul_E_HT hq0 hqp hp1]
    have hexp_eq_sqrt : Real.exp (E_HT_rand p q * (S : ℝ)) =
        Real.sqrt (gammaParam p q ^ S) := by
      rw [← hexp_sq, Real.sqrt_sq (le_of_lt hexp_pos)]
    have hS_split : S = (S - 2) + 2 := by omega
    have hsqrt_S : Real.sqrt (gammaParam p q ^ S) =
        gammaParam p q * Real.sqrt (gammaParam p q ^ (S - 2)) := by
      conv_lhs => rw [hS_split, pow_add, mul_comm]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hgam_pos)]
    have h1_lt : 1 < Real.exp (E_HT_rand p q * (S : ℝ)) := by
      rw [Real.one_lt_exp_iff]
      have he := E_HT_rand_pos hq0 hqp hp1
      have hSp : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
      exact mul_pos he hSp
    have hterm_lt : ell_T p q * Real.sqrt (gammaParam p q ^ (S - 2)) <
        Real.exp (E_HT_rand p q * (S : ℝ)) := by
      rw [hexp_eq_sqrt, hsqrt_S]
      have hs_pos : 0 < Real.sqrt (gammaParam p q ^ (S - 2)) :=
        Real.sqrt_pos.mpr (pow_pos hgam_pos _)
      have hlt_gam : ell_T p q < gammaParam p q := by
        rw [gammaParam_eq_mul]; nlinarith [hH_gt1, hT_pos]
      exact mul_lt_mul_of_pos_right hlt_gam hs_pos
    have hden_pos : 0 < 1 + ell_T p q * Real.sqrt (gammaParam p q ^ (S - 2)) := by positivity
    dsimp [B_gauge]
    have hlhs_eq : (1 / 2 : ℝ) * Real.exp (-E_HT_rand p q * (S : ℝ)) =
        1 / (2 * Real.exp (E_HT_rand p q * (S : ℝ))) := by
      rw [neg_mul, Real.exp_neg, one_div]; ring
    rw [hlhs_eq, div_le_div_iff₀ (mul_pos two_pos hexp_pos) hden_pos]
    linarith

  exact ⟨R_inf, htend_R, hB_le_R, le_trans hexp_le_B hB_le_R⟩

/-! ## Part II: Midpoint-Potential Block Transport and Symmetric-Wedge Core Bounds -/

lemma psiMid_ordered_block {n : ℕ} {f : TransRule n} {e : ArmRule n}
    {p q : ℝ} {w0 w1 : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i)
    (hinv0 : banditStep f (armBias0 p q e) w0 = w0)
    (hinv1 : banditStep f (armBias1 p q e) w1 = w1)
    (hsort : Monotone (gaugeLamVec p q e w0 w1))
    {u v : ℕ} (huv : u ≤ v) (hvn : v < n)
    (hblk : blockId (regGaugeCutBool p q e w0 w1) u =
            blockId (regGaugeCutBool p q e w0 w1) v) :
    |psiMid w0 w1 ⟨v, hvn⟩ - psiMid w0 w1 ⟨u, Nat.lt_of_le_of_lt huv hvn⟩| ≤
      ((v - u : ℕ) : ℝ) * (sigma_mid p q + deltaVal p q) := by
  induction v with
  | zero =>
    have hu0 : u = 0 := by omega
    subst hu0; simp
  | succ m ih =>
    by_cases hum : u ≤ m
    · have hm_lt : m < n := Nat.lt_of_succ_lt hvn
      have hall := (blockId_eq_iff_all_reg (regGaugeCutBool p q e w0 w1) huv).mp hblk
      have hall_m : ∀ k ∈ Finset.Ico u m, regGaugeCutBool p q e w0 w1 k = true := fun k hk =>
        hall k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
          Nat.lt_succ_of_lt (Finset.mem_Ico.mp hk).2⟩)
      have hprev := ih hum hm_lt
        ((blockId_eq_iff_all_reg (regGaugeCutBool p q e w0 w1) hum).mpr hall_m)
      have hreg_m : isRegularGaugeCut p q e w0 w1 m :=
        (regGaugeCutBool_eq_true_iff p q e w0 w1 m).mp
          (hall m (Finset.mem_Ico.mpr ⟨hum, Nat.lt_succ_self m⟩))
      have hstep := psiMid_reg_step hq0 hqp hp1 hirr hw0 hw1 hinv0 hinv1 hsort hreg_m
      have hdecomp : psiMid w0 w1 ⟨m + 1, hvn⟩ -
          psiMid w0 w1 ⟨u, Nat.lt_of_le_of_lt huv hvn⟩ =
          (psiMid w0 w1 ⟨m + 1, hvn⟩ - psiMid w0 w1 ⟨m, hm_lt⟩) +
          (psiMid w0 w1 ⟨m, hm_lt⟩ - psiMid w0 w1 ⟨u, Nat.lt_of_le_of_lt hum hm_lt⟩) := by
        ring
      have hnat : ((m + 1 - u : ℕ) : ℝ) = ((m - u : ℕ) : ℝ) + 1 := by
        have : m + 1 - u = (m - u) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hdecomp, hnat]
      calc |_ + _| ≤ |psiMid w0 w1 ⟨m + 1, hvn⟩ - psiMid w0 w1 ⟨m, hm_lt⟩| +
              |psiMid w0 w1 ⟨m, hm_lt⟩ - psiMid w0 w1 ⟨u, Nat.lt_of_le_of_lt hum hm_lt⟩| :=
            abs_add_le _ _
        _ ≤ (sigma_mid p q + deltaVal p q) +
              ((m - u : ℕ) : ℝ) * (sigma_mid p q + deltaVal p q) :=
            add_le_add hstep hprev
        _ = (((m - u : ℕ) : ℝ) + 1) * (sigma_mid p q + deltaVal p q) := by ring
    · have heq : u = m + 1 := by omega
      subst heq; simp

lemma psiMid_same_block {n : ℕ} {f : TransRule n} {e : ArmRule n}
    {p q : ℝ} {w0 w1 : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i)
    (hinv0 : banditStep f (armBias0 p q e) w0 = w0)
    (hinv1 : banditStep f (armBias1 p q e) w1 = w1)
    (hsort : Monotone (gaugeLamVec p q e w0 w1))
    {i j : Fin n} {b : ℕ}
    (hi : blockId (regGaugeCutBool p q e w0 w1) i.val = b)
    (hj : blockId (regGaugeCutBool p q e w0 w1) j.val = b) :
    psiMid w0 w1 i -
      (blockLen (regGaugeCutBool p q e w0 w1) n b : ℝ) * (sigma_mid p q + deltaVal p q) ≤
      psiMid w0 w1 j := by
  have hstep_nn : 0 ≤ sigma_mid p q + deltaVal p q :=
    add_nonneg (sigma_mid_nonneg p q) (deltaVal_bounds hq0 hqp hp1).1
  have habs : |psiMid w0 w1 j - psiMid w0 w1 i| ≤
      (blockLen (regGaugeCutBool p q e w0 w1) n b : ℝ) * (sigma_mid p q + deltaVal p q) := by
    rcases le_total i.val j.val with hij | hji
    · have h1 := psiMid_ordered_block hq0 hqp hp1 hirr hw0 hw1 hinv0 hinv1 hsort
        hij j.isLt (hi.trans hj.symm)
      have hspan : ((j.val - i.val : ℕ) : ℝ) ≤
          (blockLen (regGaugeCutBool p q e w0 w1) n b : ℝ) := by
        exact_mod_cast block_span_le_blockLen (regGaugeCutBool p q e w0 w1) hij j.isLt hi hj
      exact le_trans h1 (mul_le_mul_of_nonneg_right hspan hstep_nn)
    · rw [abs_sub_comm]
      have h1 := psiMid_ordered_block hq0 hqp hp1 hirr hw0 hw1 hinv0 hinv1 hsort
        hji i.isLt (hj.trans hi.symm)
      have hspan : ((i.val - j.val : ℕ) : ℝ) ≤
          (blockLen (regGaugeCutBool p q e w0 w1) n b : ℝ) := by
        exact_mod_cast block_span_le_blockLen (regGaugeCutBool p q e w0 w1) hji i.isLt hj hi
      exact le_trans h1 (mul_le_mul_of_nonneg_right hspan hstep_nn)
  have hlow := (abs_le.mp habs).1
  linarith

lemma psiMid_edge {n : ℕ} {f : TransRule n} {e : ArmRule n}
    {p q : ℝ} {w0 w1 : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i)
    (hinv0 : banditStep f (armBias0 p q e) w0 = w0)
    (hinv1 : banditStep f (armBias1 p q e) w1 = w1)
    {x y : Fin n} (hedge : f x true = y ∨ f x false = y) :
    psiMid w0 w1 x - (-Real.log (minParam p q)) ≤ psiMid w0 w1 y := by
  have hm := minParam_pos hq0 hqp hp1
  have he0 := edge_mass_lower hinv0 (fun i => le_of_lt (hw0 i))
    (fun i => (armBias0_bounds hq0 hqp hp1 e i).1)
    (fun i => (armBias0_bounds hq0 hqp hp1 e i).2.1) (le_of_lt hm) hedge
  have he1 := edge_mass_lower hinv1 (fun i => le_of_lt (hw1 i))
    (fun i => (armBias1_bounds hq0 hqp hp1 e i).1)
    (fun i => (armBias1_bounds hq0 hqp hp1 e i).2.1) (le_of_lt hm) hedge
  have hl0 := Real.log_le_log (mul_pos hm (hw0 x)) he0
  rw [Real.log_mul (ne_of_gt hm) (ne_of_gt (hw0 x))] at hl0
  have hl1 := Real.log_le_log (mul_pos hm (hw1 x)) he1
  rw [Real.log_mul (ne_of_gt hm) (ne_of_gt (hw1 x))] at hl1
  unfold psiMid
  linarith

lemma psiMid_global_transport {n : ℕ} {f : TransRule n} {e : ArmRule n}
    {p q : ℝ} {w0 w1 : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i)
    (hinv0 : banditStep f (armBias0 p q e) w0 = w0)
    (hinv1 : banditStep f (armBias1 p q e) w1 = w1)
    (hsort : Monotone (gaugeLamVec p q e w0 w1))
    (src dst : Fin n) :
    psiMid w0 w1 src -
      ((n - 1 : ℕ) : ℝ) * (sigma_mid p q + deltaVal p q) -
      ((blockId (regGaugeCutBool p q e w0 w1) (n - 1) : ℕ) : ℝ) *
        (-Real.log (minParam p q)) ≤
      psiMid w0 w1 dst := by
  classical
  set reg := regGaugeCutBool p q e w0 w1
  set AllB := Finset.range (blockId reg (n - 1) + 1)
  set stepD := sigma_mid p q + deltaVal p q
  set C := -Real.log (minParam p q)
  have hstep_nn : 0 ≤ stepD := add_nonneg (sigma_mid_nonneg p q) (deltaVal_bounds hq0 hqp hp1).1
  have hC0 := le_of_lt (neg_log_minParam_pos hq0 hqp hp1)
  have hmem_AllB : ∀ x : Fin n, blockId reg x.val ∈ AllB := fun x =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (blockId_mono reg (by omega : x.val ≤ n - 1)))

  suffices hgrow : ∀ rem : ℕ, ∀ Bset : Finset ℕ,
      Bset ⊆ AllB → blockId reg src.val ∈ Bset → AllB.card - Bset.card ≤ rem →
      (∀ z : Fin n, blockId reg z.val ∈ Bset →
        psiMid w0 w1 src - (∑ b ∈ Bset, (blockLen reg n b : ℝ)) * stepD -
          ((Bset.card - 1 : ℕ) : ℝ) * C ≤ psiMid w0 w1 z) →
      ∃ T : Finset ℕ, T ⊆ AllB ∧ blockId reg src.val ∈ T ∧ blockId reg dst.val ∈ T ∧
        (∀ z : Fin n, blockId reg z.val ∈ T →
          psiMid w0 w1 src - (∑ b ∈ T, (blockLen reg n b : ℝ)) * stepD -
            ((T.card - 1 : ℕ) : ℝ) * C ≤ psiMid w0 w1 z) by
    set S₀ : Finset ℕ := {blockId reg src.val}
    have hS0_sub : S₀ ⊆ AllB := Finset.singleton_subset_iff.mpr (hmem_AllB src)
    have hS0_src : blockId reg src.val ∈ S₀ := Finset.mem_singleton_self _
    have hS0_inv : ∀ z : Fin n, blockId reg z.val ∈ S₀ →
        psiMid w0 w1 src - (∑ b ∈ S₀, (blockLen reg n b : ℝ)) * stepD -
          ((S₀.card - 1 : ℕ) : ℝ) * C ≤ psiMid w0 w1 z := by
      intro z hz
      have hzb : blockId reg z.val = blockId reg src.val := Finset.mem_singleton.mp hz
      simp only [S₀, Finset.card_singleton, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero,
        Finset.sum_singleton]
      exact psiMid_same_block hq0 hqp hp1 hirr hw0 hw1 hinv0 hinv1 hsort rfl hzb
    obtain ⟨T, hT_sub, _, hT_dst, hT_inv⟩ :=
      hgrow (AllB.card - S₀.card) S₀ hS0_sub hS0_src le_rfl hS0_inv
    have hdst_bound := hT_inv dst hT_dst
    have hsum_le : (∑ b ∈ T, (blockLen reg n b : ℝ)) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast sum_blockLen_le reg n T
    have hcard_le : T.card - 1 ≤ blockId reg (n - 1) := by
      have hc := Finset.card_le_card hT_sub
      simp only [AllB, Finset.card_range] at hc; omega
    have hcard_cast : ((T.card - 1 : ℕ) : ℝ) ≤ ((blockId reg (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    have h1 := mul_le_mul_of_nonneg_right hsum_le hstep_nn
    have h2 := mul_le_mul_of_nonneg_right hcard_cast hC0
    dsimp only [stepD, C] at hdst_bound
    linarith

  intro rem
  induction rem with
  | zero =>
    intro Bset hB_sub hB_src hrem hB_inv
    have hEq : Bset = AllB := Finset.eq_of_subset_of_card_le hB_sub (by omega)
    exact ⟨Bset, hB_sub, hB_src, hEq ▸ hmem_AllB dst, hB_inv⟩
  | succ m ih =>
    intro Bset hB_sub hB_src hrem hB_inv
    by_cases hdst_in : blockId reg dst.val ∈ Bset
    · exact ⟨Bset, hB_sub, hB_src, hdst_in, hB_inv⟩
    · obtain ⟨x, y, hxS, hyS, hedge⟩ :=
        exists_pred_exit f (fun u => blockId reg u.val ∈ Bset) (hirr src dst) hB_src hdst_in
      set b_new := blockId reg y.val
      set B' := insert b_new Bset
      have hB'_sub : B' ⊆ AllB := Finset.insert_subset_iff.mpr ⟨hmem_AllB y, hB_sub⟩
      have hB'_src : blockId reg src.val ∈ B' := Finset.mem_insert_of_mem hB_src
      have hB_pos : 1 ≤ Bset.card := Finset.card_pos.mpr ⟨_, hB_src⟩
      have hB'_card : B'.card = Bset.card + 1 := Finset.card_insert_of_notMem hyS
      have hB_lt_All : Bset.card < AllB.card :=
        Finset.card_lt_card ⟨hB_sub, fun hsub => hyS (hsub (hmem_AllB y))⟩
      refine ih B' hB'_sub hB'_src (by omega) (fun z hz => ?_)
      have hsum_B' : ∑ b ∈ B', (blockLen reg n b : ℝ) =
          (blockLen reg n b_new : ℝ) + ∑ b ∈ Bset, (blockLen reg n b : ℝ) :=
        Finset.sum_insert hyS
      have hcard_B' : ((B'.card - 1 : ℕ) : ℝ) = ((Bset.card - 1 : ℕ) : ℝ) + 1 := by
        have : B'.card - 1 = (Bset.card - 1) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hsum_B', hcard_B']
      rcases Finset.mem_insert.mp hz with hnew | hold
      · have hx_bound := hB_inv x hxS
        have hedge_bound := psiMid_edge hq0 hqp hp1 hw0 hw1 hinv0 hinv1 hedge
        have hblk_bound := psiMid_same_block hq0 hqp hp1 hirr hw0 hw1 hinv0 hinv1 hsort
          (rfl : blockId reg y.val = b_new) hnew
        dsimp only [stepD, C]
        linarith
      · have hz_bound := hB_inv z hold
        have hbl_nn : 0 ≤ (blockLen reg n b_new : ℝ) * stepD :=
          mul_nonneg (Nat.cast_nonneg _) hstep_nn
        linarith

/-! ### Helper Bounds for Symmetric-Wedge Core Inequalities -/

lemma trivial_large_error_TAB {N : ℕ} {p q P : ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hN : 1 ≤ N) (hP : 1 / (2 * (N : ℝ)) ≤ P) :
    (c0_TAB p q / (N : ℝ)) *
      Real.exp (-(E_HT_rand p q - eta_wedge p q) * (N : ℝ)) ≤ P := by
  have hc0_lt := c0_TAB_lt_half hq0 hqp hp1
  have hc0_pos := c0_TAB_pos p q
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hw := (eta_wedge_bounds hq0 hqp hp1).2
  have he := E_HT_rand_pos hq0 hqp hp1
  have hexp_le1 : Real.exp (-(E_HT_rand p q - eta_wedge p q) * (N : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 < E_HT_rand p q - eta_wedge p q := by linarith
    nlinarith
  calc (c0_TAB p q / (N : ℝ)) * Real.exp (-(E_HT_rand p q - eta_wedge p q) * (N : ℝ))
      ≤ (c0_TAB p q / (N : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le1 (div_nonneg (le_of_lt hc0_pos) (le_of_lt hN_pos))
    _ ≤ ((1 / 2 : ℝ) / (N : ℝ)) * 1 := by gcongr
    _ = 1 / (2 * (N : ℝ)) := by ring
    _ ≤ P := hP

lemma exists_ge_one_div_card {N : ℕ} (hN : 1 ≤ N) {μ : Fin N → ℝ}
    (hsum : ∑ i : Fin N, μ i = 1) :
    ∃ i : Fin N, 1 / (N : ℝ) ≤ μ i := by
  by_contra hno
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin N)), μ i < 1 / (N : ℝ) :=
    fun i _ => lt_of_not_ge (fun h => hno ⟨i, h⟩)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne hall
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  rw [hsum, mul_one_div_cancel (ne_of_gt hN_pos)] at hlt
  exact lt_irrefl 1 hlt

lemma log_ell_ratio_abs_lt_two_E_HT {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    |Real.log (ell_H p q / ell_T p q)| < 2 * E_HT_rand p q := by
  have hH1 := ell_H_gt_one hq0 hqp
  have hT1 := ell_T_gt_one hqp hp1
  have hH0 := ell_H_pos hq0 hqp
  have hT0 := ell_T_pos hqp hp1
  have hlH : 0 < Real.log (ell_H p q) := Real.log_pos hH1
  have hlT : 0 < Real.log (ell_T p q) := Real.log_pos hT1
  rw [two_mul_E_HT_eq_log_gamma, gammaParam_eq_mul,
    Real.log_mul (ne_of_gt hH0) (ne_of_gt hT0),
    Real.log_div (ne_of_gt hH0) (ne_of_gt hT0), abs_lt]
  constructor <;> linarith

lemma exists_balanced_lam_state {n : ℕ} (hn : 1 ≤ n)
    {f : TransRule n} {e : ArmRule n} {p q : ℝ} {w0 w1 : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i)
    (hsum0 : ∑ i : Fin n, w0 i = 1) (hsum1 : ∑ i : Fin n, w1 i = 1)
    (hinv0 : banditStep f (armBias0 p q e) w0 = w0)
    (hinv1 : banditStep f (armBias1 p q e) w1 = w1)
    (hsort : Monotone (gaugeLamVec p q e w0 w1)) :
    ∃ v : Fin n, |Real.log (w0 v / w1 v)| ≤ 2 * E_HT_rand p q := by
  set g := 2 * E_HT_rand p q
  have hg_pos : 0 < g := by positivity [E_HT_rand_pos hq0 hqp hp1]
  have hD_lt := log_ell_ratio_abs_lt_two_E_HT hq0 hqp hp1
  change |Real.log (ell_H p q / ell_T p q)| < g at hD_lt
  by_contra hno
  have hall : ∀ v : Fin n, Real.log (w0 v / w1 v) < -g ∨ g < Real.log (w0 v / w1 v) := by
    intro v
    have hnot : ¬ |Real.log (w0 v / w1 v)| ≤ g := fun h => hno ⟨v, h⟩
    rw [abs_le, not_and_or] at hnot
    rcases hnot with h1 | h2
    · exact Or.inl (lt_of_not_ge h1)
    · exact Or.inr (lt_of_not_ge h2)
  -- Check step jump of ln(w0/w1) along gauge order is in (-g, 2g), so sign cannot flip!
  have hstep_same : ∀ k : ℕ, (hk : k + 1 < n) →
      (Real.log (w0 ⟨k, Nat.lt_of_succ_lt hk⟩ / w1 ⟨k, Nat.lt_of_succ_lt hk⟩) < -g ↔
       Real.log (w0 ⟨k + 1, hk⟩ / w1 ⟨k + 1, hk⟩) < -g) := by
    intro k hk
    set kF : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
    set kp1F : Fin n := ⟨k + 1, hk⟩
    have hcb := gaugeCutLoss_bounds hq0 hqp hp1 hirr hw0 hw1 hinv0 hinv1 hsort k
    unfold gaugeCutLoss at hcb
    simp only [hk, ↓reduceDIte] at hcb
    change 0 ≤ g - Real.log (gaugeLamVec p q e w0 w1 kp1F / gaugeLamVec p q e w0 w1 kF) ∧
      g - Real.log (gaugeLamVec p q e w0 w1 kp1F / gaugeLamVec p q e w0 w1 kF) ≤ g at hcb
    set sk : ℝ := if e kF then ell_H p q / ell_T p q else 1
    set skp1 : ℝ := if e kp1F then ell_H p q / ell_T p q else 1
    have hH0 := ell_H_pos hq0 hqp
    have hT0 := ell_T_pos hqp hp1
    have hsk_pos : 0 < sk := by dsimp [sk]; split_ifs <;> positivity
    have hskp1_pos : 0 < skp1 := by dsimp [skp1]; split_ifs <;> positivity
    have hglk := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 kF
    have hglkp1 := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 kp1F
    have hshift_abs : |Real.log sk - Real.log skp1| < g := by
      dsimp [sk, skp1]
      cases e kF <;> cases e kp1F <;> simp [Real.log_one]
      · exact hg_pos
      · simpa [abs_neg] using hD_lt
      · exact hD_lt
      · exact hg_pos
    have hdiff_eq : Real.log (gaugeLamVec p q e w0 w1 kp1F / gaugeLamVec p q e w0 w1 kF) =
        (Real.log (w0 kp1F / w1 kp1F) - Real.log (w0 kF / w1 kF)) +
        (Real.log skp1 - Real.log sk) := by
      rw [Real.log_div (ne_of_gt hglkp1) (ne_of_gt hglk)]
      have e1 : Real.log (gaugeLamVec p q e w0 w1 kF) =
          Real.log (w0 kF / w1 kF) + Real.log sk :=
        Real.log_mul (ne_of_gt (div_pos (hw0 _) (hw1 _))) (ne_of_gt hsk_pos)
      have e2 : Real.log (gaugeLamVec p q e w0 w1 kp1F) =
          Real.log (w0 kp1F / w1 kp1F) + Real.log skp1 :=
        Real.log_mul (ne_of_gt (div_pos (hw0 _) (hw1 _))) (ne_of_gt hskp1_pos)
      rw [e1, e2]; ring
    have hs_lt := abs_lt.mp hshift_abs
    constructor
    · intro hlt_k
      rcases hall kp1F with hlt_kp1 | hgt_kp1
      · exact hlt_kp1
      · exfalso; linarith
    · intro hlt_kp1
      rcases hall kF with hlt_k | hgt_k
      · exact hlt_k
      · exfalso; linarith
  let i0 : Fin n := ⟨0, by omega⟩
  have hall_same : ∀ v : Fin n,
      (Real.log (w0 i0 / w1 i0) < -g ↔ Real.log (w0 v / w1 v) < -g) := by
    intro ⟨m, hm⟩
    induction m with
    | zero =>
      have hi0_eq : (⟨0, hm⟩ : Fin n) = i0 := Fin.ext rfl
      rw [hi0_eq]
    | succ r ih =>
      exact (ih (Nat.lt_of_succ_lt hm)).trans (hstep_same r hm)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  rcases hall i0 with h0_low | h0_high
  · have hlt_all : ∀ v ∈ (Finset.univ : Finset (Fin n)), w0 v < w1 v := by
      intro v _
      have hv_low : Real.log (w0 v / w1 v) < -g := (hall_same v).mp h0_low
      have hv_neg : Real.log (w0 v / w1 v) < 0 := by linarith
      have hdiv_lt1 : w0 v / w1 v < 1 := by
        have hexp := Real.exp_lt_exp.mpr hv_neg
        rwa [Real.exp_zero, Real.exp_log (div_pos (hw0 v) (hw1 v))] at hexp
      exact (div_lt_one (hw1 v)).mp hdiv_lt1
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hlt_all
    linarith
  · have hgt_all : ∀ v ∈ (Finset.univ : Finset (Fin n)), w1 v < w0 v := by
      intro v _
      have hv_not_low : ¬ Real.log (w0 v / w1 v) < -g :=
        fun h => absurd ((hall_same v).mpr h) (by linarith)
      have hv_high : g < Real.log (w0 v / w1 v) := by
        rcases hall v with hl | hh
        · exact absurd hl hv_not_low
        · exact hh
      have h1_lt_div : 1 < w0 v / w1 v := by
        have hexp := Real.exp_lt_exp.mpr (lt_trans hg_pos hv_high)
        rwa [Real.exp_zero, Real.exp_log (div_pos (hw0 v) (hw1 v))] at hexp
      exact (one_lt_div (hw1 v)).mp h1_lt_div
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hgt_all
    linarith

lemma solve_wedge_deficit_to_error_bound {N : ℕ} {p q P : ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hwedge : 0 < (1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q)
    (hN : 1 ≤ N) (hP_pos : 0 < P)
    (hW_bound :
      let g := 2 * E_HT_rand p q
      let C := -Real.log (minParam p q)
      let W := Real.log (1 / (2 * (N : ℝ) * P))
      let Delta_star := ((N - 1 : ℕ) : ℝ) * g - 2 * W
      W ≤ ((1 / 2 : ℝ) * g - ((1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q)) * (N : ℝ) +
        3 * g + (4 + 12 * g / tau p q) * C + (6 * C / tau p q) * Delta_star) :
    (c0_TAB p q / (N : ℝ)) *
      Real.exp (-(E_HT_rand p q - eta_wedge p q) * (N : ℝ)) ≤ P := by
  set g := 2 * E_HT_rand p q
  set C := -Real.log (minParam p q)
  set b_star := (1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q
  set D := 1 + 12 * C / tau p q
  set W := Real.log (1 / (2 * (N : ℝ) * P))
  set Delta_star := ((N - 1 : ℕ) : ℝ) * g - 2 * W
  change W ≤ ((1 / 2 : ℝ) * g - b_star) * (N : ℝ) +
    3 * g + (4 + 12 * g / tau p q) * C + (6 * C / tau p q) * Delta_star at hW_bound
  have he_pos := E_HT_rand_pos hq0 hqp hp1
  have hg_pos : 0 < g := by linarith
  have hC_pos := neg_log_minParam_pos hq0 hqp hp1
  have htau_pos := tau_pos hq0 hqp hp1
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hNm1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have h2W_eq : 2 * W = ((N : ℝ) - 1) * g - Delta_star := by
    simp only [Delta_star, hNm1_cast]; ring
  have hlin_delta : D * Delta_star ≥
      2 * b_star * (N : ℝ) - 7 * g - (8 + 24 * g / tau p q) * C := by
    have hsplitD : D * Delta_star = Delta_star + 2 * ((6 * C / tau p q) * Delta_star) := by
      dsimp [D]; ring
    have hsplitC : (8 + 24 * g / tau p q) * C = 2 * ((4 + 12 * g / tau p q) * C) := by ring
    linarith
  have hdelta_ge : Delta_star ≥
      (2 * b_star * (N : ℝ) - 7 * g - (8 + 24 * g / tau p q) * C) / D :=
    (div_le_iff₀ hD_pos).mpr (by linarith)
  have heta_eq : eta_wedge p q = b_star / D := by
    unfold eta_wedge
    rw [max_eq_right (le_of_lt hwedge)]
  have hW_le_final : W ≤ (E_HT_rand p q - eta_wedge p q) * (N : ℝ) + K_wedge p q := by
    have hW_half : W = ((N : ℝ) * g - g - Delta_star) / 2 := by linarith
    have htarget : ((N : ℝ) * g - g -
        (2 * b_star * (N : ℝ) - 7 * g - (8 + 24 * g / tau p q) * C) / D) / 2 ≤
        (E_HT_rand p q - eta_wedge p q) * (N : ℝ) + K_wedge p q := by
      rw [heta_eq]
      have hK_eq : K_wedge p q = (7 * g + (8 + 12 * g / tau p q) * C) / (2 * D) := by
        unfold K_wedge; rfl
      rw [hK_eq]
      have h2D_pos : 0 < 2 * D := by positivity
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      have h2D_ne : 2 * D ≠ 0 := ne_of_gt h2D_pos
      suffices hmul2D : (2 * D) * (((N : ℝ) * g - g -
          (2 * b_star * (N : ℝ) - 7 * g - (8 + 24 * g / tau p q) * C) / D) / 2) ≤
          (2 * D) * ((E_HT_rand p q - b_star / D) * (N : ℝ) +
            (7 * g + (8 + 12 * g / tau p q) * C) / (2 * D)) from
        le_of_mul_le_mul_left hmul2D h2D_pos
      have hL : (2 * D) * (((N : ℝ) * g - g -
          (2 * b_star * (N : ℝ) - 7 * g - (8 + 24 * g / tau p q) * C) / D) / 2) =
          D * ((N : ℝ) * g - g) - (2 * b_star * (N : ℝ) - 7 * g - (8 + 24 * g / tau p q) * C) := by
        calc (2 * D) * (((N : ℝ) * g - g -
              (2 * b_star * (N : ℝ) - 7 * g - (8 + 24 * g / tau p q) * C) / D) / 2)
            = D * ((N : ℝ) * g - g) -
                D * ((2 * b_star * (N : ℝ) - 7 * g - (8 + 24 * g / tau p q) * C) / D) := by ring
          _ = D * ((N : ℝ) * g - g) -
                (2 * b_star * (N : ℝ) - 7 * g - (8 + 24 * g / tau p q) * C) := by
              rw [mul_div_cancel₀ _ hD_ne]
      have hR : (2 * D) * ((E_HT_rand p q - b_star / D) * (N : ℝ) +
            (7 * g + (8 + 12 * g / tau p q) * C) / (2 * D)) =
          (2 * D * E_HT_rand p q - 2 * b_star) * (N : ℝ) +
            (7 * g + (8 + 12 * g / tau p q) * C) := by
        have hbD : 2 * D * (b_star / D) = 2 * b_star := by
          rw [mul_assoc, mul_div_cancel₀ _ hD_ne]
        have hKD : (2 * D) * ((7 * g + (8 + 12 * g / tau p q) * C) / (2 * D)) =
            7 * g + (8 + 12 * g / tau p q) * C := mul_div_cancel₀ _ h2D_ne
        calc (2 * D) * ((E_HT_rand p q - b_star / D) * (N : ℝ) +
              (7 * g + (8 + 12 * g / tau p q) * C) / (2 * D))
            = (2 * D * E_HT_rand p q - (2 * D * (b_star / D))) * (N : ℝ) +
                (2 * D) * ((7 * g + (8 + 12 * g / tau p q) * C) / (2 * D)) := by ring
          _ = (2 * D * E_HT_rand p q - 2 * b_star) * (N : ℝ) +
                (7 * g + (8 + 12 * g / tau p q) * C) := by rw [hbD, hKD]
      rw [hL, hR]
      have hdiff_g : ((2 * D * E_HT_rand p q - 2 * b_star) * (N : ℝ) +
            (7 * g + (8 + 12 * g / tau p q) * C)) -
          (D * ((N : ℝ) * g - g) -
            (2 * b_star * (N : ℝ) - 7 * g - (8 + 24 * g / tau p q) * C)) = g := by
        dsimp only [D, g]
        have htau_ne : tau p q ≠ 0 := ne_of_gt htau_pos
        field_simp [htau_ne]
        ring
      linarith
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h2NP_pos : 0 < 2 * (N : ℝ) * P := by positivity
  have hexp := Real.exp_le_exp.mpr hW_le_final
  rw [Real.exp_log (div_pos one_pos h2NP_pos)] at hexp
  have hinv_le : (1 / (2 * (N : ℝ) * P)) * P ≤
      Real.exp ((E_HT_rand p q - eta_wedge p q) * (N : ℝ) + K_wedge p q) * P :=
    mul_le_mul_of_nonneg_right hexp (le_of_lt hP_pos)
  have hlhs : (1 / (2 * (N : ℝ) * P)) * P = 1 / (2 * (N : ℝ)) := by
    field_simp [ne_of_gt hN_pos, ne_of_gt hP_pos]
  rw [hlhs] at hinv_le
  set E_pos := Real.exp ((E_HT_rand p q - eta_wedge p q) * (N : ℝ) + K_wedge p q)
  have hE_pos : 0 < E_pos := Real.exp_pos _
  have hP_ge : (1 / (2 * (N : ℝ))) / E_pos ≤ P :=
    (div_le_iff₀ hE_pos).mpr (by linarith [hinv_le])
  refine le_of_eq_of_le ?_ hP_ge
  unfold c0_TAB
  have hexp_neg : Real.exp (-K_wedge p q) *
      Real.exp (-(E_HT_rand p q - eta_wedge p q) * (N : ℝ)) = 1 / E_pos := by
    dsimp [E_pos]
    rw [← Real.exp_add, one_div, ← Real.exp_neg]
    congr 1; ring
  calc (Real.exp (-K_wedge p q) / 2 / (N : ℝ)) *
        Real.exp (-(E_HT_rand p q - eta_wedge p q) * (N : ℝ))
      = (1 / (2 * (N : ℝ))) * (Real.exp (-K_wedge p q) *
          Real.exp (-(E_HT_rand p q - eta_wedge p q) * (N : ℝ))) := by ring
    _ = (1 / (2 * (N : ℝ))) / E_pos := by rw [hexp_neg]; ring

/-! ### Core Bound A: Irreducible Stationary System in the Active Symmetric Wedge -/

theorem irreducible_wedge_core_bound {N : ℕ} {f : TransRule N} {e : ArmRule N}
    {p q : ℝ} {μ0 μ1 : Fin N → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hwedge : 0 < (1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q)
    (hN : 1 ≤ N) (hirr : IsIrreducible f)
    (hstat0 : IsStationary f (armBias0 p q e) μ0)
    (hstat1 : IsStationary f (armBias1 p q e) μ1) :
    (c0_TAB p q / (N : ℝ)) *
      Real.exp (-(E_HT_rand p q - eta_wedge p q) * (N : ℝ)) ≤
      optStatError μ0 μ1 := by
  set P := optStatError μ0 μ1
  by_cases hP_large : 1 / (2 * (N : ℝ)) ≤ P
  · exact trivial_large_error_TAB hq0 hqp hp1 hN hP_large
  · have hP_lt : P < 1 / (2 * (N : ℝ)) := lt_of_not_ge hP_large
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h2NP_lt1 : 2 * (N : ℝ) * P < 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))).mp hP_lt
      linarith
    have hm_pos := minParam_pos hq0 hqp hp1
    have hw0 : ∀ i, 0 < μ0 i := stationary_strict_pos_of_irreducible hirr hm_pos
      (fun i => (armBias0_bounds hq0 hqp hp1 e i).1)
      (fun i => (armBias0_bounds hq0 hqp hp1 e i).2.1) hstat0
    have hw1 : ∀ i, 0 < μ1 i := stationary_strict_pos_of_irreducible hirr hm_pos
      (fun i => (armBias1_bounds hq0 hqp hp1 e i).1)
      (fun i => (armBias1_bounds hq0 hqp hp1 e i).2.1) hstat1
    have hmin_le_2P : ∀ i : Fin N, min (μ0 i) (μ1 i) ≤ 2 * P := by
      intro i
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 ≤ min (μ0 j) (μ1 j) :=
        fun j _ => le_min (le_of_lt (hw0 j)) (le_of_lt (hw1 j))
      have hs := Finset.single_le_sum hnn (Finset.mem_univ i)
      dsimp [P, optStatError]; linarith
    obtain ⟨i1, hi1_1⟩ := exists_ge_one_div_card hN hstat1.2.1
    obtain ⟨i0, hi0_0⟩ := exists_ge_one_div_card hN hstat0.2.1
    have hi1_0 : μ0 i1 ≤ 2 * P := by
      have hm := hmin_le_2P i1
      rcases min_cases (μ0 i1) (μ1 i1) with ⟨h, _⟩ | ⟨h, _⟩
      · rwa [h] at hm
      · rw [h] at hm
        have : 2 * P < 1 / (N : ℝ) := (lt_div_iff₀ hN_pos).mpr (by linarith)
        linarith
    have hi0_1 : μ1 i0 ≤ 2 * P := by
      have hm := hmin_le_2P i0
      rcases min_cases (μ0 i0) (μ1 i0) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h] at hm
        have : 2 * P < 1 / (N : ℝ) := (lt_div_iff₀ hN_pos).mpr (by linarith)
        linarith
      · rwa [h] at hm
    have hP_pos : 0 < P := by linarith [hw0 i1]

    set σ := gaugeSortPerm p q e μ0 μ1
    set f' := permTrans σ f
    set e' := permArm σ e
    set w0' := permVec σ μ0
    set w1' := permVec σ μ1
    have hirr' : IsIrreducible f' := isIrreducible_perm σ hirr
    have hw0' : ∀ i, 0 < w0' i := fun i => hw0 (σ i)
    have hw1' : ∀ i, 0 < w1' i := fun i => hw1 (σ i)
    have hsum0' : ∑ i : Fin N, w0' i = 1 :=
      (Equiv.sum_comp σ μ0).trans hstat0.2.1
    have hsum1' : ∑ i : Fin N, w1' i = 1 :=
      (Equiv.sum_comp σ μ1).trans hstat1.2.1
    have hinv0' : banditStep f' (armBias0 p q e') w0' = w0' := by
      rw [armBias0_perm, banditStep_perm]; dsimp [w0', permVec]; simp [hstat0.2.2]
    have hinv1' : banditStep f' (armBias1 p q e') w1' = w1' := by
      rw [armBias1_perm, banditStep_perm]; dsimp [w1', permVec]; simp [hstat1.2.2]
    have hsort' : Monotone (gaugeLamVec p q e' w0' w1') :=
      monotone_gaugeLamVec_perm p q e μ0 μ1
    set r : Fin N := σ.symm i1
    set t : Fin N := σ.symm i0
    have hr1 : 1 / (N : ℝ) ≤ w1' r := by simpa [w1', permVec, r] using hi1_1
    have hr0 : w0' r ≤ 2 * P := by simpa [w0', permVec, r] using hi1_0
    have ht0 : 1 / (N : ℝ) ≤ w0' t := by simpa [w0', permVec, t] using hi0_0
    have ht1 : w1' t ≤ 2 * P := by simpa [w1', permVec, t] using hi0_1

    set g := 2 * E_HT_rand p q
    set C := -Real.log (minParam p q)
    set W := Real.log (1 / (2 * (N : ℝ) * P))
    set Delta_star := ((N - 1 : ℕ) : ℝ) * g - 2 * W
    have hg_pos : 0 < g := by positivity [E_HT_rand_pos hq0 hqp hp1]
    have hC_pos := neg_log_minParam_pos hq0 hqp hp1
    have htau_pos := tau_pos hq0 hqp hp1
    have h2NP_pos : 0 < 2 * (N : ℝ) * P := by positivity
    have hW_pos : 0 < W := Real.log_pos ((one_lt_div h2NP_pos).mpr h2NP_lt1)

    -- Unconditional gauge cut-loss sum bound: ∑ ℓ̃_k ≤ Delta_star + 2 * g
    have hD_lt := log_ell_ratio_abs_lt_two_E_HT hq0 hqp hp1
    change |Real.log (ell_H p q / ell_T p q)| < g at hD_lt
    have hH0 := ell_H_pos hq0 hqp
    have hT0 := ell_T_pos hqp hp1
    have hgl_shift : ∀ u : Fin N,
        |Real.log (gaugeLamVec p q e' w0' w1' u) - Real.log (w0' u / w1' u)| < g := by
      intro u
      unfold gaugeLamVec
      cases e' u <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      · simp [hg_pos]
      · rw [Real.log_mul (ne_of_gt (div_pos (hw0' u) (hw1' u))) (ne_of_gt (div_pos hH0 hT0))]
        simpa using hD_lt
    have hr_lam_le : Real.log (w0' r / w1' r) ≤ -W := by
      have hrat : w0' r / w1' r ≤ 2 * (N : ℝ) * P := by
        rw [div_le_iff₀ (hw1' r)]
        have h1 : (1 / (N : ℝ)) * (2 * (N : ℝ) * P) = 2 * P := by field_simp [ne_of_gt hN_pos]
        have h2 := mul_le_mul_of_nonneg_right hr1 (le_of_lt h2NP_pos)
        linarith
      have hl := Real.log_le_log (div_pos (hw0' r) (hw1' r)) hrat
      have hnW : -W = Real.log (2 * (N : ℝ) * P) := by
        dsimp [W]; rw [one_div, Real.log_inv, neg_neg]
      rwa [hnW]
    have ht_lam_ge : W ≤ Real.log (w0' t / w1' t) := by
      have hrat : 1 / (2 * (N : ℝ) * P) ≤ w0' t / w1' t := by
        rw [le_div_iff₀ (hw1' t), div_mul_eq_mul_div, div_le_iff₀ h2NP_pos]
        have h1 := mul_le_mul_of_nonneg_right ht1 (le_of_lt hN_pos)
        have h2 : 1 ≤ w0' t * (N : ℝ) := (div_le_iff₀ hN_pos).mp ht0
        nlinarith
      exact Real.log_le_log (div_pos one_pos h2NP_pos) hrat
    have hloss_sum_le : ∑ k ∈ Finset.range (N - 1), gaugeCutLoss p q e' w0' w1' k ≤
        Delta_star + 2 * g := by
      have h0_lt : 0 < N := by omega
      have hNm1_lt : N - 1 < N := by omega
      have htel := gauge_cut_loss_telescope p q e' hq0 hqp hp1 hw0' hw1'
        (Nat.zero_le (N - 1)) hNm1_lt
      rw [Nat.Ico_zero_eq_range] at htel
      set idx0 : Fin N := ⟨0, h0_lt⟩
      set idxMax : Fin N := ⟨N - 1, hNm1_lt⟩
      have hgl0 := gaugeLamVec_pos hq0 hqp hp1 e' hw0' hw1' idx0
      have hglM := gaugeLamVec_pos hq0 hqp hp1 e' hw0' hw1' idxMax
      have hglr := gaugeLamVec_pos hq0 hqp hp1 e' hw0' hw1' r
      have hglt := gaugeLamVec_pos hq0 hqp hp1 e' hw0' hw1' t
      have hle_r : Real.log (gaugeLamVec p q e' w0' w1' idx0) ≤
          Real.log (gaugeLamVec p q e' w0' w1' r) :=
        Real.log_le_log hgl0 (hsort' (Fin.le_def.mpr (Nat.zero_le r.val)))
      have hle_t : Real.log (gaugeLamVec p q e' w0' w1' t) ≤
          Real.log (gaugeLamVec p q e' w0' w1' idxMax) :=
        Real.log_le_log hglt (@hsort' t idxMax (Fin.le_def.mpr (Nat.le_sub_one_of_lt t.isLt)))
      have hsr := abs_lt.mp (hgl_shift r)
      have hst := abs_lt.mp (hgl_shift t)
      rw [Real.log_div (ne_of_gt hglM) (ne_of_gt hgl0)] at htel
      simp only [Nat.cast_zero, sub_zero] at htel
      dsimp [Delta_star, g] at *
      linarith

    -- Source potential max(psiMid r, psiMid t) ≥ -ln N - (1/4) * g * N:
    set x := -Real.log (w0' r / w1' r)
    set y := Real.log (w0' t / w1' t)
    have hx_pos : 0 < x := by dsimp [x]; linarith
    have hy_pos : 0 < y := by dsimp [y]; linarith
    have hxy_le : x + y ≤ (N : ℝ) * g + g := by
      have h0_lt : 0 < N := by omega
      have hNm1_lt : N - 1 < N := by omega
      have htel := gauge_cut_loss_telescope p q e' hq0 hqp hp1 hw0' hw1'
        (Nat.zero_le (N - 1)) hNm1_lt
      rw [Nat.Ico_zero_eq_range] at htel
      set idx0 : Fin N := ⟨0, h0_lt⟩
      set idxMax : Fin N := ⟨N - 1, hNm1_lt⟩
      have hgl0 := gaugeLamVec_pos hq0 hqp hp1 e' hw0' hw1' idx0
      have hglM := gaugeLamVec_pos hq0 hqp hp1 e' hw0' hw1' idxMax
      have hglr := gaugeLamVec_pos hq0 hqp hp1 e' hw0' hw1' r
      have hglt := gaugeLamVec_pos hq0 hqp hp1 e' hw0' hw1' t
      have hle_r := Real.log_le_log hgl0 (hsort' (Fin.le_def.mpr (Nat.zero_le r.val)))
      have hle_t := Real.log_le_log hglt
        (@hsort' t idxMax (Fin.le_def.mpr (Nat.le_sub_one_of_lt t.isLt)))
      have hsr := abs_lt.mp (hgl_shift r)
      have hst := abs_lt.mp (hgl_shift t)
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N - 1), gaugeCutLoss p q e' w0' w1' k :=
        Finset.sum_nonneg (fun k _ =>
          (gaugeCutLoss_bounds hq0 hqp hp1 hirr' hw0' hw1' hinv0' hinv1' hsort' k).1)
      rw [Real.log_div (ne_of_gt hglM) (ne_of_gt hgl0)] at htel
      simp only [Nat.cast_zero, sub_zero] at htel
      have hNm1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN, Nat.cast_one]
      rw [hNm1_cast] at htel
      have hsub_mul : ((N : ℝ) - 1) * (2 * E_HT_rand p q) = (N : ℝ) * g - g := by
        dsimp [g]; ring
      rw [hsub_mul] at htel
      dsimp [x, y]
      linarith
    have hpsi_r : -Real.log (N : ℝ) - (1 / 2 : ℝ) * x ≤ psiMid w0' w1' r := by
      have hid : psiMid w0' w1' r = Real.log (w1' r) - (1 / 2 : ℝ) * x := by
        dsimp [x]; unfold psiMid; rw [Real.log_div (ne_of_gt (hw0' r)) (ne_of_gt (hw1' r))]; ring
      have hl : -Real.log (N : ℝ) ≤ Real.log (w1' r) := by
        have h1 := Real.log_le_log (div_pos one_pos hN_pos) hr1
        rwa [one_div, Real.log_inv] at h1
      linarith
    have hpsi_t : -Real.log (N : ℝ) - (1 / 2 : ℝ) * y ≤ psiMid w0' w1' t := by
      have hid : psiMid w0' w1' t = Real.log (w0' t) - (1 / 2 : ℝ) * y := by
        dsimp [y]; unfold psiMid; rw [Real.log_div (ne_of_gt (hw0' t)) (ne_of_gt (hw1' t))]; ring
      have hl : -Real.log (N : ℝ) ≤ Real.log (w0' t) := by
        have h1 := Real.log_le_log (div_pos one_pos hN_pos) ht0
        rwa [one_div, Real.log_inv] at h1
      linarith
    have hmax_psi : -Real.log (N : ℝ) - (1 / 4 : ℝ) * g * (N : ℝ) - (1 / 4 : ℝ) * g ≤
        max (psiMid w0' w1' r) (psiMid w0' w1' t) := by
      have hmin_xy : min ((1 / 2 : ℝ) * x) ((1 / 2 : ℝ) * y) ≤
          (1 / 4 : ℝ) * g * (N : ℝ) + (1 / 4 : ℝ) * g := by
        have h1 : min ((1 / 2 : ℝ) * x) ((1 / 2 : ℝ) * y) ≤ (1 / 4 : ℝ) * (x + y) := by
          rcases min_cases ((1 / 2 : ℝ) * x) ((1 / 2 : ℝ) * y) with ⟨hm, hle⟩ | ⟨hm, hlt⟩ <;>
            (rw [hm]; linarith)
        linarith
      rcases min_cases ((1 / 2 : ℝ) * x) ((1 / 2 : ℝ) * y) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hmin_xy; exact le_trans (by linarith) (le_max_left _ _)
      · rw [hm] at hmin_xy; exact le_trans (by linarith) (le_max_right _ _)

    -- Balanced destination state v with |ln(w0' v / w1' v)| ≤ g:
    obtain ⟨v, hv_bal⟩ := exists_balanced_lam_state hN hq0 hqp hp1 hirr' hw0' hw1'
      hsum0' hsum1' hinv0' hinv1' hsort'
    change |Real.log (w0' v / w1' v)| ≤ g at hv_bal
    have hpsi_v_upper : psiMid w0' w1' v ≤ Real.log (2 * P) + (1 / 2 : ℝ) * g := by
      have hv_min : min (w0' v) (w1' v) ≤ 2 * P := hmin_le_2P (σ v)
      have hv_abs := abs_le.mp hv_bal
      rcases min_cases (w0' v) (w1' v) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hv_min
        have hl : Real.log (w0' v) ≤ Real.log (2 * P) := Real.log_le_log (hw0' v) hv_min
        have hid : psiMid w0' w1' v =
            Real.log (w0' v) - (1 / 2 : ℝ) * Real.log (w0' v / w1' v) := by
          unfold psiMid; rw [Real.log_div (ne_of_gt (hw0' v)) (ne_of_gt (hw1' v))]; ring
        linarith
      · rw [hm] at hv_min
        have hl : Real.log (w1' v) ≤ Real.log (2 * P) := Real.log_le_log (hw1' v) hv_min
        have hid : psiMid w0' w1' v =
            Real.log (w1' v) + (1 / 2 : ℝ) * Real.log (w0' v / w1' v) := by
          unfold psiMid; rw [Real.log_div (ne_of_gt (hw0' v)) (ne_of_gt (hw1' v))]; ring
        linarith

    -- Transport from max(r, t) to v:
    have hpsi_v_low : max (psiMid w0' w1' r) (psiMid w0' w1' t) -
        ((N - 1 : ℕ) : ℝ) * (sigma_mid p q + deltaVal p q) -
        ((blockId (regGaugeCutBool p q e' w0' w1') (N - 1) : ℕ) : ℝ) * C ≤
        psiMid w0' w1' v := by
      have htr1 := psiMid_global_transport hq0 hqp hp1 hirr' hw0' hw1' hinv0' hinv1' hsort' r v
      have htr2 := psiMid_global_transport hq0 hqp hp1 hirr' hw0' hw1' hinv0' hinv1' hsort' t v
      rcases max_cases (psiMid w0' w1' r) (psiMid w0' w1' t) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; exact htr1
      · rw [hm]; exact htr2

    refine solve_wedge_deficit_to_error_bound hq0 hqp hp1 hwedge hN hP_pos ?_
    change W ≤ ((1 / 2 : ℝ) * g - ((1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q)) * (N : ℝ) +
      3 * g + (4 + 12 * g / tau p q) * C + (6 * C / tau p q) * Delta_star
    have hB_le := block_count_bound hq0 hqp hp1 hirr' hw0' hw1' hinv0' hinv1' hsort'
    have hbid_le : ((blockId (regGaugeCutBool p q e' w0' w1') (N - 1) : ℕ) : ℝ) ≤
        2 + (3 / tau p q) * (Delta_star + 2 * g) := by
      have h1 : ((blockId (regGaugeCutBool p q e' w0' w1') (N - 1) + 1 : ℕ) : ℝ) =
          ((blockId (regGaugeCutBool p q e' w0' w1') (N - 1) : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [h1] at hB_le
      have h2 := mul_le_mul_of_nonneg_left hloss_sum_le (by positivity : 0 ≤ 3 / tau p q)
      linarith
    have hloss_nn : 0 ≤ Delta_star + 2 * g :=
      le_trans (Finset.sum_nonneg (fun k _ =>
        (gaugeCutLoss_bounds hq0 hqp hp1 hirr' hw0' hw1' hinv0' hinv1' hsort' k).1)) hloss_sum_le
    have h3_le_6 : (3 / tau p q) * (Delta_star + 2 * g) ≤
        (6 / tau p q) * (Delta_star + 2 * g) :=
      mul_le_mul_of_nonneg_right
        (by rw [div_le_div_iff_of_pos_right htau_pos]; norm_num) hloss_nn
    have hbid_C : ((blockId (regGaugeCutBool p q e' w0' w1') (N - 1) : ℕ) : ℝ) * C ≤
        (4 + 12 * g / tau p q) * C + (6 * C / tau p q) * Delta_star := by
      have h1 : ((blockId (regGaugeCutBool p q e' w0' w1') (N - 1) : ℕ) : ℝ) ≤
          4 + 12 * g / tau p q + (6 / tau p q) * Delta_star := by
        have heq : (6 / tau p q) * (Delta_star + 2 * g) =
            12 * g / tau p q + (6 / tau p q) * Delta_star := by ring
        linarith
      calc ((blockId (regGaugeCutBool p q e' w0' w1') (N - 1) : ℕ) : ℝ) * C
          ≤ (4 + 12 * g / tau p q + (6 / tau p q) * Delta_star) * C :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hC_pos)
        _ = (4 + 12 * g / tau p q) * C + (6 * C / tau p q) * Delta_star := by ring
    obtain ⟨hdel0, hdel_le⟩ := deltaVal_bounds hq0 hqp hp1
    change deltaVal p q ≤ g / 8 at hdel_le
    have hsig_nn := sigma_mid_nonneg p q
    have hNm1_le_N : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N - 1 ≤ N)
    have hdrift_N : ((N - 1 : ℕ) : ℝ) * (sigma_mid p q + deltaVal p q) ≤
        (sigma_mid p q + g / 8) * (N : ℝ) := by
      calc ((N - 1 : ℕ) : ℝ) * (sigma_mid p q + deltaVal p q)
          ≤ (N : ℝ) * (sigma_mid p q + deltaVal p q) :=
            mul_le_mul_of_nonneg_right hNm1_le_N (by linarith)
        _ ≤ (N : ℝ) * (sigma_mid p q + g / 8) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hN_pos)
        _ = (sigma_mid p q + g / 8) * (N : ℝ) := by ring
    have hcoef_N : (1 / 4 : ℝ) * g * (N : ℝ) + (sigma_mid p q + g / 8) * (N : ℝ) ≤
        ((1 / 2 : ℝ) * g - ((1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q)) * (N : ℝ) := by
      have hl : (1 / 4 : ℝ) * g * (N : ℝ) + (sigma_mid p q + g / 8) * (N : ℝ) =
          ((1 / 4 : ℝ) * g + sigma_mid p q + g / 8) * (N : ℝ) := by ring
      rw [hl]
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hN_pos)
      dsimp [g]; linarith
    have hW_eq : W = -Real.log (N : ℝ) - Real.log (2 * P) := by
      simp only [W]
      rw [Real.log_div one_ne_zero (ne_of_gt h2NP_pos), Real.log_one,
        show 2 * (N : ℝ) * P = (N : ℝ) * (2 * P) by ring,
        Real.log_mul (ne_of_gt hN_pos) (by positivity)]
      ring
    linarith

/-! ### Core Bound B: Two-Absorber Green-Reset System in the Active Symmetric Wedge -/

theorem absorbing_wedge_core_bound {n N : ℕ} {f : TransRule n} {e : ArmRule n}
    {p q : ℝ} {w0 w1 : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hwedge : 0 < (1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q)
    (hN : 2 ≤ N) (hn2 : 2 ≤ n) (hnN : n ≤ N)
    (hirr : IsIrreducible f)
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i)
    (hinv0 : banditStep f (armBias0 p q e) w0 = w0)
    (hinv1 : banditStep f (armBias1 p q e) w1 = w1)
    {i_0 i_1 i_home : Fin n}
    (he0 : e i_0 = false) (he1 : e i_1 = false)
    (hi0_sum : w0 i_0 + w0 i_1 = 1) (hi1_sum : w1 i_0 + w1 i_1 = 1)
    (hhome0 : 1 ≤ w0 i_home) (hhome1 : 1 ≤ w1 i_home) :
    (c0_TAB p q / (N : ℝ)) *
      Real.exp (-(E_HT_rand p q - eta_wedge p q) * (N : ℝ)) ≤
      (1 / 2 : ℝ) * (w0 i_1 + w1 i_0) := by
  set P := (1 / 2 : ℝ) * (w0 i_1 + w1 i_0)
  have hN1 : 1 ≤ N := by omega
  by_cases hP_large : 1 / (2 * (N : ℝ)) ≤ P
  · exact trivial_large_error_TAB hq0 hqp hp1 hN1 hP_large
  · have hP_lt : P < 1 / (2 * (N : ℝ)) := lt_of_not_ge hP_large
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2NP_lt1 : 2 * (N : ℝ) * P < 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))).mp hP_lt
      linarith
    have hP_pos : 0 < P := by dsimp [P]; linarith [hw0 i_1, hw1 i_0]
    have hw0_i1_le : w0 i_1 ≤ 2 * P := by dsimp [P]; linarith [hw1 i_0]
    have hw1_i0_le : w1 i_0 ≤ 2 * P := by dsimp [P]; linarith [hw0 i_1]
    have h2P_lt_invN : 2 * P < 1 / (N : ℝ) := (lt_div_iff₀ hN_pos).mpr (by linarith)
    have hinvN_le_half : 1 / (N : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hN_pos two_pos]; linarith
    have hw1_i1_ge : 1 / (N : ℝ) ≤ w1 i_1 := by linarith
    have hw0_i0_ge : 1 / (N : ℝ) ≤ w0 i_0 := by linarith
    have hw1_i1_le1 : w1 i_1 ≤ 1 := by linarith [hw1 i_0]

    set σ := gaugeSortPerm p q e w0 w1
    set f' := permTrans σ f
    set e' := permArm σ e
    set w0' := permVec σ w0
    set w1' := permVec σ w1
    have hirr' : IsIrreducible f' := isIrreducible_perm σ hirr
    have hw0' : ∀ i, 0 < w0' i := fun i => hw0 (σ i)
    have hw1' : ∀ i, 0 < w1' i := fun i => hw1 (σ i)
    have hinv0' : banditStep f' (armBias0 p q e') w0' = w0' := by
      rw [armBias0_perm, banditStep_perm]; dsimp [w0', permVec]; simp [hinv0]
    have hinv1' : banditStep f' (armBias1 p q e') w1' = w1' := by
      rw [armBias1_perm, banditStep_perm]; dsimp [w1', permVec]; simp [hinv1]
    have hsort' : Monotone (gaugeLamVec p q e' w0' w1') :=
      monotone_gaugeLamVec_perm p q e w0 w1

    set r : Fin n := σ.symm i_1
    set t : Fin n := σ.symm i_0
    set home : Fin n := σ.symm i_home
    have hr_gl : gaugeLamVec p q e' w0' w1' r = w0 i_1 / w1 i_1 := by
      unfold gaugeLamVec; simp [e', w0', w1', permArm, permVec, r, he1]
    have ht_gl : gaugeLamVec p q e' w0' w1' t = w0 i_0 / w1 i_0 := by
      unfold gaugeLamVec; simp [e', w0', w1', permArm, permVec, t, he0]

    set g := 2 * E_HT_rand p q
    set C := -Real.log (minParam p q)
    set W := Real.log (1 / (2 * (N : ℝ) * P))
    set Delta_star := ((N - 1 : ℕ) : ℝ) * g - 2 * W
    have hg_pos : 0 < g := by positivity [E_HT_rand_pos hq0 hqp hp1]
    have hC_pos := neg_log_minParam_pos hq0 hqp hp1
    have htau_pos := tau_pos hq0 hqp hp1
    have h2NP_pos : 0 < 2 * (N : ℝ) * P := by positivity

    have hr_le : Real.log (gaugeLamVec p q e' w0' w1' r) ≤ -W := by
      rw [hr_gl]
      have hrat : w0 i_1 / w1 i_1 ≤ 2 * (N : ℝ) * P := by
        rw [div_le_iff₀ (hw1 i_1)]
        have h1 : (1 / (N : ℝ)) * (2 * (N : ℝ) * P) = 2 * P := by field_simp [ne_of_gt hN_pos]
        have h2 := mul_le_mul_of_nonneg_right hw1_i1_ge (le_of_lt h2NP_pos)
        linarith
      have hl := Real.log_le_log (div_pos (hw0 i_1) (hw1 i_1)) hrat
      have hnW : -W = Real.log (2 * (N : ℝ) * P) := by
        dsimp [W]; rw [one_div, Real.log_inv, neg_neg]
      rwa [hnW]
    have ht_ge : W ≤ Real.log (gaugeLamVec p q e' w0' w1' t) := by
      rw [ht_gl]
      have hrat : 1 / (2 * (N : ℝ) * P) ≤ w0 i_0 / w1 i_0 := by
        rw [le_div_iff₀ (hw1 i_0), div_mul_eq_mul_div, div_le_iff₀ h2NP_pos]
        have h1 := mul_le_mul_of_nonneg_right hw1_i0_le (le_of_lt hN_pos)
        have h2 : 1 ≤ w0 i_0 * (N : ℝ) := (div_le_iff₀ hN_pos).mp hw0_i0_ge
        nlinarith
      exact Real.log_le_log (div_pos one_pos h2NP_pos) hrat

    have hloss_sum_le : ∑ k ∈ Finset.range (n - 1), gaugeCutLoss p q e' w0' w1' k ≤ Delta_star := by
      have h0_lt : 0 < n := by omega
      have hnm1_lt : n - 1 < n := by omega
      have htel := gauge_cut_loss_telescope p q e' hq0 hqp hp1 hw0' hw1'
        (Nat.zero_le (n - 1)) hnm1_lt
      rw [Nat.Ico_zero_eq_range] at htel
      set idx0 : Fin n := ⟨0, h0_lt⟩
      set idxMax : Fin n := ⟨n - 1, hnm1_lt⟩
      have hgl0 := gaugeLamVec_pos hq0 hqp hp1 e' hw0' hw1' idx0
      have hglM := gaugeLamVec_pos hq0 hqp hp1 e' hw0' hw1' idxMax
      have hglr := gaugeLamVec_pos hq0 hqp hp1 e' hw0' hw1' r
      have hglt := gaugeLamVec_pos hq0 hqp hp1 e' hw0' hw1' t
      have hle_r := Real.log_le_log hgl0 (hsort' (Fin.le_def.mpr (Nat.zero_le r.val)))
      have hle_t := Real.log_le_log hglt
        (@hsort' t idxMax (Fin.le_def.mpr (Nat.le_sub_one_of_lt t.isLt)))
      rw [Real.log_div (ne_of_gt hglM) (ne_of_gt hgl0)] at htel
      simp only [Nat.cast_zero, sub_zero] at htel
      have hn_le_N_sub : ((n - 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - 1 ≤ N - 1)
      have hn_mul := mul_le_mul_of_nonneg_right hn_le_N_sub (le_of_lt hg_pos)
      dsimp [Delta_star, g] at *; linarith

    have hpsi_home : 0 ≤ psiMid w0' w1' home := by
      unfold psiMid
      have h0 : 0 ≤ Real.log (w0' home) := Real.log_nonneg (by simpa [w0', permVec, home] using hhome0)
      have h1 : 0 ≤ Real.log (w1' home) := Real.log_nonneg (by simpa [w1', permVec, home] using hhome1)
      linarith
    have hpsi_r_up : psiMid w0' w1' r ≤ (1 / 2 : ℝ) * Real.log (2 * P) := by
      unfold psiMid
      have h0 : Real.log (w0' r) ≤ Real.log (2 * P) :=
        Real.log_le_log (hw0' r) (by simpa [w0', permVec, r] using hw0_i1_le)
      have h1 : Real.log (w1' r) ≤ 0 :=
        Real.log_nonpos (le_of_lt (hw1' r)) (by simpa [w1', permVec, r] using hw1_i1_le1)
      linarith

    have htr := psiMid_global_transport hq0 hqp hp1 hirr' hw0' hw1' hinv0' hinv1' hsort' home r
    change psiMid w0' w1' home - ((n - 1 : ℕ) : ℝ) * (sigma_mid p q + deltaVal p q) -
      ((blockId (regGaugeCutBool p q e' w0' w1') (n - 1) : ℕ) : ℝ) * C ≤ psiMid w0' w1' r at htr
    refine solve_wedge_deficit_to_error_bound hq0 hqp hp1 hwedge hN1 hP_pos ?_
    change W ≤ ((1 / 2 : ℝ) * g - ((1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q)) * (N : ℝ) +
      3 * g + (4 + 12 * g / tau p q) * C + (6 * C / tau p q) * Delta_star
    have hB_le := block_count_bound hq0 hqp hp1 hirr' hw0' hw1' hinv0' hinv1' hsort'
    have hbid_le : ((blockId (regGaugeCutBool p q e' w0' w1') (n - 1) : ℕ) : ℝ) ≤
        2 + (3 / tau p q) * Delta_star := by
      have h1 : ((blockId (regGaugeCutBool p q e' w0' w1') (n - 1) + 1 : ℕ) : ℝ) =
          ((blockId (regGaugeCutBool p q e' w0' w1') (n - 1) : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [h1] at hB_le
      have h2 := mul_le_mul_of_nonneg_left hloss_sum_le (by positivity : 0 ≤ 3 / tau p q)
      linarith
    have h2bid_C : 2 * (((blockId (regGaugeCutBool p q e' w0' w1') (n - 1) : ℕ) : ℝ) * C) ≤
        (4 + 12 * g / tau p q) * C + (6 * C / tau p q) * Delta_star := by
      have h1 := mul_le_mul_of_nonneg_right hbid_le (le_of_lt hC_pos)
      calc 2 * (((blockId (regGaugeCutBool p q e' w0' w1') (n - 1) : ℕ) : ℝ) * C)
          ≤ 2 * ((2 + (3 / tau p q) * Delta_star) * C) := by linarith
        _ = 4 * C + (6 * C / tau p q) * Delta_star := by ring
        _ ≤ (4 + 12 * g / tau p q) * C + (6 * C / tau p q) * Delta_star := by
            have hextra : 0 ≤ (12 * g / tau p q) * C := by positivity
            have hsplit : (4 + 12 * g / tau p q) * C = 4 * C + (12 * g / tau p q) * C := by ring
            linarith
    obtain ⟨hdel0, hdel_le⟩ := deltaVal_bounds hq0 hqp hp1
    change deltaVal p q ≤ g / 8 at hdel_le
    have hsig_nn := sigma_mid_nonneg p q
    have hnm1_le_N : ((n - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ N)
    have h2drift : 2 * (((n - 1 : ℕ) : ℝ) * (sigma_mid p q + deltaVal p q)) ≤
        (2 * sigma_mid p q + (1 / 4 : ℝ) * g) * (N : ℝ) := by
      have h1 : ((n - 1 : ℕ) : ℝ) * (sigma_mid p q + deltaVal p q) ≤
          (N : ℝ) * (sigma_mid p q + g / 8) := by
        calc ((n - 1 : ℕ) : ℝ) * (sigma_mid p q + deltaVal p q)
            ≤ (N : ℝ) * (sigma_mid p q + deltaVal p q) :=
              mul_le_mul_of_nonneg_right hnm1_le_N (by linarith)
          _ ≤ (N : ℝ) * (sigma_mid p q + g / 8) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hN_pos)
      have h1_eq : 2 * ((N : ℝ) * (sigma_mid p q + g / 8)) =
          (2 * sigma_mid p q + (1 / 4 : ℝ) * g) * (N : ℝ) := by ring
      linarith
    have hcoef_N : (2 * sigma_mid p q + (1 / 4 : ℝ) * g) * (N : ℝ) ≤
        ((1 / 2 : ℝ) * g - ((1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q)) * (N : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hN_pos)
      dsimp [g]; linarith
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
    have hW_le_neg : W ≤ -Real.log (2 * P) := by
      simp only [W]
      rw [Real.log_div one_ne_zero (ne_of_gt h2NP_pos), Real.log_one,
        show 2 * (N : ℝ) * P = (N : ℝ) * (2 * P) by ring,
        Real.log_mul (ne_of_gt hN_pos) (by positivity)]
      linarith
    linarith

end CoverHellmanBandit
