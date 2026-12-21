module

public import CoverHellmanBandit.GeneralConverse

@[expose] public section

/-!
# Constructive Deterministic Bandit Achievability (`T3`, `T5`, `T6`)

Formalizes the four explicit deterministic finite-memory bandit architectures and their
closed-form Cesàro regret bounds:
1. **Robbins's (1956) 2-State Win-Stay Lose-Shift (`wslsTrans`, `T3`)**: exact Cesàro
   limit `(1 - p) / (2 - p - q)` and randomization threshold `1 ≤ p + q`.
2. **Universal Irreducible `2N`-State Run-of-Tails Reset (`runTrans`, `T6`)**: deep-entry
   reset chain achieving `R_inf ≤ (p / q) * exp(-(1/2) ln((1-q)/(1-p)) * 2N)` across all
   `0 < q < p < 1`.
3. **Upper-Triangle Irreducible `2N`-State Tsetlin Bandit (`tsetlinTrans`, `T5.1`)**:
   achieving `R_inf ≤ (p / (2q - 1)) * exp(-E_HT_rand(p, q) * 2N)` for all `1/2 < q < p < 1`.
4. **Lower-Triangle `2N`-State Double Tsetlin Absorbing Trap (`trapTrans`, `T5.2`)**:
   two-absorber machine analyzed via exact harmonic martingale invariance, achieving
   `R_inf ≤ (γ(p, q)(1 - p) / (1 - 2p)) * exp(-E_HT_rand(p, q) * 2N)` for all
   `0 < q < p < 1/2` and `N ≥ 2`.
-/

namespace CoverHellmanBandit

set_option maxHeartbeats 600000

/-! ### Helper: Cesàro Regret Limit from Explicit Stationary Distributions -/

lemma cesaroRegret_tendsto_of_irreducible {S : ℕ} (hS : 1 ≤ S)
    {f : TransRule S} (e : ArmRule S) {p q : ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f) (s₀ : Fin S)
    {μ0 μ1 : Fin S → ℝ}
    (hstat0 : IsStationary f (armBias0 p q e) μ0)
    (hstat1 : IsStationary f (armBias1 p q e) μ1) :
    Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop
      (nhds ((1 / 2 : ℝ) *
        ((∑ i : Fin S, if e i = false then μ0 i else 0) +
         (∑ i : Fin S, if e i = true then μ1 i else 0)))) := by
  have hm := minParam_pos hq0 hqp hp1
  have ht0 := cesaroDist_tendsto_of_irreducible_stationary hS hirr hm
    (fun i => (armBias0_bounds hq0 hqp hp1 e i).1)
    (fun i => (armBias0_bounds hq0 hqp hp1 e i).2.1) s₀ hstat0
  have ht1 := cesaroDist_tendsto_of_irreducible_stationary hS hirr hm
    (fun i => (armBias1_bounds hq0 hqp hp1 e i).1)
    (fun i => (armBias1_bounds hq0 hqp hp1 e i).2.1) s₀ hstat1
  have hrew : cesaroRegret f e p q s₀ = fun M =>
      (1 / 2 : ℝ) *
        ((∑ i : Fin S, if e i = false then cesaroDist f (armBias0 p q e) s₀ M i else 0) +
         (∑ i : Fin S, if e i = true then cesaroDist f (armBias1 p q e) s₀ M i else 0)) := by
    ext M; exact cesaroRegret_eq_cesaroDist f e p q s₀ M
  rw [hrew]
  refine ((tendsto_sum_finset _ (fun i _ => ?_)).add
    (tendsto_sum_finset _ (fun i _ => ?_))).const_mul (1 / 2 : ℝ)
  · split_ifs <;> [exact ht0 i; exact tendsto_const_nhds]
  · split_ifs <;> [exact ht1 i; exact tendsto_const_nhds]

/-! ## 1. Robbins's (1956) `S = 2` Win-Stay Lose-Shift Dichotomy (`T3`) -/

def wslsTrans : TransRule 2 :=
  fun i b => if b then i else ⟨1 - i.val, by omega⟩

def wslsArm : ArmRule 2 :=
  fun i => decide (i.val = 1)

lemma wslsTrans_irreducible : IsIrreducible wslsTrans := by
  intro u v
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (Or.inr rfl)
  · exact Relation.ReflTransGen.single (Or.inr rfl)
  · exact Relation.ReflTransGen.refl

noncomputable def wslsStat (θA θB : ℝ) : Fin 2 → ℝ :=
  fun i => if i.val = 0 then (1 - θA) / (2 - θA - θB) else (1 - θB) / (2 - θA - θB)

lemma wslsStat_isStationary {θA θB : ℝ}
    (_hA0 : 0 < θA) (hA1 : θA < 1) (_hB0 : 0 < θB) (hB1 : θB < 1) :
    let θ : Fin 2 → ℝ := fun i => if wslsArm i then θA else θB
    IsStationary wslsTrans θ (wslsStat θA θB) := by
  dsimp only
  have hden : 0 < 2 - θA - θB := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i; unfold wslsStat; split_ifs <;> positivity
  · simp only [Fin.sum_univ_two, wslsStat, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    field_simp [ne_of_gt hden]; ring
  · have hw0 : wslsTrans 0 false = 1 := rfl
    have hw1 : wslsTrans 1 false = 0 := rfl
    have hwt : ∀ i, wslsTrans i true = i := fun _ => rfl
    have ha0 : wslsArm 0 = false := rfl
    have ha1 : wslsArm 1 = true := rfl
    have hs0 : wslsStat θA θB 0 = (1 - θA) / (2 - θA - θB) := rfl
    have hs1 : wslsStat θA θB 1 = (1 - θB) / (2 - θA - θB) := rfl
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    ext j
    unfold banditStep; rw [Fin.sum_univ_two]
    fin_cases j
    · simp only [Fin.zero_eta, hw0, hw1, hwt, ha0, ha1, hs0, hs1, h10,
        Bool.false_eq_true, ↓reduceIte]
      field_simp [ne_of_gt hden]; ring
    · simp only [Fin.mk_one, hw0, hw1, hwt, ha0, ha1, hs0, hs1, h01,
        Bool.false_eq_true, ↓reduceIte]
      field_simp [ne_of_gt hden]; ring

theorem robbins_two_state_dichotomy_proof (p q : ℝ)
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
  have hp0 : 0 < p := lt_trans hq0 hqp
  have hq1 : q < 1 := lt_trans hqp hp1
  have h1p : 0 < 1 - p := by linarith
  have h2pq : 0 < 2 - p - q := by linarith
  refine ⟨?_, ?_, robbins_threshold_iff hq0 hqp hp1⟩
  · intro f e s₀
    obtain ⟨R_inf, htend, hlow, _⟩ :=
      universal_gauge_converse_proof p q hq0 hqp hp1 2 le_rfl f e s₀
    have heq : 1 / (1 + ell_T p q * Real.sqrt (gammaParam p q ^ (2 - 2))) =
        (1 - p) / (2 - p - q) := by
      simp only [Nat.sub_self, pow_zero, Real.sqrt_one, mul_one]
      unfold ell_T
      field_simp [ne_of_gt h1p, ne_of_gt h2pq]; ring
    rw [heq] at hlow
    exact ⟨R_inf, htend, hlow⟩
  · refine ⟨wslsTrans, wslsArm, 0, wslsTrans_irreducible, ?_⟩
    have hstat0 : IsStationary wslsTrans (armBias0 p q wslsArm) (wslsStat p q) :=
      wslsStat_isStationary hp0 hp1 hq0 hq1
    have hstat1 : IsStationary wslsTrans (armBias1 p q wslsArm) (wslsStat q p) :=
      wslsStat_isStationary hq0 hq1 hp0 hp1
    have ht := cesaroRegret_tendsto_of_irreducible (by omega) wslsArm hq0 hqp hp1
      wslsTrans_irreducible 0 hstat0 hstat1
    have hval : (1 / 2 : ℝ) *
        ((∑ i : Fin 2, if wslsArm i = false then wslsStat p q i else 0) +
         (∑ i : Fin 2, if wslsArm i = true then wslsStat q p i else 0)) =
        (1 - p) / (2 - p - q) := by
      simp [Fin.sum_univ_two, wslsArm, wslsStat]
      field_simp [ne_of_gt h2pq, show 2 - q - p ≠ 0 by linarith]; ring
    rwa [hval] at ht

/-! ## 2. Universal Irreducible `2N`-State Run-of-Tails Reset Bandit (`T6`) -/

def halfArm (N : ℕ) : ArmRule (2 * N) :=
  fun i => decide (N ≤ i.val)

def runTrans {N : ℕ} (hN : 1 ≤ N) : TransRule (2 * N) :=
  fun i b =>
    if i.val < N then
      if b then ⟨0, by omega⟩
      else if h : i.val + 1 < N then ⟨i.val + 1, by omega⟩
      else ⟨2 * N - 1, by omega⟩
    else
      if b then ⟨2 * N - 1, by omega⟩
      else if i.val = N then ⟨0, by omega⟩
      else ⟨i.val - 1, by omega⟩

lemma runTrans_irreducible {N : ℕ} (hN : 1 ≤ N) : IsIrreducible (runTrans hN) := by
  set z0 : Fin (2 * N) := ⟨0, by omega⟩
  set zM : Fin (2 * N) := ⟨2 * N - 1, by omega⟩
  have h0_to_B : ∀ k : ℕ, (hk : k < N) → Reach (runTrans hN) z0 ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm
      have hprev := ih (Nat.lt_of_succ_lt hm)
      refine Relation.ReflTransGen.tail hprev (Or.inr ?_)
      unfold runTrans
      have hm_lt : m < N := Nat.lt_of_succ_lt hm
      simp [hm_lt, hm]
  have h0_to_zM : Reach (runTrans hN) z0 zM := by
    have hNm1 : Reach (runTrans hN) z0 ⟨N - 1, by omega⟩ := h0_to_B (N - 1) (by omega)
    refine Relation.ReflTransGen.tail hNm1 (Or.inr ?_)
    unfold runTrans
    have hlt : N - 1 < N := by omega
    have hnot : ¬ (N - 1 + 1 < N) := by omega
    simp [hlt, hnot, zM]
  have hzM_to_A : ∀ k : ℕ, (hk : k < N) →
      Reach (runTrans hN) zM ⟨2 * N - 1 - k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm
      have hprev := ih (Nat.lt_of_succ_lt hm)
      refine Relation.ReflTransGen.tail hprev (Or.inr ?_)
      unfold runTrans
      have hge : ¬ (2 * N - 1 - m < N) := by omega
      have hne : 2 * N - 1 - m ≠ N := by omega
      simp only [hge, ↓reduceIte, Bool.false_eq_true, hne]
      ext; dsimp; omega
  have hzM_to_0 : Reach (runTrans hN) zM z0 := by
    have hN_reach := hzM_to_A (N - 1) (by omega)
    have hidx : (⟨2 * N - 1 - (N - 1), by omega⟩ : Fin (2 * N)) = ⟨N, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx] at hN_reach
    refine Relation.ReflTransGen.tail hN_reach (Or.inr ?_)
    unfold runTrans; simp [z0]
  have hall_to_0 : ∀ u : Fin (2 * N), Reach (runTrans hN) u z0 := by
    intro u
    by_cases hu : u.val < N
    · refine Relation.ReflTransGen.single (Or.inl ?_)
      unfold runTrans; simp [hu, z0]
    · have hu_zM : Reach (runTrans hN) u zM := by
        refine Relation.ReflTransGen.single (Or.inl ?_)
        unfold runTrans; simp [hu, zM]
      exact hu_zM.trans hzM_to_0
  have h0_to_all : ∀ v : Fin (2 * N), Reach (runTrans hN) z0 v := by
    intro v
    by_cases hv : v.val < N
    · exact h0_to_B v.val hv
    · have hk_lt : 2 * N - 1 - v.val < N := by omega
      have hr := h0_to_zM.trans (hzM_to_A (2 * N - 1 - v.val) hk_lt)
      have hveq : (⟨2 * N - 1 - (2 * N - 1 - v.val), by omega⟩ : Fin (2 * N)) = v := by
        ext; dsimp; omega
      rwa [hveq] at hr
  intro u v
  exact (hall_to_0 u).trans (h0_to_all v)

noncomputable def runWeight (N : ℕ) (θA θB : ℝ) (i : Fin (2 * N)) : ℝ :=
  if i.val < N then
    (1 - θA) ^ N * (1 - θB) ^ i.val
  else
    (1 - θB) ^ N * (1 - θA) ^ (2 * N - 1 - i.val)

lemma sum_fin_split_2N {N : ℕ} (g : Fin (2 * N) → ℝ) :
    (∑ i : Fin (2 * N), g i) =
      (∑ k ∈ Finset.range N, if hk : k < 2 * N then g ⟨k, hk⟩ else 0) +
      (∑ k ∈ Finset.range N, if hk : N + k < 2 * N then g ⟨N + k, hk⟩ else 0) := by
  have hbij1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * N) => i.val < N), g i) =
      ∑ k ∈ Finset.range N, if hk : k < 2 * N then g ⟨k, hk⟩ else 0 := by
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkN⟩, rfl⟩
    · intro i hi
      have hi2N : i.val < 2 * N := i.isLt
      simp [hi2N]
  have hbij2 : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * N) => ¬ i.val < N), g i) =
      ∑ k ∈ Finset.range N, if hk : N + k < 2 * N then g ⟨N + k, hk⟩ else 0 := by
    refine Finset.sum_bij (fun i _ => i.val - N) ?_ ?_ ?_ ?_
    · intro i hi
      have hge : ¬ i.val < N := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 : ¬ i₁.val < N := (Finset.mem_filter.mp hi₁).2
      have h2 : ¬ i₂.val < N := (Finset.mem_filter.mp hi₂).2
      exact Fin.ext (by omega)
    · intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      exact ⟨⟨N + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
    · intro i hi
      have hge : ¬ i.val < N := (Finset.mem_filter.mp hi).2
      have hNk : N + (i.val - N) < 2 * N := by omega
      simp only [hNk, ↓reduceDIte]
      congr 1; ext; simp; omega
  rw [← hbij1, ← hbij2, Finset.sum_filter_add_sum_filter_not]

lemma runWeight_sums {N : ℕ} (hN : 1 ≤ N) {θA θB : ℝ}
    (hA0 : 0 < θA) (hA1 : θA < 1) (hB0 : 0 < θB) (hB1 : θB < 1) :
    (∑ i : Fin (2 * N), if halfArm N i = false then runWeight N θA θB i else 0) =
      (1 - θA) ^ N * (1 - (1 - θB) ^ N) / θB ∧
    (∑ i : Fin (2 * N), if halfArm N i = true then runWeight N θA θB i else 0) =
      (1 - θB) ^ N * (1 - (1 - θA) ^ N) / θA := by
  have hneB : 1 - θB ≠ 1 := by linarith
  have hneA : 1 - θA ≠ 1 := by linarith
  constructor
  · rw [sum_fin_split_2N]
    have hs2 : (∑ k ∈ Finset.range N, if hk : N + k < 2 * N then
        (if halfArm N ⟨N + k, hk⟩ = false then runWeight N θA θB ⟨N + k, hk⟩ else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hkN := Finset.mem_range.mp hk
      have hlt : N + k < 2 * N := by omega
      simp [hlt, halfArm]
    rw [hs2, add_zero]
    have hs1 : (∑ k ∈ Finset.range N, if hk : k < 2 * N then
        (if halfArm N ⟨k, hk⟩ = false then runWeight N θA θB ⟨k, hk⟩ else 0) else 0) =
        (1 - θA) ^ N * ∑ k ∈ Finset.range N, (1 - θB) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkN := Finset.mem_range.mp hk
      have hlt : k < 2 * N := by omega
      have hnot : ¬ N ≤ k := by omega
      simp [hlt, halfArm, hnot, runWeight, hkN]
    rw [hs1, geom_sum_eq hneB]
    field_simp [ne_of_gt hB0]; ring
  · rw [sum_fin_split_2N]
    have hs1 : (∑ k ∈ Finset.range N, if hk : k < 2 * N then
        (if halfArm N ⟨k, hk⟩ = true then runWeight N θA θB ⟨k, hk⟩ else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hkN := Finset.mem_range.mp hk
      have hlt : k < 2 * N := by omega
      have hnot : ¬ N ≤ k := by omega
      simp [hlt, halfArm, hnot]
    rw [hs1, zero_add]
    have hs2 : (∑ k ∈ Finset.range N, if hk : N + k < 2 * N then
        (if halfArm N ⟨N + k, hk⟩ = true then runWeight N θA θB ⟨N + k, hk⟩ else 0) else 0) =
        (1 - θB) ^ N * ∑ k ∈ Finset.range N, (1 - θA) ^ (N - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkN := Finset.mem_range.mp hk
      have hlt : N + k < 2 * N := by omega
      have hnot : ¬ (N + k < N) := by omega
      have hexp : 2 * N - 1 - (N + k) = N - 1 - k := by omega
      simp [hlt, halfArm, runWeight, hnot, hexp]
    have hrev : ∑ k ∈ Finset.range N, (1 - θA) ^ (N - 1 - k) =
        ∑ k ∈ Finset.range N, (1 - θA) ^ k := by
      rw [← Finset.sum_range_reflect (fun m => (1 - θA) ^ m) N]
    rw [hs2, hrev, geom_sum_eq hneA]
    field_simp [ne_of_gt hA0]; ring

lemma runWeight_invariant {N : ℕ} (hN : 1 ≤ N) {θA θB : ℝ}
    (hA0 : 0 < θA) (hA1 : θA < 1) (hB0 : 0 < θB) (hB1 : θB < 1) :
    let θ : Fin (2 * N) → ℝ := fun i => if halfArm N i then θA else θB
    banditStep (runTrans hN) θ (runWeight N θA θB) = runWeight N θA θB := by
  dsimp only
  set θ : Fin (2 * N) → ℝ := fun i => if halfArm N i then θA else θB
  obtain ⟨hsumB, hsumA⟩ := runWeight_sums hN hA0 hA1 hB0 hB1
  ext j
  unfold banditStep
  by_cases hjB : j.val < N
  · by_cases hj0 : j.val = 0
    · -- Target j = 0: receives `true` from all i < N and `false` from i = N
      have hterm : ∀ i : Fin (2 * N),
          runWeight N θA θB i *
            ((if runTrans hN i true = j then θ i else 0) +
             (if runTrans hN i false = j then 1 - θ i else 0)) =
          (if halfArm N i = false then runWeight N θA θB i else 0) * θB +
          (if i = ⟨N, by omega⟩ then (1 - θB) ^ N * (1 - θA) ^ N else 0) := by
        intro i
        by_cases hi : i.val < N
        · have ht_eq : runTrans hN i true = j := by
            ext; unfold runTrans; simp [hi, hj0]
          have hf_ne : runTrans hN i false ≠ j := by
            intro h; have hv := congrArg Fin.val h
            unfold runTrans at hv
            by_cases hi1 : i.val + 1 < N <;> simp [hi, hi1] at hv <;> omega
          have hhalf : halfArm N i = false := by simp [halfArm]; omega
          have hineN : i ≠ ⟨N, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [ht_eq, hf_ne, hhalf, hineN, θ]
        · have ht_ne : runTrans hN i true ≠ j := by
            intro h; have hv := congrArg Fin.val h
            unfold runTrans at hv; simp [hi] at hv; omega
          have hhalf : halfArm N i = true := by simp [halfArm]; omega
          by_cases hiN : i.val = N
          · have hi_eq : i = ⟨N, by omega⟩ := Fin.ext hiN
            have hf_eq : runTrans hN i false = j := by
              ext; unfold runTrans; simp only [hi, ↓reduceIte]; simp [hiN, hj0]
            have hwN : runWeight N θA θB i * (1 - θA) = (1 - θB) ^ N * (1 - θA) ^ N := by
              unfold runWeight; simp only [hi, ↓reduceIte]; rw [hiN]
              have hexp : 2 * N - 1 - N = N - 1 := by omega
              rw [hexp, mul_assoc, ← pow_succ, show N - 1 + 1 = N by omega]
            have h_ite : (if i = ⟨N, by omega⟩ then (1 - θB) ^ N * (1 - θA) ^ N else 0) =
                (1 - θB) ^ N * (1 - θA) ^ N := by simp [hi_eq]
            rw [h_ite]
            simp only [ht_ne, hf_eq, ↓reduceIte, zero_add]
            dsimp [θ]; rw [hhalf]; simp [hwN]
          · have hineN : i ≠ ⟨N, by omega⟩ := fun h => hiN (congrArg Fin.val h)
            have hf_ne : runTrans hN i false ≠ j := by
              intro h; have hv := congrArg Fin.val h
              unfold runTrans at hv; simp [hi, hiN] at hv; omega
            simp [ht_ne, hf_ne, hhalf, hineN]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsumB]
      have hsingle : (∑ i : Fin (2 * N),
          if i = ⟨N, by omega⟩ then (1 - θB) ^ N * (1 - θA) ^ N else 0) =
          (1 - θB) ^ N * (1 - θA) ^ N := by
        rw [Finset.sum_eq_single ⟨N, by omega⟩] <;> simp
      rw [hsingle, div_mul_cancel₀ _ (ne_of_gt hB0)]
      unfold runWeight; simp only [hjB, ↓reduceIte]; rw [hj0, pow_zero, mul_one]
      ring
    · -- Target 0 < j < N: receives `false` only from j - 1
      set prev : Fin (2 * N) := ⟨j.val - 1, by omega⟩
      have hterm : ∀ i : Fin (2 * N),
          runWeight N θA θB i *
            ((if runTrans hN i true = j then θ i else 0) +
             (if runTrans hN i false = j then 1 - θ i else 0)) =
          if i = prev then runWeight N θA θB j else 0 := by
        intro i
        have ht_ne : runTrans hN i true ≠ j := by
          intro h; have hv := congrArg Fin.val h
          unfold runTrans at hv; by_cases hi : i.val < N <;> simp [hi] at hv <;> omega
        by_cases hip : i = prev
        · subst hip
          have hp_lt : prev.val < N := by dsimp [prev]; omega
          have hp1_lt : prev.val + 1 < N := by dsimp [prev]; omega
          have hf_eq : runTrans hN prev false = j := by
            ext; unfold runTrans; simp [hp_lt, hp1_lt]; dsimp [prev]; omega
          have hhalf : halfArm N prev = false := by simp [halfArm]; dsimp [prev]; omega
          simp only [ht_ne, hf_eq, ↓reduceIte, zero_add, θ, hhalf, Bool.false_eq_true]
          unfold runWeight
          simp only [hp_lt, hjB, ↓reduceIte]
          have hpow : (1 - θB) ^ prev.val * (1 - θB) = (1 - θB) ^ j.val := by
            rw [← pow_succ]; congr 1; dsimp [prev]; omega
          calc (1 - θA) ^ N * (1 - θB) ^ prev.val * (1 - θB)
              = (1 - θA) ^ N * ((1 - θB) ^ prev.val * (1 - θB)) := by ring
            _ = (1 - θA) ^ N * (1 - θB) ^ j.val := by rw [hpow]
        · have hf_ne : runTrans hN i false ≠ j := by
            intro h; apply hip; ext
            have hv := congrArg Fin.val h
            unfold runTrans at hv
            by_cases hi : i.val < N
            · by_cases hi1 : i.val + 1 < N <;> simp [hi, hi1] at hv <;> dsimp [prev] <;> omega
            · by_cases hiN : i.val = N <;> simp [hi, hiN] at hv <;> omega
          simp [ht_ne, hf_ne, hip]
      simp_rw [hterm]
      rw [Finset.sum_eq_single prev] <;> simp
  · -- Target N ≤ j.val < 2 * N
    by_cases hjM : j.val = 2 * N - 1
    · -- Target j = 2N - 1: receives `true` from all i ≥ N and `false` from i = N - 1
      have hterm : ∀ i : Fin (2 * N),
          runWeight N θA θB i *
            ((if runTrans hN i true = j then θ i else 0) +
             (if runTrans hN i false = j then 1 - θ i else 0)) =
          (if halfArm N i = true then runWeight N θA θB i else 0) * θA +
          (if i = ⟨N - 1, by omega⟩ then (1 - θA) ^ N * (1 - θB) ^ N else 0) := by
        intro i
        by_cases hi : i.val < N
        · have ht_ne : runTrans hN i true ≠ j := by
            intro h; have hv := congrArg Fin.val h
            unfold runTrans at hv; simp [hi] at hv; omega
          have hhalf : halfArm N i = false := by simp [halfArm]; omega
          by_cases hiNm1 : i.val = N - 1
          · have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext hiNm1
            have hf_eq : runTrans hN i false = j := by
              ext; unfold runTrans
              have hnot1 : ¬ (i.val + 1 < N) := by omega
              simp [hi, hnot1, hjM]
            have hwNm1 : runWeight N θA θB i * (1 - θB) = (1 - θA) ^ N * (1 - θB) ^ N := by
              unfold runWeight; simp only [hi, ↓reduceIte]
              rw [hiNm1, mul_assoc, ← pow_succ, show N - 1 + 1 = N by omega]
            have h_ite : (if i = ⟨N - 1, by omega⟩ then (1 - θA) ^ N * (1 - θB) ^ N else 0) =
                (1 - θA) ^ N * (1 - θB) ^ N := by simp [hi_eq]
            rw [h_ite]
            simp only [ht_ne, hf_eq, ↓reduceIte, zero_add]
            dsimp [θ]; rw [hhalf]; simp [hwNm1]
          · have hine : i ≠ ⟨N - 1, by omega⟩ := fun h => hiNm1 (congrArg Fin.val h)
            have hf_ne : runTrans hN i false ≠ j := by
              intro h; have hv := congrArg Fin.val h
              unfold runTrans at hv
              have hi1 : i.val + 1 < N := by omega
              simp [hi, hi1] at hv; omega
            simp [ht_ne, hf_ne, hhalf, hine]
        · have ht_eq : runTrans hN i true = j := by
            ext; unfold runTrans; simp [hi, hjM]
          have hf_ne : runTrans hN i false ≠ j := by
            intro h; have hv := congrArg Fin.val h
            unfold runTrans at hv
            by_cases hiN : i.val = N <;> simp [hi, hiN] at hv <;> omega
          have hhalf : halfArm N i = true := by simp [halfArm]; omega
          have hine : i ≠ ⟨N - 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [ht_eq, hf_ne, hhalf, hine, θ]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsumA]
      have hsingle : (∑ i : Fin (2 * N),
          if i = ⟨N - 1, by omega⟩ then (1 - θA) ^ N * (1 - θB) ^ N else 0) =
          (1 - θA) ^ N * (1 - θB) ^ N := by
        rw [Finset.sum_eq_single ⟨N - 1, by omega⟩] <;> simp
      rw [hsingle, div_mul_cancel₀ _ (ne_of_gt hA0)]
      unfold runWeight
      have hexp0 : 2 * N - 1 - j.val = 0 := by omega
      simp only [hjB, ↓reduceIte, hexp0, pow_zero, mul_one]
      ring
    · -- Target N ≤ j < 2N - 1: receives `false` only from j + 1
      set nxt : Fin (2 * N) := ⟨j.val + 1, by omega⟩
      have hterm : ∀ i : Fin (2 * N),
          runWeight N θA θB i *
            ((if runTrans hN i true = j then θ i else 0) +
             (if runTrans hN i false = j then 1 - θ i else 0)) =
          if i = nxt then runWeight N θA θB j else 0 := by
        intro i
        have ht_ne : runTrans hN i true ≠ j := by
          intro h; have hv := congrArg Fin.val h
          unfold runTrans at hv; by_cases hi : i.val < N <;> simp [hi] at hv <;> omega
        by_cases hin : i = nxt
        · subst hin
          have hn_ge : ¬ nxt.val < N := by dsimp [nxt]; omega
          have hn_neN : nxt.val ≠ N := by dsimp [nxt]; omega
          have hf_eq : runTrans hN nxt false = j := by
            ext; unfold runTrans; simp [hn_ge, hn_neN, nxt]
          have hhalf : halfArm N nxt = true := by simp [halfArm, nxt]; omega
          simp only [ht_ne, hf_eq, ↓reduceIte, zero_add, θ, hhalf]
          unfold runWeight
          simp only [hn_ge, hjB, ↓reduceIte]
          have hpow : (1 - θA) ^ (2 * N - 1 - nxt.val) * (1 - θA) =
              (1 - θA) ^ (2 * N - 1 - j.val) := by
            rw [← pow_succ]; congr 1; dsimp [nxt]; omega
          calc (1 - θB) ^ N * (1 - θA) ^ (2 * N - 1 - nxt.val) * (1 - θA)
              = (1 - θB) ^ N * ((1 - θA) ^ (2 * N - 1 - nxt.val) * (1 - θA)) := by ring
            _ = (1 - θB) ^ N * (1 - θA) ^ (2 * N - 1 - j.val) := by rw [hpow]
        · have hf_ne : runTrans hN i false ≠ j := by
            intro h; apply hin; ext
            dsimp [nxt]
            have hv := congrArg Fin.val h
            unfold runTrans at hv
            by_cases hi : i.val < N
            · by_cases hi1 : i.val + 1 < N <;> simp [hi, hi1] at hv <;> omega
            · by_cases hiN : i.val = N <;> simp [hi, hiN] at hv <;> omega
          simp [ht_ne, hf_ne, hin]
      simp_rw [hterm]
      rw [Finset.sum_eq_single nxt] <;> simp

theorem universal_irreducible_achievability_proof (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ (f : TransRule (2 * N)) (e : ArmRule (2 * N)) (s₀ : Fin (2 * N)) (R_inf : ℝ),
      IsIrreducible f ∧
      Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop (nhds R_inf) ∧
      R_inf ≤ (p / q) *
        Real.exp (-(1 / 2 : ℝ) * Real.log (ell_T p q) * ((2 * N : ℕ) : ℝ)) := by
  have hp0 : 0 < p := lt_trans hq0 hqp
  have hq1 : q < 1 := lt_trans hqp hp1
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  set s₀ : Fin (2 * N) := ⟨0, by omega⟩
  have h2N : 1 ≤ 2 * N := by omega
  set Z0 := ∑ i : Fin (2 * N), runWeight N p q i
  set Z1 := ∑ i : Fin (2 * N), runWeight N q p i
  have hw0_pos : ∀ i, 0 < runWeight N p q i := by
    intro i; unfold runWeight; split_ifs <;> positivity
  have hw1_pos : ∀ i, 0 < runWeight N q p i := by
    intro i; unfold runWeight; split_ifs <;> positivity
  have hZ0_pos : 0 < Z0 :=
    lt_of_lt_of_le (hw0_pos s₀)
      (Finset.single_le_sum (fun i _ => le_of_lt (hw0_pos i)) (Finset.mem_univ s₀))
  have hZ1_pos : 0 < Z1 :=
    lt_of_lt_of_le (hw1_pos s₀)
      (Finset.single_le_sum (fun i _ => le_of_lt (hw1_pos i)) (Finset.mem_univ s₀))
  set μ0 : Fin (2 * N) → ℝ := fun i => runWeight N p q i / Z0
  set μ1 : Fin (2 * N) → ℝ := fun i => runWeight N q p i / Z1
  have hinv0 := runWeight_invariant hN hp0 hp1 hq0 hq1
  have hinv1 := runWeight_invariant hN hq0 hq1 hp0 hp1
  have hstat0 : IsStationary (runTrans hN) (armBias0 p q (halfArm N)) μ0 := by
    refine ⟨fun i => div_nonneg (le_of_lt (hw0_pos i)) (le_of_lt hZ0_pos), ?_, ?_⟩
    · dsimp [μ0]; rw [← Finset.sum_div, div_self (ne_of_gt hZ0_pos)]
    · ext j; have hj := congr_fun hinv0 j
      dsimp [μ0]; unfold banditStep at hj ⊢
      have : (∑ i : Fin (2 * N), (runWeight N p q i / Z0) *
          ((if runTrans hN i true = j then armBias0 p q (halfArm N) i else 0) +
           (if runTrans hN i false = j then 1 - armBias0 p q (halfArm N) i else 0))) =
          (∑ i : Fin (2 * N), runWeight N p q i *
            ((if runTrans hN i true = j then armBias0 p q (halfArm N) i else 0) +
             (if runTrans hN i false = j then 1 - armBias0 p q (halfArm N) i else 0))) / Z0 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]; congr 1
  have hstat1 : IsStationary (runTrans hN) (armBias1 p q (halfArm N)) μ1 := by
    refine ⟨fun i => div_nonneg (le_of_lt (hw1_pos i)) (le_of_lt hZ1_pos), ?_, ?_⟩
    · dsimp [μ1]; rw [← Finset.sum_div, div_self (ne_of_gt hZ1_pos)]
    · ext j; have hj := congr_fun hinv1 j
      dsimp [μ1]; unfold banditStep at hj ⊢
      have : (∑ i : Fin (2 * N), (runWeight N q p i / Z1) *
          ((if runTrans hN i true = j then armBias1 p q (halfArm N) i else 0) +
           (if runTrans hN i false = j then 1 - armBias1 p q (halfArm N) i else 0))) =
          (∑ i : Fin (2 * N), runWeight N q p i *
            ((if runTrans hN i true = j then armBias1 p q (halfArm N) i else 0) +
             (if runTrans hN i false = j then 1 - armBias1 p q (halfArm N) i else 0))) / Z1 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]; congr 1

  set R_inf := (1 / 2 : ℝ) *
    ((∑ i : Fin (2 * N), if halfArm N i = false then μ0 i else 0) +
     (∑ i : Fin (2 * N), if halfArm N i = true then μ1 i else 0))
  refine ⟨runTrans hN, halfArm N, s₀, R_inf, runTrans_irreducible hN,
    cesaroRegret_tendsto_of_irreducible h2N (halfArm N) hq0 hqp hp1
      (runTrans_irreducible hN) s₀ hstat0 hstat1, ?_⟩

  obtain ⟨hs0B, hs0A⟩ := runWeight_sums hN hp0 hp1 hq0 hq1
  obtain ⟨hs1B, hs1A⟩ := runWeight_sums hN hq0 hq1 hp0 hp1
  have hZ0_split : Z0 = (∑ i, if halfArm N i = false then runWeight N p q i else 0) +
      (∑ i, if halfArm N i = true then runWeight N p q i else 0) := by
    dsimp [Z0]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_); cases halfArm N i <;> simp
  have hZ1_split : Z1 = (∑ i, if halfArm N i = false then runWeight N q p i else 0) +
      (∑ i, if halfArm N i = true then runWeight N q p i else 0) := by
    dsimp [Z1]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_); cases halfArm N i <;> simp

  set UB := (1 - p) ^ N * (1 - (1 - q) ^ N) / q
  set UA := (1 - q) ^ N * (1 - (1 - p) ^ N) / p
  have h1pN_lt : (1 - p) ^ N < (1 - q) ^ N :=
    pow_lt_pow_left₀ (by linarith) (le_of_lt h1p) (by omega)
  have h1qN_lt1 : (1 - q) ^ N < 1 := pow_lt_one₀ (le_of_lt h1q) (by linarith) (by omega)
  have hsub_p_pos : 0 < 1 - (1 - p) ^ N := by linarith
  have hsub_q_pos : 0 < 1 - (1 - q) ^ N := by linarith
  have hUA_pos : 0 < UA := by dsimp [UA]; positivity
  have hUB_pos : 0 < UB := by dsimp [UB]; positivity

  have hrat_bound : UB / (UB + UA) ≤ (p / q) * ((1 - p) / (1 - q)) ^ N := by
    have h1 : UB / (UB + UA) ≤ UB / UA :=
      div_le_div_of_nonneg_left (le_of_lt hUB_pos) hUA_pos (by linarith)
    refine le_trans h1 ?_
    have hrew : UB / UA = (p / q) * ((1 - p) / (1 - q)) ^ N *
        ((1 - (1 - q) ^ N) / (1 - (1 - p) ^ N)) := by
      dsimp [UB, UA]; rw [div_pow]
      field_simp [ne_of_gt hp0, ne_of_gt hq0, ne_of_gt (pow_pos h1q N),
        ne_of_gt hsub_p_pos]
    rw [hrew]
    have hfrac_le1 : (1 - (1 - q) ^ N) / (1 - (1 - p) ^ N) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    calc (p / q) * ((1 - p) / (1 - q)) ^ N * ((1 - (1 - q) ^ N) / (1 - (1 - p) ^ N))
        ≤ (p / q) * ((1 - p) / (1 - q)) ^ N * 1 :=
          mul_le_mul_of_nonneg_left hfrac_le1 (by positivity)
      _ = (p / q) * ((1 - p) / (1 - q)) ^ N := mul_one _

  have herr0 : (∑ i : Fin (2 * N), if halfArm N i = false then μ0 i else 0) = UB / (UB + UA) := by
    dsimp [μ0]
    have : (∑ i : Fin (2 * N), if halfArm N i = false then runWeight N p q i / Z0 else 0) =
        (∑ i : Fin (2 * N), if halfArm N i = false then runWeight N p q i else 0) / Z0 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => ?_); split_ifs <;> simp
    rw [this, hZ0_split, hs0B, hs0A]
  have herr1 : (∑ i : Fin (2 * N), if halfArm N i = true then μ1 i else 0) = UB / (UB + UA) := by
    dsimp [μ1]
    have : (∑ i : Fin (2 * N), if halfArm N i = true then runWeight N q p i / Z1 else 0) =
        (∑ i : Fin (2 * N), if halfArm N i = true then runWeight N q p i else 0) / Z1 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => ?_); split_ifs <;> simp
    rw [this, hZ1_split, hs1B, hs1A, add_comm]

  have hexp_eq : ((1 - p) / (1 - q)) ^ N =
      Real.exp (-(1 / 2 : ℝ) * Real.log (ell_T p q) * ((2 * N : ℕ) : ℝ)) := by
    have hT_pos := ell_T_pos hqp hp1
    have harg : -(1 / 2 : ℝ) * Real.log (ell_T p q) * ((2 * N : ℕ) : ℝ) =
        (N : ℕ) * (-Real.log (ell_T p q)) := by push_cast; ring
    rw [harg, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log hT_pos]
    unfold ell_T
    rw [inv_div]
  dsimp [R_inf]
  rw [herr0, herr1, ← hexp_eq]
  linarith

/-! ## 3. Upper-Triangle Irreducible `2N`-State Tsetlin Bandit (`T5.1`, `1/2 < q < p < 1`) -/

def tsetlinTrans {N : ℕ} (hN : 1 ≤ N) : TransRule (2 * N) :=
  fun i b =>
    if hi : i.val < N then
      if b then (if i.val = 0 then ⟨0, by omega⟩ else ⟨i.val - 1, by omega⟩)
      else ⟨i.val + 1, by omega⟩
    else
      if b then (if h : i.val + 1 < 2 * N then ⟨i.val + 1, h⟩ else ⟨2 * N - 1, by omega⟩)
      else ⟨i.val - 1, by omega⟩

lemma tsetlinTrans_irreducible {N : ℕ} (hN : 1 ≤ N) : IsIrreducible (tsetlinTrans hN) := by
  have hstep_right : ∀ k : ℕ, (hk : k + 1 < 2 * N) →
      Reach (tsetlinTrans hN) ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
    intro k hk
    by_cases hkN : k < N
    · refine Relation.ReflTransGen.single (Or.inr ?_)
      unfold tsetlinTrans; simp [hkN]
    · refine Relation.ReflTransGen.single (Or.inl ?_)
      unfold tsetlinTrans; simp [hkN, hk]
  have hstep_left : ∀ k : ℕ, (hk : k + 1 < 2 * N) →
      Reach (tsetlinTrans hN) ⟨k + 1, hk⟩ ⟨k, by omega⟩ := by
    intro k hk
    by_cases hk1N : k + 1 < N
    · refine Relation.ReflTransGen.single (Or.inl ?_)
      unfold tsetlinTrans; simp [hk1N]
    · refine Relation.ReflTransGen.single (Or.inr ?_)
      unfold tsetlinTrans; simp [hk1N]
  have h_le : ∀ a b : ℕ, (hb : b < 2 * N) → (hab : a ≤ b) →
      Reach (tsetlinTrans hN) ⟨a, by omega⟩ ⟨b, hb⟩ ∧
      Reach (tsetlinTrans hN) ⟨b, hb⟩ ⟨a, by omega⟩ := by
    intro a b
    induction b with
    | zero =>
      intro hb hab
      have ha0 : a = 0 := by omega
      subst ha0; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | succ m ih =>
      intro hm hab
      by_cases ham : a ≤ m
      · obtain ⟨hr1, hr2⟩ := ih (Nat.lt_of_succ_lt hm) ham
        exact ⟨hr1.trans (hstep_right m hm), (hstep_left m hm).trans hr2⟩
      · have heq : a = m + 1 := by omega
        subst heq; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  intro u v
  rcases le_total u.val v.val with huv | hvu
  · exact (h_le u.val v.val v.isLt huv).1
  · exact (h_le v.val u.val u.isLt hvu).2

noncomputable def tsetlinWeight (N : ℕ) (θA θB : ℝ) (i : Fin (2 * N)) : ℝ :=
  if i.val < N then
    (1 - θA) ^ N * θB ^ (N - 1 - i.val) * (1 - θB) ^ i.val
  else
    (1 - θB) ^ N * θA ^ (i.val - N) * (1 - θA) ^ (2 * N - 1 - i.val)

lemma tsetlinTrans_val {N : ℕ} (hN : 1 ≤ N) (i : Fin (2 * N)) (b : Bool) :
    (tsetlinTrans hN i b).val =
      if i.val < N then
        if b then i.val - 1 else i.val + 1
      else
        if b then min (i.val + 1) (2 * N - 1) else i.val - 1 := by
  unfold tsetlinTrans
  cases b <;> split_ifs <;> simp <;> omega

lemma tsetlinWeight_invariant {N : ℕ} (hN : 1 ≤ N) (θA θB : ℝ) :
    let θ : Fin (2 * N) → ℝ := fun i => if halfArm N i then θA else θB
    banditStep (tsetlinTrans hN) θ (tsetlinWeight N θA θB) = tsetlinWeight N θA θB := by
  dsimp only
  set θ : Fin (2 * N) → ℝ := fun i => if halfArm N i then θA else θB
  let K : Fin (2 * N) → Fin (2 * N) → ℝ := fun i j =>
    (if tsetlinTrans hN i true = j then θ i else 0) +
    (if tsetlinTrans hN i false = j then 1 - θ i else 0)
  have hK_sum1 : ∀ i : Fin (2 * N), ∑ j : Fin (2 * N), K i j = 1 := by
    intro i; dsimp [K]
    rw [Finset.sum_add_distrib]
    have ht : (∑ j : Fin (2 * N), if tsetlinTrans hN i true = j then θ i else 0) = θ i := by
      rw [Finset.sum_eq_single (tsetlinTrans hN i true)] <;> simp
    have hf : (∑ j : Fin (2 * N), if tsetlinTrans hN i false = j then 1 - θ i else 0) = 1 - θ i := by
      rw [Finset.sum_eq_single (tsetlinTrans hN i false)] <;> simp
    rw [ht, hf]; ring
  have hdb : ∀ i j : Fin (2 * N),
      tsetlinWeight N θA θB i * K i j = tsetlinWeight N θA θB j * K j i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · by_cases h_up : j.val = i.val + 1
      · by_cases hi_lt_Nm1 : i.val + 1 < N
        · have hiN : i.val < N := by omega
          have hjN : j.val < N := by omega
          have hj0 : j.val ≠ 0 := by omega
          have hit_ne : tsetlinTrans hN i true ≠ j := fun h => by
            have hv := congrArg Fin.val h; rw [tsetlinTrans_val] at hv; simp [hiN] at hv; omega
          have hif_eq : tsetlinTrans hN i false = j :=
            Fin.ext (by rw [tsetlinTrans_val]; simp [hiN]; omega)
          have hjt_eq : tsetlinTrans hN j true = i :=
            Fin.ext (by rw [tsetlinTrans_val]; simp [hjN]; omega)
          have hjf_ne : tsetlinTrans hN j false ≠ i := fun h => by
            have hv := congrArg Fin.val h; rw [tsetlinTrans_val] at hv; simp [hjN] at hv; omega
          have hhi : halfArm N i = false := by simp [halfArm]; omega
          have hhj : halfArm N j = false := by simp [halfArm]; omega
          dsimp [K]
          simp only [hit_ne, hif_eq, hjt_eq, hjf_ne, ↓reduceIte, zero_add, add_zero,
            θ, hhi, hhj, Bool.false_eq_true]
          unfold tsetlinWeight; simp only [hiN, hjN, ↓reduceIte]
          have e1 : N - 1 - i.val = (N - 1 - j.val) + 1 := by omega
          rw [e1, pow_succ, h_up, pow_succ]; ring
        · by_cases hi_eq_Nm1 : i.val = N - 1
          · have hiN : i.val < N := by omega
            have hj_eqN : j.val = N := by omega
            have hj_notN : ¬ j.val < N := by omega
            have hit_ne : tsetlinTrans hN i true ≠ j := fun h => by
              have hv := congrArg Fin.val h; rw [tsetlinTrans_val] at hv; simp [hiN] at hv; omega
            have hif_eq : tsetlinTrans hN i false = j :=
              Fin.ext (by rw [tsetlinTrans_val]; simp [hiN]; omega)
            have hjt_ne : tsetlinTrans hN j true ≠ i := fun h => by
              have hv := congrArg Fin.val h; rw [tsetlinTrans_val] at hv; simp [hj_notN] at hv; omega
            have hjf_eq : tsetlinTrans hN j false = i :=
              Fin.ext (by rw [tsetlinTrans_val]; simp [hj_notN]; omega)
            have hhi : halfArm N i = false := by simp [halfArm]; omega
            have hhj : halfArm N j = true := by simp [halfArm]; omega
            dsimp [K]
            simp only [hit_ne, hif_eq, hjt_ne, hjf_eq, ↓reduceIte, zero_add,
              θ, hhi, hhj, Bool.false_eq_true]
            unfold tsetlinWeight
            simp only [hiN, hj_notN, ↓reduceIte]
            rw [hi_eq_Nm1, hj_eqN]
            simp only [Nat.sub_self, pow_zero]
            have hexp : 2 * N - 1 - N = N - 1 := by omega
            rw [hexp]
            have p1 : (1 - θB) ^ (N - 1) * (1 - θB) = (1 - θB) ^ N := by
              rw [← pow_succ, show N - 1 + 1 = N by omega]
            have p2 : (1 - θA) ^ (N - 1) * (1 - θA) = (1 - θA) ^ N := by
              rw [← pow_succ, show N - 1 + 1 = N by omega]
            calc (1 - θA) ^ N * 1 * (1 - θB) ^ (N - 1) * (1 - θB)
                = (1 - θA) ^ N * ((1 - θB) ^ (N - 1) * (1 - θB)) := by ring
              _ = (1 - θA) ^ N * (1 - θB) ^ N := by rw [p1]
              _ = (1 - θB) ^ N * ((1 - θA) ^ (N - 1) * (1 - θA)) := by rw [p2]; ring
              _ = (1 - θB) ^ N * 1 * (1 - θA) ^ (N - 1) * (1 - θA) := by ring
          · have hi_notN : ¬ i.val < N := by omega
            have hj_notN : ¬ j.val < N := by omega
            have hit_eq : tsetlinTrans hN i true = j :=
              Fin.ext (by rw [tsetlinTrans_val]; simp [hi_notN]; have := j.isLt; omega)
            have hif_ne : tsetlinTrans hN i false ≠ j := fun h => by
              have hv := congrArg Fin.val h; rw [tsetlinTrans_val] at hv; simp [hi_notN] at hv; omega
            have hjt_ne : tsetlinTrans hN j true ≠ i := fun h => by
              have hv := congrArg Fin.val h; rw [tsetlinTrans_val] at hv; simp [hj_notN] at hv; omega
            have hjf_eq : tsetlinTrans hN j false = i :=
              Fin.ext (by rw [tsetlinTrans_val]; simp [hj_notN]; omega)
            have hhi : halfArm N i = true := by simp [halfArm]; omega
            have hhj : halfArm N j = true := by simp [halfArm]; omega
            dsimp [K]
            simp only [hit_eq, hif_ne, hjt_ne, hjf_eq, ↓reduceIte, add_zero, zero_add,
              θ, hhi, hhj]
            unfold tsetlinWeight; simp only [hi_notN, hj_notN, ↓reduceIte]
            have e1 : j.val - N = (i.val - N) + 1 := by omega
            have e2 : 2 * N - 1 - i.val = (2 * N - 1 - j.val) + 1 := by omega
            rw [e1, pow_succ, e2, pow_succ]; ring
      · by_cases h_dn : i.val = j.val + 1
        · by_cases hj_lt_Nm1 : j.val + 1 < N
          · have hjN : j.val < N := by omega
            have hiN : i.val < N := by omega
            have hjt_ne : tsetlinTrans hN j true ≠ i := fun h => by
              have hv := congrArg Fin.val h; rw [tsetlinTrans_val] at hv; simp [hjN] at hv; omega
            have hjf_eq : tsetlinTrans hN j false = i :=
              Fin.ext (by rw [tsetlinTrans_val]; simp [hjN]; omega)
            have hit_eq : tsetlinTrans hN i true = j :=
              Fin.ext (by rw [tsetlinTrans_val]; simp [hiN]; omega)
            have hif_ne : tsetlinTrans hN i false ≠ j := fun h => by
              have hv := congrArg Fin.val h; rw [tsetlinTrans_val] at hv; simp [hiN] at hv; omega
            have hhi : halfArm N i = false := by simp [halfArm]; omega
            have hhj : halfArm N j = false := by simp [halfArm]; omega
            dsimp [K]
            simp only [hit_eq, hif_ne, hjt_ne, hjf_eq, ↓reduceIte, add_zero, zero_add,
              θ, hhi, hhj, Bool.false_eq_true]
            unfold tsetlinWeight; simp only [hiN, hjN, ↓reduceIte]
            have e1 : N - 1 - j.val = (N - 1 - i.val) + 1 := by omega
            rw [e1, pow_succ, h_dn, pow_succ]; ring
          · by_cases hj_eq_Nm1 : j.val = N - 1
            · have hjN : j.val < N := by omega
              have hi_eqN : i.val = N := by omega
              have hi_notN : ¬ i.val < N := by omega
              have hjt_ne : tsetlinTrans hN j true ≠ i := fun h => by
                have hv := congrArg Fin.val h; rw [tsetlinTrans_val] at hv; simp [hjN] at hv; omega
              have hjf_eq : tsetlinTrans hN j false = i :=
                Fin.ext (by rw [tsetlinTrans_val]; simp [hjN]; omega)
              have hit_ne : tsetlinTrans hN i true ≠ j := fun h => by
                have hv := congrArg Fin.val h; rw [tsetlinTrans_val] at hv; simp [hi_notN] at hv; omega
              have hif_eq : tsetlinTrans hN i false = j :=
                Fin.ext (by rw [tsetlinTrans_val]; simp [hi_notN]; omega)
              have hhj : halfArm N j = false := by simp [halfArm]; omega
              have hhi : halfArm N i = true := by simp [halfArm]; omega
              dsimp [K]
              simp only [hit_ne, hif_eq, hjt_ne, hjf_eq, ↓reduceIte, zero_add,
                θ, hhi, hhj, Bool.false_eq_true]
              unfold tsetlinWeight
              simp only [hi_notN, hjN, ↓reduceIte]
              rw [hj_eq_Nm1, hi_eqN]
              simp only [Nat.sub_self, pow_zero]
              have hexp : 2 * N - 1 - N = N - 1 := by omega
              rw [hexp]
              have p1 : (1 - θB) ^ (N - 1) * (1 - θB) = (1 - θB) ^ N := by
                rw [← pow_succ, show N - 1 + 1 = N by omega]
              have p2 : (1 - θA) ^ (N - 1) * (1 - θA) = (1 - θA) ^ N := by
                rw [← pow_succ, show N - 1 + 1 = N by omega]
              calc (1 - θB) ^ N * 1 * (1 - θA) ^ (N - 1) * (1 - θA)
                  = (1 - θB) ^ N * ((1 - θA) ^ (N - 1) * (1 - θA)) := by ring
                _ = (1 - θB) ^ N * (1 - θA) ^ N := by rw [p2]
                _ = (1 - θA) ^ N * ((1 - θB) ^ (N - 1) * (1 - θB)) := by rw [p1]; ring
                _ = (1 - θA) ^ N * 1 * (1 - θB) ^ (N - 1) * (1 - θB) := by ring
            · have hj_notN : ¬ j.val < N := by omega
              have hi_notN : ¬ i.val < N := by omega
              have hjt_eq : tsetlinTrans hN j true = i :=
                Fin.ext (by rw [tsetlinTrans_val]; simp [hj_notN]; have := i.isLt; omega)
              have hjf_ne : tsetlinTrans hN j false ≠ i := fun h => by
                have hv := congrArg Fin.val h; rw [tsetlinTrans_val] at hv; simp [hj_notN] at hv; omega
              have hit_ne : tsetlinTrans hN i true ≠ j := fun h => by
                have hv := congrArg Fin.val h; rw [tsetlinTrans_val] at hv; simp [hi_notN] at hv; omega
              have hif_eq : tsetlinTrans hN i false = j :=
                Fin.ext (by rw [tsetlinTrans_val]; simp [hi_notN]; omega)
              have hhi : halfArm N i = true := by simp [halfArm]; omega
              have hhj : halfArm N j = true := by simp [halfArm]; omega
              dsimp [K]
              simp only [hit_ne, hif_eq, hjt_eq, hjf_ne, ↓reduceIte, zero_add, add_zero,
                θ, hhi, hhj]
              unfold tsetlinWeight; simp only [hi_notN, hj_notN, ↓reduceIte]
              have e1 : i.val - N = (j.val - N) + 1 := by omega
              have e2 : 2 * N - 1 - j.val = (2 * N - 1 - i.val) + 1 := by omega
              rw [e1, pow_succ, e2, pow_succ]; ring
        · have hstep_le1 : ∀ (u : Fin (2 * N)) (b : Bool),
              (tsetlinTrans hN u b).val = u.val ∨
              (tsetlinTrans hN u b).val = u.val + 1 ∨
              u.val = (tsetlinTrans hN u b).val + 1 := by
            intro u b; rw [tsetlinTrans_val]; cases b <;> split_ifs <;> simp <;> omega
          have hne_ij : ∀ b : Bool, tsetlinTrans hN i b ≠ j := by
            intro b h; have hv := congrArg Fin.val h
            have h1 := hstep_le1 i b; rw [hv] at h1
            have : i.val ≠ j.val := fun he => hij (Fin.ext he)
            omega
          have hne_ji : ∀ b : Bool, tsetlinTrans hN j b ≠ i := by
            intro b h; have hv := congrArg Fin.val h
            have h1 := hstep_le1 j b; rw [hv] at h1
            have : i.val ≠ j.val := fun he => hij (Fin.ext he)
            omega
          dsimp [K]
          simp [hne_ij true, hne_ij false, hne_ji true, hne_ji false]
  ext j
  change ∑ i : Fin (2 * N), tsetlinWeight N θA θB i * K i j = tsetlinWeight N θA θB j
  simp_rw [hdb _ j, ← Finset.mul_sum, hK_sum1 j, mul_one]

lemma tsetlin_upper_triangle_bound {p q : ℝ}
    (hq_half : 1 / 2 < q) (hqp : q < p) (hp1 : p < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ (f : TransRule (2 * N)) (e : ArmRule (2 * N)) (s₀ : Fin (2 * N)) (R_inf : ℝ),
      IsIrreducible f ∧
      Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop (nhds R_inf) ∧
      R_inf ≤ (p / (2 * q - 1)) *
        Real.exp (-E_HT_rand p q * ((2 * N : ℕ) : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := lt_trans hq0 hqp
  have hq1 : q < 1 := lt_trans hqp hp1
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have h2q1 : 0 < 2 * q - 1 := by linarith
  have h2N : 1 ≤ 2 * N := by omega
  set s₀ : Fin (2 * N) := ⟨0, by omega⟩
  set Z0 := ∑ i : Fin (2 * N), tsetlinWeight N p q i
  set Z1 := ∑ i : Fin (2 * N), tsetlinWeight N q p i
  have hw0_pos : ∀ i, 0 < tsetlinWeight N p q i := by
    intro i; unfold tsetlinWeight; split_ifs <;> positivity
  have hw1_pos : ∀ i, 0 < tsetlinWeight N q p i := by
    intro i; unfold tsetlinWeight; split_ifs <;> positivity
  have hZ0_pos : 0 < Z0 :=
    lt_of_lt_of_le (hw0_pos s₀)
      (Finset.single_le_sum (fun i _ => le_of_lt (hw0_pos i)) (Finset.mem_univ s₀))
  have hZ1_pos : 0 < Z1 :=
    lt_of_lt_of_le (hw1_pos s₀)
      (Finset.single_le_sum (fun i _ => le_of_lt (hw1_pos i)) (Finset.mem_univ s₀))
  set μ0 : Fin (2 * N) → ℝ := fun i => tsetlinWeight N p q i / Z0
  set μ1 : Fin (2 * N) → ℝ := fun i => tsetlinWeight N q p i / Z1
  have hinv0 := tsetlinWeight_invariant hN p q
  have hinv1 := tsetlinWeight_invariant hN q p
  have hstat0 : IsStationary (tsetlinTrans hN) (armBias0 p q (halfArm N)) μ0 := by
    refine ⟨fun i => div_nonneg (le_of_lt (hw0_pos i)) (le_of_lt hZ0_pos), ?_, ?_⟩
    · dsimp [μ0]; rw [← Finset.sum_div, div_self (ne_of_gt hZ0_pos)]
    · ext j; have hj := congr_fun hinv0 j
      dsimp [μ0]; unfold banditStep at hj ⊢
      have : (∑ i : Fin (2 * N), (tsetlinWeight N p q i / Z0) *
          ((if tsetlinTrans hN i true = j then armBias0 p q (halfArm N) i else 0) +
           (if tsetlinTrans hN i false = j then 1 - armBias0 p q (halfArm N) i else 0))) =
          (∑ i : Fin (2 * N), tsetlinWeight N p q i *
            ((if tsetlinTrans hN i true = j then armBias0 p q (halfArm N) i else 0) +
             (if tsetlinTrans hN i false = j then
               1 - armBias0 p q (halfArm N) i else 0))) / Z0 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]; congr 1
  have hstat1 : IsStationary (tsetlinTrans hN) (armBias1 p q (halfArm N)) μ1 := by
    refine ⟨fun i => div_nonneg (le_of_lt (hw1_pos i)) (le_of_lt hZ1_pos), ?_, ?_⟩
    · dsimp [μ1]; rw [← Finset.sum_div, div_self (ne_of_gt hZ1_pos)]
    · ext j; have hj := congr_fun hinv1 j
      dsimp [μ1]; unfold banditStep at hj ⊢
      have : (∑ i : Fin (2 * N), (tsetlinWeight N q p i / Z1) *
          ((if tsetlinTrans hN i true = j then armBias1 p q (halfArm N) i else 0) +
           (if tsetlinTrans hN i false = j then 1 - armBias1 p q (halfArm N) i else 0))) =
          (∑ i : Fin (2 * N), tsetlinWeight N q p i *
            ((if tsetlinTrans hN i true = j then armBias1 p q (halfArm N) i else 0) +
             (if tsetlinTrans hN i false = j then
               1 - armBias1 p q (halfArm N) i else 0))) / Z1 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]; congr 1

  set R_inf := (1 / 2 : ℝ) *
    ((∑ i : Fin (2 * N), if halfArm N i = false then μ0 i else 0) +
     (∑ i : Fin (2 * N), if halfArm N i = true then μ1 i else 0))
  refine ⟨tsetlinTrans hN, halfArm N, s₀, R_inf, tsetlinTrans_irreducible hN,
    cesaroRegret_tendsto_of_irreducible h2N (halfArm N) hq0 hqp hp1
      (tsetlinTrans_irreducible hN) s₀ hstat0 hstat1, ?_⟩

  -- Bound wing ratio sum_inf / Z ≤ (p / (2q - 1)) * gammaParam^{-N}:
  have hwing_bound :
      (∑ i : Fin (2 * N), if halfArm N i = false then tsetlinWeight N p q i else 0) ≤
        (p / (2 * q - 1)) * (gammaParam p q)⁻¹ ^ N * Z0 ∧
      (∑ i : Fin (2 * N), if halfArm N i = true then tsetlinWeight N q p i else 0) ≤
        (p / (2 * q - 1)) * (gammaParam p q)⁻¹ ^ N * Z1 := by
    set rq := q / (1 - q)
    have hrq_gt1 : 1 < rq := (one_lt_div h1q).mpr (by linarith)
    have hrq_ne1 : rq ≠ 1 := ne_of_gt hrq_gt1
    have hgeom_rq : ∑ k ∈ Finset.range N, rq ^ k ≤ rq ^ N / (rq - 1) := by
      rw [geom_sum_eq hrq_ne1]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hrq_sub : rq - 1 = (2 * q - 1) / (1 - q) := by
      dsimp [rq]; field_simp [ne_of_gt h1q]; ring
    have hsumB0 : (∑ i : Fin (2 * N), if halfArm N i = false then tsetlinWeight N p q i else 0) =
        (1 - p) ^ N * (1 - q) ^ (N - 1) * ∑ k ∈ Finset.range N, rq ^ (N - 1 - k) := by
      rw [sum_fin_split_2N]
      have hs2 : (∑ k ∈ Finset.range N, if hk : N + k < 2 * N then
          (if halfArm N ⟨N + k, hk⟩ = false then
            tsetlinWeight N p q ⟨N + k, hk⟩ else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hkN := Finset.mem_range.mp hk
        have hlt : N + k < 2 * N := by omega
        simp [hlt, halfArm]
      rw [hs2, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkN := Finset.mem_range.mp hk
      have hlt : k < 2 * N := by omega
      have hnot : ¬ N ≤ k := by omega
      simp only [hlt, ↓reduceDIte, halfArm, hnot, decide_false, ↓reduceIte,
        tsetlinWeight, hkN]
      dsimp [rq]
      rw [div_pow]
      have hpow_split : (1 - q) ^ (N - 1) = (1 - q) ^ (N - 1 - k) * (1 - q) ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_split]
      field_simp [ne_of_gt (pow_pos h1q (N - 1 - k))]
    have hsumA1 : (∑ i : Fin (2 * N), if halfArm N i = true then tsetlinWeight N q p i else 0) =
        (1 - p) ^ N * (1 - q) ^ (N - 1) * ∑ k ∈ Finset.range N, rq ^ k := by
      rw [sum_fin_split_2N]
      have hs1 : (∑ k ∈ Finset.range N, if hk : k < 2 * N then
          (if halfArm N ⟨k, hk⟩ = true then tsetlinWeight N q p ⟨k, hk⟩ else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hkN := Finset.mem_range.mp hk
        have hlt : k < 2 * N := by omega
        have hnot : ¬ N ≤ k := by omega
        simp [hlt, halfArm, hnot]
      rw [hs1, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkN := Finset.mem_range.mp hk
      have hlt : N + k < 2 * N := by omega
      have hnot : ¬ (N + k < N) := by omega
      simp only [hlt, ↓reduceDIte, halfArm, le_add_iff_nonneg_right, zero_le,
        decide_true, ↓reduceIte, tsetlinWeight, hnot]
      have e1 : N + k - N = k := by omega
      have e2 : 2 * N - 1 - (N + k) = N - 1 - k := by omega
      rw [e1, e2]; dsimp [rq]; rw [div_pow]
      have hpow_split : (1 - q) ^ (N - 1) = (1 - q) ^ k * (1 - q) ^ (N - 1 - k) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_split]
      field_simp [ne_of_gt (pow_pos h1q k)]
    have hrev : ∑ k ∈ Finset.range N, rq ^ (N - 1 - k) = ∑ k ∈ Finset.range N, rq ^ k := by
      rw [← Finset.sum_range_reflect (fun m => rq ^ m) N]
    have hwing_ub : (1 - p) ^ N * (1 - q) ^ (N - 1) * ∑ k ∈ Finset.range N, rq ^ k ≤
        ((1 - p) ^ N * q ^ N) / (2 * q - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hgeom_rq
        (mul_nonneg (pow_nonneg (le_of_lt h1p) N) (pow_nonneg (le_of_lt h1q) (N - 1)))
      refine le_trans h1 (le_of_eq ?_)
      rw [hrq_sub]; dsimp [rq]; rw [div_pow]
      have h1q_pow : (1 - q) ^ N = (1 - q) ^ (N - 1) * (1 - q) := by
        rw [← pow_succ, show N - 1 + 1 = N by omega]
      rw [h1q_pow]
      field_simp [ne_of_gt h1q, ne_of_gt (pow_pos h1q (N - 1)), ne_of_gt h2q1]
    -- Lower bound Z0 ≥ w0(2N - 1) and Z1 ≥ w1(0):
    set zM : Fin (2 * N) := ⟨2 * N - 1, by omega⟩
    have hZ0_ge : (1 - q) ^ N * p ^ (N - 1) ≤ Z0 := by
      have hs := Finset.single_le_sum (fun i _ => le_of_lt (hw0_pos i)) (Finset.mem_univ zM)
      have hwM : tsetlinWeight N p q zM = (1 - q) ^ N * p ^ (N - 1) := by
        unfold tsetlinWeight
        have hnot : ¬ (2 * N - 1 < N) := by omega
        have e1 : 2 * N - 1 - N = N - 1 := by omega
        simp [zM, hnot, e1]
      rwa [hwM] at hs
    have hZ1_ge : (1 - q) ^ N * p ^ (N - 1) ≤ Z1 := by
      have hs := Finset.single_le_sum (fun i _ => le_of_lt (hw1_pos i)) (Finset.mem_univ s₀)
      have hw0 : tsetlinWeight N q p s₀ = (1 - q) ^ N * p ^ (N - 1) := by
        unfold tsetlinWeight
        have hlt : 0 < N := by omega
        simp [s₀, hlt]
      rwa [hw0] at hs
    have halg : ((1 - p) ^ N * q ^ N) / (2 * q - 1) =
        (p / (2 * q - 1)) * (gammaParam p q)⁻¹ ^ N * ((1 - q) ^ N * p ^ (N - 1)) := by
      unfold gammaParam
      rw [inv_div, div_pow, mul_pow, mul_pow]
      have hp_pow : p ^ N = p ^ (N - 1) * p := by
        rw [← pow_succ, show N - 1 + 1 = N by omega]
      rw [hp_pow]
      field_simp [ne_of_gt h2q1, ne_of_gt hp0, ne_of_gt (pow_pos hp0 (N - 1)),
        ne_of_gt (pow_pos h1q N)]
    constructor
    · rw [hsumB0, hrev]
      calc (1 - p) ^ N * (1 - q) ^ (N - 1) * ∑ k ∈ Finset.range N, rq ^ k
          ≤ ((1 - p) ^ N * q ^ N) / (2 * q - 1) := hwing_ub
        _ = (p / (2 * q - 1)) * (gammaParam p q)⁻¹ ^ N * ((1 - q) ^ N * p ^ (N - 1)) := halg
        _ ≤ (p / (2 * q - 1)) * (gammaParam p q)⁻¹ ^ N * Z0 :=
            mul_le_mul_of_nonneg_left hZ0_ge
              (mul_nonneg (by positivity) (pow_nonneg (inv_nonneg.mpr
                (le_of_lt (gammaParam_pos hq0 hqp hp1))) N))
    · rw [hsumA1]
      calc (1 - p) ^ N * (1 - q) ^ (N - 1) * ∑ k ∈ Finset.range N, rq ^ k
          ≤ ((1 - p) ^ N * q ^ N) / (2 * q - 1) := hwing_ub
        _ = (p / (2 * q - 1)) * (gammaParam p q)⁻¹ ^ N * ((1 - q) ^ N * p ^ (N - 1)) := halg
        _ ≤ (p / (2 * q - 1)) * (gammaParam p q)⁻¹ ^ N * Z1 :=
            mul_le_mul_of_nonneg_left hZ1_ge
              (mul_nonneg (by positivity) (pow_nonneg (inv_nonneg.mpr
                (le_of_lt (gammaParam_pos hq0 hqp hp1))) N))

  have herr0 : (∑ i : Fin (2 * N), if halfArm N i = false then μ0 i else 0) ≤
      (p / (2 * q - 1)) * (gammaParam p q)⁻¹ ^ N := by
    dsimp [μ0]
    have : (∑ i : Fin (2 * N), if halfArm N i = false then tsetlinWeight N p q i / Z0 else 0) =
        (∑ i : Fin (2 * N), if halfArm N i = false then tsetlinWeight N p q i else 0) / Z0 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => ?_); split_ifs <;> simp
    rw [this, div_le_iff₀ hZ0_pos]
    exact hwing_bound.1
  have herr1 : (∑ i : Fin (2 * N), if halfArm N i = true then μ1 i else 0) ≤
      (p / (2 * q - 1)) * (gammaParam p q)⁻¹ ^ N := by
    dsimp [μ1]
    have : (∑ i : Fin (2 * N), if halfArm N i = true then tsetlinWeight N q p i / Z1 else 0) =
        (∑ i : Fin (2 * N), if halfArm N i = true then tsetlinWeight N q p i else 0) / Z1 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => ?_); split_ifs <;> simp
    rw [this, div_le_iff₀ hZ1_pos]
    exact hwing_bound.2
  have hexp_eq : (gammaParam p q)⁻¹ ^ N =
      Real.exp (-E_HT_rand p q * ((2 * N : ℕ) : ℝ)) := by
    have harg : -E_HT_rand p q * ((2 * N : ℕ) : ℝ) =
        (N : ℕ) * (-(2 * E_HT_rand p q)) := by push_cast; ring
    rw [harg, Real.exp_natCast_mul, Real.exp_neg, exp_two_mul_E_HT hq0 hqp hp1]
  dsimp [R_inf]
  rw [← hexp_eq]
  linarith

/-! ## 4. Lower-Triangle `2N`-State Double Tsetlin Absorbing Trap (`T5.2`, `0 < q < p < 1/2`) -/

def trapTrans {N : ℕ} (hN : 2 ≤ N) : TransRule (2 * N) :=
  fun i b =>
    if hi0 : i.val = 0 then ⟨0, by omega⟩
    else if hiN : i.val < N then
      if b then ⟨i.val - 1, by omega⟩ else ⟨i.val + 1, by omega⟩
    else if h : i.val < 2 * N - 1 then
      if b then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
    else ⟨2 * N - 1, by omega⟩

lemma trapTrans_val {N : ℕ} (hN : 2 ≤ N) (i : Fin (2 * N)) (b : Bool) :
    (trapTrans hN i b).val =
      if i.val = 0 then 0
      else if i.val < N then (if b then i.val - 1 else i.val + 1)
      else if i.val < 2 * N - 1 then (if b then i.val + 1 else i.val - 1)
      else 2 * N - 1 := by
  unfold trapTrans
  cases b <;> split_ifs <;> simp

lemma trapTrans_interior_transient {N : ℕ} (hN : 2 ≤ N) (i : Fin (2 * N))
    (hi0 : 0 < i.val) (hiM : i.val < 2 * N - 1) :
    i ∈ transSet (trapTrans hN) := by
  rw [mem_transSet_iff]
  intro hrec
  set z0 : Fin (2 * N) := ⟨0, by omega⟩
  set zM : Fin (2 * N) := ⟨2 * N - 1, by omega⟩
  have hz0_abs : ∀ v : Fin (2 * N), Reach (trapTrans hN) z0 v → v = z0 := by
    intro v hv
    induction hv with
    | refl => rfl
    | @tail mid c _ hs ih =>
      subst ih
      rcases hs with ht | hf
      · rw [← ht]; exact Fin.ext (by rw [trapTrans_val]; simp [z0])
      · rw [← hf]; exact Fin.ext (by rw [trapTrans_val]; simp [z0])
  have hzM_abs : ∀ v : Fin (2 * N), Reach (trapTrans hN) zM v → v = zM := by
    intro v hv
    induction hv with
    | refl => rfl
    | @tail mid c _ hs ih =>
      subst ih
      rcases hs with ht | hf
      · rw [← ht]; exact Fin.ext (by rw [trapTrans_val]; simp [zM]; split_ifs <;> omega)
      · rw [← hf]; exact Fin.ext (by rw [trapTrans_val]; simp [zM]; split_ifs <;> omega)
  by_cases hiN : i.val < N
  · have h_to_0 : ∀ k : ℕ, (hk : k < N) →
        Reach (trapTrans hN) ⟨k, by omega⟩ z0 := by
      intro k; induction k with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro hm
        have hstep : trapTrans hN ⟨m + 1, by omega⟩ true = ⟨m, by omega⟩ :=
          Fin.ext (by rw [trapTrans_val]; simp [hm])
        have h1step : Reach (trapTrans hN) ⟨m + 1, by omega⟩ ⟨m, by omega⟩ :=
          Relation.ReflTransGen.single (Or.inl hstep)
        exact h1step.trans (ih (Nat.lt_of_succ_lt hm))
    have hr := hrec z0 (h_to_0 i.val hiN)
    have heq := hz0_abs i hr
    have : i.val = 0 := congrArg Fin.val heq
    omega
  · have h_to_M : ∀ d : ℕ, ∀ k : ℕ, (hk : k < 2 * N - 1) → N ≤ k → 2 * N - 1 - k ≤ d →
        Reach (trapTrans hN) ⟨k, by omega⟩ zM := by
      intro d; induction d with
      | zero => intro k hk _ hd; omega
      | succ m ih =>
        intro k hk hNk hd
        have hstep : trapTrans hN ⟨k, by omega⟩ true = ⟨k + 1, by omega⟩ :=
          Fin.ext (by rw [trapTrans_val]; simp [hk]; split_ifs <;> omega)
        by_cases hk1 : k + 1 = 2 * N - 1
        · have heqM : (⟨k + 1, by omega⟩ : Fin (2 * N)) = zM := Fin.ext hk1
          rw [heqM] at hstep
          exact Relation.ReflTransGen.single (Or.inl hstep)
        · have hk1_lt : k + 1 < 2 * N - 1 := by omega
          have h1step : Reach (trapTrans hN) ⟨k, by omega⟩ ⟨k + 1, by omega⟩ :=
            Relation.ReflTransGen.single (Or.inl hstep)
          exact h1step.trans (ih (k + 1) hk1_lt (by omega) (by omega))
    have hr := hrec zM (h_to_M (2 * N - 1 - i.val) i.val hiM (by omega) le_rfl)
    have heq := hzM_abs i hr
    have : i.val = 2 * N - 1 := congrArg Fin.val heq
    omega

noncomputable def trapGap (N : ℕ) (θA θB : ℝ) (k : ℕ) : ℝ :=
  if k < N then
    (θB / (1 - θB)) ^ k
  else
    (θB / (1 - θB)) ^ (N - 1) * ((1 - θA) / θA) ^ (k - N + 1)

noncomputable def trapHarmonic (N : ℕ) (θA θB : ℝ) (i : Fin (2 * N)) : ℝ :=
  (∑ k ∈ Finset.Ico i.val (2 * N - 1), trapGap N θA θB k) /
    (∑ k ∈ Finset.range (2 * N - 1), trapGap N θA θB k)

lemma trapHarmonic_martingale {N : ℕ} (hN : 2 ≤ N) {θA θB : ℝ}
    (hA0 : 0 < θA) (hA1 : θA < 1) (hB0 : 0 < θB) (hB1 : θB < 1) :
    let θ : Fin (2 * N) → ℝ := fun i => if halfArm N i then θA else θB
    let h := trapHarmonic N θA θB
    h ⟨0, by omega⟩ = 1 ∧
    h ⟨2 * N - 1, by omega⟩ = 0 ∧
    ∀ i : Fin (2 * N),
      θ i * h (trapTrans hN i true) + (1 - θ i) * h (trapTrans hN i false) = h i := by
  dsimp only
  set θ : Fin (2 * N) → ℝ := fun i => if halfArm N i then θA else θB
  have h1A : 0 < 1 - θA := by linarith
  have h1B : 0 < 1 - θB := by linarith
  have hgap_pos : ∀ k, 0 < trapGap N θA θB k := by
    intro k; unfold trapGap; split_ifs <;> positivity
  set Z := ∑ k ∈ Finset.range (2 * N - 1), trapGap N θA θB k
  have hZ_pos : 0 < Z := by
    have h0_mem : 0 ∈ Finset.range (2 * N - 1) := Finset.mem_range.mpr (by omega)
    exact lt_of_lt_of_le (hgap_pos 0)
      (Finset.single_le_sum (fun k _ => le_of_lt (hgap_pos k)) h0_mem)
  let S_tail : ℕ → ℝ := fun m => ∑ k ∈ Finset.Ico m (2 * N - 1), trapGap N θA θB k
  have hS_step : ∀ m : ℕ, m < 2 * N - 1 → S_tail m = trapGap N θA θB m + S_tail (m + 1) := by
    intro m hm
    dsimp [S_tail]
    rw [← Finset.insert_Ico_succ_left_eq_Ico hm, Finset.sum_insert (by simp)]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold trapHarmonic; dsimp
    rw [Nat.Ico_zero_eq_range]; exact div_self (ne_of_gt hZ_pos)
  · unfold trapHarmonic; dsimp
    simp
  · intro i
    by_cases hi0 : i.val = 0
    · have ht : trapTrans hN i true = i :=
        Fin.ext (by rw [trapTrans_val]; simp [hi0])
      have hf : trapTrans hN i false = i :=
        Fin.ext (by rw [trapTrans_val]; simp [hi0])
      rw [ht, hf]; ring
    · by_cases hiN : i.val < N
      · have ht : trapTrans hN i true = ⟨i.val - 1, by omega⟩ :=
          Fin.ext (by rw [trapTrans_val]; simp [hi0, hiN])
        have hf : trapTrans hN i false = ⟨i.val + 1, by omega⟩ :=
          Fin.ext (by rw [trapTrans_val]; simp [hi0, hiN])
        have hh : halfArm N i = false := by simp [halfArm, hiN]
        rw [ht, hf, hh]; simp only [Bool.false_eq_true, ↓reduceIte]
        unfold trapHarmonic; dsimp
        change θB * (S_tail (i.val - 1) / Z) + (1 - θB) * (S_tail (i.val + 1) / Z) = S_tail i.val / Z
        have hs1 := hS_step (i.val - 1) (by omega)
        have heq1 : i.val - 1 + 1 = i.val := by omega
        rw [heq1] at hs1
        have hs2 := hS_step i.val (by omega)
        have hrel : θB * trapGap N θA θB (i.val - 1) = (1 - θB) * trapGap N θA θB i.val := by
          unfold trapGap
          have h1 : i.val - 1 < N := by omega
          simp only [h1, hiN, ↓reduceIte]
          have hpow : i.val = (i.val - 1) + 1 := by omega
          conv_rhs => rw [hpow, pow_succ]
          have hcancel : (1 - θB) * (θB / (1 - θB)) = θB := mul_div_cancel₀ _ (ne_of_gt h1B)
          calc θB * (θB / (1 - θB)) ^ (i.val - 1)
              = (θB / (1 - θB)) ^ (i.val - 1) * ((1 - θB) * (θB / (1 - θB))) := by
                rw [hcancel]; ring
            _ = (1 - θB) * ((θB / (1 - θB)) ^ (i.val - 1) * (θB / (1 - θB))) := by ring
        rw [hs1, hs2]
        field_simp [ne_of_gt hZ_pos]
        linarith
      · by_cases hiM : i.val < 2 * N - 1
        · have ht : trapTrans hN i true = ⟨i.val + 1, by omega⟩ :=
            Fin.ext (by rw [trapTrans_val]; simp [hi0, hiN, hiM])
          have hf : trapTrans hN i false = ⟨i.val - 1, by omega⟩ :=
            Fin.ext (by rw [trapTrans_val]; simp [hi0, hiN, hiM])
          have hh : halfArm N i = true := by simp [halfArm]; omega
          rw [ht, hf, hh]; simp only [↓reduceIte]
          unfold trapHarmonic; dsimp
          change θA * (S_tail (i.val + 1) / Z) + (1 - θA) * (S_tail (i.val - 1) / Z) =
            S_tail i.val / Z
          have hs1 := hS_step (i.val - 1) (by omega)
          have heq1 : i.val - 1 + 1 = i.val := by omega
          rw [heq1] at hs1
          have hs2 := hS_step i.val hiM
          have hrel : (1 - θA) * trapGap N θA θB (i.val - 1) =
              θA * trapGap N θA θB i.val := by
            unfold trapGap
            simp only [hiN, ↓reduceIte]
            have hcancel : θA * ((1 - θA) / θA) = 1 - θA := mul_div_cancel₀ _ (ne_of_gt hA0)
            by_cases hi_eqN : i.val = N
            · have h1 : i.val - 1 < N := by omega
              have h2 : i.val - N + 1 = 1 := by omega
              have h3 : i.val - 1 = N - 1 := by omega
              simp only [h1, ↓reduceIte]
              rw [h2, h3, pow_one]
              calc (1 - θA) * (θB / (1 - θB)) ^ (N - 1)
                  = (θB / (1 - θB)) ^ (N - 1) * (θA * ((1 - θA) / θA)) := by rw [hcancel]; ring
                _ = θA * ((θB / (1 - θB)) ^ (N - 1) * ((1 - θA) / θA)) := by ring
            · have h1 : ¬ (i.val - 1 < N) := by omega
              simp only [h1, ↓reduceIte]
              have hpow : i.val - N + 1 = (i.val - 1 - N + 1) + 1 := by omega
              conv_rhs => rw [hpow, pow_succ]
              calc (1 - θA) * ((θB / (1 - θB)) ^ (N - 1) * ((1 - θA) / θA) ^ (i.val - 1 - N + 1))
                  = (θB / (1 - θB)) ^ (N - 1) * ((1 - θA) / θA) ^ (i.val - 1 - N + 1) *
                      (θA * ((1 - θA) / θA)) := by rw [hcancel]; ring
                _ = θA * ((θB / (1 - θB)) ^ (N - 1) *
                      (((1 - θA) / θA) ^ (i.val - 1 - N + 1) * ((1 - θA) / θA))) := by ring
          rw [hs1, hs2]
          field_simp [ne_of_gt hZ_pos]
          linarith
        · have ht : trapTrans hN i true = i :=
            Fin.ext (by rw [trapTrans_val]; simp [hi0, hiN, hiM]; have := i.isLt; omega)
          have hf : trapTrans hN i false = i :=
            Fin.ext (by rw [trapTrans_val]; simp [hi0, hiN, hiM]; have := i.isLt; omega)
          rw [ht, hf]; ring

lemma trap_lower_triangle_bound {p q : ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp_half : p < 1 / 2)
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ (f : TransRule (2 * N)) (e : ArmRule (2 * N)) (s₀ : Fin (2 * N)) (R_inf : ℝ),
      Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop (nhds R_inf) ∧
      R_inf ≤ (gammaParam p q * (1 - p) / (1 - 2 * p)) *
        Real.exp (-E_HT_rand p q * ((2 * N : ℕ) : ℝ)) := by
  have hp1 : p < 1 := by linarith
  have hp0 : 0 < p := lt_trans hq0 hqp
  have hq1 : q < 1 := lt_trans hqp hp1
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have h12p : 0 < 1 - 2 * p := by linarith
  have h2N1 : 1 ≤ 2 * N := by omega
  set s₀ : Fin (2 * N) := ⟨N, by omega⟩
  set z0 : Fin (2 * N) := ⟨0, by omega⟩
  set zM : Fin (2 * N) := ⟨2 * N - 1, by omega⟩
  have hm := minParam_pos hq0 hqp hp1
  obtain ⟨μ0, ht0, hstat0, htr0, _, _⟩ :=
    exists_unique_cesaroDist_limit h2N1 (trapTrans hN) hm
      (fun i => (armBias0_bounds hq0 hqp hp1 (halfArm N) i).1)
      (fun i => (armBias0_bounds hq0 hqp hp1 (halfArm N) i).2.1) s₀
  obtain ⟨μ1, ht1, hstat1, htr1, _, _⟩ :=
    exists_unique_cesaroDist_limit h2N1 (trapTrans hN) hm
      (fun i => (armBias1_bounds hq0 hqp hp1 (halfArm N) i).1)
      (fun i => (armBias1_bounds hq0 hqp hp1 (halfArm N) i).2.1) s₀

  set R_inf := (1 / 2 : ℝ) *
    ((∑ i : Fin (2 * N), if halfArm N i = false then μ0 i else 0) +
     (∑ i : Fin (2 * N), if halfArm N i = true then μ1 i else 0))
  have htend_R : Filter.Tendsto (cesaroRegret (trapTrans hN) (halfArm N) p q s₀)
      Filter.atTop (nhds R_inf) := by
    have hrew : cesaroRegret (trapTrans hN) (halfArm N) p q s₀ = fun M =>
        (1 / 2 : ℝ) *
          ((∑ i : Fin (2 * N), if halfArm N i = false then
              cesaroDist (trapTrans hN) (armBias0 p q (halfArm N)) s₀ M i else 0) +
           (∑ i : Fin (2 * N), if halfArm N i = true then
              cesaroDist (trapTrans hN) (armBias1 p q (halfArm N)) s₀ M i else 0)) := by
      ext M; exact cesaroRegret_eq_cesaroDist (trapTrans hN) (halfArm N) p q s₀ M
    rw [hrew]
    refine ((tendsto_sum_finset _ (fun i _ => ?_)).add
      (tendsto_sum_finset _ (fun i _ => ?_))).const_mul (1 / 2 : ℝ)
    · split_ifs <;> [exact ht0 i; exact tendsto_const_nhds]
    · split_ifs <;> [exact ht1 i; exact tendsto_const_nhds]

  refine ⟨trapTrans hN, halfArm N, s₀, R_inf, htend_R, ?_⟩

  -- Any harmonic invariant h with h(z0) = 1, h(zM) = 0 satisfies μ_lim z0 = h s₀
  -- and μ_lim zM = 1 - h s₀!
  have hmart_eval : ∀ (θA θB : ℝ) (μ : Fin (2 * N) → ℝ),
      0 < θA → θA < 1 → 0 < θB → θB < 1 →
      let θ : Fin (2 * N) → ℝ := fun i => if halfArm N i then θA else θB
      (∀ i, Filter.Tendsto (fun M => cesaroDist (trapTrans hN) θ s₀ M i) Filter.atTop (nhds (μ i))) →
      (∑ i : Fin (2 * N), μ i = 1) →
      (∀ i ∈ transSet (trapTrans hN), μ i = 0) →
      μ z0 = trapHarmonic N θA θB s₀ ∧ μ zM = 1 - trapHarmonic N θA θB s₀ := by
    intro θA θB μ hA0 hA1 hB0 hB1 θ htend_μ hsum_μ htr_μ
    obtain ⟨hh0, hhM, hmart⟩ := trapHarmonic_martingale hN hA0 hA1 hB0 hB1
    set h := trapHarmonic N θA θB
    have hstep_inv : ∀ ν : Fin (2 * N) → ℝ,
        ∑ j : Fin (2 * N), banditStep (trapTrans hN) θ ν j * h j =
          ∑ i : Fin (2 * N), ν i * h i := by
      intro ν; unfold banditStep
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have h1 : ∑ x : Fin (2 * N), ν i *
          ((if trapTrans hN i true = x then θ i else 0) +
           (if trapTrans hN i false = x then 1 - θ i else 0)) * h x =
          ν i * (∑ x : Fin (2 * N),
            ((if trapTrans hN i true = x then θ i * h x else 0) +
             (if trapTrans hN i false = x then (1 - θ i) * h x else 0))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> ring)
      rw [h1, Finset.sum_add_distrib]
      have st : (∑ x : Fin (2 * N), if trapTrans hN i true = x then θ i * h x else 0) =
          θ i * h (trapTrans hN i true) := by
        rw [Finset.sum_eq_single (trapTrans hN i true)] <;> simp
      have sf : (∑ x : Fin (2 * N), if trapTrans hN i false = x then (1 - θ i) * h x else 0) =
          (1 - θ i) * h (trapTrans hN i false) := by
        rw [Finset.sum_eq_single (trapTrans hN i false)] <;> simp
      rw [st, sf, hmart i]
    have hdist_inv : ∀ t : ℕ,
        ∑ j : Fin (2 * N), distAt (trapTrans hN) θ s₀ t j * h j = h s₀ := by
      intro t; induction t with
      | zero =>
        unfold distAt initDist; dsimp
        rw [Finset.sum_eq_single s₀] <;> simp
      | succ m ih => rw [distAt_succ, hstep_inv, ih]
    have hces_inv : ∀ k : ℕ,
        ∑ j : Fin (2 * N), cesaroDist (trapTrans hN) θ s₀ (k + 1) j * h j = h s₀ := by
      intro k
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      unfold cesaroDist
      have : (∑ j : Fin (2 * N),
          ((1 / ((k + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (k + 1),
            distAt (trapTrans hN) θ s₀ t j) * h j) =
          (1 / ((k + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (k + 1),
            (∑ j : Fin (2 * N), distAt (trapTrans hN) θ s₀ t j * h j) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [this]; simp_rw [hdist_inv]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hk_pos), one_mul]
    have hshift : StrictMono (fun k : ℕ => k + 1) := fun a b hab => Nat.add_lt_add_right hab 1
    have ht_lhs : Filter.Tendsto
        (fun k : ℕ => ∑ j : Fin (2 * N), cesaroDist (trapTrans hN) θ s₀ (k + 1) j * h j)
        Filter.atTop (nhds (∑ j : Fin (2 * N), μ j * h j)) :=
      tendsto_sum_finset _ (fun j _ => ((htend_μ j).comp hshift.tendsto_atTop).mul_const _)
    have ht_rhs : Filter.Tendsto
        (fun k : ℕ => ∑ j : Fin (2 * N), cesaroDist (trapTrans hN) θ s₀ (k + 1) j * h j)
        Filter.atTop (nhds (h s₀)) := by
      simp_rw [hces_inv]; exact tendsto_const_nhds
    have hlim_eq : ∑ j : Fin (2 * N), μ j * h j = h s₀ := tendsto_nhds_unique ht_lhs ht_rhs
    have hinter0 : ∀ j : Fin (2 * N), j ≠ z0 → j ≠ zM → μ j = 0 := by
      intro j hj0 hjM
      have hv0 : 0 < j.val := by
        have : j.val ≠ 0 := fun h => hj0 (Fin.ext h); omega
      have hvM : j.val < 2 * N - 1 := by
        have : j.val ≠ 2 * N - 1 := fun h => hjM (Fin.ext h); omega
      exact htr_μ j (trapTrans_interior_transient hN j hv0 hvM)
    have hne_0M : z0 ≠ zM := by intro heq; have := congrArg Fin.val heq; dsimp [z0, zM] at this; omega
    have hsum_pair : ∀ g : Fin (2 * N) → ℝ,
        (∀ j, j ≠ z0 → j ≠ zM → g j = 0) → ∑ j : Fin (2 * N), g j = g z0 + g zM := by
      intro g hg0
      rw [← Finset.sum_subset (Finset.subset_univ ({z0, zM} : Finset (Fin (2 * N))))]
      · rw [Finset.sum_pair hne_0M]
      · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hg0 j hj.1 hj.2
    have h1 := hsum_pair (fun j => μ j * h j) (fun j a b => by rw [hinter0 j a b, zero_mul])
    rw [h1, hh0, hhM, mul_one, mul_zero, add_zero] at hlim_eq
    have h2 := hsum_pair μ hinter0
    rw [h2] at hsum_μ
    exact ⟨hlim_eq, by linarith⟩

  obtain ⟨hμ0_z0, _⟩ := hmart_eval p q μ0 hp0 hp1 hq0 hq1 ht0 hstat0.2.1 htr0
  obtain ⟨_, hμ1_zM⟩ := hmart_eval q p μ1 hq0 hq1 hp0 hp1 ht1 hstat1.2.1 htr1

  have herr0_eq : (∑ i : Fin (2 * N), if halfArm N i = false then μ0 i else 0) = μ0 z0 := by
    rw [Finset.sum_eq_single z0]
    · have hh0 : halfArm N z0 = false := by simp [halfArm, z0]; omega
      simp [hh0]
    · intro j _ hj0
      by_cases hjN : j.val < N
      · have hv0 : 0 < j.val := by
          have : j.val ≠ 0 := fun h => hj0 (Fin.ext h); omega
        rw [htr0 j (trapTrans_interior_transient hN j hv0 (by omega))]; simp
      · have hhj : halfArm N j = true := by simp [halfArm]; omega
        simp [hhj]
    · intro hn; exact absurd (Finset.mem_univ z0) hn

  have herr1_eq : (∑ i : Fin (2 * N), if halfArm N i = true then μ1 i else 0) = μ1 zM := by
    rw [Finset.sum_eq_single zM]
    · have hhM : halfArm N zM = true := by simp [halfArm, zM]; omega
      simp [hhM]
    · intro j _ hjM
      by_cases hjN : j.val < N
      · have hhj : halfArm N j = false := by simp [halfArm, hjN]
        simp [hhj]
      · have hvM : j.val < 2 * N - 1 := by
          have : j.val ≠ 2 * N - 1 := fun h => hjM (Fin.ext h); omega
        rw [htr1 j (trapTrans_interior_transient hN j (by omega) hvM)]; simp
    · intro hn; exact absurd (Finset.mem_univ zM) hn

  -- Bound trapHarmonic N p q s₀ (under H₀) and 1 - trapHarmonic N q p s₀ (under H₁):
  set rp := p / (1 - p)
  set rq := q / (1 - q)
  have hrp_pos : 0 < rp := div_pos hp0 h1p
  have hrq_pos : 0 < rq := div_pos hq0 h1q
  have hrp_lt1 : rp < 1 := (div_lt_one h1p).mpr (by linarith)
  have hrp_ne1 : rp ≠ 1 := ne_of_lt hrp_lt1
  have h1_sub_rp : 1 / (1 - rp) = (1 - p) / (1 - 2 * p) := by
    dsimp [rp]; field_simp [ne_of_gt h1p, ne_of_gt h12p]; ring
  have hgeom_rp : ∑ j ∈ Finset.range (N - 1), rp ^ j ≤ (1 - p) / (1 - 2 * p) := by
    rw [← h1_sub_rp, geom_sum_eq hrp_ne1]
    have hrew : (rp ^ (N - 1) - 1) / (rp - 1) = (1 - rp ^ (N - 1)) / (1 - rp) := by
      have : rp - 1 ≠ 0 := by linarith
      have : 1 - rp ≠ 0 := by linarith
      field_simp; ring
    rw [hrew]
    have hp_nn : 0 ≤ rp ^ (N - 1) := pow_nonneg (le_of_lt hrp_pos) _
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hgeom_rp_N : ∑ j ∈ Finset.range N, rp ^ j ≤ (1 - p) / (1 - 2 * p) := by
    rw [← h1_sub_rp, geom_sum_eq hrp_ne1]
    have hrew : (rp ^ N - 1) / (rp - 1) = (1 - rp ^ N) / (1 - rp) := by
      have : rp - 1 ≠ 0 := by linarith
      have : 1 - rp ≠ 0 := by linarith
      field_simp; ring
    rw [hrew]
    have hp_nn : 0 ≤ rp ^ N := pow_nonneg (le_of_lt hrp_pos) _
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hgam_inv_rp : rq / rp = (gammaParam p q)⁻¹ := by
    dsimp [rq, rp]; unfold gammaParam
    field_simp [ne_of_gt hp0, ne_of_gt hq0, ne_of_gt h1p, ne_of_gt h1q]
  have hgam_pos := gammaParam_pos hq0 hqp hp1

  -- 1) Under H₀: trapHarmonic N p q s₀ ≤ (gammaParam * (1 - p) / (1 - 2p)) * gammaParam^{-N}
  have hub0 : trapHarmonic N p q s₀ ≤
      (gammaParam p q * (1 - p) / (1 - 2 * p)) * (gammaParam p q)⁻¹ ^ N := by
    unfold trapHarmonic; dsimp [s₀]
    set Z_0 := ∑ k ∈ Finset.range (2 * N - 1), trapGap N p q k
    have hgap0_nn : ∀ k, 0 ≤ trapGap N p q k := by
      intro k; unfold trapGap; split_ifs <;> positivity
    have hZ0_ge1 : 1 ≤ Z_0 := by
      have h0_mem : 0 ∈ Finset.range (2 * N - 1) := Finset.mem_range.mpr (by omega)
      have hs := Finset.single_le_sum (fun k _ => hgap0_nn k) h0_mem
      have hg0 : trapGap N p q 0 = 1 := by unfold trapGap; simp [show 0 < N by omega]
      rwa [hg0] at hs
    have hnum0 : ∑ k ∈ Finset.Ico N (2 * N - 1), trapGap N p q k =
        (rq / rp) ^ (N - 1) * ∑ j ∈ Finset.range (N - 1), rp ^ j := by
      have hbij : ∑ k ∈ Finset.Ico N (2 * N - 1), trapGap N p q k =
          ∑ m ∈ Finset.range (N - 1), trapGap N p q (N + m) := by
        refine Finset.sum_bij (fun k _ => k - N) ?_ ?_ ?_ ?_
        · intro k hk; have := Finset.mem_Ico.mp hk
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ h
          have a1 := (Finset.mem_Ico.mp hk₁).1
          have a2 := (Finset.mem_Ico.mp hk₂).1
          omega
        · intro m hm; have := Finset.mem_range.mp hm
          exact ⟨N + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; have := (Finset.mem_Ico.mp hk).1
          congr 1; omega
      rw [hbij]
      have hrew : ∑ m ∈ Finset.range (N - 1), trapGap N p q (N + m) =
          (rq / rp) ^ (N - 1) * ∑ m ∈ Finset.range (N - 1), rp ^ (N - 2 - m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        have hm_lt := Finset.mem_range.mp hm
        unfold trapGap
        have hnot : ¬ (N + m < N) := by omega
        have e1 : N + m - N + 1 = m + 1 := by omega
        simp only [hnot, ↓reduceIte, e1]
        have hinv_rp : (1 - p) / p = rp⁻¹ := by dsimp [rp]; rw [inv_div]
        change rq ^ (N - 1) * ((1 - p) / p) ^ (m + 1) = _
        rw [hinv_rp, div_pow rq rp (N - 1)]
        have hrp_split : rp ^ (N - 1) = rp ^ (m + 1) * rp ^ (N - 2 - m) := by
          rw [← pow_add]; congr 1; omega
        rw [hrp_split, inv_pow]
        field_simp [ne_of_gt (pow_pos hrp_pos (m + 1)), ne_of_gt (pow_pos hrp_pos (N - 2 - m))]
      rw [hrew]
      congr 1
      have hlen : N - 1 - 1 = N - 2 := by omega
      have hrefl := Finset.sum_range_reflect (fun j => rp ^ j) (N - 1)
      simpa [hlen] using hrefl
    have hdiv_le : (∑ k ∈ Finset.Ico N (2 * N - 1), trapGap N p q k) / Z_0 ≤
        ∑ k ∈ Finset.Ico N (2 * N - 1), trapGap N p q k :=
      div_le_self (Finset.sum_nonneg (fun k _ => hgap0_nn k)) hZ0_ge1
    refine le_trans hdiv_le ?_
    rw [hnum0, hgam_inv_rp]
    have h1 := mul_le_mul_of_nonneg_left hgeom_rp
      (pow_nonneg (inv_nonneg.mpr (le_of_lt hgam_pos)) (N - 1))
    refine le_trans h1 (le_of_eq ?_)
    have hpowN : (gammaParam p q)⁻¹ ^ N = (gammaParam p q)⁻¹ ^ (N - 1) * (gammaParam p q)⁻¹ := by
      rw [← pow_succ, show N - 1 + 1 = N by omega]
    rw [hpowN]
    field_simp [ne_of_gt hgam_pos, ne_of_gt h12p]

  -- 2) Under H₁: 1 - trapHarmonic N q p s₀ ≤ (gammaParam * (1 - p) / (1 - 2p)) * gammaParam^{-N}
  have hub1 : 1 - trapHarmonic N q p s₀ ≤
      (gammaParam p q * (1 - p) / (1 - 2 * p)) * (gammaParam p q)⁻¹ ^ N := by
    unfold trapHarmonic; dsimp [s₀]
    set Z_1 := ∑ k ∈ Finset.range (2 * N - 1), trapGap N q p k
    have hgap1_pos : ∀ k, 0 < trapGap N q p k := by
      intro k; unfold trapGap; split_ifs <;> positivity
    have hZ1_pos : 0 < Z_1 := by
      have h0_mem : 0 ∈ Finset.range (2 * N - 1) := Finset.mem_range.mpr (by omega)
      exact lt_of_lt_of_le (hgap1_pos 0)
        (Finset.single_le_sum (fun k _ => le_of_lt (hgap1_pos k)) h0_mem)
    have hZ1_split : Z_1 = (∑ k ∈ Finset.range N, trapGap N q p k) +
        (∑ k ∈ Finset.Ico N (2 * N - 1), trapGap N q p k) := by
      dsimp [Z_1]
      rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (Nat.zero_le N) (by omega)]
      rw [Nat.Ico_zero_eq_range]
    have h1_sub : 1 - (∑ k ∈ Finset.Ico N (2 * N - 1), trapGap N q p k) / Z_1 =
        (∑ k ∈ Finset.range N, trapGap N q p k) / Z_1 := by
      field_simp [ne_of_gt hZ1_pos]; linarith
    rw [h1_sub]
    have hnum1 : ∑ k ∈ Finset.range N, trapGap N q p k = ∑ k ∈ Finset.range N, rp ^ k :=
      Finset.sum_congr rfl (fun k hk => by
        have hkN := Finset.mem_range.mp hk
        unfold trapGap; simp [hkN, rp])
    -- Lower bound Z_1 by the last term k = 2N - 2:
    have hlast_mem : 2 * N - 2 ∈ Finset.range (2 * N - 1) := Finset.mem_range.mpr (by omega)
    have hZ1_ge : gammaParam p q ^ (N - 1) ≤ Z_1 := by
      have hs := Finset.single_le_sum (fun k _ => le_of_lt (hgap1_pos k)) hlast_mem
      have hlast_eq : trapGap N q p (2 * N - 2) = gammaParam p q ^ (N - 1) := by
        unfold trapGap
        have hnot : ¬ (2 * N - 2 < N) := by omega
        have e1 : 2 * N - 2 - N + 1 = N - 1 := by omega
        simp only [hnot, ↓reduceIte, e1]
        rw [← mul_pow]
        congr 1; unfold gammaParam
        field_simp [ne_of_gt hq0, ne_of_gt h1p]
      rwa [hlast_eq] at hs
    rw [hnum1]
    have h1 : (∑ k ∈ Finset.range N, rp ^ k) / Z_1 ≤
        ((1 - p) / (1 - 2 * p)) / gammaParam p q ^ (N - 1) := by
      calc (∑ k ∈ Finset.range N, rp ^ k) / Z_1
          ≤ (∑ k ∈ Finset.range N, rp ^ k) / gammaParam p q ^ (N - 1) :=
            div_le_div_of_nonneg_left
              (Finset.sum_nonneg (fun k _ => pow_nonneg (le_of_lt hrp_pos) k))
              (pow_pos hgam_pos _) hZ1_ge
        _ ≤ ((1 - p) / (1 - 2 * p)) / gammaParam p q ^ (N - 1) :=
            div_le_div_of_nonneg_right hgeom_rp_N (le_of_lt (pow_pos hgam_pos _))
    refine le_trans h1 (le_of_eq ?_)
    have hpowN : (gammaParam p q)⁻¹ ^ N =
        ((gammaParam p q)⁻¹ ^ (N - 1)) * (gammaParam p q)⁻¹ := by
      rw [← pow_succ, show N - 1 + 1 = N by omega]
    rw [hpowN, inv_pow]
    field_simp [ne_of_gt hgam_pos, ne_of_gt (pow_pos hgam_pos (N - 1)), ne_of_gt h12p]

  have hexp_eq : (gammaParam p q)⁻¹ ^ N =
      Real.exp (-E_HT_rand p q * ((2 * N : ℕ) : ℝ)) := by
    have harg : -E_HT_rand p q * ((2 * N : ℕ) : ℝ) =
        (N : ℕ) * (-(2 * E_HT_rand p q)) := by push_cast; ring
    rw [harg, Real.exp_natCast_mul, Real.exp_neg, exp_two_mul_E_HT hq0 hqp hp1]

  dsimp [R_inf]
  rw [herr0_eq, herr1_eq, hμ0_z0, hμ1_zM, ← hexp_eq]
  linarith

theorem outer_triangles_exact_capacity_proof (p q : ℝ)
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
  ⟨fun hq_half N hN => tsetlin_upper_triangle_bound hq_half hqp hp1 N hN,
   fun hp_half N hN => trap_lower_triangle_bound hq0 hqp hp_half N hN⟩

end CoverHellmanBandit
