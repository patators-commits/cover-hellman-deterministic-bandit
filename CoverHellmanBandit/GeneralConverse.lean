module

public import CoverHellmanBandit.CoreBound

@[expose] public section

/-!
# General Reducible / Multi-Recurrent (`Non-Unichain`) Deterministic Bandit Converse (`T4`)

Formalizes the unconditional non-unichain proof of `universal_strict_randomization_gap`:
- Outside the active symmetric wedge (`eta_wedge(p, q) = 0`), reduces directly to
  `universal_gauge_converse_proof` (`S ≥ 2`) and `R_inf = 1 / 2` (`S = 1`).
- Inside the active symmetric wedge (`0 < (1/4) E_HT_rand(p, q) - 2 σ_mid(p, q)`),
  decomposes `R_inf` over reachable closed recurrent classes `recClasses f s₀`, applies
  `irreducible_wedge_core_bound` on each recurrent class and `absorbing_wedge_core_bound`
  on the `(T + 2)`-state Green-reset bandit when `2 ≤ (recClasses f s₀).card`, and
  combines them via `(T + 2) + R_* ≤ S + 1`.
-/

namespace CoverHellmanBandit

set_option maxHeartbeats 600000

/-! ### Reachable Recurrent Classes and Reachable Transient States -/

noncomputable def reachRecSet {S : ℕ} (f : TransRule S) (s₀ : Fin S) : Finset (Fin S) :=
  open Classical in Finset.univ.filter (fun u => decide (Reach f s₀ u ∧ IsRec f u))

noncomputable def recClasses {S : ℕ} (f : TransRule S) (s₀ : Fin S) :
    Finset (Finset (Fin S)) :=
  (reachRecSet f s₀).image (recClass f)

noncomputable def transReachSet {S : ℕ} (f : TransRule S) (s₀ : Fin S) : Finset (Fin S) :=
  open Classical in Finset.univ.filter (fun u => decide (Reach f s₀ u ∧ ¬ IsRec f u))

lemma mem_reachRecSet_iff {S : ℕ} (f : TransRule S) (s₀ u : Fin S) :
    u ∈ reachRecSet f s₀ ↔ Reach f s₀ u ∧ IsRec f u := by
  classical
  simp [reachRecSet]

lemma mem_transReachSet_iff {S : ℕ} (f : TransRule S) (s₀ u : Fin S) :
    u ∈ transReachSet f s₀ ↔ Reach f s₀ u ∧ ¬ IsRec f u := by
  classical
  simp [transReachSet]

lemma recClasses_nonempty {S : ℕ} (f : TransRule S) (s₀ : Fin S) :
    (recClasses f s₀).Nonempty := by
  obtain ⟨w, hsw, hw_rec⟩ := exists_rec_reachable f s₀
  exact ⟨recClass f w,
    Finset.mem_image.mpr ⟨w, (mem_reachRecSet_iff f s₀ w).mpr ⟨hsw, hw_rec⟩, rfl⟩⟩

lemma recClasses_props {S : ℕ} (f : TransRule S) (s₀ : Fin S) :
    (∀ R ∈ recClasses f s₀, R.Nonempty ∧ R ⊆ reachRecSet f s₀ ∧
      (∀ u ∈ R, ∀ b, f u b ∈ R) ∧ (∀ u ∈ R, ∀ v ∈ R, Reach f u v)) ∧
    (∀ R₁ ∈ recClasses f s₀, ∀ R₂ ∈ recClasses f s₀, R₁ ≠ R₂ → Disjoint R₁ R₂) ∧
    (recClasses f s₀).biUnion id = reachRecSet f s₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨u₀, hu₀_mem, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨hreach₀, hrec₀⟩ := (mem_reachRecSet_iff f s₀ u₀).mp hu₀_mem
    refine ⟨⟨u₀, (mem_recClass_iff f u₀ u₀).mpr Relation.ReflTransGen.refl⟩, ?_, ?_, ?_⟩
    · intro v hv
      have huv := (mem_recClass_iff f u₀ v).mp hv
      exact (mem_reachRecSet_iff f s₀ v).mpr ⟨hreach₀.trans huv, (isRec_of_reach hrec₀ huv).1⟩
    · intro u hu b; exact recClass_closed hrec₀ hu b
    · intro u hu v hv
      have hu' := (mem_recClass_iff f u₀ u).mp hu
      have hv' := (mem_recClass_iff f u₀ v).mp hv
      exact (hrec₀ u hu').trans hv'
  · intro R₁ hR₁ R₂ hR₂ hne
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hR₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hR₂
    have hr₁ := ((mem_reachRecSet_iff f s₀ u₁).mp hu₁).2
    have hr₂ := ((mem_reachRecSet_iff f s₀ u₂).mp hu₂).2
    rcases recClass_eq_or_disjoint hr₁ hr₂ with heq | hd
    · exact absurd heq hne
    · exact hd
  · ext v
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨R, hR, hvR⟩
      obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hR
      obtain ⟨hreach₀, hrec₀⟩ := (mem_reachRecSet_iff f s₀ u₀).mp hu₀
      have huv := (mem_recClass_iff f u₀ v).mp hvR
      exact (mem_reachRecSet_iff f s₀ v).mpr ⟨hreach₀.trans huv, (isRec_of_reach hrec₀ huv).1⟩
    · intro hv
      exact ⟨recClass f v, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
        (mem_recClass_iff f v v).mpr Relation.ReflTransGen.refl⟩

lemma sum_over_recClasses {S : ℕ} (f : TransRule S) (s₀ : Fin S) (g : Fin S → ℝ)
    (htr0 : ∀ i ∈ transSet f, g i = 0)
    (hunr0 : ∀ i : Fin S, ¬ Reach f s₀ i → g i = 0) :
    ∑ i : Fin S, g i = ∑ R ∈ recClasses f s₀, ∑ i ∈ R, g i := by
  obtain ⟨_, hdisj, hbi⟩ := recClasses_props f s₀
  have hsub : ∑ i : Fin S, g i = ∑ i ∈ reachRecSet f s₀, g i := by
    rw [← Finset.sum_subset (Finset.subset_univ (reachRecSet f s₀))]
    intro x _ hx
    rw [mem_reachRecSet_iff] at hx
    by_cases hr : Reach f s₀ x
    · have hnot_rec : ¬ IsRec f x := fun hrec => hx ⟨hr, hrec⟩
      exact htr0 x ((mem_transSet_iff f x).mpr hnot_rec)
    · exact hunr0 x hr
  rw [hsub, ← hbi, Finset.sum_biUnion]
  · rfl
  · intro R₁ hR₁ R₂ hR₂ hne; exact hdisj R₁ hR₁ R₂ hR₂ hne

lemma hitProb_pos_of_mem_recClasses {S : ℕ} (f : TransRule S) {θ : Fin S → ℝ} {m : ℝ}
    (hm_pos : 0 < m) (hm_lo : ∀ i, m ≤ θ i) (hm_hi : ∀ i, m ≤ 1 - θ i)
    (s₀ : Fin S) {R : Finset (Fin S)} (hR : R ∈ recClasses f s₀) :
    0 < hitProb f θ s₀ R := by
  have hm0 : 0 ≤ m := le_of_lt hm_pos
  have h0_le : ∀ i, 0 ≤ θ i := fun i => le_trans hm0 (hm_lo i)
  have h1_le : ∀ i, θ i ≤ 1 := fun i => by linarith [hm0, hm_hi i]
  obtain ⟨hprops, _, _⟩ := recClasses_props f s₀
  obtain ⟨_, _, hclosed, _⟩ := hprops R hR
  obtain ⟨u₀, hu₀_mem, rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨hreach₀, _⟩ := (mem_reachRecSet_iff f s₀ u₀).mp hu₀_mem
  obtain ⟨bs, hbs⟩ := (reach_iff_exists_runBits f s₀ u₀).mp hreach₀
  have hu₀_in : u₀ ∈ recClass f u₀ := (mem_recClass_iff f u₀ u₀).mpr Relation.ReflTransGen.refl
  have hinit_nn : ∀ i : Fin S, 0 ≤ initDist s₀ i := by
    intro i; unfold initDist; split_ifs <;> norm_num
  have hpath := iterate_banditStep_runBits_lower f hm0 hm_lo hm_hi bs s₀ (initDist s₀) hinit_nn
  have hinit_s0 : initDist s₀ s₀ = 1 := by simp [initDist]
  rw [hinit_s0, mul_one, hbs] at hpath
  change m ^ bs.length ≤ distAt f θ s₀ bs.length u₀ at hpath
  have hm_pow : 0 < m ^ bs.length := pow_pos hm_pos _
  have hsum_L_pos : 0 < ∑ u ∈ recClass f u₀, distAt f θ s₀ bs.length u := by
    have hs := Finset.single_le_sum (fun u _ => distAt_nonneg f h0_le h1_le s₀ bs.length u) hu₀_in
    linarith
  have hmono : Monotone (fun t => ∑ u ∈ recClass f u₀, distAt f θ s₀ t u) := by
    refine monotone_nat_of_le_succ (fun t => ?_)
    simp_rw [distAt_succ]
    exact closed_mass_monotone f h0_le h1_le hclosed (distAt_nonneg f h0_le h1_le s₀ t)
  have hge := ge_of_tendsto (hitProb_tendsto f h0_le h1_le s₀ hclosed)
    (Filter.eventually_atTop.mpr ⟨bs.length, fun t ht => hmono ht⟩)
  linarith

/-! ### Per-Class Stationary Error Lower Bound in the Active Wedge -/

lemma per_class_wedge_error_lower {S : ℕ} {f : TransRule S} {e : ArmRule S} {p q : ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hwedge : 0 < (1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q)
    (s₀ : Fin S) {μ0 μ1 : Fin S → ℝ}
    (hstat0 : IsStationary f (armBias0 p q e) μ0) (htr0 : ∀ i ∈ transSet f, μ0 i = 0)
    (hrec0 : ∀ u₀, IsRec f u₀ →
      ∑ u ∈ recClass f u₀, μ0 u = hitProb f (armBias0 p q e) s₀ (recClass f u₀))
    (hstat1 : IsStationary f (armBias1 p q e) μ1) (htr1 : ∀ i ∈ transSet f, μ1 i = 0)
    (hrec1 : ∀ u₀, IsRec f u₀ →
      ∑ u ∈ recClass f u₀, μ1 u = hitProb f (armBias1 p q e) s₀ (recClass f u₀))
    {R : Finset (Fin S)} (hR : R ∈ recClasses f s₀) :
    min (hitProb f (armBias0 p q e) s₀ R) (hitProb f (armBias1 p q e) s₀ R) *
      ((c0_TAB p q / (R.card : ℝ)) *
        Real.exp (-(E_HT_rand p q - eta_wedge p q) * (R.card : ℝ))) ≤
      (1 / 2 : ℝ) *
        ((∑ u ∈ R, if e u = false then μ0 u else 0) +
         (∑ u ∈ R, if e u = true then μ1 u else 0)) := by
  have hm_pos := minParam_pos hq0 hqp hp1
  have ha_pos := hitProb_pos_of_mem_recClasses f hm_pos
    (fun i => (armBias0_bounds hq0 hqp hp1 e i).1)
    (fun i => (armBias0_bounds hq0 hqp hp1 e i).2.1) s₀ hR
  have hb_pos := hitProb_pos_of_mem_recClasses f hm_pos
    (fun i => (armBias1_bounds hq0 hqp hp1 e i).1)
    (fun i => (armBias1_bounds hq0 hqp hp1 e i).2.1) s₀ hR
  obtain ⟨hprops, _, _⟩ := recClasses_props f s₀
  obtain ⟨hR_ne, _, hclosed, hsc⟩ := hprops R hR
  obtain ⟨u₀, hu₀_mem, hR_eq⟩ := Finset.mem_image.mp hR
  have hu₀_rec : IsRec f u₀ := ((mem_reachRecSet_iff f s₀ u₀).mp hu₀_mem).2
  have hsum_R0 : ∑ u ∈ R, μ0 u = hitProb f (armBias0 p q e) s₀ R := by
    rw [← hR_eq]; exact hrec0 u₀ hu₀_rec
  have hsum_R1 : ∑ u ∈ R, μ1 u = hitProb f (armBias1 p q e) s₀ R := by
    rw [← hR_eq]; exact hrec1 u₀ hu₀_rec
  have hcard1 : 1 ≤ R.card := Finset.card_pos.mpr hR_ne
  have hirr_sub := subMachine_irreducible hclosed hsc
  set eqv := R.equivFin
  set aR := hitProb f (armBias0 p q e) s₀ R
  set bR := hitProb f (armBias1 p q e) s₀ R
  set μ0_sub : Fin R.card → ℝ := fun i => μ0 (eqv.symm i).1 / aR
  set μ1_sub : Fin R.card → ℝ := fun i => μ1 (eqv.symm i).1 / bR
  have hsum_e : ∀ ν : Fin S → ℝ, ∑ i : Fin R.card, ν (eqv.symm i).1 = ∑ u ∈ R, ν u := by
    intro ν; rw [← Finset.sum_attach R]
    exact Equiv.sum_comp eqv.symm (fun u : {u // u ∈ R} => ν u.1)
  have hinv0_raw : banditStep (subMachine f R hclosed) (armBias0 p q (subArm e R))
      (fun i => μ0 (eqv.symm i).1) = fun i => μ0 (eqv.symm i).1 := by
    subst hR_eq
    rw [← subBias_armBias0]
    exact subMachine_banditStep_restrict hstat0.2.2 htr0 hu₀_rec
  have hinv1_raw : banditStep (subMachine f R hclosed) (armBias1 p q (subArm e R))
      (fun i => μ1 (eqv.symm i).1) = fun i => μ1 (eqv.symm i).1 := by
    subst hR_eq
    rw [← subBias_armBias1]
    exact subMachine_banditStep_restrict hstat1.2.2 htr1 hu₀_rec
  have hstat0_sub : IsStationary (subMachine f R hclosed) (armBias0 p q (subArm e R)) μ0_sub := by
    refine ⟨fun i => div_nonneg (hstat0.1 _) (le_of_lt ha_pos), ?_, ?_⟩
    · dsimp [μ0_sub]; rw [← Finset.sum_div, hsum_e, hsum_R0, div_self (ne_of_gt ha_pos)]
    · ext j; have hj := congr_fun hinv0_raw j
      dsimp [μ0_sub] at hj ⊢; unfold banditStep at hj ⊢
      have : ∑ i : Fin R.card, (μ0 (eqv.symm i).1 / aR) *
          ((if subMachine f R hclosed i true = j then armBias0 p q (subArm e R) i else 0) +
           (if subMachine f R hclosed i false = j then 1 - armBias0 p q (subArm e R) i else 0)) =
          (∑ i : Fin R.card, μ0 (eqv.symm i).1 *
            ((if subMachine f R hclosed i true = j then armBias0 p q (subArm e R) i else 0) +
             (if subMachine f R hclosed i false = j then
               1 - armBias0 p q (subArm e R) i else 0))) / aR := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this, hj]
  have hstat1_sub : IsStationary (subMachine f R hclosed) (armBias1 p q (subArm e R)) μ1_sub := by
    refine ⟨fun i => div_nonneg (hstat1.1 _) (le_of_lt hb_pos), ?_, ?_⟩
    · dsimp [μ1_sub]; rw [← Finset.sum_div, hsum_e, hsum_R1, div_self (ne_of_gt hb_pos)]
    · ext j; have hj := congr_fun hinv1_raw j
      dsimp [μ1_sub] at hj ⊢; unfold banditStep at hj ⊢
      have : ∑ i : Fin R.card, (μ1 (eqv.symm i).1 / bR) *
          ((if subMachine f R hclosed i true = j then armBias1 p q (subArm e R) i else 0) +
           (if subMachine f R hclosed i false = j then 1 - armBias1 p q (subArm e R) i else 0)) =
          (∑ i : Fin R.card, μ1 (eqv.symm i).1 *
            ((if subMachine f R hclosed i true = j then armBias1 p q (subArm e R) i else 0) +
             (if subMachine f R hclosed i false = j then
               1 - armBias1 p q (subArm e R) i else 0))) / bR := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this, hj]
  have hcore := irreducible_wedge_core_bound hq0 hqp hp1 hwedge hcard1 hirr_sub
    hstat0_sub hstat1_sub
  set PR := (1 / 2 : ℝ) * (((∑ u ∈ R, if e u = false then μ0 u else 0) / aR) +
                           ((∑ u ∈ R, if e u = true then μ1 u else 0) / bR))
  have hopt_le_PR : optStatError μ0_sub μ1_sub ≤ PR := by
    unfold optStatError; dsimp [PR]
    have h1 : (∑ u ∈ R, if e u = false then μ0 u else 0) / aR =
        ∑ i : Fin R.card, if e (eqv.symm i).1 = false then μ0_sub i else 0 := by
      rw [← hsum_e (fun u => if e u = false then μ0 u else 0), Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_); dsimp [μ0_sub]; split_ifs <;> simp
    have h2 : (∑ u ∈ R, if e u = true then μ1 u else 0) / bR =
        ∑ i : Fin R.card, if e (eqv.symm i).1 = true then μ1_sub i else 0 := by
      rw [← hsum_e (fun u => if e u = true then μ1 u else 0), Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_); dsimp [μ1_sub]; split_ifs <;> simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_)) (by norm_num)
    cases hd : e (eqv.symm i).1 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact min_le_left _ _
    | true => simp only [Bool.true_eq_false, ↓reduceIte, zero_add]; exact min_le_right _ _
  have hPR_to_err : min aR bR * PR ≤
      (1 / 2 : ℝ) *
        ((∑ u ∈ R, if e u = false then μ0 u else 0) +
         (∑ u ∈ R, if e u = true then μ1 u else 0)) := by
    dsimp [PR]
    set X0 := ∑ u ∈ R, if e u = false then μ0 u else 0
    set X1 := ∑ u ∈ R, if e u = true then μ1 u else 0
    have hX0_nn : 0 ≤ X0 := Finset.sum_nonneg (fun u _ => by split_ifs <;> linarith [hstat0.1 u])
    have hX1_nn : 0 ≤ X1 := Finset.sum_nonneg (fun u _ => by split_ifs <;> linarith [hstat1.1 u])
    have hm_a : min aR bR * (X0 / aR) ≤ X0 := by
      calc min aR bR * (X0 / aR) ≤ aR * (X0 / aR) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg hX0_nn (le_of_lt ha_pos))
        _ = X0 := mul_div_cancel₀ _ (ne_of_gt ha_pos)
    have hm_b : min aR bR * (X1 / bR) ≤ X1 := by
      calc min aR bR * (X1 / bR) ≤ bR * (X1 / bR) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg hX1_nn (le_of_lt hb_pos))
        _ = X1 := mul_div_cancel₀ _ (ne_of_gt hb_pos)
    linarith
  have hmin_nn : 0 ≤ min aR bR := le_min (le_of_lt ha_pos) (le_of_lt hb_pos)
  exact le_trans (mul_le_mul_of_nonneg_left (le_trans hcore hopt_le_PR) hmin_nn) hPR_to_err

/-! ### Two-Absorber Green-Reset Collapse when `2 ≤ (recClasses f s₀).card` -/

lemma s0_mem_transReach_of_two_classes {S : ℕ} {f : TransRule S} {s₀ : Fin S}
    (hcard2 : 2 ≤ (recClasses f s₀).card) :
    s₀ ∈ transReachSet f s₀ := by
  rw [mem_transReachSet_iff]
  refine ⟨Relation.ReflTransGen.refl, fun hrec => ?_⟩
  have hsub : recClasses f s₀ ⊆ {recClass f s₀} := by
    intro R hR
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨hsu, _⟩ := (mem_reachRecSet_iff f s₀ u).mp hu
    rw [Finset.mem_singleton]
    exact (isRec_of_reach hrec hsu).2
  have hc := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hc
  omega

lemma reach_stays_in_transReach {S : ℕ} {f : TransRule S} {s₀ u v : Fin S}
    (hsu : Reach f s₀ u) (huv : Reach f u v) (hv_tr : v ∈ transReachSet f s₀) :
    u ∈ transReachSet f s₀ := by
  rw [mem_transReachSet_iff] at hv_tr ⊢
  refine ⟨hsu, fun hu_rec => hv_tr.2 (isRec_of_reach hu_rec huv).1⟩

lemma distAt_succ_on_transReach {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (s₀ : Fin S)
    (t : ℕ) {u : Fin S} (hu : u ∈ transReachSet f s₀) :
    distAt f θ s₀ (t + 1) u =
      ∑ v ∈ transReachSet f s₀, distAt f θ s₀ t v *
        ((if f v true = u then θ v else 0) + (if f v false = u then 1 - θ v else 0)) := by
  rw [distAt_succ]
  unfold banditStep
  rw [← Finset.sum_subset (Finset.subset_univ (transReachSet f s₀))]
  intro v _ hv_not
  by_cases hrv : Reach f s₀ v
  · have hv_rec : IsRec f v := by
      by_contra hnr
      exact hv_not ((mem_transReachSet_iff f s₀ v).mpr ⟨hrv, hnr⟩)
    have hne1 : f v true ≠ u := fun h =>
      ((mem_transReachSet_iff f s₀ u).mp hu).2 (h ▸ (isRec_step hv_rec true).1)
    have hne0 : f v false ≠ u := fun h =>
      ((mem_transReachSet_iff f s₀ u).mp hu).2 (h ▸ (isRec_step hv_rec false).1)
    simp [hne1, hne0]
  · rw [distAt_eq_zero_of_not_reach f θ s₀ t hrv, zero_mul]

lemma class_mass_step_diff {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (s₀ : Fin S)
    (t : ℕ) {R : Finset (Fin S)} (hR : R ∈ recClasses f s₀) :
    (∑ w ∈ R, distAt f θ s₀ (t + 1) w) - (∑ w ∈ R, distAt f θ s₀ t w) =
      ∑ v ∈ transReachSet f s₀, distAt f θ s₀ t v *
        ((if f v true ∈ R then θ v else 0) + (if f v false ∈ R then 1 - θ v else 0)) := by
  obtain ⟨hprops, hdisj, _⟩ := recClasses_props f s₀
  obtain ⟨_, hR_sub, hclosed, _⟩ := hprops R hR
  simp_rw [distAt_succ]
  unfold banditStep
  rw [Finset.sum_comm]
  have hinner : ∀ v : Fin S,
      (∑ w ∈ R, distAt f θ s₀ t v *
        ((if f v true = w then θ v else 0) + (if f v false = w then 1 - θ v else 0))) =
      distAt f θ s₀ t v *
        ((if f v true ∈ R then θ v else 0) + (if f v false ∈ R then 1 - θ v else 0)) := by
    intro v
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    have s1 : (∑ w ∈ R, if f v true = w then θ v else 0) = if f v true ∈ R then θ v else 0 := by
      by_cases hc : f v true ∈ R
      · simp only [hc, ↓reduceIte]; rw [Finset.sum_eq_single (f v true)]
        · simp
        · intro w _ hne; simp [Ne.symm hne]
        · intro hn; exact absurd hc hn
      · simp only [hc, ↓reduceIte]; refine Finset.sum_eq_zero (fun w hw => ?_)
        have hne : f v true ≠ w := fun h => hc (h ▸ hw); simp [hne]
    have s0 : (∑ w ∈ R, if f v false = w then 1 - θ v else 0) =
        if f v false ∈ R then 1 - θ v else 0 := by
      by_cases hc : f v false ∈ R
      · simp only [hc, ↓reduceIte]; rw [Finset.sum_eq_single (f v false)]
        · simp
        · intro w _ hne; simp [Ne.symm hne]
        · intro hn; exact absurd hc hn
      · simp only [hc, ↓reduceIte]; refine Finset.sum_eq_zero (fun w hw => ?_)
        have hne : f v false ≠ w := fun h => hc (h ▸ hw); simp [hne]
    rw [s1, s0]
  simp_rw [hinner]
  have hdisj_R_tr : Disjoint R (transReachSet f s₀) := by
    rw [Finset.disjoint_left]
    intro x hxR hxtr
    exact ((mem_transReachSet_iff f s₀ x).mp hxtr).2
      ((mem_reachRecSet_iff f s₀ x).mp (hR_sub hxR)).2
  have hsum_univ : (∑ v : Fin S, distAt f θ s₀ t v *
      ((if f v true ∈ R then θ v else 0) + (if f v false ∈ R then 1 - θ v else 0))) =
      (∑ v ∈ R ∪ transReachSet f s₀, distAt f θ s₀ t v *
        ((if f v true ∈ R then θ v else 0) + (if f v false ∈ R then 1 - θ v else 0))) := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro v _ hv_not
    rw [Finset.mem_union, not_or] at hv_not
    by_cases hrv : Reach f s₀ v
    · have hv_rec : IsRec f v := by
        by_contra hnr
        exact hv_not.2 ((mem_transReachSet_iff f s₀ v).mpr ⟨hrv, hnr⟩)
      have hv_class_mem : recClass f v ∈ recClasses f s₀ :=
        Finset.mem_image.mpr ⟨v, (mem_reachRecSet_iff f s₀ v).mpr ⟨hrv, hv_rec⟩, rfl⟩
      have hne_class : recClass f v ≠ R := fun heq =>
        hv_not.1 (by rw [← heq, mem_recClass_iff]; exact Relation.ReflTransGen.refl)
      have hdisj_vR := hdisj _ hv_class_mem R hR hne_class
      have hn1 : f v true ∉ R := Finset.disjoint_left.mp hdisj_vR (isRec_step hv_rec true).2
      have hn0 : f v false ∉ R := Finset.disjoint_left.mp hdisj_vR (isRec_step hv_rec false).2
      simp [hn1, hn0]
    · rw [distAt_eq_zero_of_not_reach f θ s₀ t hrv, zero_mul]
  rw [hsum_univ, Finset.sum_union hdisj_R_tr]
  have hR_keep : (∑ v ∈ R, distAt f θ s₀ t v *
      ((if f v true ∈ R then θ v else 0) + (if f v false ∈ R then 1 - θ v else 0))) =
      ∑ v ∈ R, distAt f θ s₀ t v := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    simp [hclosed v hv true, hclosed v hv false]
  rw [hR_keep]; ring

lemma mem_transReach_of_reach_not_rec {S : ℕ} {f : TransRule S} {s₀ v : Fin S}
    (hrv : Reach f s₀ v) (hrec : ¬ IsRec f v) :
    v ∈ transReachSet f s₀ :=
  (mem_transReachSet_iff f s₀ v).mpr ⟨hrv, hrec⟩

lemma reach_step_of_mem_transReach {S : ℕ} {f : TransRule S} {s₀ u : Fin S}
    (hu : u ∈ transReachSet f s₀) (b : Bool) :
    Reach f s₀ (f u b) :=
  Relation.ReflTransGen.tail ((mem_transReachSet_iff f s₀ u).mp hu).1
    (by cases b <;> simp)

lemma two_absorber_wedge_hit_bound {S : ℕ} (hS : 1 ≤ S)
    {f : TransRule S} {e : ArmRule S} {p q : ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hwedge : 0 < (1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q)
    (s₀ : Fin S) (hcard2 : 2 ≤ (recClasses f s₀).card)
    (hsum_hit0 : ∑ R ∈ recClasses f s₀, hitProb f (armBias0 p q e) s₀ R = 1)
    (hsum_hit1 : ∑ R ∈ recClasses f s₀, hitProb f (armBias1 p q e) s₀ R = 1) :
    let T := (transReachSet f s₀).card
    (c0_TAB p q / ((T + 2 : ℕ) : ℝ)) *
      Real.exp (-(E_HT_rand p q - eta_wedge p q) * ((T + 2 : ℕ) : ℝ)) ≤
      (1 / 2 : ℝ) * ∑ R ∈ recClasses f s₀,
        min (hitProb f (armBias0 p q e) s₀ R) (hitProb f (armBias1 p q e) s₀ R) := by
  classical
  dsimp only
  set Tr := transReachSet f s₀
  set T := Tr.card
  set N_abs := T + 2
  set θ0 := armBias0 p q e
  set θ1 := armBias1 p q e
  set P_hit := (1 / 2 : ℝ) * ∑ R ∈ recClasses f s₀, min (hitProb f θ0 s₀ R) (hitProb f θ1 s₀ R)
  have hN_abs1 : 1 ≤ N_abs := by omega
  have hN_abs2 : 2 ≤ N_abs := by omega
  by_cases hP_large : 1 / (2 * (N_abs : ℝ)) ≤ P_hit
  · exact trivial_large_error_TAB hq0 hqp hp1 hN_abs1 hP_large
  · have hP_lt : P_hit < 1 / (2 * (N_abs : ℝ)) := lt_of_not_ge hP_large
    have hs₀_tr : s₀ ∈ Tr := s0_mem_transReach_of_two_classes hcard2
    have hT1 : 1 ≤ T := Finset.card_pos.mpr ⟨s₀, hs₀_tr⟩
    have hN_ge3 : (3 : ℝ) ≤ (N_abs : ℝ) := by exact_mod_cast (by omega : 3 ≤ N_abs)
    have h2P_lt1 : 2 * P_hit < 1 / 2 := by
      have : 1 / (2 * (N_abs : ℝ)) ≤ 1 / 6 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith

    set J0 := (recClasses f s₀).filter (fun R => hitProb f θ1 s₀ R ≤ hitProb f θ0 s₀ R)
    set J1 := (recClasses f s₀).filter (fun R => ¬ hitProb f θ1 s₀ R ≤ hitProb f θ0 s₀ R)
    have hJ0_J1_union : ∀ g : Finset (Fin S) → ℝ,
        (∑ R ∈ J0, g R) + (∑ R ∈ J1, g R) = ∑ R ∈ recClasses f s₀, g R := fun g =>
      Finset.sum_filter_add_sum_filter_not (recClasses f s₀)
        (fun R => hitProb f θ1 s₀ R ≤ hitProb f θ0 s₀ R) g
    have h2P_eq : 2 * P_hit = (∑ R ∈ J1, hitProb f θ0 s₀ R) + (∑ R ∈ J0, hitProb f θ1 s₀ R) := by
      have hmin_split := (hJ0_J1_union (fun R => min (hitProb f θ0 s₀ R) (hitProb f θ1 s₀ R))).symm
      have hs1 : ∑ R ∈ J0, min (hitProb f θ0 s₀ R) (hitProb f θ1 s₀ R) =
          ∑ R ∈ J0, hitProb f θ1 s₀ R :=
        Finset.sum_congr rfl (fun R hR => min_eq_right (Finset.mem_filter.mp hR).2)
      have hs2 : ∑ R ∈ J1, min (hitProb f θ0 s₀ R) (hitProb f θ1 s₀ R) =
          ∑ R ∈ J1, hitProb f θ0 s₀ R :=
        Finset.sum_congr rfl (fun R hR =>
          min_eq_left (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hR).2)))
      dsimp [P_hit]; linarith
    have hm_pos := minParam_pos hq0 hqp hp1
    have ha_nn : ∀ R ∈ recClasses f s₀, 0 ≤ hitProb f θ0 s₀ R := fun R hR =>
      le_of_lt (hitProb_pos_of_mem_recClasses f hm_pos
        (fun i => (armBias0_bounds hq0 hqp hp1 e i).1)
        (fun i => (armBias0_bounds hq0 hqp hp1 e i).2.1) s₀ hR)
    have hb_nn : ∀ R ∈ recClasses f s₀, 0 ≤ hitProb f θ1 s₀ R := fun R hR =>
      le_of_lt (hitProb_pos_of_mem_recClasses f hm_pos
        (fun i => (armBias1_bounds hq0 hqp hp1 e i).1)
        (fun i => (armBias1_bounds hq0 hqp hp1 e i).2.1) s₀ hR)
    have hJ1_a_nn : 0 ≤ ∑ R ∈ J1, hitProb f θ0 s₀ R :=
      Finset.sum_nonneg (fun R hR => ha_nn R (Finset.filter_subset _ _ hR))
    have hJ0_b_nn : 0 ≤ ∑ R ∈ J0, hitProb f θ1 s₀ R :=
      Finset.sum_nonneg (fun R hR => hb_nn R (Finset.filter_subset _ _ hR))

    have hJ0_ne : J0.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0_all := hJ0_J1_union (hitProb f θ0 s₀)
      rw [hempty, Finset.sum_empty, zero_add, hsum_hit0] at h0_all
      linarith
    have hJ1_ne : J1.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1_all := hJ0_J1_union (hitProb f θ1 s₀)
      rw [hempty, Finset.sum_empty, add_zero, hsum_hit1] at h1_all
      linarith

    let ResetType := {u : Fin S // u ∈ Tr} ⊕ Bool
    have hcard_res : Fintype.card ResetType = N_abs := by
      dsimp [ResetType, N_abs, T]
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool]
    set eRes : ResetType ≃ Fin N_abs := Fintype.equivFinOfCardEq hcard_res
    let s₀_res : ResetType := Sum.inl ⟨s₀, hs₀_tr⟩
    let toRes : ∀ (v : Fin S), Reach f s₀ v → ResetType := fun v hrv =>
      if hrec : IsRec f v then
        Sum.inr (decide (recClass f v ∈ J0))
      else
        Sum.inl ⟨v, mem_transReach_of_reach_not_rec hrv hrec⟩
    let resetTrans : ResetType → Bool → ResetType
      | Sum.inr _, _ => s₀_res
      | Sum.inl u, b => toRes (f u.1 b) (reach_step_of_mem_transReach u.2 b)
    let resetArm : ResetType → Bool
      | Sum.inr _ => false
      | Sum.inl u => e u.1
    let f_reset : TransRule N_abs := fun i b => eRes (resetTrans (eRes.symm i) b)
    let e_reset : ArmRule N_abs := fun i => resetArm (eRes.symm i)
    let wReset : (Fin S → ℝ) → ResetType → ℝ := fun θ x =>
      match x with
      | Sum.inl u => greenMeasure f θ s₀ u.1
      | Sum.inr false => ∑ R ∈ J1, hitProb f θ s₀ R
      | Sum.inr true => ∑ R ∈ J0, hitProb f θ s₀ R
    let w_res : (Fin S → ℝ) → Fin N_abs → ℝ := fun θ i => wReset θ (eRes.symm i)

    have hinv_res : ∀ (θ : Fin S → ℝ) (θ_res : Fin N_abs → ℝ),
        (∀ i, minParam p q ≤ θ i) → (∀ i, minParam p q ≤ 1 - θ i) →
        (∀ u : {u // u ∈ Tr}, θ_res (eRes (Sum.inl u)) = θ u.1) →
        (∑ R ∈ recClasses f s₀, hitProb f θ s₀ R = 1) →
        banditStep f_reset θ_res (w_res θ) = w_res θ := by
      intro θ θ_res hm_lo hm_hi hθ_match hsum_hit
      have h0_le : ∀ i, 0 ≤ θ i := fun i => le_trans (le_of_lt hm_pos) (hm_lo i)
      have h1_le : ∀ i, θ i ≤ 1 := fun i => by linarith [hm_pos, hm_hi i]
      ext j
      set y := eRes.symm j
      have hj_eq : j = eRes y := (Equiv.apply_symm_apply eRes j).symm
      change banditStep f_reset θ_res (w_res θ) j = wReset θ y
      rw [hj_eq]
      unfold banditStep
      have hcomp := Equiv.sum_comp eRes.symm (fun x : ResetType =>
        wReset θ x *
          ((if eRes (resetTrans x true) = eRes y then θ_res (eRes x) else 0) +
           (if eRes (resetTrans x false) = eRes y then 1 - θ_res (eRes x) else 0)))
      dsimp [f_reset, w_res]
      simp_rw [Equiv.apply_symm_apply] at hcomp
      rw [hcomp]
      simp_rw [eRes.apply_eq_iff_eq]
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      rcases y with ⟨u₀, hu₀⟩ | b_abs
      · have hinr_eq : ∀ b_r : Bool,
            ((if s₀_res = Sum.inl ⟨u₀, hu₀⟩ then θ_res (eRes (Sum.inr b_r)) else 0) +
             (if s₀_res = Sum.inl ⟨u₀, hu₀⟩ then 1 - θ_res (eRes (Sum.inr b_r)) else 0)) =
            initDist s₀ u₀ := by
          intro b_r; dsimp [s₀_res, initDist]
          by_cases heq : u₀ = s₀
          · subst heq; simp only [↓reduceIte]; ring
          · have hne : (Sum.inl ⟨s₀, hs₀_tr⟩ : ResetType) ≠ Sum.inl ⟨u₀, hu₀⟩ := by
              intro h; apply heq; exact (Subtype.ext_iff.mp (Sum.inl.inj h)).symm
            simp [heq, hne]
        change (∑ x : {u // u ∈ Tr}, greenMeasure f θ s₀ x.1 *
            ((if resetTrans (Sum.inl x) true = Sum.inl ⟨u₀, hu₀⟩ then
                θ_res (eRes (Sum.inl x)) else 0) +
             (if resetTrans (Sum.inl x) false = Sum.inl ⟨u₀, hu₀⟩ then
                1 - θ_res (eRes (Sum.inl x)) else 0))) +
          ((∑ R ∈ J0, hitProb f θ s₀ R) * _ + (∑ R ∈ J1, hitProb f θ s₀ R) * _) =
          greenMeasure f θ s₀ u₀
        rw [hinr_eq true, hinr_eq false, ← add_mul, hJ0_J1_union, hsum_hit, one_mul]
        simp_rw [hθ_match]
        have htrans_match : ∀ (x : {u // u ∈ Tr}) (b : Bool),
            (resetTrans (Sum.inl x) b = Sum.inl ⟨u₀, hu₀⟩) ↔ (f x.1 b = u₀) := by
          intro x b; dsimp [resetTrans, toRes]
          by_cases hrec_v : IsRec f (f x.1 b)
          · simp only [hrec_v, ↓reduceDIte, reduceCtorEq, false_iff]
            intro h; rw [h] at hrec_v
            exact ((mem_transReachSet_iff f s₀ u₀).mp hu₀).2 hrec_v
          · simp only [hrec_v, ↓reduceDIte]
            exact ⟨fun h => Subtype.ext_iff.mp (Sum.inl.inj h),
              fun h => congrArg Sum.inl (Subtype.ext h)⟩
        simp_rw [htrans_match]
        have hsum_tr_u0 : (∑ x : {u // u ∈ Tr}, greenMeasure f θ s₀ x.1 *
            ((if f x.1 true = u₀ then θ x.1 else 0) +
             (if f x.1 false = u₀ then 1 - θ x.1 else 0))) =
            ∑ v ∈ Tr, greenMeasure f θ s₀ v *
              ((if f v true = u₀ then θ v else 0) + (if f v false = u₀ then 1 - θ v else 0)) := by
          rw [← Finset.sum_attach Tr (fun v => greenMeasure f θ s₀ v *
            ((if f v true = u₀ then θ v else 0) + (if f v false = u₀ then 1 - θ v else 0)))]
          exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
        rw [hsum_tr_u0]
        have hfin_K : ∀ K : ℕ,
            (∑ v ∈ Tr, (∑ t ∈ Finset.range K, distAt f θ s₀ t v) *
              ((if f v true = u₀ then θ v else 0) + (if f v false = u₀ then 1 - θ v else 0))) +
              initDist s₀ u₀ =
            ∑ t ∈ Finset.range (K + 1), distAt f θ s₀ t u₀ := by
          intro K
          have hswap : (∑ v ∈ Tr, (∑ t ∈ Finset.range K, distAt f θ s₀ t v) *
              ((if f v true = u₀ then θ v else 0) + (if f v false = u₀ then 1 - θ v else 0))) =
              ∑ t ∈ Finset.range K, distAt f θ s₀ (t + 1) u₀ := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun t _ => (distAt_succ_on_transReach f θ s₀ t hu₀).symm)
          rw [hswap, Finset.sum_range_succ', distAt_zero]
        have hu₀_tr_all : u₀ ∈ transSet f :=
          (mem_transSet_iff f u₀).mpr ((mem_transReachSet_iff f s₀ u₀).mp hu₀).2
        have ht_lhs : Filter.Tendsto
            (fun K : ℕ => (∑ v ∈ Tr, (∑ t ∈ Finset.range K, distAt f θ s₀ t v) *
              ((if f v true = u₀ then θ v else 0) + (if f v false = u₀ then 1 - θ v else 0))) +
              initDist s₀ u₀)
            Filter.atTop
            (nhds ((∑ v ∈ Tr, greenMeasure f θ s₀ v *
              ((if f v true = u₀ then θ v else 0) + (if f v false = u₀ then 1 - θ v else 0))) +
              initDist s₀ u₀)) := by
          refine (tendsto_sum_finset Tr (fun v hv => ?_)).add tendsto_const_nhds
          have hv_tr_all : v ∈ transSet f :=
            (mem_transSet_iff f v).mpr ((mem_transReachSet_iff f s₀ v).mp hv).2
          exact (greenMeasure_tendsto hS f hm_pos hm_lo hm_hi s₀ hv_tr_all).mul_const _
        have ht_rhs : Filter.Tendsto
            (fun K : ℕ => ∑ t ∈ Finset.range (K + 1), distAt f θ s₀ t u₀)
            Filter.atTop (nhds (greenMeasure f θ s₀ u₀)) := by
          have hmono_s : StrictMono (fun K : ℕ => K + 1) :=
            fun a b hab => Nat.add_lt_add_right hab 1
          exact (greenMeasure_tendsto hS f hm_pos hm_lo hm_hi s₀ hu₀_tr_all).comp
            hmono_s.tendsto_atTop
        simp_rw [hfin_K] at ht_lhs
        exact tendsto_nhds_unique ht_lhs ht_rhs
      · have hreset_ne : s₀_res ≠ Sum.inr b_abs := by dsimp [s₀_res]; simp
        set J_target : Finset (Finset (Fin S)) := if b_abs then J0 else J1
        have hJ_sub : J_target ⊆ recClasses f s₀ := by
          dsimp [J_target]; split_ifs <;> exact Finset.filter_subset _ _
        have hw_target : wReset θ (Sum.inr b_abs) = ∑ R ∈ J_target, hitProb f θ s₀ R := by
          cases b_abs <;> rfl
        change (∑ x : {u // u ∈ Tr}, greenMeasure f θ s₀ x.1 *
            ((if resetTrans (Sum.inl x) true = Sum.inr b_abs then
                θ_res (eRes (Sum.inl x)) else 0) +
             (if resetTrans (Sum.inl x) false = Sum.inr b_abs then
                1 - θ_res (eRes (Sum.inl x)) else 0))) +
          ((∑ R ∈ J0, hitProb f θ s₀ R) *
              ((if s₀_res = Sum.inr b_abs then θ_res (eRes (Sum.inr true)) else 0) +
               (if s₀_res = Sum.inr b_abs then 1 - θ_res (eRes (Sum.inr true)) else 0)) +
           (∑ R ∈ J1, hitProb f θ s₀ R) *
              ((if s₀_res = Sum.inr b_abs then θ_res (eRes (Sum.inr false)) else 0) +
               (if s₀_res = Sum.inr b_abs then 1 - θ_res (eRes (Sum.inr false)) else 0))) =
          wReset θ (Sum.inr b_abs)
        simp only [hreset_ne, ↓reduceIte, add_zero, mul_zero]
        simp_rw [hθ_match]
        rw [hw_target]
        obtain ⟨hprops, hdisj, _⟩ := recClasses_props f s₀
        have hind_eq : ∀ (x : {u // u ∈ Tr}) (b : Bool) (c : ℝ),
            (if resetTrans (Sum.inl x) b = Sum.inr b_abs then c else 0) =
              ∑ R ∈ J_target, (if f x.1 b ∈ R then c else 0) := by
          intro x b c
          have hrv : Reach f s₀ (f x.1 b) :=
            Relation.ReflTransGen.tail ((mem_transReachSet_iff f s₀ x.1).mp x.2).1
              (by cases b <;> simp)
          dsimp [resetTrans, toRes]
          by_cases hrec_v : IsRec f (f x.1 b)
          · simp only [hrec_v, ↓reduceDIte]
            set Rv := recClass f (f x.1 b)
            have hRv_mem : Rv ∈ recClasses f s₀ :=
              Finset.mem_image.mpr ⟨f x.1 b, (mem_reachRecSet_iff f s₀ _).mpr ⟨hrv, hrec_v⟩, rfl⟩
            have hvin : f x.1 b ∈ Rv :=
              (mem_recClass_iff f _ _).mpr Relation.ReflTransGen.refl
            have hother : ∀ R ∈ J_target, R ≠ Rv → f x.1 b ∉ R := fun R hRJ hne =>
              Finset.disjoint_left.mp (hdisj Rv hRv_mem R (hJ_sub hRJ) hne.symm) hvin
            have hcond_iff : (decide (Rv ∈ J0) = b_abs) ↔ (Rv ∈ J_target) := by
              cases b_abs with
              | true => simp [J_target]
              | false =>
                simp only [Bool.false_eq_true, decide_eq_false_iff_not, J_target, ↓reduceIte]
                simp only [J0, J1, Finset.mem_filter]
                exact ⟨fun hn => ⟨hRv_mem, fun hle => hn ⟨hRv_mem, hle⟩⟩,
                       fun h => fun hp => h.2 hp.2⟩
            by_cases hmem_J : Rv ∈ J_target
            · have hc_eq : (Sum.inr (decide (Rv ∈ J0)) : ResetType) = Sum.inr b_abs :=
                congrArg Sum.inr (hcond_iff.mpr hmem_J)
              simp only [hc_eq, ↓reduceIte]
              rw [Finset.sum_eq_single Rv]
              · simp [hvin]
              · intro R hRJ hne; simp [hother R hRJ hne]
              · intro hn; exact absurd hmem_J hn
            · have hc_ne : ¬ ((Sum.inr (decide (Rv ∈ J0)) : ResetType) = Sum.inr b_abs) :=
                fun h => hmem_J (hcond_iff.mp (Sum.inr.inj h))
              simp only [hc_ne, ↓reduceIte]
              refine (Finset.sum_eq_zero (fun R hRJ => ?_)).symm
              have hne : R ≠ Rv := fun h => hmem_J (h ▸ hRJ)
              simp [hother R hRJ hne]
          · simp only [hrec_v, ↓reduceDIte, reduceCtorEq, ↓reduceIte]
            refine (Finset.sum_eq_zero (fun R hRJ => ?_)).symm
            have hsub_R := (hprops R (hJ_sub hRJ)).2.1
            have hnot_in : f x.1 b ∉ R := fun hin =>
              hrec_v ((mem_reachRecSet_iff f s₀ _).mp (hsub_R hin)).2
            simp [hnot_in]
        have hrew_sum : (∑ x : {u // u ∈ Tr}, greenMeasure f θ s₀ x.1 *
            ((if resetTrans (Sum.inl x) true = Sum.inr b_abs then θ x.1 else 0) +
             (if resetTrans (Sum.inl x) false = Sum.inr b_abs then 1 - θ x.1 else 0))) =
            ∑ R ∈ J_target, ∑ v ∈ Tr, greenMeasure f θ s₀ v *
              ((if f v true ∈ R then θ v else 0) + (if f v false ∈ R then 1 - θ v else 0)) := by
          simp_rw [hind_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun R _ => ?_)
          rw [← Finset.sum_attach Tr (fun v => greenMeasure f θ s₀ v *
            ((if f v true ∈ R then θ v else 0) + (if f v false ∈ R then 1 - θ v else 0)))]
          exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
        rw [hrew_sum]
        refine Finset.sum_congr rfl (fun R hRJ => ?_)
        have hR_rc : R ∈ recClasses f s₀ := hJ_sub hRJ
        have htele : ∀ K : ℕ,
            ∑ t ∈ Finset.range K,
              ((∑ w ∈ R, distAt f θ s₀ (t + 1) w) - (∑ w ∈ R, distAt f θ s₀ t w)) =
            ∑ w ∈ R, distAt f θ s₀ K w := by
          intro K; induction K with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty]
            symm; refine Finset.sum_eq_zero (fun w hw => ?_)
            unfold distAt initDist; dsimp
            have hne : w ≠ s₀ := by
              intro h
              have hrec_w := ((mem_reachRecSet_iff f s₀ w).mp ((hprops R hR_rc).2.1 hw)).2
              exact ((mem_transReachSet_iff f s₀ s₀).mp hs₀_tr).2 (h ▸ hrec_w)
            simp [hne]
          | succ m ih => rw [Finset.sum_range_succ, ih]; ring
        have hfin_R : ∀ K : ℕ,
            ∑ v ∈ Tr, (∑ t ∈ Finset.range K, distAt f θ s₀ t v) *
              ((if f v true ∈ R then θ v else 0) + (if f v false ∈ R then 1 - θ v else 0)) =
            ∑ w ∈ R, distAt f θ s₀ K w := by
          intro K; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          have hswap_R : (∑ t ∈ Finset.range K, ∑ v ∈ Tr, distAt f θ s₀ t v *
              ((if f v true ∈ R then θ v else 0) + (if f v false ∈ R then 1 - θ v else 0))) =
              ∑ t ∈ Finset.range K,
                ((∑ w ∈ R, distAt f θ s₀ (t + 1) w) - (∑ w ∈ R, distAt f θ s₀ t w)) :=
            Finset.sum_congr rfl (fun t _ => (class_mass_step_diff f θ s₀ t hR_rc).symm)
          rw [hswap_R, htele K]
        have ht_lhs : Filter.Tendsto
            (fun K : ℕ => ∑ v ∈ Tr, (∑ t ∈ Finset.range K, distAt f θ s₀ t v) *
              ((if f v true ∈ R then θ v else 0) + (if f v false ∈ R then 1 - θ v else 0)))
            Filter.atTop
            (nhds (∑ v ∈ Tr, greenMeasure f θ s₀ v *
              ((if f v true ∈ R then θ v else 0) + (if f v false ∈ R then 1 - θ v else 0)))) := by
          refine tendsto_sum_finset Tr (fun v hv => ?_)
          have hv_tr_all : v ∈ transSet f :=
            (mem_transSet_iff f v).mpr ((mem_transReachSet_iff f s₀ v).mp hv).2
          exact (greenMeasure_tendsto hS f hm_pos hm_lo hm_hi s₀ hv_tr_all).mul_const _
        have ht_rhs := hitProb_tendsto f h0_le h1_le s₀ (hprops R hR_rc).2.2.1
        simp_rw [hfin_R] at ht_lhs
        exact tendsto_nhds_unique ht_lhs ht_rhs

    -- Strong connectivity IsIrreducible f_reset (identical graph topology):
    have hreach_res_trans : ∀ (u v : Fin S) (hsu : Reach f s₀ u) (huv : Reach f u v)
        (hv_tr : v ∈ Tr),
        let hu_tr := reach_stays_in_transReach hsu huv hv_tr
        Reach f_reset (eRes (Sum.inl ⟨u, hu_tr⟩)) (eRes (Sum.inl ⟨v, hv_tr⟩)) := by
      intro u v hsu huv
      induction huv with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail mid c h_umid hstep ih =>
        intro hc_tr
        have hsmid : Reach f s₀ mid := hsu.trans h_umid
        have hmid_tr : mid ∈ Tr :=
          reach_stays_in_transReach hsmid (Relation.ReflTransGen.single hstep) hc_tr
        refine Relation.ReflTransGen.tail (ih hmid_tr) ?_
        have hstep_res : ∀ b : Bool, f mid b = c →
            f_reset (eRes (Sum.inl ⟨mid, hmid_tr⟩)) b = eRes (Sum.inl ⟨c, hc_tr⟩) := by
          intro b hfb; dsimp [f_reset]; simp only [Equiv.symm_apply_apply]
          dsimp [resetTrans, toRes]
          have hnot_rec : ¬ IsRec f (f mid b) :=
            hfb.symm ▸ ((mem_transReachSet_iff f s₀ c).mp hc_tr).2
          simp only [hnot_rec, ↓reduceDIte]
          congr 2; exact Subtype.ext hfb
        rcases hstep with ht | hf
        · left; exact hstep_res true ht
        · right; exact hstep_res false hf

    have hreach_from_s0_to_abs : ∀ b_abs : Bool,
        Reach f_reset (eRes s₀_res) (eRes (Sum.inr b_abs)) := by
      intro b_abs
      obtain ⟨R_t, hRt_mem⟩ : (if b_abs then J0 else J1).Nonempty := by
        cases b_abs with | false => exact hJ1_ne | true => exact hJ0_ne
      have hRt_rc : R_t ∈ recClasses f s₀ := by
        cases b_abs <;> exact Finset.filter_subset _ _ hRt_mem
      obtain ⟨w₀, hw₀_mem, hRt_eq⟩ := Finset.mem_image.mp hRt_rc
      obtain ⟨hsw₀, hw₀_rec⟩ := (mem_reachRecSet_iff f s₀ w₀).mp hw₀_mem
      have hex_tail : ∃ x y : Fin S, Reach f s₀ x ∧ x ∈ Tr ∧ y ∉ Tr ∧
          (f x true = y ∨ f x false = y) ∧ Reach f y w₀ := by
        have hgen : ∀ z : Fin S, Reach f s₀ z → z ∉ Tr →
            ∃ x y : Fin S, Reach f s₀ x ∧ x ∈ Tr ∧ y ∉ Tr ∧
              (f x true = y ∨ f x false = y) ∧ Reach f y z := by
          intro z hsz
          induction hsz with
          | refl => intro hnot; exact absurd hs₀_tr hnot
          | @tail mid c h_smid hstep ih =>
            intro hc_not
            by_cases hmid_in : mid ∈ Tr
            · exact ⟨mid, c, h_smid, hmid_in, hc_not, hstep, Relation.ReflTransGen.refl⟩
            · obtain ⟨x, y, hsx, hx_in, hy_not, hxy, hy_mid⟩ := ih hmid_in
              exact ⟨x, y, hsx, hx_in, hy_not, hxy, Relation.ReflTransGen.tail hy_mid hstep⟩
        exact hgen w₀ hsw₀ (fun h => ((mem_transReachSet_iff f s₀ w₀).mp h).2 hw₀_rec)
      obtain ⟨x, y, hsx, hx_in, hy_not, hxy, hy_w0⟩ := hex_tail
      have hsy : Reach f s₀ y := Relation.ReflTransGen.tail hsx hxy
      have hy_rec : IsRec f y := by
        by_contra hnr; exact hy_not ((mem_transReachSet_iff f s₀ y).mpr ⟨hsy, hnr⟩)
      have hy_class : recClass f y = R_t := by
        rw [← hRt_eq]; exact ((isRec_of_reach hy_rec hy_w0).2).symm
      have h_s0_x := hreach_res_trans s₀ x Relation.ReflTransGen.refl hsx hx_in
      refine Relation.ReflTransGen.tail h_s0_x ?_
      have hstep_abs : ∀ b : Bool, f x b = y →
          f_reset (eRes (Sum.inl ⟨x, hx_in⟩)) b = eRes (Sum.inr b_abs) := by
        intro b hfb; dsimp [f_reset]; simp only [Equiv.symm_apply_apply]
        dsimp [resetTrans, toRes]
        have hrec_fb : IsRec f (f x b) := hfb.symm ▸ hy_rec
        simp only [hrec_fb, ↓reduceDIte]; congr 2
        have hcl_fb : recClass f (f x b) = R_t := hfb.symm ▸ hy_class
        rw [hcl_fb]
        cases b_abs with
        | true => simp only [↓reduceIte] at hRt_mem; simp [hRt_mem]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hRt_mem
          have hnot0 : R_t ∉ J0 := fun hp =>
            (Finset.mem_filter.mp hRt_mem).2 (Finset.mem_filter.mp hp).2
          simp [hnot0]
      rcases hxy with ht | hf
      · left; exact hstep_abs true ht
      · right; exact hstep_abs false hf

    have hreach_to_s0 : ∀ x : ResetType, Reach f_reset (eRes x) (eRes s₀_res) := by
      intro x; rcases x with ⟨u, hu⟩ | b_abs
      · obtain ⟨w, huw, hw_rec⟩ := exists_rec_reachable f u
        have hsu : Reach f s₀ u := ((mem_transReachSet_iff f s₀ u).mp hu).1
        have hex : ∃ x₁ y₁ : Fin S, Reach f u x₁ ∧ x₁ ∈ Tr ∧ y₁ ∉ Tr ∧
            (f x₁ true = y₁ ∨ f x₁ false = y₁) := by
          have hgen : ∀ z : Fin S, Reach f u z → z ∉ Tr →
              ∃ x₁ y₁ : Fin S, Reach f u x₁ ∧ x₁ ∈ Tr ∧ y₁ ∉ Tr ∧
                (f x₁ true = y₁ ∨ f x₁ false = y₁) := by
            intro z huz; induction huz with
            | refl => intro hn; exact absurd hu hn
            | @tail mid c h_umid hstep ih =>
              intro hc_not
              by_cases hmid_in : mid ∈ Tr
              · exact ⟨mid, c, h_umid, hmid_in, hc_not, hstep⟩
              · exact ih hmid_in
          exact hgen w huw (fun h => ((mem_transReachSet_iff f s₀ w).mp h).2 hw_rec)
        obtain ⟨x₁, y₁, hux₁, hx₁_in, hy₁_not, hstep₁⟩ := hex
        have h_u_x1 := hreach_res_trans u x₁ hsu hux₁ hx₁_in
        have hsx₁ : Reach f s₀ x₁ := hsu.trans hux₁
        have hsy₁ : Reach f s₀ y₁ := Relation.ReflTransGen.tail hsx₁ hstep₁
        have hy₁_rec : IsRec f y₁ := by
          by_contra hnr; exact hy₁_not ((mem_transReachSet_iff f s₀ y₁).mpr ⟨hsy₁, hnr⟩)
        set b_y := decide (recClass f y₁ ∈ J0)
        have h_x1_abs : Reach f_reset (eRes (Sum.inl ⟨x₁, hx₁_in⟩)) (eRes (Sum.inr b_y)) := by
          refine Relation.ReflTransGen.single ?_
          have hs : ∀ b : Bool, f x₁ b = y₁ →
              f_reset (eRes (Sum.inl ⟨x₁, hx₁_in⟩)) b = eRes (Sum.inr b_y) := by
            intro b hfb; dsimp [f_reset]; simp only [Equiv.symm_apply_apply]
            dsimp [resetTrans, toRes]
            have hr : IsRec f (f x₁ b) := hfb.symm ▸ hy₁_rec
            simp only [hr, ↓reduceDIte]; congr 3; rw [hfb]
          rcases hstep₁ with ht | hf
          · left; exact hs true ht
          · right; exact hs false hf
        have h_abs_s0 : Reach f_reset (eRes (Sum.inr b_y)) (eRes s₀_res) := by
          refine Relation.ReflTransGen.single (Or.inl ?_)
          dsimp [f_reset]; simp [resetTrans]
        exact (h_u_x1.trans h_x1_abs).trans h_abs_s0
      · refine Relation.ReflTransGen.single (Or.inl ?_)
        dsimp [f_reset]; simp [resetTrans]

    have hirr_res : IsIrreducible f_reset := by
      intro i j
      have hi_s0 := hreach_to_s0 (eRes.symm i)
      simp only [Equiv.apply_symm_apply] at hi_s0
      have hs0_j : Reach f_reset (eRes s₀_res) (eRes (eRes.symm j)) := by
        rcases hy : eRes.symm j with ⟨v, hv⟩ | b_abs
        · exact hreach_res_trans s₀ v Relation.ReflTransGen.refl
            ((mem_transReachSet_iff f s₀ v).mp hv).1 hv
        · exact hreach_from_s0_to_abs b_abs
      simp only [Equiv.apply_symm_apply] at hs0_j
      exact hi_s0.trans hs0_j

    have hinv0 := hinv_res θ0 (armBias0 p q e_reset)
      (fun i => (armBias0_bounds hq0 hqp hp1 e i).1)
      (fun i => (armBias0_bounds hq0 hqp hp1 e i).2.1)
      (fun u => by dsimp [armBias0, e_reset, θ0]; simp [resetArm])
      hsum_hit0
    have hinv1 := hinv_res θ1 (armBias1 p q e_reset)
      (fun i => (armBias1_bounds hq0 hqp hp1 e i).1)
      (fun i => (armBias1_bounds hq0 hqp hp1 e i).2.1)
      (fun u => by dsimp [armBias1, e_reset, θ1]; simp [resetArm])
      hsum_hit1

    set i_home := eRes s₀_res
    set i_1 := eRes (Sum.inr false)
    set i_0 := eRes (Sum.inr true)

    have hw_s0_ge1 : ∀ (θ : Fin S → ℝ),
        (∀ i, minParam p q ≤ θ i) → (∀ i, minParam p q ≤ 1 - θ i) →
        1 ≤ w_res θ i_home := by
      intro θ hm_lo hm_hi
      dsimp [w_res, i_home]; simp only [Equiv.symm_apply_apply]; dsimp [wReset, s₀_res]
      have hs0_tr_all : s₀ ∈ transSet f :=
        (mem_transSet_iff f s₀).mpr ((mem_transReachSet_iff f s₀ s₀).mp hs₀_tr).2
      have h0_le : ∀ i, 0 ≤ θ i := fun i => le_trans (le_of_lt hm_pos) (hm_lo i)
      have h1_le : ∀ i, θ i ≤ 1 := fun i => by linarith [hm_pos, hm_hi i]
      have hmono : Monotone (fun K => ∑ t ∈ Finset.range K, distAt f θ s₀ t s₀) := fun a b hab =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
          (fun t _ _ => distAt_nonneg f h0_le h1_le s₀ t s₀)
      have h1 : (1 : ℝ) = ∑ t ∈ Finset.range 1, distAt f θ s₀ t s₀ := by simp [distAt, initDist]
      rw [h1]
      exact ge_of_tendsto (greenMeasure_tendsto hS f hm_pos hm_lo hm_hi s₀ hs0_tr_all)
        (Filter.eventually_atTop.mpr ⟨1, fun K hK => hmono hK⟩)

    have hw_nonneg : ∀ (θ : Fin S → ℝ),
        (∀ i, minParam p q ≤ θ i) → (∀ i, minParam p q ≤ 1 - θ i) →
        ∀ i, 0 ≤ w_res θ i := by
      intro θ hm_lo hm_hi i
      have h0_le : ∀ j, 0 ≤ θ j := fun j => le_trans (le_of_lt hm_pos) (hm_lo j)
      have h1_le : ∀ j, θ j ≤ 1 := fun j => by linarith [hm_pos, hm_hi j]
      dsimp [w_res]
      rcases eRes.symm i with ⟨u, hu⟩ | b_abs
      · dsimp [wReset]
        have hu_tr_all : u ∈ transSet f :=
          (mem_transSet_iff f u).mpr ((mem_transReachSet_iff f s₀ u).mp hu).2
        exact ge_of_tendsto (greenMeasure_tendsto hS f hm_pos hm_lo hm_hi s₀ hu_tr_all)
          (Filter.Eventually.of_forall (fun K =>
            Finset.sum_nonneg (fun t _ => distAt_nonneg f h0_le h1_le s₀ t u)))
      · cases b_abs <;> dsimp [wReset] <;>
          exact Finset.sum_nonneg (fun R hR =>
            le_of_lt (hitProb_pos_of_mem_recClasses f hm_pos hm_lo hm_hi s₀
              (Finset.filter_subset _ _ hR)))

    have hw_pos : ∀ (θ : Fin S → ℝ) (θ_res : Fin N_abs → ℝ),
        (∀ i, minParam p q ≤ θ i) → (∀ i, minParam p q ≤ 1 - θ i) →
        (∀ i, minParam p q ≤ θ_res i) → (∀ i, minParam p q ≤ 1 - θ_res i) →
        banditStep f_reset θ_res (w_res θ) = w_res θ →
        ∀ j, 0 < w_res θ j := by
      intro θ θ_res hm_lo hm_hi hr_lo hr_hi hinv j
      have h0 := lt_of_lt_of_le one_pos (hw_s0_ge1 θ hm_lo hm_hi)
      have hnn := hw_nonneg θ hm_lo hm_hi
      have hr := hirr_res i_home j
      induction hr with
      | refl => exact h0
      | @tail mid c _ hstep ih =>
        exact lt_of_lt_of_le (mul_pos hm_pos ih)
          (edge_mass_lower hinv hnn hr_lo hr_hi (le_of_lt hm_pos) hstep)

    have hw0_pos := hw_pos θ0 (armBias0 p q e_reset)
      (fun i => (armBias0_bounds hq0 hqp hp1 e i).1)
      (fun i => (armBias0_bounds hq0 hqp hp1 e i).2.1)
      (fun i => (armBias0_bounds hq0 hqp hp1 e_reset i).1)
      (fun i => (armBias0_bounds hq0 hqp hp1 e_reset i).2.1) hinv0
    have hw1_pos := hw_pos θ1 (armBias1 p q e_reset)
      (fun i => (armBias1_bounds hq0 hqp hp1 e i).1)
      (fun i => (armBias1_bounds hq0 hqp hp1 e i).2.1)
      (fun i => (armBias1_bounds hq0 hqp hp1 e_reset i).1)
      (fun i => (armBias1_bounds hq0 hqp hp1 e_reset i).2.1) hinv1

    have hh0 := hw_s0_ge1 θ0
      (fun i => (armBias0_bounds hq0 hqp hp1 e i).1)
      (fun i => (armBias0_bounds hq0 hqp hp1 e i).2.1)
    have hh1 := hw_s0_ge1 θ1
      (fun i => (armBias1_bounds hq0 hqp hp1 e i).1)
      (fun i => (armBias1_bounds hq0 hqp hp1 e i).2.1)
    have he_i0 : e_reset i_0 = false := by dsimp [e_reset, i_0]; simp [resetArm]
    have he_i1 : e_reset i_1 = false := by dsimp [e_reset, i_1]; simp [resetArm]
    have hi0_sum : w_res θ0 i_0 + w_res θ0 i_1 = 1 := by
      dsimp [w_res, i_0, i_1]; simp only [Equiv.symm_apply_apply]; dsimp [wReset]
      exact (hJ0_J1_union (hitProb f θ0 s₀)).trans hsum_hit0
    have hi1_sum : w_res θ1 i_0 + w_res θ1 i_1 = 1 := by
      dsimp [w_res, i_0, i_1]; simp only [Equiv.symm_apply_apply]; dsimp [wReset]
      exact (hJ0_J1_union (hitProb f θ1 s₀)).trans hsum_hit1
    have hP_eq : (1 / 2 : ℝ) * (w_res θ0 i_1 + w_res θ1 i_0) = P_hit := by
      dsimp [w_res, i_0, i_1]; simp only [Equiv.symm_apply_apply]; dsimp [wReset]
      linarith [h2P_eq]
    rw [← hP_eq]
    exact absorbing_wedge_core_bound hq0 hqp hp1 hwedge hN_abs2 hN_abs2 le_rfl
      hirr_res hw0_pos hw1_pos hinv0 hinv1 he_i0 he_i1 hi0_sum hi1_sum hh0 hh1

/-! ### Master Theorem (`T4`): Unconditional Non-Unichain Strict Randomization Gap -/

theorem universal_strict_randomization_gap_proof (p q : ℝ)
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
  have hm_pos := minParam_pos hq0 hqp hp1
  obtain ⟨μ0, ht0, hstat0, htr0, hunr0, hrec0⟩ :=
    exists_unique_cesaroDist_limit hS f hm_pos
      (fun i => (armBias0_bounds hq0 hqp hp1 e i).1)
      (fun i => (armBias0_bounds hq0 hqp hp1 e i).2.1) s₀
  obtain ⟨μ1, ht1, hstat1, htr1, hunr1, hrec1⟩ :=
    exists_unique_cesaroDist_limit hS f hm_pos
      (fun i => (armBias1_bounds hq0 hqp hp1 e i).1)
      (fun i => (armBias1_bounds hq0 hqp hp1 e i).2.1) s₀
  set R_inf := (1 / 2 : ℝ) *
    ((∑ i : Fin S, if e i = false then μ0 i else 0) +
     (∑ i : Fin S, if e i = true then μ1 i else 0))

  have htend_R : Filter.Tendsto (cesaroRegret f e p q s₀) Filter.atTop (nhds R_inf) := by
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

  set c := E_TAB_rand p q - eta_TAB p q
  have hc_eq : c = E_HT_rand p q - eta_wedge p q := by
    dsimp [c]; unfold eta_TAB; ring
  obtain ⟨_, heta_lt, hcTAB_pos, _, _⟩ := eta_TAB_pos_and_two_coin_gap_proof p q hq0 hqp hp1
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc0_pos := c0_TAB_pos p q
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)

  have hR_ge : (c_TAB p q / (S : ℝ) ^ 2) * Real.exp (-c * (S : ℝ)) ≤ R_inf := by
    by_cases hwedge : 0 < (1 / 4 : ℝ) * E_HT_rand p q - 2 * sigma_mid p q
    · -- Active symmetric wedge: decompose over reachable closed recurrent classes
      have hsum_hit0 : ∑ R ∈ recClasses f s₀, hitProb f (armBias0 p q e) s₀ R = 1 := by
        have h1 := sum_over_recClasses f s₀ μ0 htr0 hunr0
        rw [hstat0.2.1] at h1; rw [h1]
        refine Finset.sum_congr rfl (fun R hR => ?_)
        obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hR
        exact (hrec0 u₀ ((mem_reachRecSet_iff f s₀ u₀).mp hu₀).2).symm
      have hsum_hit1 : ∑ R ∈ recClasses f s₀, hitProb f (armBias1 p q e) s₀ R = 1 := by
        have h1 := sum_over_recClasses f s₀ μ1 htr1 hunr1
        rw [hstat1.2.1] at h1; rw [h1]
        refine Finset.sum_congr rfl (fun R hR => ?_)
        obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hR
        exact (hrec1 u₀ ((mem_reachRecSet_iff f s₀ u₀).mp hu₀).2).symm
      have hR_decomp : R_inf = ∑ R ∈ recClasses f s₀,
          (1 / 2 : ℝ) *
            ((∑ u ∈ R, if e u = false then μ0 u else 0) +
             (∑ u ∈ R, if e u = true then μ1 u else 0)) := by
        have h0_dec := sum_over_recClasses f s₀ (fun i => if e i = false then μ0 i else 0)
          (fun i hi => by split_ifs <;> [exact htr0 i hi; rfl])
          (fun i hi => by split_ifs <;> [exact hunr0 i hi; rfl])
        have h1_dec := sum_over_recClasses f s₀ (fun i => if e i = true then μ1 i else 0)
          (fun i hi => by split_ifs <;> [exact htr1 i hi; rfl])
          (fun i hi => by split_ifs <;> [exact hunr1 i hi; rfl])
        dsimp [R_inf]
        rw [h0_dec, h1_dec, ← Finset.sum_add_distrib, Finset.mul_sum]

      have hrc_ne := recClasses_nonempty f s₀
      by_cases hcard1 : (recClasses f s₀).card ≤ 1
      · have hcard_eq1 : (recClasses f s₀).card = 1 :=
          le_antisymm hcard1 (Finset.card_pos.mpr hrc_ne)
        obtain ⟨R₀, hR₀_eq⟩ := Finset.card_eq_one.mp hcard_eq1
        have hR₀_mem : R₀ ∈ recClasses f s₀ := by
          rw [hR₀_eq]; exact Finset.mem_singleton_self R₀
        have ha1 : hitProb f (armBias0 p q e) s₀ R₀ = 1 := by
          rw [hR₀_eq, Finset.sum_singleton] at hsum_hit0; exact hsum_hit0
        have hb1 : hitProb f (armBias1 p q e) s₀ R₀ = 1 := by
          rw [hR₀_eq, Finset.sum_singleton] at hsum_hit1; exact hsum_hit1
        have hper := per_class_wedge_error_lower hq0 hqp hp1 hwedge s₀
          hstat0 htr0 hrec0 hstat1 htr1 hrec1 hR₀_mem
        rw [ha1, hb1, min_self, one_mul, ← hc_eq] at hper
        rw [hR_decomp, hR₀_eq, Finset.sum_singleton]
        have hR0_ne := ((recClasses_props f s₀).1 R₀ hR₀_mem).1
        have hR0_pos : (0 : ℝ) < (R₀.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hR0_ne)
        have hR0_le_S : (R₀.card : ℝ) ≤ (S : ℝ) := by
          have : R₀.card ≤ S := le_trans (Finset.card_le_univ R₀) (by simp)
          exact_mod_cast this
        have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
        have hR0_le_S2 : (R₀.card : ℝ) ≤ (S : ℝ) ^ 2 := by
          have : (S : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
          linarith
        have hdiv_le : c_TAB p q / (S : ℝ) ^ 2 ≤ c0_TAB p q / (R₀.card : ℝ) := by
          calc c_TAB p q / (S : ℝ) ^ 2
              ≤ c0_TAB p q / (S : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
            _ ≤ c0_TAB p q / (R₀.card : ℝ) :=
                div_le_div_of_nonneg_left (le_of_lt hc0_pos) hR0_pos hR0_le_S2
        have hexp_le : Real.exp (-c * (S : ℝ)) ≤ Real.exp (-c * (R₀.card : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact le_trans (mul_le_mul hdiv_le hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)) hper
      · have hcard2 : 2 ≤ (recClasses f s₀).card := by omega
        obtain ⟨R_star, hRstar_mem, hRstar_max⟩ :=
          Finset.exists_max_image (recClasses f s₀) (fun R => R.card) hrc_ne
        have hR_fact : (∑ R ∈ recClasses f s₀,
            min (hitProb f (armBias0 p q e) s₀ R) (hitProb f (armBias1 p q e) s₀ R)) *
            ((c0_TAB p q / (R_star.card : ℝ)) * Real.exp (-c * (R_star.card : ℝ))) ≤ R_inf := by
          rw [hR_decomp, Finset.sum_mul]
          refine Finset.sum_le_sum (fun R hR => ?_)
          have hper := per_class_wedge_error_lower hq0 hqp hp1 hwedge s₀
            hstat0 htr0 hrec0 hstat1 htr1 hrec1 hR
          rw [← hc_eq] at hper
          have hR_ne := ((recClasses_props f s₀).1 R hR).1
          have hR_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hR_ne)
          have hR_le : (R.card : ℝ) ≤ (R_star.card : ℝ) := by exact_mod_cast (hRstar_max R hR)
          have hdiv : c0_TAB p q / (R_star.card : ℝ) ≤ c0_TAB p q / (R.card : ℝ) :=
            div_le_div_of_nonneg_left (le_of_lt hc0_pos) hR_pos hR_le
          have hexp : Real.exp (-c * (R_star.card : ℝ)) ≤ Real.exp (-c * (R.card : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hmin_nn : 0 ≤ min (hitProb f (armBias0 p q e) s₀ R)
              (hitProb f (armBias1 p q e) s₀ R) :=
            le_min (le_of_lt (hitProb_pos_of_mem_recClasses f hm_pos
                (fun i => (armBias0_bounds hq0 hqp hp1 e i).1)
                (fun i => (armBias0_bounds hq0 hqp hp1 e i).2.1) s₀ hR))
              (le_of_lt (hitProb_pos_of_mem_recClasses f hm_pos
                (fun i => (armBias1_bounds hq0 hqp hp1 e i).1)
                (fun i => (armBias1_bounds hq0 hqp hp1 e i).2.1) s₀ hR))
          exact le_trans (mul_le_mul_of_nonneg_left
            (mul_le_mul hdiv hexp (le_of_lt (Real.exp_pos _)) (by positivity)) hmin_nn) hper

        have hhit := two_absorber_wedge_hit_bound hS hq0 hqp hp1 hwedge s₀ hcard2
          hsum_hit0 hsum_hit1
        dsimp only at hhit
        rw [← hc_eq] at hhit
        set T := (transReachSet f s₀).card
        have hex_other : ((recClasses f s₀).erase R_star).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hRstar_mem]; omega
        obtain ⟨R_other, hRother_er⟩ := hex_other
        obtain ⟨hRother_ne_star, hRother_mem⟩ := Finset.mem_erase.mp hRother_er
        obtain ⟨hprops, hdisj_rc, _⟩ := recClasses_props f s₀
        have hRother_card1 : 1 ≤ R_other.card := Finset.card_pos.mpr (hprops R_other hRother_mem).1
        have hRstar_card1 : 1 ≤ R_star.card := Finset.card_pos.mpr (hprops R_star hRstar_mem).1
        have hdisj_12 : Disjoint (transReachSet f s₀) R_star := by
          rw [Finset.disjoint_left]
          intro x hx_tr hx_st
          exact ((mem_transReachSet_iff f s₀ x).mp hx_tr).2
            ((mem_reachRecSet_iff f s₀ x).mp ((hprops R_star hRstar_mem).2.1 hx_st)).2
        have hdisj_13 : Disjoint (transReachSet f s₀) R_other := by
          rw [Finset.disjoint_left]
          intro x hx_tr hx_ot
          exact ((mem_transReachSet_iff f s₀ x).mp hx_tr).2
            ((mem_reachRecSet_iff f s₀ x).mp ((hprops R_other hRother_mem).2.1 hx_ot)).2
        have hdisj_23 : Disjoint R_star R_other :=
          hdisj_rc R_star hRstar_mem R_other hRother_mem hRother_ne_star.symm
        have hcard_sum : T + R_star.card + R_other.card ≤ S := by
          have hdisj_u : Disjoint (transReachSet f s₀ ∪ R_star) R_other :=
            Finset.disjoint_union_left.mpr ⟨hdisj_13, hdisj_23⟩
          have hc := Finset.card_le_univ ((transReachSet f s₀ ∪ R_star) ∪ R_other)
          rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_union_of_disjoint hdisj_12,
            Fintype.card_fin] at hc
          exact hc
        have hT2_le_S : ((T + 2 : ℕ) : ℝ) ≤ (S : ℝ) := by
          have hs₀_tr := s0_mem_transReach_of_two_classes hcard2
          have : 1 ≤ T := Finset.card_pos.mpr ⟨s₀, hs₀_tr⟩
          exact_mod_cast (by omega : T + 2 ≤ S)
        have hRs_le_S : (R_star.card : ℝ) ≤ (S : ℝ) := by
          exact_mod_cast (by omega : R_star.card ≤ S)
        have hbudget_cast : ((T + 2 : ℕ) : ℝ) + (R_star.card : ℝ) ≤ (S : ℝ) + 1 := by
          exact_mod_cast (by omega : (T + 2) + R_star.card ≤ S + 1)

        have h2hit : 2 * ((c0_TAB p q / ((T + 2 : ℕ) : ℝ)) *
            Real.exp (-c * ((T + 2 : ℕ) : ℝ))) ≤
            ∑ R ∈ recClasses f s₀,
              min (hitProb f (armBias0 p q e) s₀ R) (hitProb f (armBias1 p q e) s₀ R) := by
          linarith
        have hprod_le : (2 * ((c0_TAB p q / ((T + 2 : ℕ) : ℝ)) *
              Real.exp (-c * ((T + 2 : ℕ) : ℝ)))) *
            ((c0_TAB p q / (R_star.card : ℝ)) * Real.exp (-c * (R_star.card : ℝ))) ≤ R_inf :=
          le_trans (mul_le_mul_of_nonneg_right h2hit (by positivity)) hR_fact

        have hT2_pos : (0 : ℝ) < ((T + 2 : ℕ) : ℝ) := by positivity
        have hRs_pos : (0 : ℝ) < (R_star.card : ℝ) := by
          exact_mod_cast (by omega : 0 < R_star.card)
        have hdenom_le : ((T + 2 : ℕ) : ℝ) * (R_star.card : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
        have hprod_rew : (2 * ((c0_TAB p q / ((T + 2 : ℕ) : ℝ)) *
              Real.exp (-c * ((T + 2 : ℕ) : ℝ)))) *
            ((c0_TAB p q / (R_star.card : ℝ)) * Real.exp (-c * (R_star.card : ℝ))) =
            ((2 * c0_TAB p q ^ 2) / (((T + 2 : ℕ) : ℝ) * (R_star.card : ℝ))) *
            Real.exp (-c * (((T + 2 : ℕ) : ℝ) + (R_star.card : ℝ))) := by
          have hexp_add : Real.exp (-c * ((T + 2 : ℕ) : ℝ)) *
              Real.exp (-c * (R_star.card : ℝ)) =
              Real.exp (-c * (((T + 2 : ℕ) : ℝ) + (R_star.card : ℝ))) := by
            rw [← Real.exp_add]; ring_nf
          calc _ = ((2 * c0_TAB p q ^ 2) / (((T + 2 : ℕ) : ℝ) * (R_star.card : ℝ))) *
                (Real.exp (-c * ((T + 2 : ℕ) : ℝ)) * Real.exp (-c * (R_star.card : ℝ))) := by ring
            _ = _ := by rw [hexp_add]
        rw [hprod_rew] at hprod_le
        have hexp_budget : Real.exp (-c) * Real.exp (-c * (S : ℝ)) ≤
            Real.exp (-c * (((T + 2 : ℕ) : ℝ) + (R_star.card : ℝ))) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        have hdiv_S2 : (2 * c0_TAB p q ^ 2) / (S : ℝ) ^ 2 ≤
            (2 * c0_TAB p q ^ 2) / (((T + 2 : ℕ) : ℝ) * (R_star.card : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hT2_pos hRs_pos) hdenom_le
        have hcTAB_le : c_TAB p q ≤ 2 * c0_TAB p q ^ 2 * Real.exp (-c) := min_le_right _ _
        calc (c_TAB p q / (S : ℝ) ^ 2) * Real.exp (-c * (S : ℝ))
            ≤ ((2 * c0_TAB p q ^ 2 * Real.exp (-c)) / (S : ℝ) ^ 2) *
                Real.exp (-c * (S : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hcTAB_le (sq_nonneg _))
                (le_of_lt (Real.exp_pos _))
          _ = ((2 * c0_TAB p q ^ 2) / (S : ℝ) ^ 2) *
                (Real.exp (-c) * Real.exp (-c * (S : ℝ))) := by ring
          _ ≤ ((2 * c0_TAB p q ^ 2) / (((T + 2 : ℕ) : ℝ) * (R_star.card : ℝ))) *
                Real.exp (-c * (((T + 2 : ℕ) : ℝ) + (R_star.card : ℝ))) :=
              mul_le_mul hdiv_S2 hexp_budget (by positivity) (by positivity)
          _ ≤ R_inf := hprod_le
    · -- Outside the active symmetric wedge: eta_wedge = 0, c = E_HT_rand
      have heta_w0 : eta_wedge p q = 0 := by
        unfold eta_wedge
        rw [max_eq_left (le_of_not_gt hwedge), zero_div]
      have hc_ht : c = E_HT_rand p q := by rw [hc_eq, heta_w0, sub_zero]
      have hcTAB_lt_half : c_TAB p q < 1 / 2 :=
        lt_of_le_of_lt (min_le_left _ _) (c0_TAB_lt_half hq0 hqp hp1)
      have hS2_ge1 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by
        have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
        nlinarith
      have hpref_le : c_TAB p q / (S : ℝ) ^ 2 ≤ 1 / 2 := by
        calc c_TAB p q / (S : ℝ) ^ 2 ≤ c_TAB p q / 1 :=
              div_le_div_of_nonneg_left (le_of_lt hcTAB_pos) one_pos hS2_ge1
          _ ≤ 1 / 2 := by linarith
      by_cases hS2 : 2 ≤ S
      · obtain ⟨R', ht', _, hgauge⟩ :=
          universal_gauge_converse_proof p q hq0 hqp hp1 S hS2 f e s₀
        have hReq : R' = R_inf := tendsto_nhds_unique ht' htend_R
        rw [hReq] at hgauge
        rw [hc_ht]
        exact le_trans (mul_le_mul_of_nonneg_right hpref_le (le_of_lt (Real.exp_pos _))) hgauge
      · have hSeq1 : S = 1 := by omega
        subst hSeq1
        have h0_1 : μ0 0 = 1 := by simpa using hstat0.2.1
        have h1_1 : μ1 0 = 1 := by simpa using hstat1.2.1
        have hR_half : R_inf = 1 / 2 := by
          dsimp [R_inf]
          simp only [Fin.sum_univ_one, h0_1, h1_1]
          cases e 0 <;> norm_num
        rw [hR_half]
        have hexp_le1 : Real.exp (-c * ((1 : ℕ) : ℝ)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; push_cast; linarith
        calc (c_TAB p q / ((1 : ℕ) : ℝ) ^ 2) * Real.exp (-c * ((1 : ℕ) : ℝ))
            ≤ (1 / 2 : ℝ) * 1 :=
              mul_le_mul hpref_le hexp_le1 (le_of_lt (Real.exp_pos _)) (by norm_num)
          _ = 1 / 2 := mul_one _

  have hlow_pos : 0 < (c_TAB p q / (S : ℝ) ^ 2) * Real.exp (-c * (S : ℝ)) := by positivity
  have hlog_R := Real.log_le_log hlow_pos hR_ge
  rw [Real.log_mul (ne_of_gt (div_pos hcTAB_pos (sq_pos_of_pos hS_pos)))
      (ne_of_gt (Real.exp_pos _)),
    Real.log_div (ne_of_gt hcTAB_pos) (ne_of_gt (sq_pos_of_pos hS_pos)),
    Real.log_pow, Real.log_exp] at hlog_R
  have hexp_bound : -Real.log R_inf / (S : ℝ) ≤
      c + (2 * Real.log (S : ℝ) - Real.log (c_TAB p q)) / (S : ℝ) := by
    rw [div_le_iff₀ hS_pos]
    have hrew : (c + (2 * Real.log (S : ℝ) - Real.log (c_TAB p q)) / (S : ℝ)) * (S : ℝ) =
        c * (S : ℝ) + 2 * Real.log (S : ℝ) - Real.log (c_TAB p q) := by
      field_simp [ne_of_gt hS_pos]; ring
    rw [hrew]
    push_cast at hlog_R
    linarith
  exact ⟨R_inf, htend_R, hR_ge, hexp_bound⟩

end CoverHellmanBandit
