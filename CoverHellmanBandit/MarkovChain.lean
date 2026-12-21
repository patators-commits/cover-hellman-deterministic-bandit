module

public import CoverHellmanBandit.Constants

@[expose] public section

/-!
# Finite State-Dependent Markov Chain Decomposition, Green's Measure, and Exact Cesàro Convergence

Generalizes the elementary finite Markov chain decomposition (`IsRec`, `recClass`,
`transSet`, `greenMeasure`, `hitProb`, 6-line maximum-ratio uniqueness on strongly
connected components, and Bolzano–Weierstrass Cesàro convergence) to state-dependent
arm biases `θ : Fin S → ℝ` uniformly bounded away from `0` and `1` (`∀ i, m ≤ θ i ∧ m ≤ 1 - θ i`).
-/

namespace CoverHellmanBandit

set_option maxHeartbeats 400000

lemma tendsto_sum_finset {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a => ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert x t hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ### Uniform Bias Bounds for `armBias0` and `armBias1` -/

lemma armBias0_bounds {S : ℕ} {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (e : ArmRule S) (i : Fin S) :
    minParam p q ≤ armBias0 p q e i ∧ minParam p q ≤ 1 - armBias0 p q e i ∧
      0 < armBias0 p q e i ∧ armBias0 p q e i < 1 := by
  have hm := minParam_pos hq0 hqp hp1
  have hm_p : minParam p q ≤ p := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm_1p : minParam p q ≤ 1 - p := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm_q : minParam p q ≤ q := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm_1q : minParam p q ≤ 1 - q := le_trans (min_le_right _ _) (min_le_right _ _)
  unfold armBias0
  cases e i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨hm_q, hm_1q, hq0, lt_trans hqp hp1⟩
  · exact ⟨hm_p, hm_1p, lt_trans hq0 hqp, hp1⟩

lemma armBias1_bounds {S : ℕ} {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (e : ArmRule S) (i : Fin S) :
    minParam p q ≤ armBias1 p q e i ∧ minParam p q ≤ 1 - armBias1 p q e i ∧
      0 < armBias1 p q e i ∧ armBias1 p q e i < 1 := by
  have hm := minParam_pos hq0 hqp hp1
  have hm_p : minParam p q ≤ p := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm_1p : minParam p q ≤ 1 - p := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm_q : minParam p q ≤ q := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm_1q : minParam p q ≤ 1 - q := le_trans (min_le_right _ _) (min_le_right _ _)
  unfold armBias1
  cases e i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨hm_p, hm_1p, lt_trans hq0 hqp, hp1⟩
  · exact ⟨hm_q, hm_1q, hq0, lt_trans hqp hp1⟩

/-! ### Edge Mass Transfer and Strict Positivity on Irreducible Graphs -/

lemma edge_mass_lower {n : ℕ} {f : TransRule n} {θ : Fin n → ℝ} {m : ℝ} {w : Fin n → ℝ}
    (hinv : banditStep f θ w = w) (hw : ∀ i, 0 ≤ w i)
    (hm_lo : ∀ i, m ≤ θ i) (hm_hi : ∀ i, m ≤ 1 - θ i) (hm0 : 0 ≤ m)
    {x y : Fin n} (hedge : f x true = y ∨ f x false = y) :
    m * w x ≤ w y := by
  have hθ0 : ∀ i, 0 ≤ θ i := fun i => le_trans hm0 (hm_lo i)
  have hθ1 : ∀ i, 0 ≤ 1 - θ i := fun i => le_trans hm0 (hm_hi i)
  have hwy : w y = banditStep f θ w y := by rw [hinv]
  rw [hwy]
  unfold banditStep
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ w i * ((if f i true = y then θ i else 0) + (if f i false = y then 1 - θ i else 0)) := by
    intro i _
    have h1 : 0 ≤ if f i true = y then θ i else 0 := by split_ifs <;> linarith [hθ0 i]
    have h2 : 0 ≤ if f i false = y then 1 - θ i else 0 := by split_ifs <;> linarith [hθ1 i]
    exact mul_nonneg (hw i) (add_nonneg h1 h2)
  have hsingle := Finset.single_le_sum hnonneg (Finset.mem_univ x)
  have hprob : m ≤
      (if f x true = y then θ x else 0) + (if f x false = y then 1 - θ x else 0) := by
    rcases hedge with ht | hf
    · have h2 : 0 ≤ if f x false = y then 1 - θ x else 0 := by split_ifs <;> linarith [hθ1 x]
      simp only [ht, ↓reduceIte]
      linarith [hm_lo x]
    · have h1 : 0 ≤ if f x true = y then θ x else 0 := by split_ifs <;> linarith [hθ0 x]
      simp only [hf, ↓reduceIte]
      linarith [hm_hi x]
  calc m * w x = w x * m := mul_comm _ _
    _ ≤ w x * ((if f x true = y then θ x else 0) + (if f x false = y then 1 - θ x else 0)) :=
        mul_le_mul_of_nonneg_left hprob (hw x)
    _ ≤ _ := hsingle

lemma stationary_strict_pos_of_irreducible {N : ℕ} {f : TransRule N} {θ : Fin N → ℝ} {m : ℝ}
    {μ : Fin N → ℝ} (hirr : IsIrreducible f)
    (hm_pos : 0 < m) (hm_lo : ∀ i, m ≤ θ i) (hm_hi : ∀ i, m ≤ 1 - θ i)
    (hstat : IsStationary f θ μ) :
    ∀ j : Fin N, 0 < μ j := by
  rcases hstat with ⟨hnonneg, hsum1, hinv⟩
  have hex : ∃ i₀ : Fin N, 0 < μ i₀ := by
    by_contra hno
    have hall0 : ∀ i : Fin N, μ i = 0 := fun i =>
      le_antisymm (le_of_not_gt (fun h => hno ⟨i, h⟩)) (hnonneg i)
    have hs0 : ∑ i : Fin N, μ i = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  intro j
  have hreach := hirr i₀ j
  induction hreach with
  | refl => exact hi₀
  | @tail mid c _ hstep ih =>
    have hedge := edge_mass_lower hinv hnonneg hm_lo hm_hi (le_of_lt hm_pos) hstep
    exact lt_of_lt_of_le (mul_pos hm_pos ih) hedge

/-! ### Basic Markov Evolution Properties -/

noncomputable def distAt {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (s₀ : Fin S)
    (t : ℕ) : Fin S → ℝ :=
  (banditStep f θ)^[t] (initDist s₀)

noncomputable def cesaroDist {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (s₀ : Fin S)
    (M : ℕ) : Fin S → ℝ :=
  fun i => (1 / (M : ℝ)) * ∑ t ∈ Finset.range M, distAt f θ s₀ t i

lemma distAt_zero {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (s₀ : Fin S) :
    distAt f θ s₀ 0 = initDist s₀ := rfl

lemma distAt_succ {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (s₀ : Fin S) (t : ℕ) :
    distAt f θ s₀ (t + 1) = banditStep f θ (distAt f θ s₀ t) :=
  Function.iterate_succ_apply' (banditStep f θ) t (initDist s₀)

lemma banditStep_nonneg {S : ℕ} (f : TransRule S) {θ : Fin S → ℝ}
    (hθ0 : ∀ i, 0 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1)
    {μ : Fin S → ℝ} (hμ : ∀ i, 0 ≤ μ i) (j : Fin S) :
    0 ≤ banditStep f θ μ j := by
  unfold banditStep
  refine Finset.sum_nonneg (fun i _ => mul_nonneg (hμ i) ?_)
  have h1 : 0 ≤ if f i true = j then θ i else 0 := by split_ifs <;> linarith [hθ0 i]
  have h2 : 0 ≤ if f i false = j then 1 - θ i else 0 := by split_ifs <;> linarith [hθ1 i]
  linarith

lemma banditStep_sum {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (μ : Fin S → ℝ) :
    ∑ j : Fin S, banditStep f θ μ j = ∑ i : Fin S, μ i := by
  unfold banditStep
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.mul_sum]
  have hsum1 : (∑ j : Fin S, ((if f i true = j then θ i else 0) +
      (if f i false = j then 1 - θ i else 0))) = 1 := by
    rw [Finset.sum_add_distrib]
    have ht : (∑ j : Fin S, if f i true = j then θ i else 0) = θ i := by
      rw [Finset.sum_eq_single (f i true)]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hf : (∑ j : Fin S, if f i false = j then 1 - θ i else 0) = 1 - θ i := by
      rw [Finset.sum_eq_single (f i false)]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [ht, hf]; ring
  rw [hsum1, mul_one]

lemma distAt_nonneg {S : ℕ} (f : TransRule S) {θ : Fin S → ℝ}
    (hθ0 : ∀ i, 0 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1)
    (s₀ : Fin S) (t : ℕ) (i : Fin S) :
    0 ≤ distAt f θ s₀ t i := by
  induction t generalizing i with
  | zero =>
    unfold distAt initDist; dsimp; split_ifs <;> norm_num
  | succ m ih =>
    rw [distAt_succ]
    exact banditStep_nonneg f hθ0 hθ1 ih i

lemma distAt_sum_one {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (s₀ : Fin S) (t : ℕ) :
    ∑ i : Fin S, distAt f θ s₀ t i = 1 := by
  induction t with
  | zero =>
    unfold distAt initDist; dsimp
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro j _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  | succ m ih =>
    rw [distAt_succ, banditStep_sum]
    exact ih

lemma distAt_le_one {S : ℕ} (f : TransRule S) {θ : Fin S → ℝ}
    (hθ0 : ∀ i, 0 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1)
    (s₀ : Fin S) (t : ℕ) (i : Fin S) :
    distAt f θ s₀ t i ≤ 1 := by
  have hs := distAt_sum_one f θ s₀ t
  have hsingle := Finset.single_le_sum (fun j _ => distAt_nonneg f hθ0 hθ1 s₀ t j)
    (Finset.mem_univ i)
  linarith

lemma distAt_eq_zero_of_not_reach {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (s₀ : Fin S)
    (t : ℕ) {j : Fin S} (hnot : ¬ Reach f s₀ j) :
    distAt f θ s₀ t j = 0 := by
  induction t generalizing j with
  | zero =>
    unfold distAt initDist; dsimp
    have hne : j ≠ s₀ := fun h => hnot (h ▸ Relation.ReflTransGen.refl)
    simp [hne]
  | succ m ih =>
    rw [distAt_succ]
    unfold banditStep
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hri : Reach f s₀ i
    · have hne1 : f i true ≠ j := fun h =>
        hnot (Relation.ReflTransGen.tail hri (Or.inl h))
      have hne0 : f i false ≠ j := fun h =>
        hnot (Relation.ReflTransGen.tail hri (Or.inr h))
      simp [hne1, hne0]
    · rw [ih hri, zero_mul]

lemma cesaroDist_bounds {S : ℕ} (f : TransRule S) {θ : Fin S → ℝ}
    (hθ0 : ∀ i, 0 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1)
    (s₀ : Fin S) {M : ℕ} (hM : 1 ≤ M) :
    (∀ i, 0 ≤ cesaroDist f θ s₀ M i ∧ cesaroDist f θ s₀ M i ≤ 1) ∧
      ∑ i : Fin S, cesaroDist f θ s₀ M i = 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  constructor
  · intro i
    unfold cesaroDist
    constructor
    · exact mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun t _ => distAt_nonneg f hθ0 hθ1 s₀ t i))
    · have hsum_le : ∑ t ∈ Finset.range M, distAt f θ s₀ t i ≤ (M : ℝ) := by
        calc ∑ t ∈ Finset.range M, distAt f θ s₀ t i
            ≤ ∑ _t ∈ Finset.range M, (1 : ℝ) :=
              Finset.sum_le_sum (fun t _ => distAt_le_one f hθ0 hθ1 s₀ t i)
          _ = (M : ℝ) := by simp
      calc (1 / (M : ℝ)) * ∑ t ∈ Finset.range M, distAt f θ s₀ t i
          ≤ (1 / (M : ℝ)) * (M : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := one_div_mul_cancel (ne_of_gt hM_pos)
  · unfold cesaroDist
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum_t : (∑ t ∈ Finset.range M, ∑ i : Fin S, distAt f θ s₀ t i) = (M : ℝ) := by
      simp_rw [distAt_sum_one]; simp
    rw [hsum_t]
    exact one_div_mul_cancel (ne_of_gt hM_pos)

lemma banditStep_cesaroDist_telescope {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (s₀ : Fin S)
    (M : ℕ) (j : Fin S) :
    banditStep f θ (cesaroDist f θ s₀ M) j - cesaroDist f θ s₀ M j =
      (1 / (M : ℝ)) * (distAt f θ s₀ M j - initDist s₀ j) := by
  have htel : (∑ t ∈ Finset.range M, distAt f θ s₀ (t + 1) j) -
      (∑ t ∈ Finset.range M, distAt f θ s₀ t j) =
      distAt f θ s₀ M j - initDist s₀ j := by
    induction M with
    | zero => simp [distAt]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  by_cases hM0 : M = 0
  · subst hM0; simp [cesaroDist, banditStep]
  · have hlin : banditStep f θ (cesaroDist f θ s₀ M) j =
        (1 / (M : ℝ)) * ∑ t ∈ Finset.range M, distAt f θ s₀ (t + 1) j := by
      unfold banditStep cesaroDist
      simp_rw [distAt_succ]
      unfold banditStep
      rw [Finset.mul_sum]
      have hswap : (∑ i : Fin S, ((1 / (M : ℝ)) * ∑ t ∈ Finset.range M, distAt f θ s₀ t i) *
          ((if f i true = j then θ i else 0) + (if f i false = j then 1 - θ i else 0))) =
          ∑ i : Fin S, ∑ t ∈ Finset.range M, (1 / (M : ℝ)) * (distAt f θ s₀ t i *
            ((if f i true = j then θ i else 0) + (if f i false = j then 1 - θ i else 0))) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun t _ => by ring)
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
    rw [hlin]
    unfold cesaroDist
    rw [← mul_sub, htel]

lemma cesaroRegret_eq_cesaroDist {S : ℕ} (f : TransRule S) (e : ArmRule S) (p q : ℝ)
    (s₀ : Fin S) (M : ℕ) :
    cesaroRegret f e p q s₀ M =
      (1 / 2 : ℝ) *
        ((∑ i : Fin S, if e i = false then cesaroDist f (armBias0 p q e) s₀ M i else 0) +
         (∑ i : Fin S, if e i = true then cesaroDist f (armBias1 p q e) s₀ M i else 0)) := by
  unfold cesaroRegret stepRegret cesaroDist distAt
  have h1 : (1 / (M : ℝ)) * ∑ t ∈ Finset.range M,
      (1 / 2 : ℝ) *
        ((∑ i : Fin S, if e i = false then
            (banditStep f (armBias0 p q e))^[t] (initDist s₀) i else 0) +
         (∑ i : Fin S, if e i = true then
            (banditStep f (armBias1 p q e))^[t] (initDist s₀) i else 0)) =
      (1 / 2 : ℝ) * ((1 / (M : ℝ)) *
        (∑ t ∈ Finset.range M,
          ∑ i : Fin S, if e i = false then
            (banditStep f (armBias0 p q e))^[t] (initDist s₀) i else 0) +
        (1 / (M : ℝ)) *
        (∑ t ∈ Finset.range M,
          ∑ i : Fin S, if e i = true then
            (banditStep f (armBias1 p q e))^[t] (initDist s₀) i else 0)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  rw [h1, Finset.sum_comm, Finset.mul_sum]
  congr 2
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> simp [Finset.mul_sum]
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> simp [Finset.mul_sum]

/-! ### Graph Decomposition into Minimal Closed Recurrent Classes and Transient States -/

def IsRec {S : ℕ} (f : TransRule S) (u : Fin S) : Prop :=
  ∀ v : Fin S, Reach f u v → Reach f v u

noncomputable def recClass {S : ℕ} (f : TransRule S) (u : Fin S) : Finset (Fin S) :=
  open Classical in Finset.univ.filter (fun v => decide (Reach f u v))

lemma mem_recClass_iff {S : ℕ} (f : TransRule S) (u v : Fin S) :
    v ∈ recClass f u ↔ Reach f u v := by
  classical
  simp [recClass]

lemma isRec_of_reach {S : ℕ} {f : TransRule S} {u v : Fin S}
    (hu : IsRec f u) (huv : Reach f u v) :
    IsRec f v ∧ recClass f v = recClass f u := by
  have hvu : Reach f v u := hu v huv
  have hv_rec : IsRec f v := fun w hvw => (hu w (huv.trans hvw)).trans huv
  refine ⟨hv_rec, ?_⟩
  ext w
  simp only [mem_recClass_iff]
  exact ⟨fun hvw => huv.trans hvw, fun huw => hvu.trans huw⟩

lemma isRec_step {S : ℕ} {f : TransRule S} {u : Fin S} (hu : IsRec f u) (b : Bool) :
    IsRec f (f u b) ∧ f u b ∈ recClass f u := by
  have hreach : Reach f u (f u b) :=
    Relation.ReflTransGen.single (by cases b <;> simp)
  exact ⟨(isRec_of_reach hu hreach).1, (mem_recClass_iff f u _).mpr hreach⟩

lemma recClass_closed {S : ℕ} {f : TransRule S} {u v : Fin S}
    (_hu : IsRec f u) (hv : v ∈ recClass f u) (b : Bool) :
    f v b ∈ recClass f u := by
  have huv := (mem_recClass_iff f u v).mp hv
  have hstep : Reach f u (f v b) :=
    Relation.ReflTransGen.tail huv (by cases b <;> simp)
  exact (mem_recClass_iff f u _).mpr hstep

lemma recClass_eq_or_disjoint {S : ℕ} {f : TransRule S} {u v : Fin S}
    (hu : IsRec f u) (hv : IsRec f v) :
    recClass f u = recClass f v ∨ Disjoint (recClass f u) (recClass f v) := by
  by_cases hdisj : Disjoint (recClass f u) (recClass f v)
  · exact Or.inr hdisj
  · rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨w, hwu, hwv⟩ := hdisj
    have eq1 := (isRec_of_reach hu ((mem_recClass_iff f u w).mp hwu)).2
    have eq2 := (isRec_of_reach hv ((mem_recClass_iff f v w).mp hwv)).2
    exact Or.inl (eq1.symm.trans eq2)

lemma exists_rec_reachable {S : ℕ} (f : TransRule S) (u : Fin S) :
    ∃ w : Fin S, Reach f u w ∧ IsRec f w := by
  classical
  set rcard := fun x : Fin S => (Finset.univ.filter (fun y => decide (Reach f x y))).card
  suffices h : ∀ k : ℕ, ∀ x : Fin S, rcard x ≤ k → ∃ w : Fin S, Reach f x w ∧ IsRec f w from
    h (rcard u) u le_rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hmem : x ∈ Finset.univ.filter (fun y => decide (Reach f x y)) := by
      simp; exact Relation.ReflTransGen.refl
    have hpos : 1 ≤ rcard x := Finset.card_pos.mpr ⟨x, hmem⟩
    omega
  | succ m ih =>
    intro x hx
    by_cases hrec : IsRec f x
    · exact ⟨x, Relation.ReflTransGen.refl, hrec⟩
    · unfold IsRec at hrec
      have hex : ∃ v : Fin S, Reach f x v ∧ ¬ Reach f v x := by
        by_contra hno
        exact hrec (fun v hxv => Classical.byContradiction (fun hnv => hno ⟨v, hxv, hnv⟩))
      obtain ⟨v, hxv, hnvx⟩ := hex
      have hssub : Finset.univ.filter (fun y => decide (Reach f v y)) ⊂
          Finset.univ.filter (fun y => decide (Reach f x y)) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨x, ?_, ?_⟩
          · simp; exact Relation.ReflTransGen.refl
          · simp [hnvx]
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hy ⊢
          exact hxv.trans hy
      have hlt : rcard v < rcard x := Finset.card_lt_card hssub
      obtain ⟨w, hvw, hwrec⟩ := ih v (by omega)
      exact ⟨w, hxv.trans hvw, hwrec⟩

/-! ### Bit-String Paths of Length `≤ S` and Geometric Escape from Transient States -/

def runBits {S : ℕ} (f : TransRule S) : Fin S → List Bool → Fin S
  | u, [] => u
  | u, b :: bs => runBits f (f u b) bs

lemma runBits_append {S : ℕ} (f : TransRule S) (u : Fin S) (bs₁ bs₂ : List Bool) :
    runBits f u (bs₁ ++ bs₂) = runBits f (runBits f u bs₁) bs₂ := by
  induction bs₁ generalizing u with
  | nil => rfl
  | cons b bs ih => exact ih (f u b)

lemma reach_iff_exists_runBits {S : ℕ} (f : TransRule S) (u v : Fin S) :
    Reach f u v ↔ ∃ bs : List Bool, runBits f u bs = v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | @tail mid c _ hstep ih =>
      obtain ⟨bs, hbs⟩ := ih
      rcases hstep with ht | hf
      · exact ⟨bs ++ [true], by rw [runBits_append, hbs]; exact ht⟩
      · exact ⟨bs ++ [false], by rw [runBits_append, hbs]; exact hf⟩
  · rintro ⟨bs, rfl⟩
    induction bs generalizing u with
    | nil => exact Relation.ReflTransGen.refl
    | cons b bs ih =>
      exact (Relation.ReflTransGen.single (by cases b <;> simp)).trans (ih (f u b))

def traceStates {S : ℕ} (f : TransRule S) : Fin S → List Bool → List (Fin S)
  | u, [] => [u]
  | u, b :: bs => u :: traceStates f (f u b) bs

lemma traceStates_length {S : ℕ} (f : TransRule S) (u : Fin S) (bs : List Bool) :
    (traceStates f u bs).length = bs.length + 1 := by
  induction bs generalizing u with
  | nil => rfl
  | cons b bs ih => simp [traceStates, ih]

lemma mem_traceStates_split {S : ℕ} (f : TransRule S) (u x : Fin S) (bs : List Bool)
    (hmem : x ∈ traceStates f u bs) :
    ∃ bs₁ bs₂ : List Bool, bs = bs₁ ++ bs₂ ∧ runBits f u bs₁ = x := by
  induction bs generalizing u with
  | nil =>
    simp only [traceStates, List.mem_singleton] at hmem
    exact ⟨[], [], rfl, hmem.symm⟩
  | cons b bs ih =>
    simp only [traceStates, List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · exact ⟨[], b :: bs, rfl, rfl⟩
    · obtain ⟨bs₁, bs₂, rfl, hrun⟩ := ih (f u b) htail
      exact ⟨b :: bs₁, bs₂, rfl, hrun⟩

lemma not_nodup_shorten {S : ℕ} (f : TransRule S) (u : Fin S) (bs : List Bool)
    (hnot : ¬ (traceStates f u bs).Nodup) :
    ∃ bs' : List Bool, bs'.length < bs.length ∧ runBits f u bs' = runBits f u bs := by
  induction bs generalizing u with
  | nil =>
    exfalso; apply hnot; simp [traceStates]
  | cons b bs ih =>
    simp only [traceStates, List.nodup_cons] at hnot
    by_cases hmem : u ∈ traceStates f (f u b) bs
    · obtain ⟨bs₁, bs₂, rfl, hrun⟩ := mem_traceStates_split f (f u b) u bs hmem
      refine ⟨bs₂, by simp, ?_⟩
      change runBits f u bs₂ = runBits f (f u b) (bs₁ ++ bs₂)
      rw [runBits_append, hrun]
    · have hnot_tail : ¬ (traceStates f (f u b) bs).Nodup := fun hnd => hnot ⟨hmem, hnd⟩
      obtain ⟨bs', hlen, hrun⟩ := ih (f u b) hnot_tail
      exact ⟨b :: bs', Nat.succ_lt_succ hlen, hrun⟩

lemma reach_short_runBits {S : ℕ} (f : TransRule S) {u v : Fin S} (h : Reach f u v) :
    ∃ bs : List Bool, bs.length ≤ S ∧ runBits f u bs = v := by
  obtain ⟨bs₀, hbs₀⟩ := (reach_iff_exists_runBits f u v).mp h
  suffices hlen : ∀ L : ℕ, ∀ bs : List Bool, bs.length ≤ L → runBits f u bs = v →
      ∃ bs' : List Bool, bs'.length ≤ S ∧ runBits f u bs' = v from
    hlen bs₀.length bs₀ le_rfl hbs₀
  intro L
  induction L with
  | zero =>
    intro bs h0 hrun
    exact ⟨bs, by omega, hrun⟩
  | succ m ih =>
    intro bs hm hrun
    by_cases hle : bs.length ≤ S
    · exact ⟨bs, hle, hrun⟩
    · have hnd : ¬ (traceStates f u bs).Nodup := by
        intro hnodup
        have hcard := hnodup.length_le_card
        rw [traceStates_length, Fintype.card_fin] at hcard
        omega
      obtain ⟨bs', hlt, hrun'⟩ := not_nodup_shorten f u bs hnd
      exact ih bs' (by omega) (hrun'.trans hrun)

lemma exists_exact_length_S_rec {S : ℕ} (f : TransRule S) (u : Fin S) :
    ∃ bs : List Bool, bs.length = S ∧ IsRec f (runBits f u bs) := by
  obtain ⟨w, huw, hw_rec⟩ := exists_rec_reachable f u
  obtain ⟨bs₀, hlen, hrun⟩ := reach_short_runBits f huw
  set pad := List.replicate (S - bs₀.length) true
  refine ⟨bs₀ ++ pad, by simp [pad]; omega, ?_⟩
  rw [runBits_append, hrun]
  have hkeep : ∀ k : ℕ, ∀ z : Fin S, IsRec f z →
      IsRec f (runBits f z (List.replicate k true)) := by
    intro k
    induction k with
    | zero => intro z hz; exact hz
    | succ m ih => intro z hz; exact ih (f z true) (isRec_step hz true).1
  exact hkeep (S - bs₀.length) w hw_rec

lemma iterate_banditStep_runBits_lower {S : ℕ} (f : TransRule S) {θ : Fin S → ℝ} {m : ℝ}
    (hm0 : 0 ≤ m) (hm_lo : ∀ i, m ≤ θ i) (hm_hi : ∀ i, m ≤ 1 - θ i) :
    ∀ (bs : List Bool) (u : Fin S) (μ : Fin S → ℝ), (∀ i, 0 ≤ μ i) →
      m ^ bs.length * μ u ≤ (banditStep f θ)^[bs.length] μ (runBits f u bs) := by
  have hθ0 : ∀ i, 0 ≤ θ i := fun i => le_trans hm0 (hm_lo i)
  have hθ1 : ∀ i, θ i ≤ 1 := fun i => by linarith [hm0, hm_hi i]
  intro bs
  induction bs with
  | nil =>
    intro u μ _; simp [runBits]
  | cons b bs ih =>
    intro u μ hμ
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep_nonneg : ∀ i, 0 ≤ banditStep f θ μ i := banditStep_nonneg f hθ0 hθ1 hμ
    have h1 : m * μ u ≤ banditStep f θ μ (f u b) := by
      unfold banditStep
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin S)),
          0 ≤ μ i * ((if f i true = f u b then θ i else 0) +
                     (if f i false = f u b then 1 - θ i else 0)) := by
        intro i _
        have a1 : 0 ≤ if f i true = f u b then θ i else 0 := by split_ifs <;> linarith [hθ0 i]
        have a2 : 0 ≤ if f i false = f u b then 1 - θ i else 0 := by split_ifs <;> linarith [hθ1 i]
        exact mul_nonneg (hμ i) (add_nonneg a1 a2)
      have hs := Finset.single_le_sum hnn (Finset.mem_univ u)
      have hprob : m ≤
          (if f u true = f u b then θ u else 0) + (if f u false = f u b then 1 - θ u else 0) := by
        cases b with
        | true =>
          simp only [↓reduceIte]
          have : 0 ≤ if f u false = f u true then 1 - θ u else 0 := by
            split_ifs <;> linarith [hθ1 u]
          linarith [hm_lo u]
        | false =>
          simp only [↓reduceIte]
          have : 0 ≤ if f u true = f u false then θ u else 0 := by
            split_ifs <;> linarith [hθ0 u]
          linarith [hm_hi u]
      calc m * μ u = μ u * m := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hprob (hμ u)
        _ ≤ _ := hs
    have hrec := ih (f u b) (banditStep f θ μ) hstep_nonneg
    have hm_nn : 0 ≤ m ^ bs.length := pow_nonneg hm0 _
    calc m ^ (bs.length + 1) * μ u
        = m ^ bs.length * (m * μ u) := by rw [pow_succ]; ring
      _ ≤ m ^ bs.length * banditStep f θ μ (f u b) :=
          mul_le_mul_of_nonneg_left h1 hm_nn
      _ ≤ _ := hrec

noncomputable def recSet {S : ℕ} (f : TransRule S) : Finset (Fin S) :=
  open Classical in Finset.univ.filter (fun u => decide (IsRec f u))

noncomputable def transSet {S : ℕ} (f : TransRule S) : Finset (Fin S) :=
  open Classical in Finset.univ.filter (fun u => ¬ decide (IsRec f u))

lemma mem_recSet_iff {S : ℕ} (f : TransRule S) (u : Fin S) :
    u ∈ recSet f ↔ IsRec f u := by
  classical
  simp [recSet]

lemma mem_transSet_iff {S : ℕ} (f : TransRule S) (u : Fin S) :
    u ∈ transSet f ↔ ¬ IsRec f u := by
  classical
  simp [transSet]

lemma closed_mass_monotone {S : ℕ} (f : TransRule S) {θ : Fin S → ℝ}
    (hθ0 : ∀ i, 0 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1)
    {R : Finset (Fin S)} (hclosed : ∀ u ∈ R, ∀ b, f u b ∈ R)
    {μ : Fin S → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    ∑ u ∈ R, μ u ≤ ∑ v ∈ R, banditStep f θ μ v := by
  unfold banditStep
  rw [Finset.sum_comm]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin S)),
      0 ≤ ∑ v ∈ R, μ i * ((if f i true = v then θ i else 0) +
                          (if f i false = v then 1 - θ i else 0)) := by
    intro i _
    refine Finset.sum_nonneg (fun v _ => mul_nonneg (hμ i) ?_)
    have a1 : 0 ≤ if f i true = v then θ i else 0 := by split_ifs <;> linarith [hθ0 i]
    have a2 : 0 ≤ if f i false = v then 1 - θ i else 0 := by split_ifs <;> linarith [hθ1 i]
    linarith
  have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
    (fun i _ _ => hnonneg i (Finset.mem_univ i))
  refine le_trans ?_ hsub_le
  refine Finset.sum_le_sum (fun u hu => ?_)
  rw [← Finset.mul_sum]
  have ht_in : f u true ∈ R := hclosed u hu true
  have hf_in : f u false ∈ R := hclosed u hu false
  have h1 : (∑ v ∈ R, ((if f u true = v then θ u else 0) +
      (if f u false = v then 1 - θ u else 0))) = 1 := by
    rw [Finset.sum_add_distrib]
    have s1 : (∑ v ∈ R, if f u true = v then θ u else 0) = θ u := by
      rw [Finset.sum_eq_single (f u true)]
      · simp
      · intro v _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd ht_in hnot
    have s2 : (∑ v ∈ R, if f u false = v then 1 - θ u else 0) = 1 - θ u := by
      rw [Finset.sum_eq_single (f u false)]
      · simp
      · intro v _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hf_in hnot
    rw [s1, s2]; ring
  rw [h1, mul_one]

lemma recSet_closed {S : ℕ} (f : TransRule S) :
    ∀ u ∈ recSet f, ∀ b, f u b ∈ recSet f := by
  intro u hu b
  exact (mem_recSet_iff f _).mpr (isRec_step ((mem_recSet_iff f u).mp hu) b).1

lemma banditStep_add {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ)
    (μ₁ μ₂ : Fin S → ℝ) (j : Fin S) :
    banditStep f θ (fun i => μ₁ i + μ₂ i) j = banditStep f θ μ₁ j + banditStep f θ μ₂ j := by
  unfold banditStep
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma banditStep_linear_split {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) :
    ∀ (k : ℕ) (μ₁ μ₂ : Fin S → ℝ) (j : Fin S),
      (banditStep f θ)^[k] (fun i => μ₁ i + μ₂ i) j =
        (banditStep f θ)^[k] μ₁ j + (banditStep f θ)^[k] μ₂ j := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ m ih =>
    intro μ₁ μ₂ j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (banditStep f θ)^[m] (fun i => μ₁ i + μ₂ i) =
        fun i => (banditStep f θ)^[m] μ₁ i + (banditStep f θ)^[m] μ₂ i := by
      ext i; exact ih μ₁ μ₂ i
    rw [hfun, banditStep_add]

lemma banditStep_linear_finset_sum {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (k : ℕ)
    (A : Finset (Fin S)) (g : Fin S → Fin S → ℝ) (j : Fin S) :
    (banditStep f θ)^[k] (fun i => ∑ u ∈ A, g u i) j =
      ∑ u ∈ A, (banditStep f θ)^[k] (g u) j := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have h0 : ∀ m : ℕ, (banditStep f θ)^[m] (fun _ => (0 : ℝ)) = fun _ => 0 := by
      intro m; induction m with
      | zero => rfl
      | succ r ihr =>
        rw [Function.iterate_succ_apply', ihr]
        ext x; simp [banditStep]
    simp [h0 k]
  | @insert a B ha ih =>
    have hfun : (fun i => ∑ u ∈ insert a B, g u i) =
        fun i => g a i + ∑ u ∈ B, g u i := by
      ext i; exact Finset.sum_insert ha
    rw [hfun, banditStep_linear_split, Finset.sum_insert ha, ih]

lemma transSet_geometric_step {S : ℕ} (f : TransRule S) {θ : Fin S → ℝ} {m : ℝ}
    (hm_pos : 0 < m) (hm_lo : ∀ i, m ≤ θ i) (hm_hi : ∀ i, m ≤ 1 - θ i)
    {μ : Fin S → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    ∑ j ∈ transSet f, (banditStep f θ)^[S] μ j ≤
      (1 - m ^ S) * ∑ i ∈ transSet f, μ i := by
  classical
  have hm0 : 0 ≤ m := le_of_lt hm_pos
  have h0_le : ∀ i, 0 ≤ θ i := fun i => le_trans hm0 (hm_lo i)
  have h1_le : ∀ i, θ i ≤ 1 := fun i => by linarith [hm0, hm_hi i]
  set μ_rec : Fin S → ℝ := fun i => if i ∈ recSet f then μ i else 0
  set μ_tr : Fin S → ℝ := fun i => if i ∈ transSet f then μ i else 0
  have hμ_split : μ = fun i => μ_rec i + μ_tr i := by
    ext i
    dsimp [μ_rec, μ_tr]
    by_cases hr : IsRec f i
    · have h1 : i ∈ recSet f := (mem_recSet_iff f i).mpr hr
      have h2 : i ∉ transSet f := by rw [mem_transSet_iff]; exact not_not.mpr hr
      simp [h1, h2]
    · have h1 : i ∉ recSet f := by rw [mem_recSet_iff]; exact hr
      have h2 : i ∈ transSet f := (mem_transSet_iff f i).mpr hr
      simp [h1, h2]
  have hpart : ∀ ν : Fin S → ℝ,
      (∑ j ∈ recSet f, ν j) + (∑ j ∈ transSet f, ν j) = ∑ j : Fin S, ν j := by
    intro ν
    exact Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin S))
      (fun u => decide (IsRec f u)) ν
  have hsum_iter : ∑ j : Fin S, (banditStep f θ)^[S] μ j = ∑ i : Fin S, μ i := by
    have hiter : ∀ k : ℕ, ∑ j : Fin S, (banditStep f θ)^[k] μ j = ∑ i : Fin S, μ i := by
      intro k; induction k with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', banditStep_sum, ih]
    exact hiter S
  have hrec_keep : ∑ i ∈ recSet f, μ i ≤ ∑ j ∈ recSet f, (banditStep f θ)^[S] μ_rec j := by
    have hmono : ∀ k : ℕ, (∀ i, 0 ≤ (banditStep f θ)^[k] μ_rec i) ∧
        ∑ i ∈ recSet f, μ_rec i ≤ ∑ j ∈ recSet f, (banditStep f θ)^[k] μ_rec j := by
      intro k; induction k with
      | zero =>
        refine ⟨fun i => by dsimp [μ_rec]; split_ifs <;> linarith [hμ i], le_rfl⟩
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨banditStep_nonneg f h0_le h1_le ih.1,
          le_trans ih.2 (closed_mass_monotone f h0_le h1_le (recSet_closed f) ih.1)⟩
    have hsum_rec_eq : ∑ i ∈ recSet f, μ_rec i = ∑ i ∈ recSet f, μ i :=
      Finset.sum_congr rfl (fun i hi => by simp [μ_rec, hi])
    rw [← hsum_rec_eq]
    exact (hmono S).2
  have htr_atoms : μ_tr = fun i => ∑ u ∈ transSet f, (if i = u then μ u else 0) := by
    ext i
    dsimp [μ_tr]
    by_cases hi : i ∈ transSet f
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro u _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hi hnot
    · simp only [hi, ↓reduceIte]
      refine (Finset.sum_eq_zero (fun u hu => ?_)).symm
      have hne : i ≠ u := fun h => hi (h ▸ hu)
      simp [hne]
  have htr_escape : m ^ S * ∑ u ∈ transSet f, μ u ≤
      ∑ j ∈ recSet f, (banditStep f θ)^[S] μ_tr j := by
    have hlin : ∑ j ∈ recSet f, (banditStep f θ)^[S] μ_tr j =
        ∑ u ∈ transSet f, ∑ j ∈ recSet f,
          (banditStep f θ)^[S] (fun i => if i = u then μ u else 0) j := by
      rw [htr_atoms]
      simp_rw [banditStep_linear_finset_sum]
      exact Finset.sum_comm
    rw [hlin, Finset.mul_sum]
    refine Finset.sum_le_sum (fun u _ => ?_)
    obtain ⟨bs, hbs_len, hbs_rec⟩ := exists_exact_length_S_rec f u
    have htarget_in : runBits f u bs ∈ recSet f := (mem_recSet_iff f _).mpr hbs_rec
    have hatom_nn : ∀ i, 0 ≤ (if i = u then μ u else 0) := by
      intro i; split_ifs <;> linarith [hμ u]
    have hiter_nn : ∀ r : ℕ, ∀ j,
        0 ≤ (banditStep f θ)^[r] (fun i => if i = u then μ u else 0) j := by
      intro r; induction r with
      | zero => exact hatom_nn
      | succ l ihl =>
        intro j; rw [Function.iterate_succ_apply']
        exact banditStep_nonneg f h0_le h1_le ihl j
    have hsingle := Finset.single_le_sum (fun j _ => hiter_nn S j) htarget_in
    have hpath := iterate_banditStep_runBits_lower f hm0 hm_lo hm_hi bs u
      (fun i => if i = u then μ u else 0) hatom_nn
    rw [hbs_len] at hpath
    simp only [↓reduceIte] at hpath
    exact le_trans hpath hsingle
  have hrec_total : (∑ i ∈ recSet f, μ i) + m ^ S * (∑ u ∈ transSet f, μ u) ≤
      ∑ j ∈ recSet f, (banditStep f θ)^[S] μ j := by
    have hadd : ∑ j ∈ recSet f, (banditStep f θ)^[S] μ j =
        (∑ j ∈ recSet f, (banditStep f θ)^[S] μ_rec j) +
        (∑ j ∈ recSet f, (banditStep f θ)^[S] μ_tr j) := by
      conv_lhs => rw [hμ_split]
      simp_rw [banditStep_linear_split]
      exact Finset.sum_add_distrib
    rw [hadd]
    exact add_le_add hrec_keep htr_escape
  have hp1 := hpart μ
  have hp2 := hpart ((banditStep f θ)^[S] μ)
  rw [hsum_iter] at hp2
  linarith

lemma transSet_partial_sum_bdd {S : ℕ} (hS : 1 ≤ S) (f : TransRule S) {θ : Fin S → ℝ} {m : ℝ}
    (hm_pos : 0 < m) (hm_lo : ∀ i, m ≤ θ i) (hm_hi : ∀ i, m ≤ 1 - θ i)
    (s₀ : Fin S) (K : ℕ) :
    ∑ t ∈ Finset.range K, ∑ j ∈ transSet f, distAt f θ s₀ t j ≤
      (S : ℝ) / m ^ S := by
  set α := m ^ S
  have i0 : Fin S := ⟨0, by omega⟩
  have hm_le1 : m ≤ 1 := by linarith [hm_lo i0, hm_hi i0]
  have hα_pos : 0 < α := pow_pos hm_pos S
  have hα_le1 : α ≤ 1 := pow_le_one₀ (le_of_lt hm_pos) hm_le1
  have hm0 : 0 ≤ m := le_of_lt hm_pos
  have h0_le : ∀ i, 0 ≤ θ i := fun i => le_trans hm0 (hm_lo i)
  have h1_le : ∀ i, θ i ≤ 1 := fun i => by linarith [hm0, hm_hi i]
  have hblock : ∀ q : ℕ, ∀ r < S,
      ∑ j ∈ transSet f, distAt f θ s₀ (q * S + r) j ≤ (1 - α) ^ q := by
    intro q
    induction q with
    | zero =>
      intro r _
      simp only [zero_mul, zero_add, pow_zero]
      calc ∑ j ∈ transSet f, distAt f θ s₀ r j
          ≤ ∑ j : Fin S, distAt f θ s₀ r j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun j _ _ => distAt_nonneg f h0_le h1_le s₀ r j)
        _ = 1 := distAt_sum_one f θ s₀ r
    | succ l ih =>
      intro r hr
      have hidx : (l + 1) * S + r = S + (l * S + r) := by ring
      rw [hidx]
      unfold distAt
      rw [Function.iterate_add_apply]
      have hstep := transSet_geometric_step f hm_pos hm_lo hm_hi
        (fun i => distAt_nonneg f h0_le h1_le s₀ (l * S + r) i)
      calc ∑ j ∈ transSet f, (banditStep f θ)^[S] (distAt f θ s₀ (l * S + r)) j
          ≤ (1 - α) * ∑ i ∈ transSet f, distAt f θ s₀ (l * S + r) i := hstep
        _ ≤ (1 - α) * (1 - α) ^ l :=
            mul_le_mul_of_nonneg_left (ih r hr) (by linarith)
        _ = (1 - α) ^ (l + 1) := by rw [pow_succ']
  have hS_pos : 0 < S := by omega
  calc ∑ t ∈ Finset.range K, ∑ j ∈ transSet f, distAt f θ s₀ t j
      ≤ ∑ qr ∈ Finset.range K ×ˢ Finset.range S, (1 - α) ^ qr.1 := by
        have hinj : ∀ t ∈ Finset.range K,
            (t / S, t % S) ∈ Finset.range K ×ˢ Finset.range S := by
          intro t ht
          have htk : t < K := Finset.mem_range.mp ht
          exact Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.div_le_self t S) htk),
             Finset.mem_range.mpr (Nat.mod_lt t hS_pos)⟩
        have hmap_le : ∑ t ∈ Finset.range K, (1 - α) ^ (t / S) ≤
            ∑ qr ∈ Finset.range K ×ˢ Finset.range S, (1 - α) ^ qr.1 := by
          have h := Finset.sum_le_sum_of_subset_of_nonneg
            (s := (Finset.range K).image (fun t => (t / S, t % S)))
            (t := Finset.range K ×ˢ Finset.range S)
            (f := fun qr => (1 - α) ^ qr.1)
            (by intro x hx; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx; exact hinj t ht)
            (fun qr _ _ => pow_nonneg (by linarith) qr.1)
          rw [Finset.sum_image] at h
          · exact h
          · intro t₁ _ t₂ _ heq
            have h1 : t₁ / S = t₂ / S := (Prod.mk.inj heq).1
            have h2 : t₁ % S = t₂ % S := (Prod.mk.inj heq).2
            rw [← Nat.div_add_mod t₁ S, ← Nat.div_add_mod t₂ S, h1, h2]
        refine le_trans (Finset.sum_le_sum (fun t _ => ?_)) hmap_le
        have hdiv : (t / S) * S + t % S = t := by
          have := Nat.div_add_mod t S; linarith
        conv_lhs => rw [← hdiv]
        exact hblock (t / S) (t % S) (Nat.mod_lt t hS_pos)
    _ = (S : ℝ) * ∑ q ∈ Finset.range K, (1 - α) ^ q := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← Finset.mul_sum]
    _ ≤ (S : ℝ) * (1 / α) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg S)
        have hne1 : 1 - α ≠ 1 := by linarith
        rw [geom_sum_eq hne1]
        have hneg_eq : ((1 - α) ^ K - 1) / (1 - α - 1) = (1 - (1 - α) ^ K) / α := by
          field_simp [ne_of_gt hα_pos]; ring
        rw [hneg_eq]
        have hp_nn : 0 ≤ (1 - α) ^ K := pow_nonneg (by linarith) K
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hα_pos)
    _ = (S : ℝ) / α := by ring

/-! ### Green's Measure on Transient States and Hitting Probabilities on Closed Classes -/

noncomputable def greenMeasure {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (s₀ u : Fin S) : ℝ :=
  ⨆ K : ℕ, ∑ t ∈ Finset.range K, distAt f θ s₀ t u

lemma greenMeasure_tendsto {S : ℕ} (hS : 1 ≤ S) (f : TransRule S) {θ : Fin S → ℝ} {m : ℝ}
    (hm_pos : 0 < m) (hm_lo : ∀ i, m ≤ θ i) (hm_hi : ∀ i, m ≤ 1 - θ i)
    (s₀ : Fin S) {u : Fin S} (hu : u ∈ transSet f) :
    Filter.Tendsto (fun K => ∑ t ∈ Finset.range K, distAt f θ s₀ t u)
      Filter.atTop (nhds (greenMeasure f θ s₀ u)) := by
  have hm0 : 0 ≤ m := le_of_lt hm_pos
  have h0_le : ∀ i, 0 ≤ θ i := fun i => le_trans hm0 (hm_lo i)
  have h1_le : ∀ i, θ i ≤ 1 := fun i => by linarith [hm0, hm_hi i]
  have hmono : Monotone (fun K => ∑ t ∈ Finset.range K, distAt f θ s₀ t u) := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      (fun t _ _ => distAt_nonneg f h0_le h1_le s₀ t u)
  have hbdd : BddAbove (Set.range (fun K => ∑ t ∈ Finset.range K, distAt f θ s₀ t u)) := by
    refine ⟨(S : ℝ) / m ^ S, ?_⟩
    rintro _ ⟨K, rfl⟩
    calc ∑ t ∈ Finset.range K, distAt f θ s₀ t u
        ≤ ∑ t ∈ Finset.range K, ∑ j ∈ transSet f, distAt f θ s₀ t j :=
          Finset.sum_le_sum (fun t _ =>
            Finset.single_le_sum (fun j _ => distAt_nonneg f h0_le h1_le s₀ t j) hu)
      _ ≤ (S : ℝ) / m ^ S := transSet_partial_sum_bdd hS f hm_pos hm_lo hm_hi s₀ K
  exact tendsto_atTop_ciSup hmono hbdd

lemma cesaroDist_tendsto_zero_on_trans {S : ℕ} (hS : 1 ≤ S) (f : TransRule S)
    {θ : Fin S → ℝ} {m : ℝ}
    (hm_pos : 0 < m) (hm_lo : ∀ i, m ≤ θ i) (hm_hi : ∀ i, m ≤ 1 - θ i)
    (s₀ : Fin S) {u : Fin S} (hu : u ∈ transSet f) :
    Filter.Tendsto (fun M => cesaroDist f θ s₀ M u) Filter.atTop (nhds 0) := by
  set B := (S : ℝ) / m ^ S
  have hm0 : 0 ≤ m := le_of_lt hm_pos
  have h0_le : ∀ i, 0 ≤ θ i := fun i => le_trans hm0 (hm_lo i)
  have h1_le : ∀ i, θ i ≤ 1 := fun i => by linarith [hm0, hm_hi i]
  have hupper : Filter.Tendsto (fun M : ℕ => B * (1 / (M : ℝ))) Filter.atTop (nhds 0) := by
    have ht := (tendsto_const_nhds (x := B)).mul tendsto_one_div_atTop_nhds_zero_nat
    rwa [mul_zero] at ht
  refine squeeze_zero (fun M => ?_) (fun M => ?_) hupper
  · unfold cesaroDist
    by_cases hM : M = 0
    · subst hM; simp
    · exact mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun t _ => distAt_nonneg f h0_le h1_le s₀ t u))
  · unfold cesaroDist
    by_cases hM : M = 0
    · subst hM; simp
    · have hle : ∑ t ∈ Finset.range M, distAt f θ s₀ t u ≤ B := by
        calc ∑ t ∈ Finset.range M, distAt f θ s₀ t u
            ≤ ∑ t ∈ Finset.range M, ∑ j ∈ transSet f, distAt f θ s₀ t j :=
              Finset.sum_le_sum (fun t _ =>
                Finset.single_le_sum (fun j _ => distAt_nonneg f h0_le h1_le s₀ t j) hu)
          _ ≤ B := transSet_partial_sum_bdd hS f hm_pos hm_lo hm_hi s₀ M
      calc (1 / (M : ℝ)) * ∑ t ∈ Finset.range M, distAt f θ s₀ t u
          ≤ (1 / (M : ℝ)) * B := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = B * (1 / (M : ℝ)) := mul_comm _ _

noncomputable def hitProb {S : ℕ} (f : TransRule S) (θ : Fin S → ℝ) (s₀ : Fin S)
    (R : Finset (Fin S)) : ℝ :=
  ⨆ t : ℕ, ∑ u ∈ R, distAt f θ s₀ t u

lemma hitProb_tendsto {S : ℕ} (f : TransRule S) {θ : Fin S → ℝ}
    (hθ0 : ∀ i, 0 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1)
    (s₀ : Fin S) {R : Finset (Fin S)} (hclosed : ∀ u ∈ R, ∀ b, f u b ∈ R) :
    Filter.Tendsto (fun t => ∑ u ∈ R, distAt f θ s₀ t u)
      Filter.atTop (nhds (hitProb f θ s₀ R)) := by
  have hmono : Monotone (fun t => ∑ u ∈ R, distAt f θ s₀ t u) := by
    refine monotone_nat_of_le_succ (fun t => ?_)
    simp_rw [distAt_succ]
    exact closed_mass_monotone f hθ0 hθ1 hclosed (distAt_nonneg f hθ0 hθ1 s₀ t)
  have hbdd : BddAbove (Set.range (fun t => ∑ u ∈ R, distAt f θ s₀ t u)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    calc ∑ u ∈ R, distAt f θ s₀ t u
        ≤ ∑ u : Fin S, distAt f θ s₀ t u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
            (fun u _ _ => distAt_nonneg f hθ0 hθ1 s₀ t u)
      _ = 1 := distAt_sum_one f θ s₀ t
  exact tendsto_atTop_ciSup hmono hbdd

/-! ### Elementary Cesàro Limit Preservation, Cube Compactness, and Uniqueness -/

lemma tendsto_cesaro_of_tendsto {a : ℕ → ℝ} {L : ℝ}
    (ha_bdd : ∀ t, |a t - L| ≤ 2)
    (ha : Filter.Tendsto a Filter.atTop (nhds L)) :
    Filter.Tendsto (fun M : ℕ => (1 / (M : ℝ)) * ∑ t ∈ Finset.range M, a t)
      Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := ha (ε / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((4 * (N₀ : ℝ)) / ε)
  refine ⟨max (N₀ + 1) (N₁ + 1), fun M hM => ?_⟩
  have hM_ge1 : 1 ≤ M := le_trans (by omega : 1 ≤ N₀ + 1) (le_trans (le_max_left _ _) hM)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN0_le_M : N₀ ≤ M := by
    have := le_trans (le_max_left _ _) hM; omega
  rw [Real.dist_eq]
  have hident : (1 / (M : ℝ)) * (∑ t ∈ Finset.range M, a t) - L =
      (1 / (M : ℝ)) * ∑ t ∈ Finset.range M, (a t - L) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [ne_of_gt hM_pos]
  rw [hident, abs_mul, abs_of_pos (div_pos one_pos hM_pos)]
  have hsplit : ∑ t ∈ Finset.range M, (a t - L) =
      (∑ t ∈ Finset.Ico 0 N₀, (a t - L)) + (∑ t ∈ Finset.Ico N₀ M, (a t - L)) := by
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (Nat.zero_le N₀) hN0_le_M]
  have habs_le : |∑ t ∈ Finset.range M, (a t - L)| ≤
      2 * (N₀ : ℝ) + ((M - N₀ : ℕ) : ℝ) * (ε / 2) := by
    rw [hsplit]
    calc |(∑ t ∈ Finset.Ico 0 N₀, (a t - L)) + (∑ t ∈ Finset.Ico N₀ M, (a t - L))|
        ≤ |∑ t ∈ Finset.Ico 0 N₀, (a t - L)| + |∑ t ∈ Finset.Ico N₀ M, (a t - L)| :=
          abs_add_le _ _
      _ ≤ (∑ t ∈ Finset.Ico 0 N₀, |a t - L|) + (∑ t ∈ Finset.Ico N₀ M, |a t - L|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ _t ∈ Finset.Ico 0 N₀, (2 : ℝ)) + (∑ _t ∈ Finset.Ico N₀ M, (ε / 2)) := by
          refine add_le_add (Finset.sum_le_sum (fun t _ => ha_bdd t))
            (Finset.sum_le_sum (fun t ht => ?_))
          have hge : N₀ ≤ t := (Finset.mem_Ico.mp ht).1
          have hd := hN₀ t hge
          rw [Real.dist_eq] at hd
          exact le_of_lt hd
      _ = 2 * (N₀ : ℝ) + ((M - N₀ : ℕ) : ℝ) * (ε / 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hMN_le : ((M - N₀ : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M N₀
  have hM_gt : (4 * (N₀ : ℝ)) / ε < (M : ℝ) := by
    have hge : N₁ < M := by
      have := le_trans (le_max_right _ _) hM; omega
    exact lt_trans hN₁ (by exact_mod_cast hge)
  have h2N0 : 2 * (N₀ : ℝ) < (M : ℝ) * (ε / 2) := by
    have := (div_lt_iff₀ hε).mp hM_gt
    linarith
  rw [one_div, inv_mul_lt_iff₀ hM_pos]
  have hpart2 : ((M - N₀ : ℕ) : ℝ) * (ε / 2) ≤ (M : ℝ) * (ε / 2) :=
    mul_le_mul_of_nonneg_right hMN_le (by linarith)
  linarith

lemma exists_subseq_tendsto_cube {S : ℕ} {seq : ℕ → Fin S → ℝ}
    (hbdd : ∀ n i, 0 ≤ seq n i ∧ seq n i ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ lim : Fin S → ℝ, ∀ i : Fin S,
        Filter.Tendsto (fun k => seq (φ k) i) Filter.atTop (nhds (lim i)) := by
  suffices h : ∀ m : ℕ, m ≤ S →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ lim : Fin S → ℝ, ∀ i : Fin S, i.val < m →
          Filter.Tendsto (fun k => seq (φ k) i) Filter.atTop (nhds (lim i)) by
    obtain ⟨φ, hφ, lim, hlim⟩ := h S le_rfl
    exact ⟨φ, hφ, lim, fun i => hlim i i.isLt⟩
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨id, strictMono_id, fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro hr
    obtain ⟨φ₀, hφ₀, lim₀, hlim₀⟩ := ih (Nat.le_of_succ_le hr)
    set idx : Fin S := ⟨r, hr⟩
    have hin : ∀ k, seq (φ₀ k) idx ∈ Set.Icc (0 : ℝ) 1 :=
      fun k => ⟨(hbdd (φ₀ k) idx).1, (hbdd (φ₀ k) idx).2⟩
    obtain ⟨y, _, ψ, hψ_mono, hψ_tend⟩ := isCompact_Icc.tendsto_subseq hin
    refine ⟨φ₀ ∘ ψ, hφ₀.comp hψ_mono, fun i => if i = idx then y else lim₀ i, ?_⟩
    intro i hi
    by_cases heq : i = idx
    · subst heq; simp only [↓reduceIte]; exact hψ_tend
    · simp only [heq, ↓reduceIte]
      have hilt : i.val < r := by
        have hne : i.val ≠ r := fun h => heq (Fin.ext h)
        omega
      exact (hlim₀ i hilt).comp hψ_mono.tendsto_atTop

/-! ### Restriction to Closed Strongly Connected Submachines and 6-Line Uniqueness -/

noncomputable def subMachine {S : ℕ} (f : TransRule S) (R : Finset (Fin S))
    (hclosed : ∀ u ∈ R, ∀ b, f u b ∈ R) : TransRule R.card :=
  let eqv := R.equivFin
  fun i b => eqv ⟨f (eqv.symm i).1 b, hclosed _ (eqv.symm i).2 b⟩

noncomputable def subBias {S : ℕ} (θ : Fin S → ℝ) (R : Finset (Fin S)) : Fin R.card → ℝ :=
  fun i => θ ((R.equivFin).symm i).1

noncomputable def subArm {S : ℕ} (e : ArmRule S) (R : Finset (Fin S)) : ArmRule R.card :=
  fun i => e ((R.equivFin).symm i).1

lemma subBias_armBias0 {S : ℕ} (p q : ℝ) (e : ArmRule S) (R : Finset (Fin S)) :
    subBias (armBias0 p q e) R = armBias0 p q (subArm e R) := by
  ext i; rfl

lemma subBias_armBias1 {S : ℕ} (p q : ℝ) (e : ArmRule S) (R : Finset (Fin S)) :
    subBias (armBias1 p q e) R = armBias1 p q (subArm e R) := by
  ext i; rfl

lemma subMachine_irreducible {S : ℕ} {f : TransRule S} {R : Finset (Fin S)}
    (hclosed : ∀ u ∈ R, ∀ b, f u b ∈ R)
    (hsc : ∀ u ∈ R, ∀ v ∈ R, Reach f u v) :
    IsIrreducible (subMachine f R hclosed) := by
  set eqv := R.equivFin
  intro i j
  have hreach := hsc (eqv.symm i).1 (eqv.symm i).2 (eqv.symm j).1 (eqv.symm j).2
  suffices h : ∀ u v : Fin S, Reach f u v → ∀ hu : u ∈ R, ∀ hv : v ∈ R,
      Reach (subMachine f R hclosed) (eqv ⟨u, hu⟩) (eqv ⟨v, hv⟩) by
    have := h (eqv.symm i).1 (eqv.symm j).1 hreach (eqv.symm i).2 (eqv.symm j).2
    simpa [eqv] using this
  intro u v huv
  induction huv with
  | refl => intro hu _; exact Relation.ReflTransGen.refl
  | @tail mid c h_umid hstep ih =>
    intro hu hc
    have hmid_in : mid ∈ R := by
      clear hstep hc ih
      induction h_umid with
      | refl => exact hu
      | @tail m1 m2 _ hs ihm =>
        rcases hs with h1 | h0
        · rw [← h1]; exact hclosed m1 ihm true
        · rw [← h0]; exact hclosed m1 ihm false
    refine Relation.ReflTransGen.tail (ih hu hmid_in) ?_
    unfold subMachine
    rcases hstep with h1 | h0
    · left; simp [eqv, h1]
    · right; simp [eqv, h0]

lemma irreducible_invariant_unique {k : ℕ} {g : TransRule k} {θ : Fin k → ℝ} {m : ℝ}
    (hk : 1 ≤ k) (hirr : IsIrreducible g)
    (hm_pos : 0 < m) (hm_lo : ∀ i, m ≤ θ i) (hm_hi : ∀ i, m ≤ 1 - θ i)
    {u v : Fin k → ℝ}
    (hinv_u : banditStep g θ u = u) (hstat_v : IsStationary g θ v)
    (hsum_eq : ∑ i : Fin k, u i = ∑ i : Fin k, v i) :
    u = v := by
  have hv_pos : ∀ i, 0 < v i :=
    stationary_strict_pos_of_irreducible hirr hm_pos hm_lo hm_hi hstat_v
  have hθ0 : ∀ i, 0 < θ i := fun i => lt_of_lt_of_le hm_pos (hm_lo i)
  have hθ1 : ∀ i, 0 < 1 - θ i := fun i => lt_of_lt_of_le hm_pos (hm_hi i)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun i => u i / v i) hne
  set M := u j_max / v j_max
  have hu_le : ∀ i : Fin k, u i ≤ M * v i := fun i =>
    (div_le_iff₀ (hv_pos i)).mp (hj_max i (Finset.mem_univ i))
  have hpull : ∀ x y : Fin k, (g x true = y ∨ g x false = y) →
      u y = M * v y → u x = M * v x := by
    intro x y hedge hy_eq
    have hdiff0 : ∑ i : Fin k, (M * v i - u i) *
        ((if g i true = y then θ i else 0) + (if g i false = y then 1 - θ i else 0)) = 0 := by
      have h1 : M * banditStep g θ v y - banditStep g θ u y = M * v y - u y := by
        rw [hstat_v.2.2, hinv_u]
      have h2 : M * banditStep g θ v y - banditStep g θ u y =
          ∑ i : Fin k, (M * v i - u i) *
            ((if g i true = y then θ i else 0) + (if g i false = y then 1 - θ i else 0)) := by
        unfold banditStep
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      linarith
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ (M * v i - u i) *
          ((if g i true = y then θ i else 0) + (if g i false = y then 1 - θ i else 0)) := by
      intro i _
      have a1 : 0 ≤ if g i true = y then θ i else 0 := by split_ifs <;> linarith [hθ0 i]
      have a2 : 0 ≤ if g i false = y then 1 - θ i else 0 := by split_ifs <;> linarith [hθ1 i]
      exact mul_nonneg (by linarith [hu_le i]) (add_nonneg a1 a2)
    have hx0 : (M * v x - u x) *
        ((if g x true = y then θ x else 0) + (if g x false = y then 1 - θ x else 0)) ≤ 0 := by
      calc (M * v x - u x) *
            ((if g x true = y then θ x else 0) + (if g x false = y then 1 - θ x else 0))
          ≤ ∑ i : Fin k, (M * v i - u i) *
              ((if g i true = y then θ i else 0) + (if g i false = y then 1 - θ i else 0)) :=
            Finset.single_le_sum hnn (Finset.mem_univ x)
        _ = 0 := hdiff0
    have hprob_pos : 0 < (if g x true = y then θ x else 0) +
        (if g x false = y then 1 - θ x else 0) := by
      rcases hedge with ht | hf
      · have h0 : 0 ≤ if g x false = y then 1 - θ x else 0 := by split_ifs <;> linarith [hθ1 x]
        simp only [ht, ↓reduceIte] at h0 ⊢
        linarith [hθ0 x]
      · have h1 : 0 ≤ if g x true = y then θ x else 0 := by split_ifs <;> linarith [hθ0 x]
        simp only [hf, ↓reduceIte] at h1 ⊢
        linarith [hθ1 x]
    have term_eq0 : (M * v x - u x) *
        ((if g x true = y then θ x else 0) + (if g x false = y then 1 - θ x else 0)) = 0 :=
      le_antisymm hx0 (hnn x (Finset.mem_univ x))
    rcases mul_eq_zero.mp term_eq0 with hsub | hp0
    · linarith
    · linarith
  have hall_eq : ∀ dst : Fin k, u dst = M * v dst := by
    intro dst
    have hr := hirr dst j_max
    suffices hprop : ∀ a b : Fin k, Reach g a b → u b = M * v b → u a = M * v a by
      refine hprop dst j_max hr ?_
      dsimp [M]; exact (div_mul_cancel₀ _ (ne_of_gt (hv_pos j_max))).symm
    intro a b hab
    induction hab with
    | refl => exact id
    | @tail mid c _ hstep ih =>
      intro hc; exact ih (hpull mid c hstep hc)
  have hsum_M : ∑ i : Fin k, u i = M * ∑ i : Fin k, v i := by
    simp_rw [hall_eq, ← Finset.mul_sum]
  rw [hstat_v.2.1] at hsum_eq hsum_M
  have hM1 : M = 1 := by linarith
  ext i
  rw [hall_eq i, hM1, one_mul]

lemma subMachine_banditStep_restrict {S : ℕ} {f : TransRule S} {θ : Fin S → ℝ} {μ : Fin S → ℝ}
    (hinv : banditStep f θ μ = μ)
    (htrans0 : ∀ i ∈ transSet f, μ i = 0)
    {u₀ : Fin S} (hu₀ : IsRec f u₀) :
    let R := recClass f u₀
    let hclosed := fun _u hu b => recClass_closed hu₀ hu b
    banditStep (subMachine f R hclosed) (subBias θ R)
      (fun i => μ ((R.equivFin).symm i).1) =
      fun i => μ ((R.equivFin).symm i).1 := by
  dsimp only
  set R := recClass f u₀
  set eqv := R.equivFin
  have hclosed : ∀ u ∈ R, ∀ b, f u b ∈ R := fun u hu b => recClass_closed hu₀ hu b
  ext j
  have htarget : μ (eqv.symm j).1 = banditStep f θ μ (eqv.symm j).1 := by rw [hinv]
  rw [htarget]
  unfold banditStep subMachine subBias
  dsimp only
  have hout0 : ∀ i : Fin S, i ∉ R →
      μ i * ((if f i true = (eqv.symm j).1 then θ i else 0) +
             (if f i false = (eqv.symm j).1 then 1 - θ i else 0)) = 0 := by
    intro i hi_not
    by_cases hir : IsRec f i
    · have hdisj : Disjoint (recClass f i) R := by
        rcases recClass_eq_or_disjoint hir hu₀ with heq | hd
        · exfalso; apply hi_not
          change i ∈ recClass f u₀
          rw [← heq, mem_recClass_iff]
          exact Relation.ReflTransGen.refl
        · exact hd
      have h1 : f i true ≠ (eqv.symm j).1 := by
        intro h
        have hin1 : f i true ∈ recClass f i := (isRec_step hir true).2
        have hin2 : f i true ∈ R := h ▸ (eqv.symm j).2
        exact Finset.disjoint_left.mp hdisj hin1 hin2
      have h0 : f i false ≠ (eqv.symm j).1 := by
        intro h
        have hin1 : f i false ∈ recClass f i := (isRec_step hir false).2
        have hin2 : f i false ∈ R := h ▸ (eqv.symm j).2
        exact Finset.disjoint_left.mp hdisj hin1 hin2
      simp [h1, h0]
    · rw [htrans0 i ((mem_transSet_iff f i).mpr hir), zero_mul]
  have hsum_R : (∑ i : Fin S, μ i *
      ((if f i true = (eqv.symm j).1 then θ i else 0) +
       (if f i false = (eqv.symm j).1 then 1 - θ i else 0))) =
      ∑ i ∈ R, μ i *
        ((if f i true = (eqv.symm j).1 then θ i else 0) +
         (if f i false = (eqv.symm j).1 then 1 - θ i else 0)) := by
    rw [← Finset.sum_subset (Finset.subset_univ R)]
    intro x _ hx; exact hout0 x hx
  rw [hsum_R, ← Finset.sum_attach R]
  have hattach_univ : R.attach = (Finset.univ : Finset {x // x ∈ R}) := rfl
  rw [hattach_univ, ← Equiv.sum_comp eqv.symm (fun x : {x // x ∈ R} => μ x.1 *
    ((if f x.1 true = (eqv.symm j).1 then θ x.1 else 0) +
     (if f x.1 false = (eqv.symm j).1 then 1 - θ x.1 else 0)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 2
  · simp only [← Equiv.eq_symm_apply, Subtype.ext_iff]; rfl
  · simp only [← Equiv.eq_symm_apply, Subtype.ext_iff]; rfl

/-! ### Exact Convergence of `cesaroDist` for Arbitrary Deterministic Bandit Machines -/

lemma subseq_limit_characterization {S : ℕ} (hS : 1 ≤ S) (f : TransRule S)
    {θ : Fin S → ℝ} {m : ℝ}
    (hm_pos : 0 < m) (hm_lo : ∀ i, m ≤ θ i) (hm_hi : ∀ i, m ≤ 1 - θ i)
    (s₀ : Fin S)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {μ : Fin S → ℝ}
    (htend : ∀ i : Fin S,
      Filter.Tendsto (fun k => cesaroDist f θ s₀ (φ k + 1) i) Filter.atTop (nhds (μ i))) :
    IsStationary f θ μ ∧
      (∀ i ∈ transSet f, μ i = 0) ∧
      (∀ i : Fin S, ¬ Reach f s₀ i → μ i = 0) ∧
      (∀ u₀ : Fin S, IsRec f u₀ → ∑ u ∈ recClass f u₀, μ u = hitProb f θ s₀ (recClass f u₀)) := by
  have hm0 : 0 ≤ m := le_of_lt hm_pos
  have h0_le : ∀ i, 0 ≤ θ i := fun i => le_trans hm0 (hm_lo i)
  have h1_le : ∀ i, θ i ≤ 1 := fun i => by linarith [hm0, hm_hi i]
  have hφ1 : StrictMono (fun k => φ k + 1) := fun a b hab => Nat.add_lt_add_right (hφ hab) 1
  have hnonneg : ∀ i, 0 ≤ μ i := fun i =>
    ge_of_tendsto (htend i) (Filter.Eventually.of_forall (fun k =>
      ((cesaroDist_bounds f h0_le h1_le s₀ (by omega : 1 ≤ φ k + 1)).1 i).1))
  have hsum1 : ∑ i : Fin S, μ i = 1 := by
    have htsum : Filter.Tendsto (fun k => ∑ i : Fin S, cesaroDist f θ s₀ (φ k + 1) i)
        Filter.atTop (nhds (∑ i : Fin S, μ i)) :=
      tendsto_sum_finset _ (fun i _ => htend i)
    have hconst : Filter.Tendsto (fun k => ∑ i : Fin S, cesaroDist f θ s₀ (φ k + 1) i)
        Filter.atTop (nhds 1) := by
      have heq : (fun k => ∑ i : Fin S, cesaroDist f θ s₀ (φ k + 1) i) = fun _ => 1 := by
        ext k; exact (cesaroDist_bounds f h0_le h1_le s₀ (by omega)).2
      rw [heq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htsum hconst
  have hinv : banditStep f θ μ = μ := by
    ext j
    have hstep_tend : Filter.Tendsto
        (fun k => banditStep f θ (cesaroDist f θ s₀ (φ k + 1)) j)
        Filter.atTop (nhds (banditStep f θ μ j)) := by
      unfold banditStep
      refine tendsto_sum_finset _ (fun i _ => (htend i).mul_const _)
    have hdiff_tend : Filter.Tendsto
        (fun k => banditStep f θ (cesaroDist f θ s₀ (φ k + 1)) j -
          cesaroDist f θ s₀ (φ k + 1) j)
        Filter.atTop (nhds 0) := by
      have hup : Filter.Tendsto (fun k : ℕ => (2 : ℝ) * (1 / ((φ k + 1 : ℕ) : ℝ)))
          Filter.atTop (nhds 0) := by
        have ht := (tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_one_div_atTop_nhds_zero_nat.comp hφ1.tendsto_atTop)
        rw [mul_zero] at ht
        exact ht
      refine squeeze_zero_norm (fun k => ?_) hup
      rw [Real.norm_eq_abs, banditStep_cesaroDist_telescope, abs_mul]
      have hM_pos : (0 : ℝ) < ((φ k + 1 : ℕ) : ℝ) := by positivity
      rw [abs_of_pos (div_pos one_pos hM_pos)]
      have hd_bdd : |distAt f θ s₀ (φ k + 1) j - initDist s₀ j| ≤ 2 := by
        have a1 := distAt_nonneg f h0_le h1_le s₀ (φ k + 1) j
        have a2 := distAt_le_one f h0_le h1_le s₀ (φ k + 1) j
        have b1 : 0 ≤ initDist s₀ j ∧ initDist s₀ j ≤ 1 := by
          unfold initDist; split_ifs <;> constructor <;> norm_num
        rw [abs_le]; constructor <;> linarith
      calc (1 / ((φ k + 1 : ℕ) : ℝ)) * |distAt f θ s₀ (φ k + 1) j - initDist s₀ j|
          ≤ (1 / ((φ k + 1 : ℕ) : ℝ)) * 2 := mul_le_mul_of_nonneg_left hd_bdd (by positivity)
        _ = 2 * (1 / ((φ k + 1 : ℕ) : ℝ)) := mul_comm _ _
    have hsub := hstep_tend.sub (htend j)
    have h0 := tendsto_nhds_unique hsub hdiff_tend
    linarith
  have htr0 : ∀ i ∈ transSet f, μ i = 0 := fun i hi =>
    tendsto_nhds_unique (htend i)
      ((cesaroDist_tendsto_zero_on_trans hS f hm_pos hm_lo hm_hi s₀ hi).comp hφ1.tendsto_atTop)
  have hunreach0 : ∀ i : Fin S, ¬ Reach f s₀ i → μ i = 0 := by
    intro i hnr
    have hzero : (fun k => cesaroDist f θ s₀ (φ k + 1) i) = fun _ => 0 := by
      ext k; unfold cesaroDist
      simp_rw [distAt_eq_zero_of_not_reach f θ s₀ _ hnr]
      simp
    have ht0 : Filter.Tendsto (fun k => cesaroDist f θ s₀ (φ k + 1) i)
        Filter.atTop (nhds 0) := by rw [hzero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (htend i) ht0
  have hrec_mass : ∀ u₀ : Fin S, IsRec f u₀ →
      ∑ u ∈ recClass f u₀, μ u = hitProb f θ s₀ (recClass f u₀) := by
    intro u₀ hu₀
    set R := recClass f u₀
    have hclosed : ∀ u ∈ R, ∀ b, f u b ∈ R := fun u hu b => recClass_closed hu₀ hu b
    have hhit := hitProb_tendsto f h0_le h1_le s₀ hclosed
    have hhit_bdd : ∀ t, |(∑ u ∈ R, distAt f θ s₀ t u) - hitProb f θ s₀ R| ≤ 2 := by
      intro t
      have hs0 : 0 ≤ ∑ u ∈ R, distAt f θ s₀ t u :=
        Finset.sum_nonneg (fun u _ => distAt_nonneg f h0_le h1_le s₀ t u)
      have hs1 : ∑ u ∈ R, distAt f θ s₀ t u ≤ 1 := by
        calc ∑ u ∈ R, distAt f θ s₀ t u
            ≤ ∑ u : Fin S, distAt f θ s₀ t u :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
                (fun u _ _ => distAt_nonneg f h0_le h1_le s₀ t u)
          _ = 1 := distAt_sum_one f θ s₀ t
      have hp0 : 0 ≤ hitProb f θ s₀ R :=
        ge_of_tendsto hhit (Filter.Eventually.of_forall (fun r =>
          Finset.sum_nonneg (fun u _ => distAt_nonneg f h0_le h1_le s₀ r u)))
      have hp1 : hitProb f θ s₀ R ≤ 1 :=
        le_of_tendsto hhit (Filter.Eventually.of_forall (fun r => by
          calc ∑ u ∈ R, distAt f θ s₀ r u
              ≤ ∑ u : Fin S, distAt f θ s₀ r u :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
                  (fun u _ _ => distAt_nonneg f h0_le h1_le s₀ r u)
            _ = 1 := distAt_sum_one f θ s₀ r))
      rw [abs_le]; constructor <;> linarith
    have hces := (tendsto_cesaro_of_tendsto hhit_bdd hhit).comp hφ1.tendsto_atTop
    change Filter.Tendsto (fun k => (1 / ((φ k + 1 : ℕ) : ℝ)) *
      ∑ t ∈ Finset.range (φ k + 1), ∑ u ∈ R, distAt f θ s₀ t u) Filter.atTop
      (nhds (hitProb f θ s₀ R)) at hces
    have hces_eq : (fun k => (1 / ((φ k + 1 : ℕ) : ℝ)) *
        ∑ t ∈ Finset.range (φ k + 1), ∑ u ∈ R, distAt f θ s₀ t u) =
        fun k => ∑ u ∈ R, cesaroDist f θ s₀ (φ k + 1) u := by
      ext k; unfold cesaroDist
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hces_eq] at hces
    exact tendsto_nhds_unique (tendsto_sum_finset R (fun u _ => htend u)) hces
  exact ⟨⟨hnonneg, hsum1, hinv⟩, htr0, hunreach0, hrec_mass⟩

lemma subseq_limits_agree {S : ℕ} (_hS : 1 ≤ S) (f : TransRule S)
    {θ : Fin S → ℝ} {m : ℝ}
    (hm_pos : 0 < m) (hm_lo : ∀ i, m ≤ θ i) (hm_hi : ∀ i, m ≤ 1 - θ i)
    (s₀ : Fin S)
    {μ₁ μ₂ : Fin S → ℝ}
    (h₁ : IsStationary f θ μ₁ ∧ (∀ i ∈ transSet f, μ₁ i = 0) ∧
      (∀ u₀ : Fin S, IsRec f u₀ → ∑ u ∈ recClass f u₀, μ₁ u = hitProb f θ s₀ (recClass f u₀)))
    (h₂ : IsStationary f θ μ₂ ∧ (∀ i ∈ transSet f, μ₂ i = 0) ∧
      (∀ u₀ : Fin S, IsRec f u₀ → ∑ u ∈ recClass f u₀, μ₂ u = hitProb f θ s₀ (recClass f u₀))) :
    μ₁ = μ₂ := by
  ext x
  by_cases hrec : IsRec f x
  · set R := recClass f x
    set A := hitProb f θ s₀ R
    have hsum1 : ∑ u ∈ R, μ₁ u = A := h₁.2.2 x hrec
    have hsum2 : ∑ u ∈ R, μ₂ u = A := h₂.2.2 x hrec
    have hxR : x ∈ R := (mem_recClass_iff f x x).mpr Relation.ReflTransGen.refl
    by_cases hA0 : A ≤ 0
    · have h0_1 : μ₁ x ≤ 0 := by
        have hs := Finset.single_le_sum (fun u _ => h₁.1.1 u) hxR
        linarith
      have h0_2 : μ₂ x ≤ 0 := by
        have hs := Finset.single_le_sum (fun u _ => h₂.1.1 u) hxR
        linarith
      linarith [h₁.1.1 x, h₂.1.1 x]
    · have hA_pos : 0 < A := lt_of_not_ge hA0
      have hclosed : ∀ u ∈ R, ∀ b, f u b ∈ R := fun u hu b => recClass_closed hrec hu b
      have hsc : ∀ u ∈ R, ∀ v ∈ R, Reach f u v := by
        intro u hu v hv
        have hxu := (mem_recClass_iff f x u).mp hu
        have hxv := (mem_recClass_iff f x v).mp hv
        exact (hrec u hxu).trans hxv
      have hirr_sub := subMachine_irreducible hclosed hsc
      have hk1 : 1 ≤ R.card := Finset.card_pos.mpr ⟨x, hxR⟩
      set eqv := R.equivFin
      set u_sub : Fin R.card → ℝ := fun i => μ₁ (eqv.symm i).1 / A
      set v_sub : Fin R.card → ℝ := fun i => μ₂ (eqv.symm i).1 / A
      have hinv1 := subMachine_banditStep_restrict h₁.1.2.2 h₁.2.1 hrec
      have hinv2 := subMachine_banditStep_restrict h₂.1.2.2 h₂.2.1 hrec
      have hinv_u : banditStep (subMachine f R hclosed) (subBias θ R) u_sub = u_sub := by
        ext j
        have hj := congr_fun hinv1 j
        dsimp [u_sub] at hj ⊢
        unfold banditStep at hj ⊢
        have : ∑ i : Fin R.card, (μ₁ (eqv.symm i).1 / A) *
            ((if subMachine f R hclosed i true = j then subBias θ R i else 0) +
             (if subMachine f R hclosed i false = j then 1 - subBias θ R i else 0)) =
            (∑ i : Fin R.card, μ₁ (eqv.symm i).1 *
              ((if subMachine f R hclosed i true = j then subBias θ R i else 0) +
               (if subMachine f R hclosed i false = j then 1 - subBias θ R i else 0))) / A := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [this, hj]
      have hinv_v : banditStep (subMachine f R hclosed) (subBias θ R) v_sub = v_sub := by
        ext j
        have hj := congr_fun hinv2 j
        dsimp [v_sub] at hj ⊢
        unfold banditStep at hj ⊢
        have : ∑ i : Fin R.card, (μ₂ (eqv.symm i).1 / A) *
            ((if subMachine f R hclosed i true = j then subBias θ R i else 0) +
             (if subMachine f R hclosed i false = j then 1 - subBias θ R i else 0)) =
            (∑ i : Fin R.card, μ₂ (eqv.symm i).1 *
              ((if subMachine f R hclosed i true = j then subBias θ R i else 0) +
               (if subMachine f R hclosed i false = j then 1 - subBias θ R i else 0))) / A := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [this, hj]
      have hsum_e : ∀ ν : Fin S → ℝ, ∑ i : Fin R.card, ν (eqv.symm i).1 = ∑ u ∈ R, ν u := by
        intro ν
        rw [← Finset.sum_attach R]
        exact Equiv.sum_comp eqv.symm (fun u : {u // u ∈ R} => ν u.1)
      have hsum_u1 : ∑ i : Fin R.card, u_sub i = 1 := by
        dsimp [u_sub]; rw [← Finset.sum_div, hsum_e, hsum1, div_self (ne_of_gt hA_pos)]
      have hsum_v1 : ∑ i : Fin R.card, v_sub i = 1 := by
        dsimp [v_sub]; rw [← Finset.sum_div, hsum_e, hsum2, div_self (ne_of_gt hA_pos)]
      have hstat_v : IsStationary (subMachine f R hclosed) (subBias θ R) v_sub :=
        ⟨fun i => div_nonneg (h₂.1.1 _) (le_of_lt hA_pos), hsum_v1, hinv_v⟩
      have hm_lo_sub : ∀ i, m ≤ subBias θ R i := fun i => hm_lo _
      have hm_hi_sub : ∀ i, m ≤ 1 - subBias θ R i := fun i => hm_hi _
      have heq_uv := irreducible_invariant_unique hk1 hirr_sub hm_pos hm_lo_sub hm_hi_sub
        hinv_u hstat_v (hsum_u1.trans hsum_v1.symm)
      have hpt := congr_fun heq_uv (eqv ⟨x, hxR⟩)
      dsimp [u_sub, v_sub] at hpt
      simp only [Equiv.symm_apply_apply] at hpt
      exact (div_left_inj₀ (ne_of_gt hA_pos)).mp hpt
  · rw [h₁.2.1 x ((mem_transSet_iff f x).mpr hrec),
        h₂.2.1 x ((mem_transSet_iff f x).mpr hrec)]

theorem exists_unique_cesaroDist_limit {S : ℕ} (hS : 1 ≤ S) (f : TransRule S)
    {θ : Fin S → ℝ} {m : ℝ}
    (hm_pos : 0 < m) (hm_lo : ∀ i, m ≤ θ i) (hm_hi : ∀ i, m ≤ 1 - θ i)
    (s₀ : Fin S) :
    ∃ μ : Fin S → ℝ,
      (∀ i : Fin S, Filter.Tendsto (fun M => cesaroDist f θ s₀ M i) Filter.atTop (nhds (μ i))) ∧
      IsStationary f θ μ ∧
      (∀ i ∈ transSet f, μ i = 0) ∧
      (∀ i : Fin S, ¬ Reach f s₀ i → μ i = 0) ∧
      (∀ u₀ : Fin S, IsRec f u₀ → ∑ u ∈ recClass f u₀, μ u = hitProb f θ s₀ (recClass f u₀)) := by
  have hm0 : 0 ≤ m := le_of_lt hm_pos
  have h0_le : ∀ i, 0 ≤ θ i := fun i => le_trans hm0 (hm_lo i)
  have h1_le : ∀ i, θ i ≤ 1 := fun i => by linarith [hm0, hm_hi i]
  have hbdd : ∀ n i, 0 ≤ cesaroDist f θ s₀ (n + 1) i ∧ cesaroDist f θ s₀ (n + 1) i ≤ 1 :=
    fun n i => (cesaroDist_bounds f h0_le h1_le s₀ (by omega : 1 ≤ n + 1)).1 i
  obtain ⟨φ₀, hφ₀, μ, hμ_tend⟩ := exists_subseq_tendsto_cube hbdd
  obtain ⟨hstat, htr0, hunr0, hrec_m⟩ :=
    subseq_limit_characterization hS f hm_pos hm_lo hm_hi s₀ hφ₀ hμ_tend
  refine ⟨μ, fun i₀ => ?_, hstat, htr0, hunr0, hrec_m⟩
  suffices hshift : Filter.Tendsto (fun n => cesaroDist f θ s₀ (n + 1) i₀)
      Filter.atTop (nhds (μ i₀)) by
    rw [Metric.tendsto_atTop] at hshift ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hshift ε hε
    refine ⟨N₀ + 1, fun M hM => ?_⟩
    have hMeq : M = (M - 1) + 1 := by omega
    rw [hMeq]
    exact hN₀ (M - 1) (by omega)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  have hex_bad : ∃ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ε ≤ dist (cesaroDist f θ s₀ (n + 1) i₀) (μ i₀) := by
    by_contra hno
    apply hnot
    intro ε hε
    by_contra hN
    refine hno ⟨ε, hε, fun N => ?_⟩
    by_contra hall_lt
    apply hN
    refine ⟨N, fun n hn => lt_of_not_ge (fun hge => hall_lt ⟨n, hn, hge⟩)⟩
  obtain ⟨ε, hε, hbad⟩ := hex_bad
  let badSeq : ℕ → ℕ := fun k =>
    Nat.recOn k (Classical.choose (hbad 0))
      (fun _ prev => Classical.choose (hbad (prev + 1)))
  have hbad_mono : StrictMono badSeq := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    have hspec := Classical.choose_spec (hbad (badSeq k + 1))
    exact Nat.lt_of_succ_le hspec.1
  have hbad_dist : ∀ k, ε ≤ dist (cesaroDist f θ s₀ (badSeq k + 1) i₀) (μ i₀) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hbad 0)).2
    | succ l => exact (Classical.choose_spec (hbad (badSeq l + 1))).2
  have hbdd_sub : ∀ k i,
      0 ≤ cesaroDist f θ s₀ (badSeq k + 1) i ∧ cesaroDist f θ s₀ (badSeq k + 1) i ≤ 1 :=
    fun k i => hbdd (badSeq k) i
  obtain ⟨ψ, hψ_mono, μ', hμ'_tend⟩ := exists_subseq_tendsto_cube hbdd_sub
  obtain ⟨hstat', htr0', _, hrec_m'⟩ :=
    subseq_limit_characterization hS f hm_pos hm_lo hm_hi s₀ (hbad_mono.comp hψ_mono) hμ'_tend
  have heq_μ : μ' = μ :=
    subseq_limits_agree hS f hm_pos hm_lo hm_hi s₀ ⟨hstat', htr0', hrec_m'⟩ ⟨hstat, htr0, hrec_m⟩
  subst heq_μ
  have ht_i0 := hμ'_tend i₀
  rw [Metric.tendsto_atTop] at ht_i0
  obtain ⟨K₀, hK₀⟩ := ht_i0 ε hε
  have hlt := hK₀ K₀ le_rfl
  have hge := hbad_dist (ψ K₀)
  linarith

/-- Corollary: on a strongly connected (`IsIrreducible`) graph, any explicit stationary
distribution `μ` is automatically the exact coordinatewise Cesàro limit from any `s₀`. -/
lemma cesaroDist_tendsto_of_irreducible_stationary {S : ℕ} (hS : 1 ≤ S)
    {f : TransRule S} {θ : Fin S → ℝ} {m : ℝ}
    (hirr : IsIrreducible f)
    (hm_pos : 0 < m) (hm_lo : ∀ i, m ≤ θ i) (hm_hi : ∀ i, m ≤ 1 - θ i)
    (s₀ : Fin S) {μ : Fin S → ℝ} (hstat : IsStationary f θ μ) :
    ∀ i : Fin S, Filter.Tendsto (fun M => cesaroDist f θ s₀ M i) Filter.atTop (nhds (μ i)) := by
  obtain ⟨μ_lim, htend, hstat_lim, _, _, _⟩ :=
    exists_unique_cesaroDist_limit hS f hm_pos hm_lo hm_hi s₀
  have heq : μ_lim = μ :=
    irreducible_invariant_unique hS hirr hm_pos hm_lo hm_hi hstat_lim.2.2 hstat
      (hstat_lim.2.1.trans hstat.2.1.symm)
  subst heq
  exact htend

end CoverHellmanBandit
