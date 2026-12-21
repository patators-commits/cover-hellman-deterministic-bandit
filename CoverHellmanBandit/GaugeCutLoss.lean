module

public import CoverHellmanBandit.MarkovChain
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Gauge-Sorted Cut-Loss Identity, Regular Cut Concentration, and Midpoint Potential Step

Formalizes the arrow-normalized gauge representation of deterministic two-armed bandits:
- Arrow normalization `normTrans f e` aligning `true` with `H₀`-favoring symbols at every state
- Exact gauge arrow identities `w₀ α₀ = ℓ_T λ̃ (w₁ α₁)` and `w₀ (1 - α₀) = (1/ℓ_H) λ̃ (w₁ (1 - α₁))`
- State sorting by gauge likelihood ratio `λ̃ᵢ = (w₀ᵢ / w₁ᵢ) * (ℓ_H / ℓ_T)^{1_{e(i)=A}}`
- Cut-flux conservation, positivity, sandwich `(1/ℓ_H) λ̃_{k+1} Φ₁ ≤ Φ₀ ≤ ℓ_T λ̃_k Φ₁`,
  and canonical gauge cut loss `0 ≤ ℓ̃_k ≤ 2 E_HT_rand`
- Regular gauge-cut concentration and 4-arm-pair midpoint potential drift bound
  `|Ψ_{k+1} - Ψ_k| ≤ σ_mid(p, q) + δ(p, q)` (with exact cancellation on mixed cuts `AB`/`BA`)
- Fiber block decomposition `blockId`, `blockLen`, and `block_count_bound`.
-/

namespace CoverHellmanBandit

set_option maxHeartbeats 400000

/-! ### Arrow Normalization (`true` Always Favors `H₀`) -/

def normTrans {n : ℕ} (f : TransRule n) (e : ArmRule n) : TransRule n :=
  fun i b => if e i then f i b else f i (!b)

noncomputable def normBias0 {n : ℕ} (p q : ℝ) (e : ArmRule n) (i : Fin n) : ℝ :=
  if e i then p else 1 - q

noncomputable def normBias1 {n : ℕ} (p q : ℝ) (e : ArmRule n) (i : Fin n) : ℝ :=
  if e i then q else 1 - p

lemma banditStep_normTrans0 {n : ℕ} (f : TransRule n) (e : ArmRule n) (p q : ℝ)
    (w : Fin n → ℝ) :
    banditStep (normTrans f e) (normBias0 p q e) w = banditStep f (armBias0 p q e) w := by
  ext j
  unfold banditStep normTrans normBias0 armBias0
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases e i
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false, sub_sub_cancel]
    ring
  · simp only [↓reduceIte]

lemma banditStep_normTrans1 {n : ℕ} (f : TransRule n) (e : ArmRule n) (p q : ℝ)
    (w : Fin n → ℝ) :
    banditStep (normTrans f e) (normBias1 p q e) w = banditStep f (armBias1 p q e) w := by
  ext j
  unfold banditStep normTrans normBias1 armBias1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases e i
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false, sub_sub_cancel]
    ring
  · simp only [↓reduceIte]

lemma reach_normTrans_iff {n : ℕ} (f : TransRule n) (e : ArmRule n) (u v : Fin n) :
    Reach (normTrans f e) u v ↔ Reach f u v := by
  have hstep : ∀ x y : Fin n,
      (normTrans f e x true = y ∨ normTrans f e x false = y) ↔
      (f x true = y ∨ f x false = y) := by
    intro x y
    unfold normTrans
    cases e x <;> simp [or_comm]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail mid c _ hs ih => exact Relation.ReflTransGen.tail ih ((hstep mid c).mp hs)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail mid c _ hs ih => exact Relation.ReflTransGen.tail ih ((hstep mid c).mpr hs)

lemma isIrreducible_normTrans {n : ℕ} {f : TransRule n} (e : ArmRule n)
    (hirr : IsIrreducible f) : IsIrreducible (normTrans f e) :=
  fun u v => (reach_normTrans_iff f e u v).mpr (hirr u v)

lemma normBias1_bounds {n : ℕ} {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (e : ArmRule n) (i : Fin n) :
    minParam p q ≤ normBias1 p q e i ∧ minParam p q ≤ 1 - normBias1 p q e i ∧
      0 < normBias1 p q e i ∧ normBias1 p q e i < 1 := by
  have hm_p : minParam p q ≤ p := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm_1p : minParam p q ≤ 1 - p := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm_q : minParam p q ≤ q := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm_1q : minParam p q ≤ 1 - q := le_trans (min_le_right _ _) (min_le_right _ _)
  unfold normBias1
  cases e i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨hm_1p, by linarith, by linarith, by linarith [lt_trans hq0 hqp]⟩
  · exact ⟨hm_q, hm_1q, hq0, lt_trans hqp hp1⟩

/-! ### State-Space Permutation and Gauge Likelihood-Ratio Sorting -/

def permTrans {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : TransRule n) : TransRule n :=
  fun i b => σ.symm (f (σ i) b)

def permArm {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : ArmRule n) : ArmRule n :=
  fun i => e (σ i)

def permVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => w (σ i)

lemma banditStep_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : TransRule n)
    (θ : Fin n → ℝ) (w : Fin n → ℝ) :
    banditStep (permTrans σ f) (permVec σ θ) (permVec σ w) =
      permVec σ (banditStep f θ w) := by
  ext j
  unfold banditStep permTrans permVec
  simp only [Equiv.symm_apply_eq]
  exact Equiv.sum_comp σ (fun x => w x *
    ((if f x true = σ j then θ x else 0) + (if f x false = σ j then 1 - θ x else 0)))

lemma armBias0_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (p q : ℝ) (e : ArmRule n) :
    armBias0 p q (permArm σ e) = permVec σ (armBias0 p q e) := rfl

lemma armBias1_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (p q : ℝ) (e : ArmRule n) :
    armBias1 p q (permArm σ e) = permVec σ (armBias1 p q e) := rfl

lemma reach_perm_of_reach {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : TransRule n)
    {a b : Fin n} (h : Reach f a b) :
    Reach (permTrans σ f) (σ.symm a) (σ.symm b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail mid c _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    unfold permTrans
    simp only [Equiv.apply_symm_apply]
    rcases hstep with h1 | h0
    · left; rw [h1]
    · right; rw [h0]

lemma isIrreducible_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {f : TransRule n}
    (hirr : IsIrreducible f) : IsIrreducible (permTrans σ f) := by
  intro u v
  have h := reach_perm_of_reach σ f (hirr (σ u) (σ v))
  simpa using h

noncomputable def lamVec {n : ℕ} (w0 w1 : Fin n → ℝ) (i : Fin n) : ℝ :=
  w0 i / w1 i

noncomputable def gaugeLamVec {n : ℕ} (p q : ℝ) (e : ArmRule n)
    (w0 w1 : Fin n → ℝ) (i : Fin n) : ℝ :=
  (w0 i / w1 i) * (if e i then ell_H p q / ell_T p q else 1)

lemma gaugeLamVec_pos {n : ℕ} {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (e : ArmRule n) {w0 w1 : Fin n → ℝ}
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i) (i : Fin n) :
    0 < gaugeLamVec p q e w0 w1 i := by
  unfold gaugeLamVec
  have hrat : 0 < w0 i / w1 i := div_pos (hw0 i) (hw1 i)
  have hH := ell_H_pos hq0 hqp
  have hT := ell_T_pos hqp hp1
  cases e i <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  · exact hrat
  · exact mul_pos hrat (div_pos hH hT)

noncomputable def gaugeSortPerm {n : ℕ} (p q : ℝ) (e : ArmRule n)
    (w0 w1 : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (gaugeLamVec p q e w0 w1)

lemma monotone_gaugeLamVec_perm {n : ℕ} (p q : ℝ) (e : ArmRule n) (w0 w1 : Fin n → ℝ) :
    let σ := gaugeSortPerm p q e w0 w1
    Monotone (gaugeLamVec p q (permArm σ e) (permVec σ w0) (permVec σ w1)) :=
  Tuple.monotone_sort (gaugeLamVec p q e w0 w1)

/-! ### Exact Gauge Arrow Identities -/

lemma gauge_arrow_true_eq {n : ℕ} {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (e : ArmRule n) {w0 w1 : Fin n → ℝ} (hw1 : ∀ i, 0 < w1 i) (i : Fin n) :
    w0 i * normBias0 p q e i =
      ell_T p q * gaugeLamVec p q e w0 w1 i * (w1 i * normBias1 p q e i) := by
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  unfold normBias0 normBias1 gaugeLamVec ell_H ell_T
  cases e i <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  · field_simp [ne_of_gt h1p, ne_of_gt (hw1 i)]
  · field_simp [ne_of_gt hq0, ne_of_gt h1p, ne_of_gt h1q, ne_of_gt (hw1 i)]

lemma gauge_arrow_false_eq {n : ℕ} {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (e : ArmRule n) {w0 w1 : Fin n → ℝ} (hw1 : ∀ i, 0 < w1 i) (i : Fin n) :
    w0 i * (1 - normBias0 p q e i) =
      (1 / ell_H p q) * gaugeLamVec p q e w0 w1 i * (w1 i * (1 - normBias1 p q e i)) := by
  have hp0 : 0 < p := lt_trans hq0 hqp
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  unfold normBias0 normBias1 gaugeLamVec ell_H ell_T
  cases e i <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  · field_simp [ne_of_gt hp0, ne_of_gt hq0, ne_of_gt (hw1 i)]
    ring
  · field_simp [ne_of_gt hp0, ne_of_gt hq0, ne_of_gt h1p, ne_of_gt h1q, ne_of_gt (hw1 i)]

/-! ### Cut Fluxes, Conservation, Positivity, and Gauge Sandwich -/

def lowSet (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val ≤ k)

def highSet (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => k < i.val)

noncomputable def upFlux {n : ℕ} (g : TransRule n) (α : Fin n → ℝ)
    (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ lowSet n k,
    ((if k < (g i true).val then w i * α i else 0) +
     (if k < (g i false).val then w i * (1 - α i) else 0))

noncomputable def downFlux {n : ℕ} (g : TransRule n) (α : Fin n → ℝ)
    (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ highSet n k,
    ((if (g i true).val ≤ k then w i * α i else 0) +
     (if (g i false).val ≤ k then w i * (1 - α i) else 0))

lemma sum_lowSet_ite {n k : ℕ} (u : Fin n) (c : ℝ) :
    (∑ j ∈ lowSet n k, if u = j then c else 0) = if u.val ≤ k then c else 0 := by
  by_cases hu : u.val ≤ k
  · have hmem : u ∈ lowSet n k := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    simp only [hu, ↓reduceIte]
    rw [Finset.sum_eq_single u]
    · simp
    · intro j _ hju; simp [Ne.symm hju]
    · intro hnot; exact absurd hmem hnot
  · simp only [hu, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : j.val ≤ k := (Finset.mem_filter.mp hj).2
    have hne : u ≠ j := fun h => hu (h ▸ hjk)
    simp [hne]

lemma upFlux_eq_downFlux {n : ℕ} {g : TransRule n} {α : Fin n → ℝ} {w : Fin n → ℝ}
    (hinv : banditStep g α w = w) (k : ℕ) :
    upFlux g α w k = downFlux g α w k := by
  have hsum : ∑ j ∈ lowSet n k, w j = ∑ j ∈ lowSet n k, banditStep g α w j :=
    Finset.sum_congr rfl (fun j _ => by rw [hinv])
  unfold banditStep at hsum
  rw [Finset.sum_comm] at hsum
  have hinner : ∀ i : Fin n,
      (∑ j ∈ lowSet n k, w i *
        ((if g i true = j then α i else 0) + (if g i false = j then 1 - α i else 0))) =
      ((if (g i true).val ≤ k then w i * α i else 0) +
       (if (g i false).val ≤ k then w i * (1 - α i) else 0)) := by
    intro i
    have hmul : ∀ j : Fin n,
        w i * ((if g i true = j then α i else 0) + (if g i false = j then 1 - α i else 0)) =
        (if g i true = j then w i * α i else 0) + (if g i false = j then w i * (1 - α i) else 0) := by
      intro j; split_ifs <;> ring
    simp_rw [hmul, Finset.sum_add_distrib, sum_lowSet_ite]
  simp_rw [hinner] at hsum
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i : Fin n => i.val ≤ k)
    (f := fun i : Fin n =>
      (if (g i true).val ≤ k then w i * α i else 0) +
      (if (g i false).val ≤ k then w i * (1 - α i) else 0))).symm
  have hnot_eq : (Finset.univ.filter (fun i : Fin n => ¬ i.val ≤ k)) = highSet n k := by
    ext i; simp [highSet]
  rw [hnot_eq] at hsplit
  change _ = (∑ i ∈ lowSet n k, _) + downFlux g α w k at hsplit
  rw [hsplit] at hsum
  have hlow_ident : (∑ i ∈ lowSet n k,
      ((if (g i true).val ≤ k then w i * α i else 0) +
       (if (g i false).val ≤ k then w i * (1 - α i) else 0))) + upFlux g α w k =
      ∑ i ∈ lowSet n k, w i := by
    unfold upFlux
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : (if (g i true).val ≤ k then w i * α i else 0) +
        (if k < (g i true).val then w i * α i else 0) = w i * α i := by
      by_cases hc : (g i true).val ≤ k
      · have hnc : ¬ k < (g i true).val := by omega
        simp [hc, hnc]
      · have hnc : k < (g i true).val := by omega
        simp [hc, hnc]
    have h0 : (if (g i false).val ≤ k then w i * (1 - α i) else 0) +
        (if k < (g i false).val then w i * (1 - α i) else 0) = w i * (1 - α i) := by
      by_cases hc : (g i false).val ≤ k
      · have hnc : ¬ k < (g i false).val := by omega
        simp [hc, hnc]
      · have hnc : k < (g i false).val := by omega
        simp [hc, hnc]
    linarith
  linarith

lemma exists_cut_crossing {n : ℕ} (g : TransRule n) (k : ℕ) {u v : Fin n}
    (hreach : Reach g u v) (hu : u.val ≤ k) (hv : k < v.val) :
    ∃ x : Fin n, ∃ b : Bool, x.val ≤ k ∧ k < (g x b).val := by
  induction hreach with
  | refl => omega
  | @tail b_mid c _ hbc ih =>
    by_cases hmid : k < b_mid.val
    · exact ih hmid
    · have hmid_le : b_mid.val ≤ k := by omega
      rcases hbc with htrue | hfalse
      · exact ⟨b_mid, true, hmid_le, htrue ▸ hv⟩
      · exact ⟨b_mid, false, hmid_le, hfalse ▸ hv⟩

lemma upFlux_pos {n : ℕ} {g : TransRule n} {α : Fin n → ℝ} {w : Fin n → ℝ}
    (hirr : IsIrreducible g) (hw : ∀ i, 0 < w i)
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    {k : ℕ} (hk : k + 1 < n) :
    0 < upFlux g α w k := by
  have h0_lt : 0 < n := by omega
  obtain ⟨x, b, hxk, hfk⟩ := exists_cut_crossing g k
    (hirr ⟨0, h0_lt⟩ ⟨k + 1, hk⟩) (by simp) (by simp)
  unfold upFlux
  have hmem : x ∈ lowSet n k := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxk⟩
  have hnonneg : ∀ i ∈ lowSet n k,
      0 ≤ (if k < (g i true).val then w i * α i else 0) +
          (if k < (g i false).val then w i * (1 - α i) else 0) := by
    intro i _
    have h1 : 0 ≤ if k < (g i true).val then w i * α i else 0 := by
      split_ifs <;> nlinarith [hw i, hα0 i]
    have h2 : 0 ≤ if k < (g i false).val then w i * (1 - α i) else 0 := by
      split_ifs <;> nlinarith [hw i, hα1 i]
    linarith
  have hsingle := Finset.single_le_sum hnonneg hmem
  have hterm_pos : 0 < (if k < (g x true).val then w x * α x else 0) +
      (if k < (g x false).val then w x * (1 - α x) else 0) := by
    cases b with
    | false =>
      simp only [hfk, ↓reduceIte]
      have h1 : 0 ≤ if k < (g x true).val then w x * α x else 0 := by
        split_ifs <;> nlinarith [hw x, hα0 x]
      nlinarith [hw x, hα1 x]
    | true =>
      simp only [hfk, ↓reduceIte]
      have h2 : 0 ≤ if k < (g x false).val then w x * (1 - α x) else 0 := by
        split_ifs <;> nlinarith [hw x, hα1 x]
      nlinarith [hw x, hα0 x]
  exact lt_of_lt_of_le hterm_pos hsingle

lemma gauge_cut_flux_sandwich {n : ℕ} {f : TransRule n} {e : ArmRule n}
    {p q : ℝ} {w0 w1 : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i)
    (hinv0 : banditStep f (armBias0 p q e) w0 = w0)
    (hinv1 : banditStep f (armBias1 p q e) w1 = w1)
    (hsort : Monotone (gaugeLamVec p q e w0 w1))
    {k : ℕ} (hk : k + 1 < n) :
    let g := normTrans f e
    let α0 := normBias0 p q e
    let α1 := normBias1 p q e
    (1 / ell_H p q) * gaugeLamVec p q e w0 w1 ⟨k + 1, hk⟩ * upFlux g α1 w1 k ≤
        upFlux g α0 w0 k ∧
      upFlux g α0 w0 k ≤
        ell_T p q * gaugeLamVec p q e w0 w1 ⟨k, Nat.lt_of_succ_lt hk⟩ * upFlux g α1 w1 k := by
  dsimp only
  set g := normTrans f e
  set α0 := normBias0 p q e
  set α1 := normBias1 p q e
  set kFin : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  set kp1Fin : Fin n := ⟨k + 1, hk⟩
  have hinv_g0 : banditStep g α0 w0 = w0 := (banditStep_normTrans0 f e p q w0).trans hinv0
  have hinv_g1 : banditStep g α1 w1 = w1 := (banditStep_normTrans1 f e p q w1).trans hinv1
  have hH_gt1 := ell_H_gt_one hq0 hqp
  have hT_gt1 := ell_T_gt_one hqp hp1
  have hH_pos := ell_H_pos hq0 hqp
  have hT_pos := ell_T_pos hqp hp1
  have hinvH_le_T : 1 / ell_H p q ≤ ell_T p q := by
    have h1 : 1 / ell_H p q ≤ 1 := div_le_one_of_le₀ (le_of_lt hH_gt1) (le_of_lt hH_pos)
    linarith
  constructor
  · rw [upFlux_eq_downFlux hinv_g1 k, upFlux_eq_downFlux hinv_g0 k]
    unfold downFlux
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hik : kp1Fin ≤ i := by
      have hgt : k < i.val := (Finset.mem_filter.mp hi).2
      change k + 1 ≤ i.val; omega
    have hlam : gaugeLamVec p q e w0 w1 kp1Fin ≤ gaugeLamVec p q e w0 w1 i := hsort hik
    have hlam_pos := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 kp1Fin
    obtain ⟨_, _, hα1_0, hα1_1⟩ := normBias1_bounds hq0 hqp hp1 e i
    have hw1_t : 0 ≤ w1 i * α1 i := mul_nonneg (le_of_lt (hw1 i)) (le_of_lt hα1_0)
    have hw1_f : 0 ≤ w1 i * (1 - α1 i) := mul_nonneg (le_of_lt (hw1 i)) (by linarith)
    have h_true : (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * (w1 i * α1 i) ≤
        w0 i * α0 i := by
      rw [gauge_arrow_true_eq hq0 hqp hp1 e hw1 i]
      have h1 : (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin ≤
          ell_T p q * gaugeLamVec p q e w0 w1 i :=
        mul_le_mul hinvH_le_T hlam (le_of_lt hlam_pos) (le_of_lt hT_pos)
      exact mul_le_mul_of_nonneg_right h1 hw1_t
    have h_false : (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * (w1 i * (1 - α1 i)) ≤
        w0 i * (1 - α0 i) := by
      rw [gauge_arrow_false_eq hq0 hqp hp1 e hw1 i]
      have h1 : (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin ≤
          (1 / ell_H p q) * gaugeLamVec p q e w0 w1 i :=
        mul_le_mul_of_nonneg_left hlam (by positivity)
      exact mul_le_mul_of_nonneg_right h1 hw1_f
    split_ifs <;> linarith
  · unfold upFlux
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hik : i ≤ kFin := (Finset.mem_filter.mp hi).2
    have hlam : gaugeLamVec p q e w0 w1 i ≤ gaugeLamVec p q e w0 w1 kFin := hsort hik
    have hlam_i_pos := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 i
    obtain ⟨_, _, hα1_0, hα1_1⟩ := normBias1_bounds hq0 hqp hp1 e i
    have hw1_t : 0 ≤ w1 i * α1 i := mul_nonneg (le_of_lt (hw1 i)) (le_of_lt hα1_0)
    have hw1_f : 0 ≤ w1 i * (1 - α1 i) := mul_nonneg (le_of_lt (hw1 i)) (by linarith)
    have h_true : w0 i * α0 i ≤
        ell_T p q * gaugeLamVec p q e w0 w1 kFin * (w1 i * α1 i) := by
      rw [gauge_arrow_true_eq hq0 hqp hp1 e hw1 i]
      have h1 : ell_T p q * gaugeLamVec p q e w0 w1 i ≤
          ell_T p q * gaugeLamVec p q e w0 w1 kFin :=
        mul_le_mul_of_nonneg_left hlam (le_of_lt hT_pos)
      exact mul_le_mul_of_nonneg_right h1 hw1_t
    have h_false : w0 i * (1 - α0 i) ≤
        ell_T p q * gaugeLamVec p q e w0 w1 kFin * (w1 i * (1 - α1 i)) := by
      rw [gauge_arrow_false_eq hq0 hqp hp1 e hw1 i]
      have h1 : (1 / ell_H p q) * gaugeLamVec p q e w0 w1 i ≤
          ell_T p q * gaugeLamVec p q e w0 w1 kFin :=
        mul_le_mul hinvH_le_T hlam (le_of_lt hlam_i_pos) (le_of_lt hT_pos)
      exact mul_le_mul_of_nonneg_right h1 hw1_f
    split_ifs <;> linarith

/-! ### Canonical Gauge Cut Loss and Telescope -/

noncomputable def gaugeCutLoss {n : ℕ} (p q : ℝ) (e : ArmRule n)
    (w0 w1 : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k + 1 < n then
    2 * E_HT_rand p q -
      Real.log (gaugeLamVec p q e w0 w1 ⟨k + 1, hk⟩ /
        gaugeLamVec p q e w0 w1 ⟨k, Nat.lt_of_succ_lt hk⟩)
  else 0

lemma gaugeCutLoss_bounds {n : ℕ} {f : TransRule n} {e : ArmRule n}
    {p q : ℝ} {w0 w1 : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i)
    (hinv0 : banditStep f (armBias0 p q e) w0 = w0)
    (hinv1 : banditStep f (armBias1 p q e) w1 = w1)
    (hsort : Monotone (gaugeLamVec p q e w0 w1))
    (k : ℕ) :
    0 ≤ gaugeCutLoss p q e w0 w1 k ∧ gaugeCutLoss p q e w0 w1 k ≤ 2 * E_HT_rand p q := by
  unfold gaugeCutLoss
  by_cases hk : k + 1 < n
  · simp only [hk, ↓reduceDIte]
    have hirr_g := isIrreducible_normTrans e hirr
    have hphi_pos : 0 < upFlux (normTrans f e) (normBias1 p q e) w1 k :=
      upFlux_pos hirr_g hw1
        (fun i => (normBias1_bounds hq0 hqp hp1 e i).2.2.1)
        (fun i => (normBias1_bounds hq0 hqp hp1 e i).2.2.2) hk
    have hsand := gauge_cut_flux_sandwich hq0 hqp hp1 hw0 hw1 hinv0 hinv1 hsort hk
    have hle_flux : (1 / ell_H p q) * gaugeLamVec p q e w0 w1 ⟨k + 1, hk⟩ ≤
        ell_T p q * gaugeLamVec p q e w0 w1 ⟨k, Nat.lt_of_succ_lt hk⟩ :=
      le_of_mul_le_mul_right (le_trans hsand.1 hsand.2) hphi_pos
    set lk := gaugeLamVec p q e w0 w1 ⟨k, Nat.lt_of_succ_lt hk⟩
    set lkp1 := gaugeLamVec p q e w0 w1 ⟨k + 1, hk⟩
    have hlk_pos := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 ⟨k, Nat.lt_of_succ_lt hk⟩
    have hlkp1_pos := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 ⟨k + 1, hk⟩
    have hH_pos := ell_H_pos hq0 hqp
    have hinvH_pos : 0 < 1 / ell_H p q := div_pos one_pos hH_pos
    have hrat_le : lkp1 / lk ≤ gammaParam p q := by
      rw [div_le_iff₀ hlk_pos, gammaParam_eq_mul]
      have h1 : lkp1 ≤ (ell_T p q / (1 / ell_H p q)) * lk := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hinvH_pos]
        linarith
      have h2 : ell_T p q / (1 / ell_H p q) = ell_H p q * ell_T p q := by
        field_simp [ne_of_gt hH_pos]
      rwa [h2] at h1
    have hlog_le : Real.log (lkp1 / lk) ≤ 2 * E_HT_rand p q := by
      rw [two_mul_E_HT_eq_log_gamma]
      exact Real.log_le_log (div_pos hlkp1_pos hlk_pos) hrat_le
    have hmono : lk ≤ lkp1 := hsort (Fin.mk_le_mk.mpr (Nat.le_succ k))
    have hlog_nn : 0 ≤ Real.log (lkp1 / lk) := Real.log_nonneg ((one_le_div hlk_pos).mpr hmono)
    constructor <;> linarith
  · simp only [hk, ↓reduceDIte]
    have he := E_HT_rand_pos hq0 hqp hp1
    constructor <;> linarith

lemma gauge_cut_loss_telescope {n : ℕ} (p q : ℝ) (e : ArmRule n) {w0 w1 : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i)
    {u v : ℕ} (hu : u ≤ v) (hv : v < n) :
    Real.log (gaugeLamVec p q e w0 w1 ⟨v, hv⟩ /
        gaugeLamVec p q e w0 w1 ⟨u, Nat.lt_of_le_of_lt hu hv⟩) =
      ((v : ℝ) - (u : ℝ)) * (2 * E_HT_rand p q) -
        ∑ k ∈ Finset.Ico u v, gaugeCutLoss p q e w0 w1 k := by
  induction v with
  | zero =>
    have hu0 : u = 0 := by omega
    subst hu0; simp
  | succ m ih =>
    by_cases hum : u ≤ m
    · have hm_lt : m < n := Nat.lt_of_succ_lt hv
      have hprev := ih hum hm_lt
      rw [Finset.sum_Ico_succ_top hum]
      have hcut : gaugeCutLoss p q e w0 w1 m =
          2 * E_HT_rand p q -
            Real.log (gaugeLamVec p q e w0 w1 ⟨m + 1, hv⟩ /
              gaugeLamVec p q e w0 w1 ⟨m, hm_lt⟩) := by
        unfold gaugeCutLoss; simp only [hv, ↓reduceDIte]
      have hlu := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 ⟨u, Nat.lt_of_le_of_lt hu hv⟩
      have hlm := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 ⟨m, hm_lt⟩
      have hlmp1 := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 ⟨m + 1, hv⟩
      have hmul : gaugeLamVec p q e w0 w1 ⟨m + 1, hv⟩ /
            gaugeLamVec p q e w0 w1 ⟨u, Nat.lt_of_le_of_lt hu hv⟩ =
          (gaugeLamVec p q e w0 w1 ⟨m + 1, hv⟩ / gaugeLamVec p q e w0 w1 ⟨m, hm_lt⟩) *
          (gaugeLamVec p q e w0 w1 ⟨m, hm_lt⟩ /
            gaugeLamVec p q e w0 w1 ⟨u, Nat.lt_of_le_of_lt hum hm_lt⟩) := by
        field_simp [ne_of_gt hlu, ne_of_gt hlm]
      rw [hmul, Real.log_mul (ne_of_gt (div_pos hlmp1 hlm)) (ne_of_gt (div_pos hlm hlu)),
        hprev, hcut]
      push_cast; ring
    · have heq : u = m + 1 := by omega
      subst heq; simp

/-! ### Regular Gauge Cuts, Concentration, and 4-Case Midpoint Potential Drift -/

def isRegularGaugeCut {n : ℕ} (p q : ℝ) (e : ArmRule n) (w0 w1 : Fin n → ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ k + 2 < n ∧
    gaugeCutLoss p q e w0 w1 (k - 1) ≤ tau p q ∧
    gaugeCutLoss p q e w0 w1 k ≤ tau p q ∧
    gaugeCutLoss p q e w0 w1 (k + 1) ≤ tau p q

lemma gaugeCutLoss_le_tau_ratio {n : ℕ} {p q : ℝ} {e : ArmRule n} {w0 w1 : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i)
    {r : ℕ} (hr : r + 1 < n) (hloss : gaugeCutLoss p q e w0 w1 r ≤ tau p q) :
    Real.exp (2 * E_HT_rand p q - tau p q) *
        gaugeLamVec p q e w0 w1 ⟨r, Nat.lt_of_succ_lt hr⟩ ≤
      gaugeLamVec p q e w0 w1 ⟨r + 1, hr⟩ ∧
    gaugeLamVec p q e w0 w1 ⟨r, Nat.lt_of_succ_lt hr⟩ ≤
      Real.exp (tau p q - 2 * E_HT_rand p q) * gaugeLamVec p q e w0 w1 ⟨r + 1, hr⟩ := by
  unfold gaugeCutLoss at hloss
  simp only [hr, ↓reduceDIte] at hloss
  set lr := gaugeLamVec p q e w0 w1 ⟨r, Nat.lt_of_succ_lt hr⟩
  set lrp1 := gaugeLamVec p q e w0 w1 ⟨r + 1, hr⟩
  have hlr := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 ⟨r, Nat.lt_of_succ_lt hr⟩
  have hlrp1 := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 ⟨r + 1, hr⟩
  have hexp_le := Real.exp_le_exp.mpr (by linarith : 2 * E_HT_rand p q - tau p q ≤ Real.log (lrp1 / lr))
  rw [Real.exp_log (div_pos hlrp1 hlr), le_div_iff₀ hlr] at hexp_le
  refine ⟨hexp_le, ?_⟩
  have hinv : Real.exp (tau p q - 2 * E_HT_rand p q) *
      Real.exp (2 * E_HT_rand p q - tau p q) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hmul := mul_le_mul_of_nonneg_left hexp_le
    (le_of_lt (Real.exp_pos (tau p q - 2 * E_HT_rand p q)))
  rwa [← mul_assoc, hinv, one_mul] at hmul

lemma regular_gauge_cut_upward {n : ℕ} {f : TransRule n} {e : ArmRule n}
    {p q : ℝ} {w0 w1 : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i)
    (hinv0 : banditStep f (armBias0 p q e) w0 = w0)
    (hinv1 : banditStep f (armBias1 p q e) w1 = w1)
    (hsort : Monotone (gaugeLamVec p q e w0 w1))
    {k : ℕ} (hreg : isRegularGaugeCut p q e w0 w1 k) :
    let hk : k + 1 < n := by have := hreg.2.1; omega
    let hk0 : k < n := Nat.lt_of_succ_lt hk
    let g := normTrans f e
    let α1 := normBias1 p q e
    (1 - eps1Val p q) * upFlux g α1 w1 k ≤ w1 ⟨k, hk0⟩ * α1 ⟨k, hk0⟩ ∧
      w1 ⟨k, hk0⟩ * α1 ⟨k, hk0⟩ ≤ upFlux g α1 w1 k := by
  rcases hreg with ⟨hk_ge1, hk_lt, hkm1_loss, hk_loss, _⟩
  have hk : k + 1 < n := by omega
  have hk0 : k < n := Nat.lt_of_succ_lt hk
  have hkm1_lt : (k - 1) + 1 < n := by omega
  set g := normTrans f e
  set α0 := normBias0 p q e
  set α1 := normBias1 p q e
  set kFin : Fin n := ⟨k, hk0⟩
  set kp1Fin : Fin n := ⟨k + 1, hk⟩
  set km1Fin : Fin n := ⟨k - 1, Nat.lt_of_succ_lt hkm1_lt⟩
  set G := 2 * E_HT_rand p q
  have hH_gt1 := ell_H_gt_one hq0 hqp
  have hT_gt1 := ell_T_gt_one hqp hp1
  have hH_pos := ell_H_pos hq0 hqp
  have hT_pos := ell_T_pos hqp hp1
  have hinvH_le_T : 1 / ell_H p q ≤ ell_T p q := by
    have h1 : 1 / ell_H p q ≤ 1 := div_le_one_of_le₀ (le_of_lt hH_gt1) (le_of_lt hH_pos)
    linarith
  have hirr_g := isIrreducible_normTrans e hirr
  have hphi_pos : 0 < upFlux g α1 w1 k :=
    upFlux_pos hirr_g hw1
      (fun i => (normBias1_bounds hq0 hqp hp1 e i).2.2.1)
      (fun i => (normBias1_bounds hq0 hqp hp1 e i).2.2.2) hk
  have hsand := gauge_cut_flux_sandwich hq0 hqp hp1 hw0 hw1 hinv0 hinv1 hsort hk
  have hexp_G : Real.exp G = ell_H p q * ell_T p q := by
    rw [exp_two_mul_E_HT hq0 hqp hp1, gammaParam_eq_mul]
  have hkm1_rat : gaugeLamVec p q e w0 w1 km1Fin ≤
      Real.exp (tau p q - G) * gaugeLamVec p q e w0 w1 kFin := by
    have hr := (gaugeCutLoss_le_tau_ratio hq0 hqp hp1 hw0 hw1 hkm1_lt hkm1_loss).2
    have hfeq : (⟨k - 1 + 1, hkm1_lt⟩ : Fin n) = kFin := by ext; dsimp [kFin]; omega
    rwa [hfeq] at hr
  have hk_rat : Real.exp (G - tau p q) * gaugeLamVec p q e w0 w1 kFin ≤
      gaugeLamVec p q e w0 w1 kp1Fin :=
    (gaugeCutLoss_le_tau_ratio hq0 hqp hp1 hw0 hw1 hk hk_loss).1

  have hflux0_low : ell_T p q * gaugeLamVec p q e w0 w1 kFin * Real.exp (-tau p q) *
      upFlux g α1 w1 k ≤ upFlux g α0 w0 k := by
    have hDR : (1 / ell_H p q) * Real.exp (G - tau p q) = ell_T p q * Real.exp (-tau p q) := by
      have hexp_split : Real.exp (G - tau p q) = Real.exp G * Real.exp (-tau p q) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp_split, hexp_G]
      field_simp [ne_of_gt hH_pos]
    have hstep : (1 / ell_H p q) * (Real.exp (G - tau p q) * gaugeLamVec p q e w0 w1 kFin) *
        upFlux g α1 w1 k ≤
        (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * upFlux g α1 w1 k := by
      gcongr
    calc ell_T p q * gaugeLamVec p q e w0 w1 kFin * Real.exp (-tau p q) * upFlux g α1 w1 k
        = (((ell_T p q * Real.exp (-tau p q)) * gaugeLamVec p q e w0 w1 kFin)) *
            upFlux g α1 w1 k := by ring
      _ = (((1 / ell_H p q) * Real.exp (G - tau p q)) * gaugeLamVec p q e w0 w1 kFin) *
            upFlux g α1 w1 k := by rw [← hDR]
      _ = (1 / ell_H p q) * (Real.exp (G - tau p q) * gaugeLamVec p q e w0 w1 kFin) *
            upFlux g α1 w1 k := by ring
      _ ≤ (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * upFlux g α1 w1 k := hstep
      _ ≤ upFlux g α0 w0 k := hsand.1

  set mainUp1 : ℝ := if k < (g kFin true).val then w1 kFin * α1 kFin else 0
  set restUp1 : ℝ := upFlux g α1 w1 k - mainUp1
  have htau_pos := tau_pos hq0 hqp hp1
  have hlam_k_pos := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 kFin

  have hup_refined : upFlux g α0 w0 k ≤
      ell_T p q * gaugeLamVec p q e w0 w1 kFin * mainUp1 +
      ell_T p q * gaugeLamVec p q e w0 w1 kFin * Real.exp (tau p q - G) * restUp1 := by
    have hk_mem : kFin ∈ lowSet n k := Finset.mem_filter.mpr ⟨Finset.mem_univ kFin, le_rfl⟩
    have hsplit0 := (Finset.add_sum_erase (lowSet n k)
      (fun i => (if k < (g i true).val then w0 i * α0 i else 0) +
                (if k < (g i false).val then w0 i * (1 - α0 i) else 0)) hk_mem).symm
    have hsplit1 := (Finset.add_sum_erase (lowSet n k)
      (fun i => (if k < (g i true).val then w1 i * α1 i else 0) +
                (if k < (g i false).val then w1 i * (1 - α1 i) else 0)) hk_mem).symm
    change upFlux g α0 w0 k = _ at hsplit0
    change upFlux g α1 w1 k = _ at hsplit1
    have hrest1_eq : restUp1 =
        (if k < (g kFin false).val then w1 kFin * (1 - α1 kFin) else 0) +
        ∑ i ∈ (lowSet n k).erase kFin,
          ((if k < (g i true).val then w1 i * α1 i else 0) +
           (if k < (g i false).val then w1 i * (1 - α1 i) else 0)) := by
      simp only [restUp1, mainUp1]; linarith
    have hk_true_eq : (if k < (g kFin true).val then w0 kFin * α0 kFin else 0) =
        ell_T p q * gaugeLamVec p q e w0 w1 kFin * mainUp1 := by
      simp only [mainUp1]
      split_ifs
      · exact gauge_arrow_true_eq hq0 hqp hp1 e hw1 kFin
      · ring
    have hk_false_le : (if k < (g kFin false).val then w0 kFin * (1 - α0 kFin) else 0) ≤
        ell_T p q * gaugeLamVec p q e w0 w1 kFin * Real.exp (tau p q - G) *
          (if k < (g kFin false).val then w1 kFin * (1 - α1 kFin) else 0) := by
      split_ifs
      · rw [gauge_arrow_false_eq hq0 hqp hp1 e hw1 kFin]
        have hexp_neg_G : Real.exp (-G) ≤ Real.exp (tau p q - G) :=
          Real.exp_le_exp.mpr (by linarith)
        have hident : (1 / ell_H p q) = ell_T p q * Real.exp (-G) := by
          rw [Real.exp_neg, hexp_G]; field_simp [ne_of_gt hH_pos, ne_of_gt hT_pos]
        rw [hident]
        obtain ⟨_, _, _, hα1_1⟩ := normBias1_bounds hq0 hqp hp1 e kFin
        have hw1_f : 0 ≤ w1 kFin * (1 - α1 kFin) := mul_nonneg (le_of_lt (hw1 kFin)) (by linarith)
        have hfac0 : 0 ≤ ell_T p q * gaugeLamVec p q e w0 w1 kFin :=
          mul_nonneg (le_of_lt hT_pos) (le_of_lt hlam_k_pos)
        calc ell_T p q * Real.exp (-G) * gaugeLamVec p q e w0 w1 kFin * (w1 kFin * (1 - α1 kFin))
            = (ell_T p q * gaugeLamVec p q e w0 w1 kFin) * Real.exp (-G) *
                (w1 kFin * (1 - α1 kFin)) := by ring
          _ ≤ (ell_T p q * gaugeLamVec p q e w0 w1 kFin) * Real.exp (tau p q - G) *
                (w1 kFin * (1 - α1 kFin)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_neg_G hfac0) hw1_f
      · simp
    have herase_le : ∑ i ∈ (lowSet n k).erase kFin,
          ((if k < (g i true).val then w0 i * α0 i else 0) +
           (if k < (g i false).val then w0 i * (1 - α0 i) else 0)) ≤
        ell_T p q * gaugeLamVec p q e w0 w1 kFin * Real.exp (tau p q - G) *
          ∑ i ∈ (lowSet n k).erase kFin,
            ((if k < (g i true).val then w1 i * α1 i else 0) +
             (if k < (g i false).val then w1 i * (1 - α1 i) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi_ne : i ≠ kFin := (Finset.mem_erase.mp hi).1
      have hi_le_k : i.val ≤ k := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      have hi_le_km1 : i ≤ km1Fin := by
        change i.val ≤ k - 1
        have hne_val : i.val ≠ k := fun h => hi_ne (Fin.ext h)
        omega
      have hlam_i : gaugeLamVec p q e w0 w1 i ≤
          Real.exp (tau p q - G) * gaugeLamVec p q e w0 w1 kFin :=
        le_trans (hsort hi_le_km1) hkm1_rat
      have hlam_i_pos := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 i
      obtain ⟨_, _, hα1_0, hα1_1⟩ := normBias1_bounds hq0 hqp hp1 e i
      have hw1_t : 0 ≤ w1 i * α1 i := mul_nonneg (le_of_lt (hw1 i)) (le_of_lt hα1_0)
      have hw1_f : 0 ≤ w1 i * (1 - α1 i) := mul_nonneg (le_of_lt (hw1 i)) (by linarith)
      have h_t : w0 i * α0 i ≤
          ell_T p q * gaugeLamVec p q e w0 w1 kFin * Real.exp (tau p q - G) * (w1 i * α1 i) := by
        rw [gauge_arrow_true_eq hq0 hqp hp1 e hw1 i]
        have h1 : ell_T p q * gaugeLamVec p q e w0 w1 i ≤
            ell_T p q * (Real.exp (tau p q - G) * gaugeLamVec p q e w0 w1 kFin) :=
          mul_le_mul_of_nonneg_left hlam_i (le_of_lt hT_pos)
        calc ell_T p q * gaugeLamVec p q e w0 w1 i * (w1 i * α1 i)
            ≤ (ell_T p q * (Real.exp (tau p q - G) * gaugeLamVec p q e w0 w1 kFin)) *
                (w1 i * α1 i) := mul_le_mul_of_nonneg_right h1 hw1_t
          _ = ell_T p q * gaugeLamVec p q e w0 w1 kFin * Real.exp (tau p q - G) *
                (w1 i * α1 i) := by ring
      have h_f : w0 i * (1 - α0 i) ≤
          ell_T p q * gaugeLamVec p q e w0 w1 kFin * Real.exp (tau p q - G) *
            (w1 i * (1 - α1 i)) := by
        rw [gauge_arrow_false_eq hq0 hqp hp1 e hw1 i]
        have h1 : (1 / ell_H p q) * gaugeLamVec p q e w0 w1 i ≤
            ell_T p q * (Real.exp (tau p q - G) * gaugeLamVec p q e w0 w1 kFin) :=
          mul_le_mul hinvH_le_T hlam_i (le_of_lt hlam_i_pos) (le_of_lt hT_pos)
        calc (1 / ell_H p q) * gaugeLamVec p q e w0 w1 i * (w1 i * (1 - α1 i))
            ≤ (ell_T p q * (Real.exp (tau p q - G) * gaugeLamVec p q e w0 w1 kFin)) *
                (w1 i * (1 - α1 i)) := mul_le_mul_of_nonneg_right h1 hw1_f
          _ = ell_T p q * gaugeLamVec p q e w0 w1 kFin * Real.exp (tau p q - G) *
                (w1 i * (1 - α1 i)) := by ring
      split_ifs <;> linarith
    rw [hsplit0, hrest1_eq]
    linarith

  have htau_le_G : tau p q ≤ G / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hG_pos : 0 < G := by positivity [E_HT_rand_pos hq0 hqp hp1]
  have h1_sub_exp_pos : 0 < 1 - Real.exp (tau p q - G) := by
    have hlt : Real.exp (tau p q - G) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hrest_up_le : restUp1 ≤ eps1Val p q * upFlux g α1 w1 k := by
    have hcomb := le_trans hflux0_low hup_refined
    have hfac_pos : 0 < ell_T p q * gaugeLamVec p q e w0 w1 kFin := mul_pos hT_pos hlam_k_pos
    have hcomb' : (ell_T p q * gaugeLamVec p q e w0 w1 kFin) *
        (Real.exp (-tau p q) * upFlux g α1 w1 k) ≤
        (ell_T p q * gaugeLamVec p q e w0 w1 kFin) *
        (mainUp1 + Real.exp (tau p q - G) * restUp1) := by linarith
    have hcancel := le_of_mul_le_mul_left hcomb' hfac_pos
    have hsum1 : mainUp1 = upFlux g α1 w1 k - restUp1 := by simp [restUp1]
    rw [hsum1] at hcancel
    unfold eps1Val
    change restUp1 ≤ ((1 - Real.exp (-tau p q)) / (1 - Real.exp (tau p q - G))) *
      upFlux g α1 w1 k
    rw [div_mul_eq_mul_div, le_div_iff₀ h1_sub_exp_pos]
    linarith

  have hmain_up_ge : (1 - eps1Val p q) * upFlux g α1 w1 k ≤ mainUp1 := by
    have : mainUp1 = upFlux g α1 w1 k - restUp1 := by simp [restUp1]
    linarith

  have heps_max := max_epsVal_lt hq0 hqp hp1
  have heps1_lt_14 : eps1Val p q < 1 / 4 :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le heps_max (min_le_left _ _))
  have hk_true_cross : k < (g kFin true).val := by
    by_contra hnot
    have hm0 : mainUp1 = 0 := by simp [mainUp1, hnot]
    rw [hm0] at hmain_up_ge
    nlinarith
  have hmain_up_eq : mainUp1 = w1 kFin * α1 kFin := by simp [mainUp1, hk_true_cross]
  rw [hmain_up_eq] at hmain_up_ge

  have hk_mem : kFin ∈ lowSet n k := Finset.mem_filter.mpr ⟨Finset.mem_univ kFin, le_rfl⟩
  have hlow_nonneg : ∀ i ∈ lowSet n k,
      0 ≤ (if k < (g i true).val then w1 i * α1 i else 0) +
          (if k < (g i false).val then w1 i * (1 - α1 i) else 0) := by
    intro i _
    obtain ⟨_, _, ha0, ha1⟩ := normBias1_bounds hq0 hqp hp1 e i
    have h1 : 0 ≤ if k < (g i true).val then w1 i * α1 i else 0 := by
      split_ifs <;> nlinarith [hw1 i]
    have h2 : 0 ≤ if k < (g i false).val then w1 i * (1 - α1 i) else 0 := by
      split_ifs <;> nlinarith [hw1 i]
    linarith
  have hsingle_k := Finset.single_le_sum hlow_nonneg hk_mem
  change _ ≤ upFlux g α1 w1 k at hsingle_k
  have hmain_up_le : w1 kFin * α1 kFin ≤ upFlux g α1 w1 k := by
    simp only [hk_true_cross, ↓reduceIte] at hsingle_k
    obtain ⟨_, _, _, ha1⟩ := normBias1_bounds hq0 hqp hp1 e kFin
    have h0 : 0 ≤ if k < (g kFin false).val then w1 kFin * (1 - α1 kFin) else 0 := by
      split_ifs <;> nlinarith [hw1 kFin]
    linarith
  exact ⟨hmain_up_ge, hmain_up_le⟩

lemma regular_gauge_cut_downward {n : ℕ} {f : TransRule n} {e : ArmRule n}
    {p q : ℝ} {w0 w1 : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i)
    (hinv0 : banditStep f (armBias0 p q e) w0 = w0)
    (hinv1 : banditStep f (armBias1 p q e) w1 = w1)
    (hsort : Monotone (gaugeLamVec p q e w0 w1))
    {k : ℕ} (hreg : isRegularGaugeCut p q e w0 w1 k) :
    let hk : k + 1 < n := by have := hreg.2.1; omega
    let g := normTrans f e
    let α1 := normBias1 p q e
    (1 - eps2Val p q) * upFlux g α1 w1 k ≤ w1 ⟨k + 1, hk⟩ * (1 - α1 ⟨k + 1, hk⟩) ∧
      w1 ⟨k + 1, hk⟩ * (1 - α1 ⟨k + 1, hk⟩) ≤ upFlux g α1 w1 k := by
  rcases hreg with ⟨_, hk_lt, _, hk_loss, hkp1_loss⟩
  have hk : k + 1 < n := by omega
  have hk0 : k < n := Nat.lt_of_succ_lt hk
  set g := normTrans f e
  set α0 := normBias0 p q e
  set α1 := normBias1 p q e
  set kFin : Fin n := ⟨k, hk0⟩
  set kp1Fin : Fin n := ⟨k + 1, hk⟩
  set kp2Fin : Fin n := ⟨k + 2, hk_lt⟩
  set G := 2 * E_HT_rand p q
  have hH_gt1 := ell_H_gt_one hq0 hqp
  have hT_gt1 := ell_T_gt_one hqp hp1
  have hH_pos := ell_H_pos hq0 hqp
  have hT_pos := ell_T_pos hqp hp1
  have hinvH_pos : 0 < 1 / ell_H p q := div_pos one_pos hH_pos
  have hinvH_le_T : 1 / ell_H p q ≤ ell_T p q := by
    have h1 : 1 / ell_H p q ≤ 1 := div_le_one_of_le₀ (le_of_lt hH_gt1) (le_of_lt hH_pos)
    linarith
  have hirr_g := isIrreducible_normTrans e hirr
  have hphi_pos : 0 < upFlux g α1 w1 k :=
    upFlux_pos hirr_g hw1
      (fun i => (normBias1_bounds hq0 hqp hp1 e i).2.2.1)
      (fun i => (normBias1_bounds hq0 hqp hp1 e i).2.2.2) hk
  have hsand := gauge_cut_flux_sandwich hq0 hqp hp1 hw0 hw1 hinv0 hinv1 hsort hk
  have hexp_G : Real.exp G = ell_H p q * ell_T p q := by
    rw [exp_two_mul_E_HT hq0 hqp hp1, gammaParam_eq_mul]
  have hk_rat : Real.exp (G - tau p q) * gaugeLamVec p q e w0 w1 kFin ≤
      gaugeLamVec p q e w0 w1 kp1Fin :=
    (gaugeCutLoss_le_tau_ratio hq0 hqp hp1 hw0 hw1 hk hk_loss).1
  have hkp1_rat : Real.exp (G - tau p q) * gaugeLamVec p q e w0 w1 kp1Fin ≤
      gaugeLamVec p q e w0 w1 kp2Fin :=
    (gaugeCutLoss_le_tau_ratio hq0 hqp hp1 hw0 hw1 hk_lt hkp1_loss).1
  have hinv_g0 : banditStep g α0 w0 = w0 := (banditStep_normTrans0 f e p q w0).trans hinv0
  have hinv_g1 : banditStep g α1 w1 = w1 := (banditStep_normTrans1 f e p q w1).trans hinv1

  have hflux0_high : upFlux g α0 w0 k ≤
      (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * Real.exp (tau p q) *
        upFlux g α1 w1 k := by
    have hRD : ell_T p q = (1 / ell_H p q) * Real.exp G := by
      rw [hexp_G]; field_simp [ne_of_gt hH_pos]
    have hle_lam : Real.exp G * gaugeLamVec p q e w0 w1 kFin ≤
        Real.exp (tau p q) * gaugeLamVec p q e w0 w1 kp1Fin := by
      have h1 : Real.exp G = Real.exp (tau p q) * Real.exp (G - tau p q) := by
        rw [← Real.exp_add]; ring_nf
      rw [h1, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk_rat (le_of_lt (Real.exp_pos _))
    have hstep : (1 / ell_H p q) * (Real.exp G * gaugeLamVec p q e w0 w1 kFin) *
        upFlux g α1 w1 k ≤
        (1 / ell_H p q) * (Real.exp (tau p q) * gaugeLamVec p q e w0 w1 kp1Fin) *
        upFlux g α1 w1 k := by gcongr
    calc upFlux g α0 w0 k
        ≤ ell_T p q * gaugeLamVec p q e w0 w1 kFin * upFlux g α1 w1 k := hsand.2
      _ = (1 / ell_H p q) * (Real.exp G * gaugeLamVec p q e w0 w1 kFin) *
            upFlux g α1 w1 k := by rw [hRD]; ring
      _ ≤ _ := hstep
      _ = (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * Real.exp (tau p q) *
            upFlux g α1 w1 k := by ring

  set mainDn1 : ℝ := if (g kp1Fin false).val ≤ k then w1 kp1Fin * (1 - α1 kp1Fin) else 0
  set restDn1 : ℝ := downFlux g α1 w1 k - mainDn1
  have hlam_kp1_pos := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 kp1Fin

  have hdn_refined :
      (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * mainDn1 +
      (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * Real.exp (G - tau p q) * restDn1 ≤
      downFlux g α0 w0 k := by
    have hkp1_mem : kp1Fin ∈ highSet n k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ kp1Fin, by simp [kp1Fin]⟩
    have hsplit0 := (Finset.add_sum_erase (highSet n k)
      (fun i => (if (g i true).val ≤ k then w0 i * α0 i else 0) +
                (if (g i false).val ≤ k then w0 i * (1 - α0 i) else 0)) hkp1_mem).symm
    have hsplit1 := (Finset.add_sum_erase (highSet n k)
      (fun i => (if (g i true).val ≤ k then w1 i * α1 i else 0) +
                (if (g i false).val ≤ k then w1 i * (1 - α1 i) else 0)) hkp1_mem).symm
    change downFlux g α0 w0 k = _ at hsplit0
    change downFlux g α1 w1 k = _ at hsplit1
    have hrest1_eq : restDn1 =
        (if (g kp1Fin true).val ≤ k then w1 kp1Fin * α1 kp1Fin else 0) +
        ∑ i ∈ (highSet n k).erase kp1Fin,
          ((if (g i true).val ≤ k then w1 i * α1 i else 0) +
           (if (g i false).val ≤ k then w1 i * (1 - α1 i) else 0)) := by
      simp only [restDn1, mainDn1]; linarith
    have hkp1_false_eq : (if (g kp1Fin false).val ≤ k then w0 kp1Fin * (1 - α0 kp1Fin) else 0) =
        (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * mainDn1 := by
      simp only [mainDn1]
      split_ifs
      · exact gauge_arrow_false_eq hq0 hqp hp1 e hw1 kp1Fin
      · ring
    have hkp1_true_ge :
        (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * Real.exp (G - tau p q) *
          (if (g kp1Fin true).val ≤ k then w1 kp1Fin * α1 kp1Fin else 0) ≤
        (if (g kp1Fin true).val ≤ k then w0 kp1Fin * α0 kp1Fin else 0) := by
      split_ifs
      · rw [gauge_arrow_true_eq hq0 hqp hp1 e hw1 kp1Fin]
        have htau_pos := tau_pos hq0 hqp hp1
        have hexp_le : Real.exp (G - tau p q) ≤ Real.exp G := Real.exp_le_exp.mpr (by linarith)
        have hident : ell_T p q = (1 / ell_H p q) * Real.exp G := by
          rw [hexp_G]; field_simp [ne_of_gt hH_pos]
        rw [hident]
        obtain ⟨_, _, ha0, _⟩ := normBias1_bounds hq0 hqp hp1 e kp1Fin
        have hw1_t : 0 ≤ w1 kp1Fin * α1 kp1Fin := mul_nonneg (le_of_lt (hw1 kp1Fin)) (le_of_lt ha0)
        have hfac0 : 0 ≤ (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin :=
          mul_nonneg (le_of_lt hinvH_pos) (le_of_lt hlam_kp1_pos)
        calc (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * Real.exp (G - tau p q) *
              (w1 kp1Fin * α1 kp1Fin)
            ≤ (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * Real.exp G *
              (w1 kp1Fin * α1 kp1Fin) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hfac0) hw1_t
          _ = (1 / ell_H p q) * Real.exp G * gaugeLamVec p q e w0 w1 kp1Fin *
              (w1 kp1Fin * α1 kp1Fin) := by ring
      · simp
    have herase_ge :
        (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * Real.exp (G - tau p q) *
          ∑ i ∈ (highSet n k).erase kp1Fin,
            ((if (g i true).val ≤ k then w1 i * α1 i else 0) +
             (if (g i false).val ≤ k then w1 i * (1 - α1 i) else 0)) ≤
        ∑ i ∈ (highSet n k).erase kp1Fin,
          ((if (g i true).val ≤ k then w0 i * α0 i else 0) +
           (if (g i false).val ≤ k then w0 i * (1 - α0 i) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi_ne : i ≠ kp1Fin := (Finset.mem_erase.mp hi).1
      have hi_gt_k : k < i.val := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      have hi_ge_kp2 : kp2Fin ≤ i := by
        change k + 2 ≤ i.val
        have hne_val : i.val ≠ k + 1 := fun h => hi_ne (Fin.ext h)
        omega
      have hlam_i : Real.exp (G - tau p q) * gaugeLamVec p q e w0 w1 kp1Fin ≤
          gaugeLamVec p q e w0 w1 i :=
        le_trans hkp1_rat (hsort hi_ge_kp2)
      have hlam_Floor_pos : 0 < Real.exp (G - tau p q) * gaugeLamVec p q e w0 w1 kp1Fin :=
        mul_pos (Real.exp_pos _) hlam_kp1_pos
      obtain ⟨_, _, ha0, ha1⟩ := normBias1_bounds hq0 hqp hp1 e i
      have hw1_t : 0 ≤ w1 i * α1 i := mul_nonneg (le_of_lt (hw1 i)) (le_of_lt ha0)
      have hw1_f : 0 ≤ w1 i * (1 - α1 i) := mul_nonneg (le_of_lt (hw1 i)) (by linarith)
      have h_t : (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * Real.exp (G - tau p q) *
          (w1 i * α1 i) ≤ w0 i * α0 i := by
        rw [gauge_arrow_true_eq hq0 hqp hp1 e hw1 i]
        have h1 : (1 / ell_H p q) * (Real.exp (G - tau p q) * gaugeLamVec p q e w0 w1 kp1Fin) ≤
            ell_T p q * gaugeLamVec p q e w0 w1 i :=
          mul_le_mul hinvH_le_T hlam_i (le_of_lt hlam_Floor_pos) (le_of_lt hT_pos)
        calc (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * Real.exp (G - tau p q) *
              (w1 i * α1 i)
            = ((1 / ell_H p q) * (Real.exp (G - tau p q) * gaugeLamVec p q e w0 w1 kp1Fin)) *
              (w1 i * α1 i) := by ring
          _ ≤ ell_T p q * gaugeLamVec p q e w0 w1 i * (w1 i * α1 i) :=
              mul_le_mul_of_nonneg_right h1 hw1_t
      have h_f : (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * Real.exp (G - tau p q) *
          (w1 i * (1 - α1 i)) ≤ w0 i * (1 - α0 i) := by
        rw [gauge_arrow_false_eq hq0 hqp hp1 e hw1 i]
        have h1 : (1 / ell_H p q) * (Real.exp (G - tau p q) * gaugeLamVec p q e w0 w1 kp1Fin) ≤
            (1 / ell_H p q) * gaugeLamVec p q e w0 w1 i :=
          mul_le_mul_of_nonneg_left hlam_i (le_of_lt hinvH_pos)
        calc (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin * Real.exp (G - tau p q) *
              (w1 i * (1 - α1 i))
            = ((1 / ell_H p q) * (Real.exp (G - tau p q) * gaugeLamVec p q e w0 w1 kp1Fin)) *
              (w1 i * (1 - α1 i)) := by ring
          _ ≤ (1 / ell_H p q) * gaugeLamVec p q e w0 w1 i * (w1 i * (1 - α1 i)) :=
              mul_le_mul_of_nonneg_right h1 hw1_f
      split_ifs <;> linarith
    rw [hsplit0, hrest1_eq]
    linarith

  have htau_le_G : tau p q ≤ G / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hG_pos : 0 < G := by positivity [E_HT_rand_pos hq0 hqp hp1]
  have hexp_sub_pos : 0 < Real.exp (G - tau p q) - 1 := by
    have hgt1 : 1 < Real.exp (G - tau p q) := by rw [Real.one_lt_exp_iff]; linarith
    linarith
  have hdn_eq_up1 : downFlux g α1 w1 k = upFlux g α1 w1 k := (upFlux_eq_downFlux hinv_g1 k).symm
  have hdn_eq_up0 : downFlux g α0 w0 k = upFlux g α0 w0 k := (upFlux_eq_downFlux hinv_g0 k).symm

  have hrest_dn_le : restDn1 ≤ eps2Val p q * upFlux g α1 w1 k := by
    rw [hdn_eq_up0] at hdn_refined
    have hcomb := le_trans hdn_refined hflux0_high
    have hfac_pos : 0 < (1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin :=
      mul_pos hinvH_pos hlam_kp1_pos
    have hcomb' : ((1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin) *
        (mainDn1 + Real.exp (G - tau p q) * restDn1) ≤
        ((1 / ell_H p q) * gaugeLamVec p q e w0 w1 kp1Fin) *
        (Real.exp (tau p q) * upFlux g α1 w1 k) := by linarith
    have hcancel := le_of_mul_le_mul_left hcomb' hfac_pos
    have hsum1 : mainDn1 = upFlux g α1 w1 k - restDn1 := by simp [restDn1, hdn_eq_up1]
    rw [hsum1] at hcancel
    unfold eps2Val
    change restDn1 ≤ ((Real.exp (tau p q) - 1) / (Real.exp (G - tau p q) - 1)) * upFlux g α1 w1 k
    rw [div_mul_eq_mul_div, le_div_iff₀ hexp_sub_pos]
    linarith

  have hmain_dn_ge : (1 - eps2Val p q) * upFlux g α1 w1 k ≤ mainDn1 := by
    have : mainDn1 = upFlux g α1 w1 k - restDn1 := by simp [restDn1, hdn_eq_up1]
    linarith

  have heps_max := max_epsVal_lt hq0 hqp hp1
  have heps2_lt_14 : eps2Val p q < 1 / 4 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le heps_max (min_le_left _ _))
  have hkp1_false_cross : (g kp1Fin false).val ≤ k := by
    by_contra hnot
    have hm0 : mainDn1 = 0 := by simp [mainDn1, hnot]
    rw [hm0] at hmain_dn_ge
    nlinarith
  have hmain_dn_eq : mainDn1 = w1 kp1Fin * (1 - α1 kp1Fin) := by
    simp [mainDn1, hkp1_false_cross]
  rw [hmain_dn_eq] at hmain_dn_ge

  have hkp1_mem : kp1Fin ∈ highSet n k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ kp1Fin, by simp [kp1Fin]⟩
  have hhigh_nonneg : ∀ i ∈ highSet n k,
      0 ≤ (if (g i true).val ≤ k then w1 i * α1 i else 0) +
          (if (g i false).val ≤ k then w1 i * (1 - α1 i) else 0) := by
    intro i _
    obtain ⟨_, _, ha0, ha1⟩ := normBias1_bounds hq0 hqp hp1 e i
    have h1 : 0 ≤ if (g i true).val ≤ k then w1 i * α1 i else 0 := by
      split_ifs <;> nlinarith [hw1 i]
    have h2 : 0 ≤ if (g i false).val ≤ k then w1 i * (1 - α1 i) else 0 := by
      split_ifs <;> nlinarith [hw1 i]
    linarith
  have hsingle_kp1 := Finset.single_le_sum hhigh_nonneg hkp1_mem
  change _ ≤ downFlux g α1 w1 k at hsingle_kp1
  rw [hdn_eq_up1] at hsingle_kp1
  have hmain_dn_le : w1 kp1Fin * (1 - α1 kp1Fin) ≤ upFlux g α1 w1 k := by
    simp only [hkp1_false_cross, ↓reduceIte] at hsingle_kp1
    obtain ⟨_, _, ha0, _⟩ := normBias1_bounds hq0 hqp hp1 e kp1Fin
    have h0 : 0 ≤ if (g kp1Fin true).val ≤ k then w1 kp1Fin * α1 kp1Fin else 0 := by
      split_ifs <;> nlinarith [hw1 kp1Fin]
    linarith
  exact ⟨hmain_dn_ge, hmain_dn_le⟩

/-! ### Four-Case Midpoint Potential Drift Bound on Regular Gauge Cuts -/

noncomputable def psiMid {n : ℕ} (w0 w1 : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 / 2 : ℝ) * (Real.log (w0 i) + Real.log (w1 i))

lemma arm_junction_ideal_drift_abs_le {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (ek ekp1 : Bool) :
    let α1_k := if ek then q else 1 - p
    let α1_kp1 := if ekp1 then q else 1 - p
    let shift_k := if ek then ell_H p q / ell_T p q else 1
    let shift_kp1 := if ekp1 then ell_H p q / ell_T p q else 1
    |Real.log (α1_k / (1 - α1_kp1)) + E_HT_rand p q +
        (1 / 2 : ℝ) * Real.log (shift_k / shift_kp1)| ≤ sigma_mid p q := by
  have hp0 : 0 < p := lt_trans hq0 hqp
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hH_pos := ell_H_pos hq0 hqp
  have hT_pos := ell_T_pos hqp hp1
  have hgam_pos := gammaParam_pos hq0 hqp hp1
  dsimp only
  unfold sigma_mid E_HT_rand
  cases ek <;> cases ekp1 <;> simp only [Bool.false_eq_true, ↓reduceIte, div_self (ne_of_gt
    (div_pos hH_pos hT_pos)), div_one, Real.log_one, mul_zero, add_zero]
  · -- (B, B): ln((1-p)/p) + (1/2) ln(gamma) = -(1/2) ln(pq / ((1-p)(1-q)))
    have h1 : Real.log ((1 - p) / (1 - (1 - p))) + (1 / 2 : ℝ) * Real.log (gammaParam p q) =
        -(1 / 2 : ℝ) * Real.log ((p * q) / ((1 - p) * (1 - q))) := by
      have hsub : 1 - (1 - p) = p := by ring
      rw [hsub]
      unfold gammaParam
      rw [Real.log_div (ne_of_gt h1p) (ne_of_gt hp0),
        Real.log_div (ne_of_gt (mul_pos hp0 h1q)) (ne_of_gt (mul_pos hq0 h1p)),
        Real.log_div (ne_of_gt (mul_pos hp0 hq0)) (ne_of_gt (mul_pos h1p h1q)),
        Real.log_mul (ne_of_gt hp0) (ne_of_gt h1q),
        Real.log_mul (ne_of_gt hq0) (ne_of_gt h1p),
        Real.log_mul (ne_of_gt hp0) (ne_of_gt hq0),
        Real.log_mul (ne_of_gt h1p) (ne_of_gt h1q)]
      ring
    rw [h1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · -- (B, A): exact zero cancellation!
    have h1 : Real.log ((1 - p) / (1 - q)) + (1 / 2 : ℝ) * Real.log (gammaParam p q) +
        (1 / 2 : ℝ) * Real.log (1 / (ell_H p q / ell_T p q)) = 0 := by
      unfold gammaParam ell_H ell_T
      have hinv : 1 / ((p / q) / ((1 - q) / (1 - p))) = ((1 - q) * q) / (p * (1 - p)) := by
        field_simp [ne_of_gt hp0, ne_of_gt hq0, ne_of_gt h1p, ne_of_gt h1q]
      rw [hinv,
        Real.log_div (ne_of_gt h1p) (ne_of_gt h1q),
        Real.log_div (ne_of_gt (mul_pos hp0 h1q)) (ne_of_gt (mul_pos hq0 h1p)),
        Real.log_div (ne_of_gt (mul_pos h1q hq0)) (ne_of_gt (mul_pos hp0 h1p)),
        Real.log_mul (ne_of_gt hp0) (ne_of_gt h1q),
        Real.log_mul (ne_of_gt hq0) (ne_of_gt h1p),
        Real.log_mul (ne_of_gt h1q) (ne_of_gt hq0),
        Real.log_mul (ne_of_gt hp0) (ne_of_gt h1p)]
      ring
    rw [h1, abs_zero]
    positivity
  · -- (A, B): exact zero cancellation!
    have h1 : Real.log (q / (1 - (1 - p))) + (1 / 2 : ℝ) * Real.log (gammaParam p q) +
        (1 / 2 : ℝ) * Real.log (ell_H p q / ell_T p q) = 0 := by
      have hsub : 1 - (1 - p) = p := by ring
      rw [hsub]
      unfold gammaParam ell_H ell_T
      have hrat : (p / q) / ((1 - q) / (1 - p)) = (p * (1 - p)) / (q * (1 - q)) := by
        field_simp [ne_of_gt hq0, ne_of_gt h1p, ne_of_gt h1q]
      rw [hrat,
        Real.log_div (ne_of_gt hq0) (ne_of_gt hp0),
        Real.log_div (ne_of_gt (mul_pos hp0 h1q)) (ne_of_gt (mul_pos hq0 h1p)),
        Real.log_div (ne_of_gt (mul_pos hp0 h1p)) (ne_of_gt (mul_pos hq0 h1q)),
        Real.log_mul (ne_of_gt hp0) (ne_of_gt h1q),
        Real.log_mul (ne_of_gt hq0) (ne_of_gt h1p),
        Real.log_mul (ne_of_gt hp0) (ne_of_gt h1p),
        Real.log_mul (ne_of_gt hq0) (ne_of_gt h1q)]
      ring
    rw [h1, abs_zero]
    positivity
  · -- (A, A): ln(q/(1-q)) + (1/2) ln(gamma) = +(1/2) ln(pq / ((1-p)(1-q)))
    have h1 : Real.log (q / (1 - q)) + (1 / 2 : ℝ) * Real.log (gammaParam p q) =
        (1 / 2 : ℝ) * Real.log ((p * q) / ((1 - p) * (1 - q))) := by
      unfold gammaParam
      rw [Real.log_div (ne_of_gt hq0) (ne_of_gt h1q),
        Real.log_div (ne_of_gt (mul_pos hp0 h1q)) (ne_of_gt (mul_pos hq0 h1p)),
        Real.log_div (ne_of_gt (mul_pos hp0 hq0)) (ne_of_gt (mul_pos h1p h1q)),
        Real.log_mul (ne_of_gt hp0) (ne_of_gt h1q),
        Real.log_mul (ne_of_gt hq0) (ne_of_gt h1p),
        Real.log_mul (ne_of_gt hp0) (ne_of_gt hq0),
        Real.log_mul (ne_of_gt h1p) (ne_of_gt h1q)]
      ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

lemma psiMid_reg_step {n : ℕ} {f : TransRule n} {e : ArmRule n}
    {p q : ℝ} {w0 w1 : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i)
    (hinv0 : banditStep f (armBias0 p q e) w0 = w0)
    (hinv1 : banditStep f (armBias1 p q e) w1 = w1)
    (hsort : Monotone (gaugeLamVec p q e w0 w1))
    {k : ℕ} (hreg : isRegularGaugeCut p q e w0 w1 k) :
    let hk : k + 1 < n := by have := hreg.2.1; omega
    let hk0 : k < n := Nat.lt_of_succ_lt hk
    |psiMid w0 w1 ⟨k + 1, hk⟩ - psiMid w0 w1 ⟨k, hk0⟩| ≤
      sigma_mid p q + deltaVal p q := by
  dsimp only
  have hk : k + 1 < n := by have := hreg.2.1; omega
  have hk0 : k < n := Nat.lt_of_succ_lt hk
  set kFin : Fin n := ⟨k, hk0⟩
  set kp1Fin : Fin n := ⟨k + 1, hk⟩
  set α1 := normBias1 p q e
  obtain ⟨hup_ge, hup_le⟩ :=
    regular_gauge_cut_upward hq0 hqp hp1 hirr hw0 hw1 hinv0 hinv1 hsort hreg
  obtain ⟨hdn_ge, hdn_le⟩ :=
    regular_gauge_cut_downward hq0 hqp hp1 hirr hw0 hw1 hinv0 hinv1 hsort hreg
  obtain ⟨_, _, ha_k0, _⟩ := normBias1_bounds hq0 hqp hp1 e kFin
  obtain ⟨_, _, _, ha_kp1_1⟩ := normBias1_bounds hq0 hqp hp1 e kp1Fin
  have h1_kp1_pos : 0 < 1 - α1 kp1Fin := by linarith
  have heps_max := max_epsVal_lt hq0 hqp hp1
  have heps1_lt : eps1Val p q < 1 / 4 :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le heps_max (min_le_left _ _))
  have heps2_lt : eps2Val p q < 1 / 4 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le heps_max (min_le_left _ _))
  have h1_eps1_pos : 0 < 1 - eps1Val p q := by linarith
  have h1_eps2_pos : 0 < 1 - eps2Val p q := by linarith

  have hw1_low : (1 - eps2Val p q) * (α1 kFin / (1 - α1 kp1Fin)) ≤ w1 kp1Fin / w1 kFin := by
    rw [le_div_iff₀ (hw1 kFin), mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ h1_kp1_pos]
    nlinarith
  have hw1_high : w1 kp1Fin / w1 kFin ≤ (1 / (1 - eps1Val p q)) * (α1 kFin / (1 - α1 kp1Fin)) := by
    have hden_pos : 0 < (1 - eps1Val p q) * (1 - α1 kp1Fin) := mul_pos h1_eps1_pos h1_kp1_pos
    rw [← mul_div_mul_comm 1 (α1 kFin) (1 - eps1Val p q) (1 - α1 kp1Fin), one_mul,
      div_le_div_iff₀ (hw1 kFin) hden_pos]
    nlinarith

  have hlog_w1_low := Real.log_le_log (mul_pos h1_eps2_pos (div_pos ha_k0 h1_kp1_pos)) hw1_low
  rw [Real.log_mul (ne_of_gt h1_eps2_pos) (ne_of_gt (div_pos ha_k0 h1_kp1_pos))] at hlog_w1_low
  have hlog_w1_high := Real.log_le_log (div_pos (hw1 kp1Fin) (hw1 kFin)) hw1_high
  rw [Real.log_mul (ne_of_gt (div_pos one_pos h1_eps1_pos)) (ne_of_gt (div_pos ha_k0 h1_kp1_pos)),
    Real.log_div one_ne_zero (ne_of_gt h1_eps1_pos), Real.log_one, zero_sub] at hlog_w1_high

  set M_eps := max (-Real.log (1 - eps1Val p q)) (-Real.log (1 - eps2Val p q))
  have hmax1 : -Real.log (1 - eps1Val p q) ≤ M_eps := le_max_left _ _
  have hmax2 : -Real.log (1 - eps2Val p q) ≤ M_eps := le_max_right _ _
  have hw1_drift : |Real.log (w1 kp1Fin / w1 kFin) - Real.log (α1 kFin / (1 - α1 kp1Fin))| ≤
      M_eps := by
    rw [abs_le]; constructor <;> linarith

  set sk : ℝ := if e kFin then ell_H p q / ell_T p q else 1
  set skp1 : ℝ := if e kp1Fin then ell_H p q / ell_T p q else 1
  have hH_pos := ell_H_pos hq0 hqp
  have hT_pos := ell_T_pos hqp hp1
  have hsk_pos : 0 < sk := by dsimp [sk]; split_ifs <;> positivity
  have hskp1_pos : 0 < skp1 := by dsimp [skp1]; split_ifs <;> positivity
  have hglk_pos := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 kFin
  have hglkp1_pos := gaugeLamVec_pos hq0 hqp hp1 e hw0 hw1 kp1Fin

  have hpsi_decomp : psiMid w0 w1 kp1Fin - psiMid w0 w1 kFin =
      (Real.log (w1 kp1Fin / w1 kFin) - Real.log (α1 kFin / (1 - α1 kp1Fin))) +
      (Real.log (α1 kFin / (1 - α1 kp1Fin)) + E_HT_rand p q +
        (1 / 2 : ℝ) * Real.log (sk / skp1)) -
      (1 / 2 : ℝ) * gaugeCutLoss p q e w0 w1 k := by
    have hcut_eq : gaugeCutLoss p q e w0 w1 k =
        2 * E_HT_rand p q -
          Real.log (gaugeLamVec p q e w0 w1 kp1Fin / gaugeLamVec p q e w0 w1 kFin) := by
      unfold gaugeCutLoss; simp only [hk, ↓reduceDIte]; rfl
    have hgl_k : Real.log (gaugeLamVec p q e w0 w1 kFin) =
        Real.log (w0 kFin) - Real.log (w1 kFin) + Real.log sk := by
      have : gaugeLamVec p q e w0 w1 kFin = (w0 kFin / w1 kFin) * sk := rfl
      rw [this, Real.log_mul (ne_of_gt (div_pos (hw0 _) (hw1 _))) (ne_of_gt hsk_pos),
        Real.log_div (ne_of_gt (hw0 _)) (ne_of_gt (hw1 _))]
    have hgl_kp1 : Real.log (gaugeLamVec p q e w0 w1 kp1Fin) =
        Real.log (w0 kp1Fin) - Real.log (w1 kp1Fin) + Real.log skp1 := by
      have : gaugeLamVec p q e w0 w1 kp1Fin = (w0 kp1Fin / w1 kp1Fin) * skp1 := rfl
      rw [this, Real.log_mul (ne_of_gt (div_pos (hw0 _) (hw1 _))) (ne_of_gt hskp1_pos),
        Real.log_div (ne_of_gt (hw0 _)) (ne_of_gt (hw1 _))]
    rw [hcut_eq, Real.log_div (ne_of_gt hglkp1_pos) (ne_of_gt hglk_pos), hgl_k, hgl_kp1,
      Real.log_div (ne_of_gt (hw1 kp1Fin)) (ne_of_gt (hw1 kFin)),
      Real.log_div (ne_of_gt hsk_pos) (ne_of_gt hskp1_pos)]
    unfold psiMid
    ring

  have hideal := arm_junction_ideal_drift_abs_le hq0 hqp hp1 (e kFin) (e kp1Fin)
  dsimp only at hideal
  change |Real.log (α1 kFin / (1 - α1 kp1Fin)) + E_HT_rand p q +
    (1 / 2 : ℝ) * Real.log (sk / skp1)| ≤ sigma_mid p q at hideal
  have hloss_nn := (gaugeCutLoss_bounds hq0 hqp hp1 hirr hw0 hw1 hinv0 hinv1 hsort k).1
  have hloss_tau := hreg.2.2.2.1
  have htau_pos := tau_pos hq0 hqp hp1
  have hloss_abs : |(1 / 2 : ℝ) * gaugeCutLoss p q e w0 w1 k| ≤ tau p q := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [hpsi_decomp]
  set X1 := Real.log (w1 kp1Fin / w1 kFin) - Real.log (α1 kFin / (1 - α1 kp1Fin))
  set X2 := Real.log (α1 kFin / (1 - α1 kp1Fin)) + E_HT_rand p q +
      (1 / 2 : ℝ) * Real.log (sk / skp1)
  set X3 := (1 / 2 : ℝ) * gaugeCutLoss p q e w0 w1 k
  have htri : |X1 + X2 - X3| ≤ |X1| + |X2| + |X3| := by
    calc |X1 + X2 - X3| = |(X1 + X2) + (-X3)| := by ring_nf
      _ ≤ |X1 + X2| + |-X3| := abs_add_le _ _
      _ ≤ |X1| + |X2| + |X3| := by
          rw [abs_neg]; linarith [abs_add_le X1 X2]
  have hdel_eq : deltaVal p q = tau p q + M_eps := rfl
  linarith

/-! ### Fiber-Based Block Decomposition and Block Count Bound -/

def blockId (reg : ℕ → Bool) (i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range i, if reg k then 0 else 1

lemma blockId_mono (reg : ℕ → Bool) : Monotone (blockId reg) := by
  intro i j hij
  unfold blockId
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
    (fun _ _ _ => by split_ifs <;> omega)

lemma blockId_succ (reg : ℕ → Bool) (k : ℕ) :
    blockId reg (k + 1) = blockId reg k + (if reg k then 0 else 1) := by
  unfold blockId
  rw [Finset.sum_range_succ]

lemma blockId_eq_iff_all_reg (reg : ℕ → Bool) {i j : ℕ} (hij : i ≤ j) :
    blockId reg i = blockId reg j ↔ ∀ k ∈ Finset.Ico i j, reg k = true := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp
  | succ m ih =>
    by_cases him : i ≤ m
    · rw [blockId_succ]
      constructor
      · intro heq k hk
        have hmem := Finset.mem_Ico.mp hk
        have hbm : blockId reg i ≤ blockId reg m := blockId_mono reg him
        have hreg_m : reg m = true := by
          cases hrm : reg m with
          | false => rw [hrm] at heq; simp at heq; omega
          | true => rfl
        have heq_m : blockId reg i = blockId reg m := by rw [hreg_m] at heq; simpa using heq
        by_cases hkm : k < m
        · exact (ih him).mp heq_m k (Finset.mem_Ico.mpr ⟨hmem.1, hkm⟩)
        · have hk_eq : k = m := by omega
          subst hk_eq; exact hreg_m
      · intro hall
        have hall_m : ∀ k ∈ Finset.Ico i m, reg k = true := fun k hk =>
          hall k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
            Nat.lt_succ_of_lt (Finset.mem_Ico.mp hk).2⟩)
        have hrm : reg m = true := hall m (Finset.mem_Ico.mpr ⟨him, Nat.lt_succ_self m⟩)
        rw [(ih him).mpr hall_m, hrm]; simp
    · have heq : i = m + 1 := by omega
      subst heq; simp

def blockLen (reg : ℕ → Bool) (n b : ℕ) : ℕ :=
  ((Finset.range (n - 1)).filter (fun k => reg k && decide (blockId reg k = b))).card

lemma sum_blockLen_le (reg : ℕ → Bool) (n : ℕ) (S : Finset ℕ) :
    ∑ b ∈ S, blockLen reg n b ≤ n - 1 := by
  unfold blockLen
  have hbi : (∑ b ∈ S, ((Finset.range (n - 1)).filter
      (fun k => reg k && decide (blockId reg k = b))).card) =
      ((Finset.range (n - 1)).filter (fun k => reg k && decide (blockId reg k ∈ S))).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext k
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨fun ⟨b, hbS, hk_lt, hreg, hbk⟩ => ⟨hk_lt, hreg, hbk ▸ hbS⟩,
             fun ⟨hk_lt, hreg, hmem⟩ => ⟨blockId reg k, hmem, hk_lt, hreg, rfl⟩⟩
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hk1 hk2
      exact hne (hk1.2.2.symm.trans hk2.2.2)
  rw [hbi]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

lemma block_span_le_blockLen (reg : ℕ → Bool) {n i j b : ℕ}
    (hij : i ≤ j) (hjn : j < n)
    (hi_b : blockId reg i = b) (hj_b : blockId reg j = b) :
    j - i ≤ blockLen reg n b := by
  have hall := (blockId_eq_iff_all_reg reg hij).mp (hi_b.trans hj_b.symm)
  unfold blockLen
  have hsub : Finset.Ico i j ⊆
      (Finset.range (n - 1)).filter (fun k => reg k && decide (blockId reg k = b)) := by
    intro k hk
    have hmem := Finset.mem_Ico.mp hk
    rw [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, hall k hk, ?_⟩
    have hle1 : blockId reg i ≤ blockId reg k := blockId_mono reg hmem.1
    have hle2 : blockId reg k ≤ blockId reg j := blockId_mono reg (le_of_lt hmem.2)
    omega
  simpa using Finset.card_le_card hsub

noncomputable def regGaugeCutBool {n : ℕ} (p q : ℝ) (e : ArmRule n)
    (w0 w1 : Fin n → ℝ) (k : ℕ) : Bool :=
  open Classical in decide (isRegularGaugeCut p q e w0 w1 k)

lemma regGaugeCutBool_eq_true_iff {n : ℕ} (p q : ℝ) (e : ArmRule n)
    (w0 w1 : Fin n → ℝ) (k : ℕ) :
    regGaugeCutBool p q e w0 w1 k = true ↔ isRegularGaugeCut p q e w0 w1 k := by
  classical
  unfold regGaugeCutBool; simp

lemma block_count_bound {n : ℕ} {f : TransRule n} {e : ArmRule n}
    {p q : ℝ} {w0 w1 : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hw0 : ∀ i, 0 < w0 i) (hw1 : ∀ i, 0 < w1 i)
    (hinv0 : banditStep f (armBias0 p q e) w0 = w0)
    (hinv1 : banditStep f (armBias1 p q e) w1 = w1)
    (hsort : Monotone (gaugeLamVec p q e w0 w1)) :
    ((blockId (regGaugeCutBool p q e w0 w1) (n - 1) + 1 : ℕ) : ℝ) ≤
      3 + (3 / tau p q) * ∑ k ∈ Finset.range (n - 1), gaugeCutLoss p q e w0 w1 k := by
  classical
  set reg := regGaugeCutBool p q e w0 w1
  set Bad := (Finset.range (n - 1)).filter (fun r => tau p q < gaugeCutLoss p q e w0 w1 r)
  set NonReg := (Finset.range (n - 1)).filter (fun k => reg k = false)
  have hbid_eq : blockId reg (n - 1) = NonReg.card := by
    unfold blockId
    have : ∀ k : ℕ, (if reg k then 0 else 1) = if reg k = false then 1 else 0 := by
      intro k; cases reg k <;> rfl
    simp_rw [this]; rw [Finset.sum_boole]; simp [NonReg]
  have hsub : NonReg ⊆ ({0, n - 2} : Finset ℕ) ∪
      Bad.image (· + 1) ∪ Bad ∪ Bad.image (· - 1) := by
    intro k hk
    have hk_mem := Finset.mem_filter.mp hk
    have hk_lt : k < n - 1 := Finset.mem_range.mp hk_mem.1
    have hnot_reg : ¬ isRegularGaugeCut p q e w0 w1 k := by
      intro hr
      have ht : reg k = true := (regGaugeCutBool_eq_true_iff p q e w0 w1 k).mpr hr
      rw [ht] at hk_mem; exact Bool.noConfusion hk_mem.2
    by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hkn2 : k = n - 2
      · simp [hkn2]
      · have hk1 : 1 ≤ k := by omega
        have hk2 : k + 2 < n := by omega
        have hbad_or : tau p q < gaugeCutLoss p q e w0 w1 (k - 1) ∨
            tau p q < gaugeCutLoss p q e w0 w1 k ∨
            tau p q < gaugeCutLoss p q e w0 w1 (k + 1) := by
          by_contra hno
          exact hnot_reg ⟨hk1, hk2,
            le_of_not_gt (fun h => hno (Or.inl h)),
            le_of_not_gt (fun h => hno (Or.inr (Or.inl h))),
            le_of_not_gt (fun h => hno (Or.inr (Or.inr h)))⟩
        rcases hbad_or with h1 | h2 | h3
        · have hmem_bad : k - 1 ∈ Bad :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩
          have hmem_img : k ∈ Bad.image (· + 1) :=
            Finset.mem_image.mpr ⟨k - 1, hmem_bad, by omega⟩
          simp [hmem_img]
        · have hmem_bad : k ∈ Bad :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, h2⟩
          simp [hmem_bad]
        · have hmem_bad : k + 1 ∈ Bad :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3⟩
          have hmem_img : k ∈ Bad.image (· - 1) :=
            Finset.mem_image.mpr ⟨k + 1, hmem_bad, by omega⟩
          simp [hmem_img]
  have hcard_nonreg : NonReg.card ≤ 2 + 3 * Bad.card := by
    have hc1 := Finset.card_le_card hsub
    have hc2 : (({0, n - 2} : Finset ℕ) ∪ Bad.image (· + 1) ∪ Bad ∪ Bad.image (· - 1)).card ≤
        ({0, n - 2} : Finset ℕ).card + (Bad.image (· + 1)).card + Bad.card +
        (Bad.image (· - 1)).card := by
      calc _ ≤ (({0, n - 2} : Finset ℕ) ∪ Bad.image (· + 1) ∪ Bad).card +
              (Bad.image (· - 1)).card := Finset.card_union_le _ _
        _ ≤ (({0, n - 2} : Finset ℕ) ∪ Bad.image (· + 1)).card + Bad.card +
              (Bad.image (· - 1)).card := by
            have h := Finset.card_union_le (({0, n - 2} : Finset ℕ) ∪ Bad.image (· + 1)) Bad
            omega
        _ ≤ _ := by
            have h := Finset.card_union_le ({0, n - 2} : Finset ℕ) (Bad.image (· + 1))
            omega
    have hpair : ({0, n - 2} : Finset ℕ).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    have himg1 : (Bad.image (· + 1)).card ≤ Bad.card := Finset.card_image_le
    have himg2 : (Bad.image (· - 1)).card ≤ Bad.card := Finset.card_image_le
    omega
  have htau_pos := tau_pos hq0 hqp hp1
  have hmarkov : (Bad.card : ℝ) * tau p q ≤
      ∑ k ∈ Finset.range (n - 1), gaugeCutLoss p q e w0 w1 k := by
    have h1 : (Bad.card : ℝ) * tau p q = ∑ _r ∈ Bad, tau p q := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    calc ∑ r ∈ Bad, tau p q
        ≤ ∑ r ∈ Bad, gaugeCutLoss p q e w0 w1 r :=
          Finset.sum_le_sum (fun r hr => le_of_lt (Finset.mem_filter.mp hr).2)
      _ ≤ ∑ k ∈ Finset.range (n - 1), gaugeCutLoss p q e w0 w1 k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun k _ _ => (gaugeCutLoss_bounds hq0 hqp hp1 hirr hw0 hw1 hinv0 hinv1 hsort k).1)
  have hbad_div : (Bad.card : ℝ) ≤
      (∑ k ∈ Finset.range (n - 1), gaugeCutLoss p q e w0 w1 k) / tau p q :=
    (le_div_iff₀ htau_pos).mpr hmarkov
  rw [hbid_eq]
  have hcast : ((NonReg.card + 1 : ℕ) : ℝ) ≤ 3 + 3 * (Bad.card : ℝ) := by
    exact_mod_cast (by omega : NonReg.card + 1 ≤ 3 + 3 * Bad.card)
  calc ((NonReg.card + 1 : ℕ) : ℝ)
      ≤ 3 + 3 * (Bad.card : ℝ) := hcast
    _ ≤ 3 + 3 * ((∑ k ∈ Finset.range (n - 1), gaugeCutLoss p q e w0 w1 k) / tau p q) := by linarith
    _ = 3 + (3 / tau p q) * ∑ k ∈ Finset.range (n - 1), gaugeCutLoss p q e w0 w1 k := by ring

end CoverHellmanBandit
