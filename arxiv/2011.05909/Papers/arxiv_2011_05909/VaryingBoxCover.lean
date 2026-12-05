module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, "Directed harmonic currents
   near non-hyperbolic linearized singularities", arXiv:2011.05909v1,
   https://arxiv.org/abs/2011.05909, DOI: https://doi.org/10.1017/etds.2022.46. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05909.VaryingFlowBoxUniqueness

import Mathlib.MeasureTheory.Measure.Sum
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Box Exhaustion, Slice Reachability, and Compatible Transversal Measures

This module provides the finite-stage exhaustion and reachability infrastructure used to construct
varying-basepoint leafwise harmonic disintegrations globally, completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_05909.boxExhaustion`, `Papers.arxiv_2011_05909.compTrans`,
  `Papers.arxiv_2011_05909.reachDom`: finite-stage product-box exhaustions and slicewise
  connectedness reachability along rational overlap chains.
* `Papers.arxiv_2011_05909.exists_finite_exhaustion_disintegration`: existence of normalized-free
  fiberwise harmonic disintegrations `(μ₀ m, h₀ m)` on each finite stage `boxExhaustion B T m`.
* `Papers.arxiv_2011_05909.normTransMeasure`, `Papers.arxiv_2011_05909.gluedTransMeasure`,
  `Papers.arxiv_2011_05909.normTransMeasure_compat`: normalized transversal measures and stage
  restriction compatibility via `flowBox_uniqueness_on_prod_subset`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2011_05909

/-! ### Rational Points and Disjointed Sum Helpers -/

/-- Complex point with rational real and imaginary parts. -/
def ratPt (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩

/-- Every complex number admits a rational-coordinate approximation within distance `r > 0`. -/
theorem exists_ratPt_dist_lt (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℚ × ℚ, dist (ratPt q) z < r := by
  have h2 : 0 < r / 2 := half_pos hr
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (by linarith : z.re - r / 2 < z.re)
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (by linarith : z.im - r / 2 < z.im)
  refine ⟨(q₁, q₂), ?_⟩
  rw [Complex.dist_eq]
  have hre : |(ratPt (q₁, q₂) - z).re| < r / 2 := by
    rw [Complex.sub_re, abs_lt]
    exact ⟨by linarith [show (ratPt (q₁, q₂)).re = q₁ from rfl],
      by linarith [show (ratPt (q₁, q₂)).re = q₁ from rfl]⟩
  have him : |(ratPt (q₁, q₂) - z).im| < r / 2 := by
    rw [Complex.sub_im, abs_lt]
    exact ⟨by linarith [show (ratPt (q₁, q₂)).im = q₂ from rfl],
      by linarith [show (ratPt (q₁, q₂)).im = q₂ from rfl]⟩
  have hle : ‖ratPt (q₁, q₂) - z‖ ≤
      |(ratPt (q₁, q₂) - z).re| + |(ratPt (q₁, q₂) - z).im| := by
    simpa [Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (ratPt (q₁, q₂) - z)
  linarith

/-- Evaluating a sum of measures restricted to pairwise disjoint sets on a measurable subset of
`D m` selects the `m`-th summand. -/
theorem sum_restrict_disjoint_apply (νs : ℕ → Measure ℂ) {D : ℕ → Set ℂ}
    (hD_disj : Pairwise (Function.onFun Disjoint D)) {E : Set ℂ} (hE : MeasurableSet E)
    {m : ℕ} (hED : E ⊆ D m) :
    (Measure.sum fun n ↦ (νs n).restrict (D n)) E = νs m E := by
  rw [Measure.sum_apply _ hE, tsum_eq_single m]
  · rw [Measure.restrict_apply hE, inter_eq_left.mpr hED]
  · intro n hn
    rw [Measure.restrict_apply hE,
      Set.disjoint_iff_inter_eq_empty.mp ((hD_disj hn.symm).mono_left hED), measure_empty]

/-! ### Box Exhaustions and Slicewise Reachability -/

/-- Finite union of the first `m` open product boxes `B j ×ˢ T j`. -/
def boxExhaustion (B T : ℕ → Set ℂ) (m : ℕ) : Set (ℂ × ℂ) :=
  ⋃ j < m, B j ×ˢ T j

@[simp, grind =] theorem mem_boxExhaustion_iff {B T : ℕ → Set ℂ} {m : ℕ} {q : ℂ × ℂ} :
    q ∈ boxExhaustion B T m ↔ ∃ j < m, q ∈ B j ×ˢ T j := by
  simp only [boxExhaustion, mem_iUnion, mem_prod, exists_prop]

theorem boxExhaustion_mono (B T : ℕ → Set ℂ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    boxExhaustion B T m₁ ⊆ boxExhaustion B T m₂ := by
  rintro ⟨ζ, α⟩ h
  simp only [mem_boxExhaustion_iff] at h ⊢
  obtain ⟨j, hj, hmem⟩ := h
  exact ⟨j, lt_of_lt_of_le hj hm, hmem⟩

theorem isOpen_boxExhaustion {B T : ℕ → Set ℂ} (hB : ∀ j, IsOpen (B j))
    (hT : ∀ j, IsOpen (T j)) (m : ℕ) : IsOpen (boxExhaustion B T m) :=
  isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (hB j).prod (hT j)

/-- Transversal set of parameters `α ∈ T_dom` for which box `B j` is reachable from `b₀ α` in `k`
rational-overlap steps among the first `m` boxes. -/
def compTrans (B T : ℕ → Set ℂ) (T_dom : Set ℂ) (b₀ : ℂ → ℂ) : ℕ → ℕ → ℕ → Set ℂ
  | m, 0, j => {α ∈ T_dom | j < m ∧ b₀ α ∈ B j ∧ α ∈ T j}
  | m, k + 1, j => compTrans B T T_dom b₀ m k j ∪
      {α ∈ T j | j < m ∧ ∃ i : ℕ, i < m ∧ ∃ p : ℚ × ℚ,
        ratPt p ∈ B j ∩ B i ∧ α ∈ compTrans B T T_dom b₀ m k i}

theorem compTrans_subset {B T : ℕ → Set ℂ} {T_dom : Set ℂ} {b₀ : ℂ → ℂ} :
    ∀ m k j : ℕ, compTrans B T T_dom b₀ m k j ⊆
      {α ∈ T_dom | (b₀ α, α) ∈ boxExhaustion B T m} ∩ {α | j < m ∧ α ∈ T j} := by
  intro m k; induction k with
  | zero =>
    intro j α ⟨hαT, hj, hB, hT⟩
    exact ⟨⟨hαT, mem_iUnion₂.mpr ⟨j, hj, hB, hT⟩⟩, hj, hT⟩
  | succ k ih =>
    intro j α hα
    rcases hα with h | ⟨hαt, hj, i, hi, _, _, hαi⟩
    · exact ih j h
    · exact ⟨(ih i hαi).1, hj, hαt⟩

theorem measurableSet_compTrans {B T : ℕ → Set ℂ} (hB : ∀ j, IsOpen (B j))
    (hT_o : ∀ j, IsOpen (T j)) {T_dom : Set ℂ} (hT : MeasurableSet T_dom)
    {b₀ : ℂ → ℂ} (hb₀ : Measurable b₀) (m k j : ℕ) :
    MeasurableSet (compTrans B T T_dom b₀ m k j) := by
  induction k generalizing j with
  | zero =>
    by_cases hj : j < m
    · have heq : compTrans B T T_dom b₀ m 0 j = T_dom ∩ (b₀ ⁻¹' B j ∩ T j) := by
        ext α; simp only [compTrans, hj, true_and, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]
      rw [heq]
      exact hT.inter (((hB j).measurableSet.preimage hb₀).inter (hT_o j).measurableSet)
    · have heq : compTrans B T T_dom b₀ m 0 j = ∅ := by ext α; simp [compTrans, hj]
      rw [heq]; exact MeasurableSet.empty
  | succ k ih =>
    dsimp only [compTrans]
    refine (ih j).union ?_
    by_cases hj : j < m
    · have heq : {α ∈ T j | j < m ∧ ∃ i : ℕ, i < m ∧ ∃ p : ℚ × ℚ,
            ratPt p ∈ B j ∩ B i ∧ α ∈ compTrans B T T_dom b₀ m k i} =
          T j ∩ ⋃ (i : ℕ) (_ : i < m) (p : ℚ × ℚ) (_ : ratPt p ∈ B j ∩ B i),
            compTrans B T T_dom b₀ m k i := by
        ext α; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_iUnion, exists_prop, hj, true_and]
      rw [heq]
      exact (hT_o j).measurableSet.inter (MeasurableSet.iUnion fun i ↦
        MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
          MeasurableSet.iUnion fun _ ↦ ih i)
    · have heq : {α ∈ T j | j < m ∧ ∃ i : ℕ, i < m ∧ ∃ p : ℚ × ℚ,
            ratPt p ∈ B j ∩ B i ∧ α ∈ compTrans B T T_dom b₀ m k i} = ∅ := by
        ext α; simp [hj]
      rw [heq]; exact MeasurableSet.empty

theorem compTrans_mono_right {B T : ℕ → Set ℂ} {T_dom : Set ℂ} {b₀ : ℂ → ℂ}
    {m k₁ k₂ j : ℕ} (hk : k₁ ≤ k₂) :
    compTrans B T T_dom b₀ m k₁ j ⊆ compTrans B T T_dom b₀ m k₂ j := by
  induction hk with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

theorem compTrans_mono_left {B T : ℕ → Set ℂ} {T_dom : Set ℂ} {b₀ : ℂ → ℂ}
    {m₁ m₂ k j : ℕ} (hm : m₁ ≤ m₂) :
    compTrans B T T_dom b₀ m₁ k j ⊆ compTrans B T T_dom b₀ m₂ k j := by
  induction k generalizing j with
  | zero =>
    intro α ⟨hαT, hj, hB, hT⟩
    exact ⟨hαT, lt_of_lt_of_le hj hm, hB, hT⟩
  | succ k ih =>
    intro α hα; rcases hα with h | ⟨hαt, hj, i, hi, p, hrat, hp⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨hαt, lt_of_lt_of_le hj hm, i, lt_of_lt_of_le hi hm, p, hrat, ih hp⟩

/-- Union of boxes `B j ×ˢ compTrans ... m k j` reachable in `k` steps among the first `m` boxes.
-/
def reachDom (B T : ℕ → Set ℂ) (T_dom : Set ℂ) (b₀ : ℂ → ℂ) (m k : ℕ) : Set (ℂ × ℂ) :=
  ⋃ (j : ℕ) (_ : j < m), B j ×ˢ compTrans B T T_dom b₀ m k j

@[simp, grind =] theorem mem_reachDom_iff {B T : ℕ → Set ℂ} {T_dom : Set ℂ} {b₀ : ℂ → ℂ}
    {m k : ℕ} {q : ℂ × ℂ} :
    q ∈ reachDom B T T_dom b₀ m k ↔
      ∃ j < m, q.1 ∈ B j ∧ q.2 ∈ compTrans B T T_dom b₀ m k j := by
  simp only [reachDom, mem_iUnion, mem_prod, exists_prop]

theorem measurableSet_reachDom {B T : ℕ → Set ℂ} (hB : ∀ j, IsOpen (B j))
    (hT_o : ∀ j, IsOpen (T j)) {T_dom : Set ℂ} (hT : MeasurableSet T_dom)
    {b₀ : ℂ → ℂ} (hb₀ : Measurable b₀) (m k : ℕ) :
    MeasurableSet (reachDom B T T_dom b₀ m k) :=
  MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
    (hB j).measurableSet.prod (measurableSet_compTrans hB hT_o hT hb₀ m k j)

theorem isOpen_reachDom_slice {B : ℕ → Set ℂ} (hB : ∀ j, IsOpen (B j))
    (T : ℕ → Set ℂ) (T_dom : Set ℂ) (b₀ : ℂ → ℂ) (m k : ℕ) (α : ℂ) :
    IsOpen {ζ : ℂ | (ζ, α) ∈ reachDom B T T_dom b₀ m k} := by
  rw [show {ζ : ℂ | (ζ, α) ∈ reachDom B T T_dom b₀ m k} =
      ⋃ (j : ℕ) (_ : j < m) (_ : α ∈ compTrans B T T_dom b₀ m k j), B j by
    ext ζ; simp only [Set.mem_ofPred_eq, mem_reachDom_iff, mem_iUnion, exists_prop]
    exact ⟨fun ⟨j, hj, hζ, hα⟩ ↦ ⟨j, hj, hα, hζ⟩, fun ⟨j, hj, hα, hζ⟩ ↦ ⟨j, hj, hζ, hα⟩⟩]
  exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ hB j

theorem reachDom_subset_V {B T : ℕ → Set ℂ} {T_dom : Set ℂ} {b₀ : ℂ → ℂ} (m k : ℕ) :
    reachDom B T T_dom b₀ m k ⊆ boxExhaustion B T m := by
  rintro ⟨ζ, α⟩ hq
  simp only [mem_reachDom_iff] at hq
  obtain ⟨j, hj, hζ, hα⟩ := hq
  exact mem_iUnion₂.mpr ⟨j, hj, hζ, (compTrans_subset m k j hα).2.2⟩

theorem reachDom_mono {B T : ℕ → Set ℂ} {T_dom : Set ℂ} {b₀ : ℂ → ℂ}
    {m₁ m₂ k₁ k₂ : ℕ} (hm : m₁ ≤ m₂) (hk : k₁ ≤ k₂) :
    reachDom B T T_dom b₀ m₁ k₁ ⊆ reachDom B T T_dom b₀ m₂ k₂ := by
  rintro ⟨ζ, α⟩ hq
  simp only [mem_reachDom_iff] at hq
  obtain ⟨j, hj, hζ, hα⟩ := hq
  exact mem_reachDom_iff.mpr ⟨j, lt_of_lt_of_le hj hm, hζ,
    compTrans_mono_left hm (compTrans_mono_right hk hα)⟩

theorem iUnion_reachDom_diag_eq {W : Set (ℂ × ℂ)} {B T : ℕ → Set ℂ} {T_dom : Set ℂ}
    (hB : ∀ j, IsOpen (B j)) (hBT_sub : ∀ j, B j ×ˢ T j ⊆ W)
    (hBT_cov : (⋃ j, B j ×ˢ T j) = W)
    (hW_conn : ∀ α ∈ T_dom, IsPreconnected {ζ : ℂ | (ζ, α) ∈ W})
    {b₀ : ℂ → ℂ} (hb₀ : ∀ α ∈ T_dom, (b₀ α, α) ∈ W) :
    (⋃ m : ℕ, reachDom B T T_dom b₀ m m) = {q ∈ W | q.2 ∈ T_dom} := by
  ext ⟨ζ, α⟩; constructor
  · rintro ⟨_, ⟨m, rfl⟩, hm⟩
    have hV := reachDom_subset_V m m hm
    simp only [mem_boxExhaustion_iff] at hV
    obtain ⟨j, _, hj⟩ := hV
    refine ⟨hBT_sub j hj, ?_⟩
    simp only [mem_reachDom_iff] at hm
    obtain ⟨j', _, -, hα⟩ := hm
    exact (compTrans_subset m m j' hα).1.1
  · rintro ⟨hW_mem, hαT⟩
    let R_α : Set ℂ := {z : ℂ | ∃ m k : ℕ, (z, α) ∈ reachDom B T T_dom b₀ m k}
    have hR_open : IsOpen R_α := by
      rw [isOpen_iff_forall_mem_open]; intro z ⟨m, k, hz⟩
      simp only [mem_reachDom_iff] at hz
      obtain ⟨j, hj, hzj, hαj⟩ := hz
      refine ⟨B j, fun w hw ↦ ⟨m, k, mem_reachDom_iff.mpr ⟨j, hj, hw, hαj⟩⟩, hB j, hzj⟩
    let C_α : Set ℂ := {z ∈ {w | (w, α) ∈ W} | z ∉ R_α}
    have hC_open : IsOpen C_α := by
      rw [isOpen_iff_forall_mem_open]; intro z ⟨hzW, hzR⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hBT_cov.symm ▸ hzW)
      refine ⟨B j, fun w hw ↦ ⟨hBT_sub j ⟨hw, hj.2⟩, fun ⟨m, k, hw_r⟩ ↦ ?_⟩, hB j, hj.1⟩
      have h_sub_open : IsOpen (B j ∩ {y | (y, α) ∈ reachDom B T T_dom b₀ m k}) :=
        (hB j).inter (isOpen_reachDom_slice hB T T_dom b₀ m k α)
      obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp h_sub_open w ⟨hw, hw_r⟩
      obtain ⟨p, hp⟩ := exists_ratPt_dist_lt w hr
      have hp_mem := hr_sub hp
      simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_reachDom_iff] at hp_mem
      obtain ⟨hp_Bj, ⟨i, hi, hp_Bi, hα_i⟩⟩ := hp_mem
      let m' := max m (j + 1)
      have hj_m' : j < m' := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
      have hi_m' : i < m' := lt_of_lt_of_le hi (le_max_left _ _)
      have hα_comp : α ∈ compTrans B T T_dom b₀ m' (k + 1) j :=
        Or.inr ⟨hj.2, hj_m', i, hi_m', p, ⟨hp_Bj, hp_Bi⟩,
          compTrans_mono_left (le_max_left _ _) hα_i⟩
      exact hzR ⟨m', k + 1, mem_reachDom_iff.mpr ⟨j, hj_m', hj.1, hα_comp⟩⟩
    have hb₀_R : b₀ α ∈ R_α := by
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hBT_cov.symm ▸ hb₀ α hαT)
      exact ⟨j + 1, 0, mem_reachDom_iff.mpr ⟨j, Nat.lt_succ_self j, hj.1, hαT,
        Nat.lt_succ_self j, hj.1, hj.2⟩⟩
    have h_sub : {z : ℂ | (z, α) ∈ W} ⊆ R_α :=
      (hW_conn α hαT).subset_left_of_subset_union hR_open hC_open
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1)
        (fun z hz ↦ by by_cases h : z ∈ R_α; exacts [Or.inl h, Or.inr ⟨hz, h⟩])
        ⟨b₀ α, hb₀ α hαT, hb₀_R⟩
    obtain ⟨m, k, hmk⟩ := h_sub hW_mem
    exact mem_iUnion.mpr ⟨max m k, reachDom_mono (le_max_left m k) (le_max_right m k) hmk⟩

theorem slice_harmonic_pos_or_zero_along_compTrans {B T : ℕ → Set ℂ} {T_dom : Set ℂ}
    {b₀ : ℂ → ℂ} (hB : ∀ j, IsOpen (B j)) (hB_conn : ∀ j, (B j).Nonempty → IsConnected (B j))
    {m : ℕ} {h : ℂ → ℂ → ℝ} {α : ℂ}
    (hh_dich : ∀ U : Set ℂ, IsOpen U → IsPreconnected U →
      U ⊆ {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m} → EqOn (h α) 0 U ∨ ∀ ζ ∈ U, 0 < h α ζ) :
    ∀ k j : ℕ, j < m → α ∈ compTrans B T T_dom b₀ m k j →
      (h α (b₀ α) = 0 → EqOn (h α) 0 (B j)) ∧ (0 < h α (b₀ α) → ∀ ζ ∈ B j, 0 < h α ζ) := by
  intro k; induction k with
  | zero =>
    intro j hj ⟨_, _, hb₀_B, hα_T⟩
    have h_sub : B j ⊆ {ζ | (ζ, α) ∈ boxExhaustion B T m} := fun ζ hζ ↦
      mem_iUnion₂.mpr ⟨j, hj, hζ, hα_T⟩
    rcases hh_dich (B j) (hB j) (hB_conn j ⟨b₀ α, hb₀_B⟩).isPreconnected h_sub with h0 | hpos
    · exact ⟨fun _ ↦ h0, fun hbp ↦ False.elim (hbp.ne' (h0 hb₀_B))⟩
    · exact ⟨fun hb0 ↦ False.elim ((hpos _ hb₀_B).ne' hb0), fun _ ↦ hpos⟩
  | succ k ih =>
    intro j hj hα
    rcases hα with h | ⟨hαt, _, i, hi, p, hrat, hp⟩
    · exact ih j hj h
    · obtain ⟨ih0, ihp⟩ := ih i hi hp
      have h_sub : B j ⊆ {ζ | (ζ, α) ∈ boxExhaustion B T m} := fun ζ hζ ↦
        mem_iUnion₂.mpr ⟨j, hj, hζ, hαt⟩
      rcases hh_dich (B j) (hB j) (hB_conn j ⟨ratPt p, hrat.1⟩).isPreconnected h_sub
          with h0 | hpos
      · exact ⟨fun _ ↦ h0, fun hbp ↦ False.elim ((ihp hbp (ratPt p) hrat.2).ne' (h0 hrat.1))⟩
      · exact ⟨fun hb0 ↦ False.elim ((hpos _ hrat.1).ne' (ih0 hb0 hrat.2)), fun _ ↦ hpos⟩

theorem ratio_const_along_compTrans {B T : ℕ → Set ℂ} {T_dom : Set ℂ} {b₀ : ℂ → ℂ} {c : ℕ → ℂ}
    {m₁ : ℕ} (hB_c : ∀ j, (B j).Nonempty → c j ∈ B j) {h₁ h₂ : ℂ → ℝ} {α : ℂ} {b_pt : ℂ}
    (hb_eq : b_pt = b₀ α) (h₁_b₀ : 0 < h₁ b_pt) (h₂_b₀ : 0 < h₂ b_pt)
    (h_box_eq : ∀ j : ℕ, j < m₁ → α ∈ T j → (B j).Nonempty →
      0 < h₁ (c j) → 0 < h₂ (c j) →
      EqOn (fun ζ ↦ (h₁ (c j))⁻¹ * h₁ ζ) (fun ζ ↦ (h₂ (c j))⁻¹ * h₂ ζ) (B j))
    (h_pos₁ : ∀ k j : ℕ, j < m₁ → α ∈ compTrans B T T_dom b₀ m₁ k j → ∀ ζ ∈ B j, 0 < h₁ ζ)
    (h_pos₂ : ∀ k j : ℕ, j < m₁ → α ∈ compTrans B T T_dom b₀ m₁ k j → ∀ ζ ∈ B j, 0 < h₂ ζ) :
    ∀ k j : ℕ, j < m₁ → α ∈ compTrans B T T_dom b₀ m₁ k j →
      EqOn (fun ζ ↦ (h₁ b_pt)⁻¹ * h₁ ζ) (fun ζ ↦ (h₂ b_pt)⁻¹ * h₂ ζ) (B j) := by
  subst hb_eq
  have cross_ratio : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ, c₁ ≠ 0 → c₂ ≠ 0 →
      c₁⁻¹ * a₁ = c₂⁻¹ * a₂ → c₁⁻¹ * b₁ = c₂⁻¹ * b₂ → a₁ * b₂ = a₂ * b₁ := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ hc1 hc2 hA hB
    have hmul := congrArg (fun x : ℝ ↦ x * (c₁ * c₂)) (show c₁⁻¹ * a₁ * (c₂⁻¹ * b₂) =
      c₂⁻¹ * a₂ * (c₁⁻¹ * b₁) by rw [hA, hB])
    have hL : c₁⁻¹ * a₁ * (c₂⁻¹ * b₂) * (c₁ * c₂) = a₁ * b₂ := by field_simp [hc1, hc2]
    have hR : c₂⁻¹ * a₂ * (c₁⁻¹ * b₁) * (c₁ * c₂) = a₂ * b₁ := by field_simp [hc1, hc2]
    rwa [hL, hR] at hmul
  intro k; induction k with
  | zero =>
    intro j hj hα ζ hζ
    have hne : (B j).Nonempty := ⟨b₀ α, hα.2.2.1⟩
    have hc_mem : c j ∈ B j := hB_c j hne
    have h1c := h_pos₁ 0 j hj hα _ hc_mem
    have h2c := h_pos₂ 0 j hj hα _ hc_mem
    have heq := h_box_eq j hj hα.2.2.2 hne h1c h2c
    have hratio := cross_ratio (h₁ ζ) (h₂ ζ) (h₁ (b₀ α)) (h₂ (b₀ α)) (h₁ (c j)) (h₂ (c j))
      h1c.ne' h2c.ne' (heq hζ) (heq hα.2.2.1)
    field_simp [h₁_b₀.ne', h₂_b₀.ne']; linarith
  | succ k ih =>
    intro j hj hα ζ hζ
    rcases hα with h | ⟨hαt, hj', i, hi, p, hrat, hp⟩
    · exact ih j hj h hζ
    · have hne : (B j).Nonempty := ⟨ratPt p, hrat.1⟩
      have hc_mem : c j ∈ B j := hB_c j hne
      have hcomp_j : α ∈ compTrans B T T_dom b₀ m₁ (k + 1) j :=
        Or.inr ⟨hαt, hj', i, hi, p, hrat, hp⟩
      have h1c := h_pos₁ (k + 1) j hj hcomp_j _ hc_mem
      have h2c := h_pos₂ (k + 1) j hj hcomp_j _ hc_mem
      have heq := h_box_eq j hj hαt hne h1c h2c
      have hp_eq := ih i hi hp hrat.2
      have h1p : 0 < h₁ (ratPt p) := h_pos₁ k i hi hp _ hrat.2
      have h2p : 0 < h₂ (ratPt p) := h_pos₂ k i hi hp _ hrat.2
      have hratio_jp := cross_ratio (h₁ ζ) (h₂ ζ) (h₁ (ratPt p)) (h₂ (ratPt p))
        (h₁ (c j)) (h₂ (c j)) h1c.ne' h2c.ne' (heq hζ) (heq hrat.1)
      have hratio_pb : h₁ (ratPt p) * h₂ (b₀ α) = h₂ (ratPt p) * h₁ (b₀ α) := by
        field_simp [h₁_b₀.ne', h₂_b₀.ne'] at hp_eq; linarith
      have hratio : h₁ ζ * h₂ (b₀ α) = h₂ ζ * h₁ (b₀ α) := mul_right_cancel₀ h2p.ne' (calc
        h₁ ζ * h₂ (b₀ α) * h₂ (ratPt p)
            = (h₁ ζ * h₂ (ratPt p)) * h₂ (b₀ α) := by ring
        _ = (h₂ ζ * h₁ (ratPt p)) * h₂ (b₀ α) := by rw [hratio_jp]
        _ = h₂ ζ * (h₁ (ratPt p) * h₂ (b₀ α)) := by ring
        _ = h₂ ζ * (h₂ (ratPt p) * h₁ (b₀ α)) := by rw [hratio_pb]
        _ = h₂ ζ * h₁ (b₀ α) * h₂ (ratPt p) := by ring)
      field_simp [h₁_b₀.ne', h₂_b₀.ne']; linarith

theorem setLIntegral_ball_harmonic_ofReal_local {B : Set ℂ} {z : ℂ} {r : ℝ}
    (hzr : closedBall z r ⊆ B) {u : ℂ → ℝ} (hu_harm : HarmonicOnNhd u B)
    (hu_nn : ∀ ζ ∈ B, 0 ≤ u ζ) :
    ∫⁻ ζ in ball z r, ENNReal.ofReal (u ζ) ∂volume = volume (ball z r) * ENNReal.ofReal (u z) := by
  have h_int : IntegrableOn u (ball z r) volume :=
    (hu_harm.continuousOn.mono hzr).integrableOn_compact
      (isCompact_closedBall z r) |>.mono_set ball_subset_closedBall
  rw [← ofReal_integral_eq_lintegral_ofReal h_int ((ae_restrict_iff' measurableSet_ball).mpr
      (Filter.Eventually.of_forall fun ζ hζ ↦ hu_nn ζ (hzr (ball_subset_closedBall hζ)))),
    (hu_harm.mono hzr).setIntegral_ball_eq, smul_eq_mul, ENNReal.ofReal_mul measureReal_nonneg,
    measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-! ### Normalized Stage Measures and Compatibility -/

/-- Transversal domain slice where `(b₀ α, α)` falls into stage `m` of `boxExhaustion B T`. -/
def normSliceSet (B T : ℕ → Set ℂ) (T_dom : Set ℂ) (b₀ : ℂ → ℂ) (m : ℕ) : Set ℂ :=
  {α ∈ T_dom | (b₀ α, α) ∈ boxExhaustion B T m}

@[simp, grind =] theorem mem_normSliceSet_iff {B T : ℕ → Set ℂ} {T_dom : Set ℂ} {b₀ : ℂ → ℂ}
    {m : ℕ} {α : ℂ} :
    α ∈ normSliceSet B T T_dom b₀ m ↔ α ∈ T_dom ∧ (b₀ α, α) ∈ boxExhaustion B T m := by
  rfl

theorem measurableSet_normSliceSet {B T : ℕ → Set ℂ} (hB : ∀ j, IsOpen (B j))
    (hT_o : ∀ j, IsOpen (T j)) {T_dom : Set ℂ} (hT : MeasurableSet T_dom) {b₀ : ℂ → ℂ}
    (hb₀ : Measurable b₀) (m : ℕ) : MeasurableSet (normSliceSet B T T_dom b₀ m) :=
  hT.inter ((isOpen_boxExhaustion hB hT_o m).measurableSet.preimage (hb₀.prodMk measurable_id))

theorem normSliceSet_mono (B T : ℕ → Set ℂ) (T_dom : Set ℂ) (b₀ : ℂ → ℂ) :
    Monotone (normSliceSet B T T_dom b₀) := fun _ _ hm _ hα ↦
  ⟨hα.1, boxExhaustion_mono B T hm hα.2⟩

theorem iUnion_normSliceSet_eq {W : Set (ℂ × ℂ)} {B T : ℕ → Set ℂ} {T_dom : Set ℂ}
    (hBT_cov : (⋃ j, B j ×ˢ T j) = W) {b₀ : ℂ → ℂ} (hb₀ : ∀ α ∈ T_dom, (b₀ α, α) ∈ W) :
    (⋃ m : ℕ, normSliceSet B T T_dom b₀ m) = T_dom := by
  ext α; constructor
  · rintro ⟨_, ⟨m, rfl⟩, hm⟩; exact hm.1
  · intro hα
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hBT_cov.symm ▸ hb₀ α hα)
    exact mem_iUnion.mpr ⟨j + 1, hα, mem_iUnion₂.mpr ⟨j, Nat.lt_succ_self j, hj⟩⟩

/-- Normalized stage transversal measure on `normSliceSet B T T_dom b₀ m`. -/
def normTransMeasure (μ₀ : ℕ → Measure ℂ) (h₀ : ℕ → ℂ → ℂ → ℝ)
    (B T : ℕ → Set ℂ) (T_dom : Set ℂ) (b₀ : ℂ → ℂ) (m : ℕ) : Measure ℂ :=
  ((μ₀ m).restrict (normSliceSet B T T_dom b₀ m)).withDensity
    (fun α ↦ ENNReal.ofReal (h₀ m α (b₀ α)))

theorem normTransMeasure_def (μ₀ : ℕ → Measure ℂ) (h₀ : ℕ → ℂ → ℂ → ℝ)
    (B T : ℕ → Set ℂ) (T_dom : Set ℂ) (b₀ : ℂ → ℂ) (m : ℕ) :
    normTransMeasure μ₀ h₀ B T T_dom b₀ m =
      ((μ₀ m).restrict (normSliceSet B T T_dom b₀ m)).withDensity
        (fun α ↦ ENNReal.ofReal (h₀ m α (b₀ α))) := by rfl

theorem normTransMeasure_compl (μ₀ : ℕ → Measure ℂ) (h₀ : ℕ → ℂ → ℂ → ℝ)
    {B T : ℕ → Set ℂ} (hB : ∀ j, IsOpen (B j)) (hT_o : ∀ j, IsOpen (T j))
    {T_dom : Set ℂ} (hT : MeasurableSet T_dom) {b₀ : ℂ → ℂ} (hb₀ : Measurable b₀) (m : ℕ) :
    normTransMeasure μ₀ h₀ B T T_dom b₀ m (normSliceSet B T T_dom b₀ m)ᶜ = 0 := by
  have hm := measurableSet_normSliceSet hB hT_o hT hb₀ m
  rw [normTransMeasure_def, withDensity_apply _ hm.compl, Measure.restrict_restrict hm.compl,
    compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

/-- Globally glued transversal measure obtained by summing `normTransMeasure` on the disjointed
partition of `normSliceSet`. -/
def gluedTransMeasure (μ₀ : ℕ → Measure ℂ) (h₀ : ℕ → ℂ → ℂ → ℝ)
    (B T : ℕ → Set ℂ) (T_dom : Set ℂ) (b₀ : ℂ → ℂ) : Measure ℂ :=
  Measure.sum fun m ↦ (normTransMeasure μ₀ h₀ B T T_dom b₀ m).restrict
    (disjointed (normSliceSet B T T_dom b₀) m)

theorem gluedTransMeasure_def (μ₀ : ℕ → Measure ℂ) (h₀ : ℕ → ℂ → ℂ → ℝ)
    (B T : ℕ → Set ℂ) (T_dom : Set ℂ) (b₀ : ℂ → ℂ) :
    gluedTransMeasure μ₀ h₀ B T T_dom b₀ =
      Measure.sum fun m ↦ (normTransMeasure μ₀ h₀ B T T_dom b₀ m).restrict
        (disjointed (normSliceSet B T T_dom b₀) m) := by rfl

/-- Stagewise finite-measure disintegration on each `boxExhaustion B T m`. -/
theorem exists_finite_exhaustion_disintegration {W : Set (ℂ × ℂ)} {B T : ℕ → Set ℂ}
    {K : ℕ → Set (ℂ × ℂ)} (hB : ∀ j, IsOpen (B j)) (hT_o : ∀ j, IsOpen (T j))
    (hK : ∀ j, IsCompact (K j) ∧ K j ⊆ W ∧ B j ×ˢ T j ⊆ K j)
    (ν : Measure (ℂ × ℂ)) (hν_comp : ∀ K' : Set (ℂ × ℂ), IsCompact K' → K' ⊆ W → ν K' < ⊤)
    (h_harm : ∀ ψ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → ContDiff ℝ (⊤ : ℕ∞) χ →
      HasCompactSupport ψ → HasCompactSupport χ → tsupport ψ ×ˢ tsupport χ ⊆ W →
      ∫ p, χ p.2 * Δ ψ p.1 ∂ν = 0) :
    (∀ m, ν (boxExhaustion B T m) < ⊤) ∧
    ∃ (μ₀ : ℕ → Measure ℂ) (h₀ : ℕ → ℂ → ℂ → ℝ),
      (∀ m, IsFiniteMeasure (μ₀ m)) ∧
      (∀ m, Measurable (fun p : ℂ × ℂ ↦ h₀ m p.2 p.1)) ∧
      (∀ (m : ℕ) (α ζ : ℂ), 0 ≤ h₀ m α ζ) ∧
      (∀ (m : ℕ) (α ζ : ℂ), (ζ, α) ∉ boxExhaustion B T m → h₀ m α ζ = 0) ∧
      (∀ (m : ℕ) (α : ℂ), HarmonicOnNhd (h₀ m α) {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m}) ∧
      (∀ (m : ℕ) (α : ℂ), ∀ U : Set ℂ, IsOpen U → IsPreconnected U →
        U ⊆ {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m} →
        EqOn (h₀ m α) 0 U ∨ ∀ ζ ∈ U, 0 < h₀ m α ζ) ∧
      (∀ m, ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
        ∫⁻ p, f p ∂(ν.restrict (boxExhaustion B T m)) =
          ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m},
            f (ζ, α) * ENNReal.ofReal (h₀ m α ζ) ∂volume) ∂(μ₀ m)) := by
  have hV_sub : ∀ m, boxExhaustion B T m ⊆ W := fun m ↦
    iUnion₂_subset fun j _ ↦ (hK j).2.2.trans (hK j).2.1
  have hV_lt : ∀ m, ν (boxExhaustion B T m) < ⊤ := fun m ↦ by
    let C : Set (ℂ × ℂ) := ⋃ j ∈ Finset.range m, K j
    have hC_comp : IsCompact C := (Finset.range m).isCompact_biUnion fun j _ ↦ (hK j).1
    have hC_sub : C ⊆ W := iUnion₂_subset fun j _ ↦ (hK j).2.1
    have hVC : boxExhaustion B T m ⊆ C := iUnion₂_subset fun j hj ↦
      (hK j).2.2.trans (subset_biUnion_of_mem (u := K) (Finset.mem_range.mpr hj))
    exact (measure_mono hVC).trans_lt (hν_comp C hC_comp hC_sub)
  have hV_ex : ∀ m : ℕ, ∃ (μ₀ : Measure ℂ) (h₀ : ℂ → ℂ → ℝ), IsFiniteMeasure μ₀ ∧
      Measurable (fun p : ℂ × ℂ ↦ h₀ p.2 p.1) ∧ (∀ α ζ : ℂ, 0 ≤ h₀ α ζ) ∧
      (∀ α ζ : ℂ, (ζ, α) ∉ boxExhaustion B T m → h₀ α ζ = 0) ∧
      (∀ α : ℂ, HarmonicOnNhd (h₀ α) {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m}) ∧
      (∀ α : ℂ, ∀ U : Set ℂ, IsOpen U → IsPreconnected U →
        U ⊆ {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m} → EqOn (h₀ α) 0 U ∨ ∀ ζ ∈ U, 0 < h₀ α ζ) ∧
      (∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂(ν.restrict (boxExhaustion B T m)) =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m},
          f (ζ, α) * ENNReal.ofReal (h₀ α ζ) ∂volume) ∂μ₀) := fun m ↦ by
    have _ : IsFiniteMeasure (ν.restrict (boxExhaustion B T m)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hV_lt m⟩
    have hcompl : (ν.restrict (boxExhaustion B T m)) (boxExhaustion B T m)ᶜ = 0 := by
      rw [Measure.restrict_apply (isOpen_boxExhaustion hB hT_o m).measurableSet.compl,
        compl_inter_self, measure_empty]
    have hharm_m : ∀ ψ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → ContDiff ℝ (⊤ : ℕ∞) χ →
        HasCompactSupport ψ → HasCompactSupport χ →
        tsupport ψ ×ˢ tsupport χ ⊆ boxExhaustion B T m →
        ∫ p, χ p.2 * Δ ψ p.1 ∂(ν.restrict (boxExhaustion B T m)) = 0 :=
      fun ψ χ hψ hχ hψcs hχcs hsub ↦ by
        have h_out : ∀ p ∉ boxExhaustion B T m, χ p.2 * Δ ψ p.1 = 0 := fun p hp ↦ by
          by_cases hp1 : p.1 ∈ tsupport ψ
          · have hp2 : p.2 ∉ tsupport χ := fun h2 ↦ hp (hsub ⟨hp1, h2⟩)
            rw [image_eq_zero_of_notMem_tsupport hp2, zero_mul]
          · have hp1' : p.1 ∉ tsupport (Δ ψ) := fun h1 ↦
              hp1 (TauCeti.tsupport_laplacian_subset ψ h1)
            rw [image_eq_zero_of_notMem_tsupport hp1', mul_zero]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ h_out p hp)]
        exact h_harm ψ χ hψ hχ hψcs hχcs (hsub.trans (hV_sub m))
    obtain ⟨μ₀, h₀, hfin₀, -, hm₀, hnn₀, hout₀, hharm₀, hdich₀, hlint₀, -⟩ :=
      exists_fiberwise_harmonic_disintegration_on_open
        (isOpen_boxExhaustion hB hT_o m) (ν.restrict (boxExhaustion B T m)) hcompl hharm_m
    exact ⟨μ₀, h₀, hfin₀, hm₀, hnn₀, hout₀, hharm₀, hdich₀, hlint₀⟩
  choose μ₀ h₀ hμ₀_fin hh₀_meas hh₀_nn hh₀_out hh₀_harm hh₀_dich hh₀_lint using hV_ex
  exact ⟨hV_lt, μ₀, h₀, hμ₀_fin, hh₀_meas, hh₀_nn, hh₀_out, hh₀_harm, hh₀_dich, hh₀_lint⟩

/-- Local flow-box uniqueness comparison between two exhaustion stages `m₁ ≤ m₂` on box `j`. -/
theorem box_uniqueness_between_stages {B T : ℕ → Set ℂ} {T_dom : Set ℂ} {c : ℕ → ℂ}
    (hB : ∀ j, IsOpen (B j)) (hT_o : ∀ j, IsOpen (T j)) (hT : MeasurableSet T_dom)
    (hB_conn : ∀ j, (B j).Nonempty → IsConnected (B j) ∧ c j ∈ B j)
    (hT_ne : ∀ j, (T j).Nonempty → (B j).Nonempty)
    {ν : Measure (ℂ × ℂ)} {μ₀ : ℕ → Measure ℂ} {h₀ : ℕ → ℂ → ℂ → ℝ}
    (hμ₀_fin : ∀ m, IsFiniteMeasure (μ₀ m))
    (hh₀_meas : ∀ m, Measurable (fun p : ℂ × ℂ ↦ h₀ m p.2 p.1))
    (hh₀_nn : ∀ (m : ℕ) (α ζ : ℂ), 0 ≤ h₀ m α ζ)
    (hh₀_harm : ∀ (m : ℕ) (α : ℂ), HarmonicOnNhd (h₀ m α) {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m})
    (hh₀_dich : ∀ (m : ℕ) (α : ℂ), ∀ U : Set ℂ, IsOpen U → IsPreconnected U →
      U ⊆ {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m} → EqOn (h₀ m α) 0 U ∨ ∀ ζ ∈ U, 0 < h₀ m α ζ)
    (hh₀_lint : ∀ m, ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂(ν.restrict (boxExhaustion B T m)) =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m},
          f (ζ, α) * ENNReal.ofReal (h₀ m α ζ) ∂volume) ∂(μ₀ m))
    {m₁ m₂ j : ℕ} (hm : m₁ ≤ m₂) (hj : j < m₁) :
    let Sj := T_dom ∩ T j
    let μ₁_j := ((μ₀ m₁).restrict Sj).withDensity (fun α ↦ ENNReal.ofReal (h₀ m₁ α (c j)))
    let μ₂_j := ((μ₀ m₂).restrict Sj).withDensity (fun α ↦ ENNReal.ofReal (h₀ m₂ α (c j)))
    let hb : ℕ → ℂ → ℂ → ℝ := fun m α ζ ↦
      if 0 < h₀ m α (c j) then (h₀ m α (c j))⁻¹ * h₀ m α ζ else 1
    μ₁_j = μ₂_j ∧ ∀ᵐ α ∂μ₁_j, EqOn (hb m₁ α) (hb m₂ α) (B j) := by
  intro Sj μ₁_j μ₂_j hb
  by_cases hTne : (T j).Nonempty
  · obtain ⟨hBc, hc_mem⟩ := hB_conn j (hT_ne j hTne)
    have hSj_m : MeasurableSet Sj := hT.inter (hT_o j).measurableSet
    have hBS_m : MeasurableSet (B j ×ˢ Sj) := (hB j).measurableSet.prod hSj_m
    have hBW₁ : B j ×ˢ Sj ⊆ boxExhaustion B T m₁ :=
      (prod_mono Subset.rfl inter_subset_right).trans fun _ hp ↦ mem_iUnion₂.mpr ⟨j, hj, hp⟩
    have hBW₂ : B j ×ˢ Sj ⊆ boxExhaustion B T m₂ :=
      (prod_mono Subset.rfl inter_subset_right).trans
        fun _ hp ↦ mem_iUnion₂.mpr ⟨j, lt_of_lt_of_le hj hm, hp⟩
    have hdich : ∀ m, j < m → ∀ α ∈ Sj, h₀ m α (c j) = 0 → EqOn (h₀ m α) 0 (B j) :=
      fun m hjm α hα h0 ↦ by
        rcases hh₀_dich m α (B j) (hB j) hBc.isPreconnected
            (fun ζ hζ ↦ mem_iUnion₂.mpr ⟨j, hjm, hζ, hα.2⟩) with h0' | hpos
        · exact h0'
        · exact False.elim ((hpos _ hc_mem).ne' h0)
    have _ : IsFiniteMeasure (μ₀ m₁) := hμ₀_fin m₁
    exact flowBox_uniqueness_on_prod_subset (hB j) hSj_m
      (isOpen_boxExhaustion hB hT_o m₁).measurableSet
      (isOpen_boxExhaustion hB hT_o m₂).measurableSet hc_mem hBW₁ hBW₂
      (hh₀_meas m₁) (hh₀_meas m₂)
      (fun α hα ↦ (hh₀_harm m₁ α).mono fun ζ hζ ↦ hBW₁ ⟨hζ, hα⟩)
      (fun α hα ↦ (hh₀_harm m₂ α).mono fun ζ hζ ↦ hBW₂ ⟨hζ, hα⟩)
      (fun α _ ζ _ ↦ hh₀_nn m₁ α ζ) (fun α _ ζ _ ↦ hh₀_nn m₂ α ζ)
      (hdich m₁ hj) (hdich m₂ (lt_of_lt_of_le hj hm))
      (fun f hf ↦ by
        rw [← (by rw [Measure.restrict_restrict hBS_m, inter_eq_left.mpr hBW₁] :
          (ν.restrict (boxExhaustion B T m₁)).restrict (B j ×ˢ Sj) = ν.restrict (B j ×ˢ Sj)),
          ← lintegral_indicator hBS_m]
        exact hh₀_lint m₁ _ (hf.indicator hBS_m))
      (fun f hf ↦ by
        rw [← (by rw [Measure.restrict_restrict hBS_m, inter_eq_left.mpr hBW₂] :
          (ν.restrict (boxExhaustion B T m₂)).restrict (B j ×ˢ Sj) = ν.restrict (B j ×ˢ Sj)),
          ← lintegral_indicator hBS_m]
        exact hh₀_lint m₂ _ (hf.indicator hBS_m))
  · have hemp : Sj = ∅ := by
      ext α; exact ⟨fun hα ↦ False.elim (hTne ⟨α, hα.2⟩), False.elim⟩
    simp [μ₁_j, μ₂_j, hemp]

/-- Restriction compatibility between normalized transversal measures at stages `m₁ ≤ m₂`. -/
theorem normTransMeasure_compat {B T : ℕ → Set ℂ} {T_dom : Set ℂ} {c : ℕ → ℂ} {b₀ : ℂ → ℂ}
    (hB : ∀ j, IsOpen (B j)) (hT_o : ∀ j, IsOpen (T j)) (hT : MeasurableSet T_dom)
    (hb₀ : Measurable b₀) (hB_conn : ∀ j, (B j).Nonempty → IsConnected (B j) ∧ c j ∈ B j)
    (hT_ne : ∀ j, (T j).Nonempty → (B j).Nonempty)
    {ν : Measure (ℂ × ℂ)} {μ₀ : ℕ → Measure ℂ} {h₀ : ℕ → ℂ → ℂ → ℝ}
    (hμ₀_fin : ∀ m, IsFiniteMeasure (μ₀ m))
    (hh₀_meas : ∀ m, Measurable (fun p : ℂ × ℂ ↦ h₀ m p.2 p.1))
    (hh₀_nn : ∀ (m : ℕ) (α ζ : ℂ), 0 ≤ h₀ m α ζ)
    (hh₀_harm : ∀ (m : ℕ) (α : ℂ), HarmonicOnNhd (h₀ m α) {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m})
    (hh₀_dich : ∀ (m : ℕ) (α : ℂ), ∀ U : Set ℂ, IsOpen U → IsPreconnected U →
      U ⊆ {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m} → EqOn (h₀ m α) 0 U ∨ ∀ ζ ∈ U, 0 < h₀ m α ζ)
    (hh₀_lint : ∀ m, ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂(ν.restrict (boxExhaustion B T m)) =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ boxExhaustion B T m},
          f (ζ, α) * ENNReal.ofReal (h₀ m α ζ) ∂volume) ∂(μ₀ m)) :
    ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ →
      (normTransMeasure μ₀ h₀ B T T_dom b₀ m₂).restrict (normSliceSet B T T_dom b₀ m₁) =
        normTransMeasure μ₀ h₀ B T T_dom b₀ m₁ := by
  intro m₁ m₂ hm
  let S := normSliceSet B T T_dom b₀
  let μ_norm := normTransMeasure μ₀ h₀ B T T_dom b₀
  let A : ℕ → Set ℂ := fun j ↦ {α ∈ T_dom | b₀ α ∈ B j ∧ α ∈ T j}
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦
    hT.inter (((hB j).measurableSet.preimage hb₀).inter (hT_o j).measurableSet)
  have hS_meas : ∀ m, MeasurableSet (S m) := measurableSet_normSliceSet hB hT_o hT hb₀
  have hA_eq : ∀ j : ℕ, j < m₁ → (μ_norm m₁).restrict (A j) = (μ_norm m₂).restrict (A j) := by
    intro j hj
    by_cases hTne : (T j).Nonempty
    · obtain ⟨hBc, hc_mem⟩ := hB_conn j (hT_ne j hTne)
      have hA_Sj : A j ⊆ T_dom ∩ T j := fun _ hα ↦ ⟨hα.1, hα.2.2⟩
      have hA_Sm₁ : A j ⊆ S m₁ := fun _ hα ↦ ⟨hα.1, mem_iUnion₂.mpr ⟨j, hj, hα.2⟩⟩
      have hA_Sm₂ : A j ⊆ S m₂ := fun α hα ↦ normSliceSet_mono B T T_dom b₀ hm (hA_Sm₁ hα)
      let hb : ℕ → ℂ → ℂ → ℝ := fun m α ζ ↦
        if 0 < h₀ m α (c j) then (h₀ m α (c j))⁻¹ * h₀ m α ζ else 1
      have hm_hb : ∀ m, Measurable (fun α ↦ ENNReal.ofReal (hb m α (b₀ α))) := fun m ↦
        (Measurable.ite (measurableSet_lt measurable_const
            ((hh₀_meas m).comp (measurable_const.prodMk measurable_id)))
          (((hh₀_meas m).comp (measurable_const.prodMk measurable_id)).inv.mul
            ((hh₀_meas m).comp (hb₀.prodMk measurable_id)))
          measurable_const).ennreal_ofReal
      have h_res_wd : ∀ m (hAm : A j ⊆ S m), j < m →
          (((((μ₀ m).restrict (T_dom ∩ T j)).withDensity
            (fun α ↦ ENNReal.ofReal (h₀ m α (c j)))).restrict (A j)).withDensity
            (fun α ↦ ENNReal.ofReal (hb m α (b₀ α)))) = (μ_norm m).restrict (A j) := by
        intro m hAm hjm
        have h_m1 : Measurable (fun α ↦ ENNReal.ofReal (h₀ m α (c j))) :=
          ((hh₀_meas m).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
        rw [restrict_withDensity (hA_meas j), Measure.restrict_restrict (hA_meas j),
          inter_eq_left.mpr hA_Sj, ← withDensity_mul _ h_m1 (hm_hb m)]
        dsimp only [μ_norm]
        rw [normTransMeasure_def, restrict_withDensity (hA_meas j),
          Measure.restrict_restrict (hA_meas j), inter_eq_left.mpr hAm]
        refine withDensity_congr_ae ?_
        filter_upwards [ae_restrict_mem (hA_meas j)] with α hα
        dsimp only [Pi.mul_apply]
        rcases (hh₀_nn m α (c j)).eq_or_lt with h0 | hpos
        · have hb0 : h₀ m α (b₀ α) = 0 := by
            rcases hh₀_dich m α (B j) (hB j) hBc.isPreconnected
                (fun ζ hζ ↦ mem_iUnion₂.mpr ⟨j, hjm, hζ, hα.2.2⟩) with h0' | hp
            · exact h0' hα.2.1
            · exact False.elim ((hp _ hc_mem).ne' h0.symm)
          rw [← h0, hb0, ENNReal.ofReal_zero, zero_mul]
        · have hval : hb m α (b₀ α) = (h₀ m α (c j))⁻¹ * h₀ m α (b₀ α) :=
            ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn
          rw [hval, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel_left₀ hpos.ne']
      obtain ⟨hμj, hae_j⟩ := box_uniqueness_between_stages hB hT_o hT hB_conn hT_ne hμ₀_fin
        hh₀_meas hh₀_nn hh₀_harm hh₀_dich hh₀_lint hm hj
      have h_eq_wd : (((((μ₀ m₁).restrict (T_dom ∩ T j)).withDensity
            (fun α ↦ ENNReal.ofReal (h₀ m₁ α (c j)))).restrict (A j)).withDensity
            (fun α ↦ ENNReal.ofReal (hb m₁ α (b₀ α)))) =
          (((((μ₀ m₂).restrict (T_dom ∩ T j)).withDensity
            (fun α ↦ ENNReal.ofReal (h₀ m₂ α (c j)))).restrict (A j)).withDensity
            (fun α ↦ ENNReal.ofReal (hb m₂ α (b₀ α)))) := by
        rw [← hμj]; refine withDensity_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hae_j, ae_restrict_mem (hA_meas j)] with α h_on hα
        exact congrArg ENNReal.ofReal (h_on hα.2.1)
      rw [← h_res_wd m₁ hA_Sm₁ hj, ← h_res_wd m₂ hA_Sm₂ (lt_of_lt_of_le hj hm), h_eq_wd]
    · have hemp : A j = ∅ := by
        ext α; exact ⟨fun hα ↦ False.elim (hTne ⟨α, hα.2.2⟩), False.elim⟩
      simp [hemp]
  let Af : ℕ → Set ℂ := fun j ↦ if j < m₁ then A j else ∅
  have hAf_meas : ∀ j, MeasurableSet (Af j) := fun j ↦ by
    by_cases hj : j < m₁ <;> simp [Af, hj, hA_meas j]
  let Df : ℕ → Set ℂ := disjointed Af
  have hDf_meas : ∀ j, MeasurableSet (Df j) := MeasurableSet.disjointed hAf_meas
  have hDf_disj := disjoint_disjointed Af
  have hDf_cov : (⋃ j, Df j) = S m₁ := by
    rw [iUnion_disjointed]; ext α
    simp only [Af, S, mem_normSliceSet_iff, mem_boxExhaustion_iff, mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩; split_ifs at hj with hjlt
      · exact ⟨hj.1, j, hjlt, hj.2⟩
      · exact False.elim hj
    · rintro ⟨hαT, j, hjlt, hj⟩; refine ⟨j, ?_⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hjlt hn]; exact ⟨hαT, hj⟩
  ext E hE
  rw [Measure.restrict_apply hE]
  have hE_s : ∀ (ν' : Measure ℂ), ν' (E ∩ S m₁) = ∑' j, ν' ((E ∩ S m₁) ∩ Df j) := fun ν' ↦ by
    rw [← measure_iUnion (fun i j hij ↦ (hDf_disj hij).mono inter_subset_right inter_subset_right)
        (fun j ↦ (hE.inter (hS_meas m₁)).inter (hDf_meas j)),
      ← inter_iUnion, inter_eq_left.mpr (inter_subset_right.trans hDf_cov.symm.subset)]
  have h_compl_m₁ : (μ_norm m₁) (S m₁)ᶜ = 0 :=
    normTransMeasure_compl μ₀ h₀ hB hT_o hT hb₀ m₁
  have h_m₁_E : (μ_norm m₁) E = (μ_norm m₁) (E ∩ S m₁) := by
    rw [← measure_inter_add_sdiff E (hS_meas m₁),
      measure_mono_null (sdiff_subset_compl E (S m₁)) h_compl_m₁, add_zero]
  rw [h_m₁_E, hE_s (μ_norm m₂), hE_s (μ_norm m₁)]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j < m₁
  · have hDf_sub : Df j ⊆ A j := (disjointed_subset Af j).trans (by simp [Af, hj])
    have h1 := congrArg (fun m : Measure ℂ ↦ m ((E ∩ S m₁) ∩ Df j)) (hA_eq j hj).symm
    rwa [Measure.restrict_apply ((hE.inter (hS_meas m₁)).inter (hDf_meas j)),
      Measure.restrict_apply ((hE.inter (hS_meas m₁)).inter (hDf_meas j)),
      inter_eq_left.mpr (inter_subset_right.trans hDf_sub)] at h1
  · have hDf_empty : Df j = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun α hα ↦ by
      have h := disjointed_subset Af j hα; simp [Af, hj] at h
    simp [hDf_empty]

end Papers.arxiv_2011_05909
end
