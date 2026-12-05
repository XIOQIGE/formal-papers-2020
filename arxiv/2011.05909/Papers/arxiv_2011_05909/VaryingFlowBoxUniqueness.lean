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

public import Papers.arxiv_2011_05909.FlowBoxDisintegration

import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Varying-Basepoint Uniqueness for Leafwise Harmonic Disintegrations

This module extends flow-box uniqueness from constant-basepoint product rectangles to arbitrary
open domains `W ⊆ ℂ × ℂ` with preconnected horizontal slices `{ζ : ℂ | (ζ, α) ∈ W}` and a
varying basepoint section `b₀ : ℂ → ℂ`, completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_05909.exists_countable_open_box_cover`: countable open product-box cover of
  any open set `W ⊆ ℂ × ℂ` with compact closures in `W` and uniform interior radius bounds.
* `Papers.arxiv_2011_05909.flowBox_uniqueness_on_prod_subset`: local flow-box uniqueness on any
  product rectangle `B ×ˢ S` contained in two open/measurable domains `W₁, W₂`.
* `Papers.arxiv_2011_05909.unique_flowBox_harmonic_disintegration_varying`: global uniqueness of
  the transversal Borel measure `μ` and `μ`-a.e. uniqueness of the positive leafwise harmonic
  density `h α` normalized by `h α (b₀ α) = 1`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2011_05909

/-! ### Measure Density Utilities and Slice Positivity -/

/-- A `withDensity` measure with a real-valued measurable density over a `σ`-finite measure is
`σ`-finite. -/
theorem sigmaFinite_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {f : α → ℝ} (hf : Measurable f) :
    SigmaFinite (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  let S : ℕ → Set α := fun n ↦ spanningSets μ n ∩ {x | f x ≤ (n : ℝ)}
  have hS_cnt : (Set.range S).Countable := Set.countable_range S
  have hS_lt : ∀ s ∈ Set.range S, (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) s < ⊤ := by
    rintro _ ⟨n, rfl⟩
    have hm : MeasurableSet (S n) :=
      (measurableSet_spanningSets μ n).inter (hf measurableSet_Iic)
    rw [withDensity_apply _ hm]
    refine (setLIntegral_mono' hm (g := fun _ ↦ ((n : ℕ) : ℝ≥0∞)) fun x hx ↦
      (ENNReal.ofReal_le_ofReal hx.2).trans_eq (by simp)).trans_lt ?_
    rw [setLIntegral_const, ENNReal.mul_lt_top_iff]
    exact Or.inl ⟨ENNReal.natCast_lt_top n,
      (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ n)⟩
  have hS_cov : ⋃₀ Set.range S = Set.univ := by
    rw [sUnion_range]; ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp (iUnion_spanningSets μ ▸ mem_univ x)
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge (f x)
    refine ⟨max n₁ n₂, ?_, ?_⟩
    · exact monotone_spanningSets μ (le_max_left n₁ n₂) hn₁
    · exact hn₂.trans (by exact_mod_cast le_max_right n₁ n₂)
  exact Measure.sigmaFinite_of_countable hS_cnt hS_lt hS_cov

/-- Cancels an `ENNReal.ofReal g` density on a set `S` where `g > 0` and both measures vanish off
`S`. -/
theorem measure_eq_of_withDensity_ofReal_eq {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} {S : Set α} (h1c : μ₁ Sᶜ = 0)
    (h2c : μ₂ Sᶜ = 0) {g : α → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ x ∈ S, 0 < g x)
    (heq : μ₁.withDensity (fun x ↦ ENNReal.ofReal (g x)) =
      μ₂.withDensity (fun x ↦ ENNReal.ofReal (g x))) :
    μ₁ = μ₂ := by
  let invg : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)⁻¹
  have hinv_meas : Measurable invg := ENNReal.continuous_ofReal.measurable.comp hg_meas.inv
  have hg_enn_meas : Measurable (fun x ↦ ENNReal.ofReal (g x)) :=
    ENNReal.continuous_ofReal.measurable.comp hg_meas
  have hres := congrArg (fun m : Measure α ↦ m.withDensity invg) heq
  rw [← withDensity_mul _ hg_enn_meas hinv_meas,
    ← withDensity_mul _ hg_enn_meas hinv_meas] at hres
  have h_id : ∀ μ : Measure α, μ Sᶜ = 0 →
      μ.withDensity ((fun x ↦ ENNReal.ofReal (g x)) * invg) = μ := fun μ hμc ↦ by
    have h1 : μ.withDensity ((fun x ↦ ENNReal.ofReal (g x)) * invg) = μ.withDensity 1 := by
      refine withDensity_congr_ae ?_
      filter_upwards [ae_iff.mpr hμc] with x hx
      have hxS : x ∈ S := by simpa using hx
      dsimp only [Pi.mul_apply, Pi.one_apply, invg]
      rw [← ENNReal.ofReal_mul (hg_pos x hxS).le, mul_inv_cancel₀ (hg_pos x hxS).ne',
        ENNReal.ofReal_one]
    exact h1.trans (withDensity_one (μ := μ))
  rwa [h_id μ₁ h1c, h_id μ₂ h2c] at hres

/-- A subset `E ⊆ S` of measure zero for `(μ.restrict S).withDensity (ofReal ∘ g)` with `g > 0`
on `S` is `μ`-null. -/
theorem measure_null_of_withDensity_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg_meas : Measurable g) {S E : Set α}
    (hS : MeasurableSet S) (hE_sub : E ⊆ S) (hg_pos : ∀ x ∈ S, 0 < g x)
    (hnull : ((μ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (g x))) E = 0) :
    μ E = 0 := by
  obtain ⟨F, hEF, hF_meas, hF_null⟩ := exists_measurable_superset_of_null hnull
  let F' := F ∩ S
  have hF'_meas : MeasurableSet F' := hF_meas.inter hS
  have hEF' : E ⊆ F' := subset_inter hEF hE_sub
  have hF'_null : ((μ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (g x))) F' = 0 :=
    measure_mono_null inter_subset_left hF_null
  rw [withDensity_apply _ hF'_meas, Measure.restrict_restrict hF'_meas,
    inter_eq_left.mpr inter_subset_right,
    lintegral_eq_zero_iff (f := fun x ↦ ENNReal.ofReal (g x))
      (ENNReal.continuous_ofReal.measurable.comp hg_meas)] at hF'_null
  change ∀ᵐ x ∂(μ.restrict F'), ENNReal.ofReal (g x) = 0 at hF'_null
  rw [ae_iff, Measure.restrict_apply' hF'_meas] at hF'_null
  have h_sub : E ⊆ {x | ENNReal.ofReal (g x) ≠ 0} ∩ F' := fun x hx ↦
    ⟨by simpa using hg_pos x (hE_sub hx), hEF' hx⟩
  exact measure_mono_null h_sub hF'_null

/-- Variant of `measure_null_of_withDensity_pos` requiring positivity `0 < g x` only on a
measurable subset `E ⊆ S`. -/
theorem measure_null_of_withDensity_pos_on {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg_meas : Measurable g) {S E : Set α}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ S) (hg_pos : ∀ x ∈ E, 0 < g x)
    (hnull : ((μ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (g x))) E = 0) :
    μ E = 0 := by
  have h1 : ((μ.restrict E).withDensity (fun x ↦ ENNReal.ofReal (g x))) E = 0 := by
    have hES : μ.restrict E = (μ.restrict S).restrict E := by
      rw [Measure.restrict_restrict hE_meas, inter_eq_left.mpr hE_sub]
    rw [hES, ← restrict_withDensity hE_meas, Measure.restrict_apply' hE_meas, inter_self]
    exact hnull
  exact measure_null_of_withDensity_pos hg_meas hE_meas Subset.rfl hg_pos h1

/-- Strong minimum principle on an open preconnected slice: if `u ≥ 0` is harmonic on `W_α` and
`u b₀ > 0` at a point `b₀ ∈ W_α`, then `u > 0` everywhere on `W_α`. -/
theorem harmonic_pos_on_slice_of_base {W_α : Set ℂ} (hW_open : IsOpen W_α)
    (hW_conn : IsPreconnected W_α) {u : ℂ → ℝ} (hu_harm : HarmonicOnNhd u W_α)
    (hu_nn : ∀ ζ ∈ W_α, 0 ≤ u ζ) {b₀ : ℂ} (hb₀_mem : b₀ ∈ W_α) (hb₀_pos : 0 < u b₀) :
    ∀ ζ ∈ W_α, 0 < u ζ := by
  rcases TauCeti.eq_zero_on_or_pos_on_of_harmonicOnNhd_of_nonneg hW_open hW_conn hu_harm hu_nn
    with h0 | hpos
  · exact False.elim (hb₀_pos.ne' (h0 hb₀_mem))
  · exact hpos

/-! ### Rational Product-Box Coverings -/

private def ratPt (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩

private lemma exists_ratPt_dist_lt (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℚ × ℚ, dist (ratPt q) z < r := by
  have h2 : 0 < r / 2 := half_pos hr
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (by linarith : z.re - r / 2 < z.re)
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (by linarith : z.im - r / 2 < z.im)
  refine ⟨(q₁, q₂), ?_⟩
  rw [Complex.dist_eq]
  have hre : |(ratPt (q₁, q₂) - z).re| < r / 2 := by
    rw [Complex.sub_re, abs_lt]; exact ⟨by linarith [show (ratPt (q₁, q₂)).re = q₁ from rfl],
      by linarith [show (ratPt (q₁, q₂)).re = q₁ from rfl]⟩
  have him : |(ratPt (q₁, q₂) - z).im| < r / 2 := by
    rw [Complex.sub_im, abs_lt]; exact ⟨by linarith [show (ratPt (q₁, q₂)).im = q₂ from rfl],
      by linarith [show (ratPt (q₁, q₂)).im = q₂ from rfl]⟩
  have hle : ‖ratPt (q₁, q₂) - z‖ ≤
      |(ratPt (q₁, q₂) - z).re| + |(ratPt (q₁, q₂) - z).im| := by
    simpa [Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (ratPt (q₁, q₂) - z)
  linarith

private abbrev RatBoxParam : Type := ((ℚ × ℚ) × ℚ) × ((ℚ × ℚ) × ℚ)

private noncomputable def enumRatBoxParam : ℕ → RatBoxParam :=
  (exists_surjective_nat RatBoxParam).choose

private lemma enumRatBoxParam_surj : Function.Surjective enumRatBoxParam :=
  (exists_surjective_nat RatBoxParam).choose_spec

private def boxValid (W : Set (ℂ × ℂ)) (j : ℕ) : Prop :=
  let p := enumRatBoxParam j
  0 < p.1.2 ∧ 0 < p.2.2 ∧
    closedBall (ratPt p.1.1) (p.1.2 : ℝ) ×ˢ closedBall (ratPt p.2.1) (p.2.2 : ℝ) ⊆ W

private def boxCenterB (j : ℕ) : ℂ := ratPt (enumRatBoxParam j).1.1
private def boxRadB (j : ℕ) : ℝ := ((enumRatBoxParam j).1.2 : ℝ)
private def boxCenterT (j : ℕ) : ℂ := ratPt (enumRatBoxParam j).2.1
private def boxRadT (j : ℕ) : ℝ := ((enumRatBoxParam j).2.2 : ℝ)

private def boxBase (W : Set (ℂ × ℂ)) (j : ℕ) : Set ℂ :=
  {z : ℂ | boxValid W j ∧ z ∈ ball (boxCenterB j) (boxRadB j)}

private def boxHalfBase (W : Set (ℂ × ℂ)) (j : ℕ) : Set ℂ :=
  {z : ℂ | boxValid W j ∧ z ∈ ball (boxCenterB j) (boxRadB j / 2)}

private def boxTrans (W : Set (ℂ × ℂ)) (j : ℕ) : Set ℂ :=
  {α : ℂ | boxValid W j ∧ α ∈ ball (boxCenterT j) (boxRadT j)}

private def boxHalfTrans (W : Set (ℂ × ℂ)) (j : ℕ) : Set ℂ :=
  {α : ℂ | boxValid W j ∧ α ∈ ball (boxCenterT j) (boxRadT j / 2)}

private lemma isOpen_boxBase (W : Set (ℂ × ℂ)) (j : ℕ) : IsOpen (boxBase W j) := by
  by_cases hv : boxValid W j
  · have heq : boxBase W j = ball (boxCenterB j) (boxRadB j) := by ext z; simp [boxBase, hv]
    rw [heq]; exact isOpen_ball
  · have heq : boxBase W j = ∅ := by ext z; simp [boxBase, hv]
    rw [heq]; exact isOpen_empty

private lemma isOpen_boxTrans (W : Set (ℂ × ℂ)) (j : ℕ) : IsOpen (boxTrans W j) := by
  by_cases hv : boxValid W j
  · have heq : boxTrans W j = ball (boxCenterT j) (boxRadT j) := by ext α; simp [boxTrans, hv]
    rw [heq]; exact isOpen_ball
  · have heq : boxTrans W j = ∅ := by ext α; simp [boxTrans, hv]
    rw [heq]; exact isOpen_empty

private lemma isOpen_boxHalfBase (W : Set (ℂ × ℂ)) (j : ℕ) : IsOpen (boxHalfBase W j) := by
  by_cases hv : boxValid W j
  · have heq : boxHalfBase W j = ball (boxCenterB j) (boxRadB j / 2) := by
      ext z; simp [boxHalfBase, hv]
    rw [heq]; exact isOpen_ball
  · have heq : boxHalfBase W j = ∅ := by ext z; simp [boxHalfBase, hv]
    rw [heq]; exact isOpen_empty

private lemma isOpen_boxHalfTrans (W : Set (ℂ × ℂ)) (j : ℕ) : IsOpen (boxHalfTrans W j) := by
  by_cases hv : boxValid W j
  · have heq : boxHalfTrans W j = ball (boxCenterT j) (boxRadT j / 2) := by
      ext α; simp [boxHalfTrans, hv]
    rw [heq]; exact isOpen_ball
  · have heq : boxHalfTrans W j = ∅ := by ext α; simp [boxHalfTrans, hv]
    rw [heq]; exact isOpen_empty

private lemma iUnion_boxHalfProd_eq {W : Set (ℂ × ℂ)} (hW : IsOpen W) :
    (⋃ j : ℕ, boxHalfBase W j ×ˢ boxHalfTrans W j) = W := by
  ext ⟨ζ, α⟩; constructor
  · rintro ⟨_, ⟨j, rfl⟩, ⟨hv, hζ⟩, ⟨_, hα⟩⟩
    have hrb : 0 < boxRadB j := Rat.cast_pos.mpr hv.1
    have hrt : 0 < boxRadT j := Rat.cast_pos.mpr hv.2.1
    exact hv.2.2 ⟨ball_subset_closedBall (ball_subset_ball (half_le_self hrb.le) hζ),
      ball_subset_closedBall (ball_subset_ball (half_le_self hrt.le) hα)⟩
  · intro hmem
    obtain ⟨u, v, hu, hv_o, hζu, hαv, huv_sub⟩ := isOpen_prod_iff.mp hW ζ α hmem
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hζu)
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv_o.mem_nhds hαv)
    obtain ⟨q₁, hq₁, _⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < r₁ / 3)
    obtain ⟨q₂, hq₂, _⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < r₂ / 3)
    obtain ⟨c₁, hc₁⟩ := exists_ratPt_dist_lt ζ (by linarith : 0 < (q₁ : ℝ) / 2)
    obtain ⟨c₂, hc₂⟩ := exists_ratPt_dist_lt α (by linarith : 0 < (q₂ : ℝ) / 2)
    obtain ⟨j, hj⟩ := enumRatBoxParam_surj ((c₁, q₁), (c₂, q₂))
    have hq₁_pos : 0 < q₁ := by exact_mod_cast hq₁
    have hq₂_pos : 0 < q₂ := by exact_mod_cast hq₂
    have h_sub : closedBall (ratPt c₁) (q₁ : ℝ) ×ˢ closedBall (ratPt c₂) (q₂ : ℝ) ⊆ W := by
      rintro ⟨z, β⟩ ⟨hz, hβ⟩; refine huv_sub ⟨hr₁_sub ?_, hr₂_sub ?_⟩
      · rw [mem_closedBall] at hz ⊢; linarith [dist_triangle z (ratPt c₁) ζ]
      · rw [mem_closedBall] at hβ ⊢; linarith [dist_triangle β (ratPt c₂) α]
    have hv : boxValid W j := by simpa [boxValid, hj] using ⟨hq₁_pos, hq₂_pos, h_sub⟩
    refine mem_iUnion.mpr ⟨j, ⟨⟨hv, ?_⟩, ⟨hv, ?_⟩⟩⟩
    · simpa [boxCenterB, boxRadB, hj, mem_ball, dist_comm] using hc₁
    · simpa [boxCenterT, boxRadT, hj, mem_ball, dist_comm] using hc₂

/-- Countable open product-box exhaustion of an open set `W ⊆ ℂ × ℂ` with compact envelopes inside
`W`, connected first-coordinate balls containing explicit centers, and half-box interior radius
margins. -/
theorem exists_countable_open_box_cover {W : Set (ℂ × ℂ)} (hW : IsOpen W) :
    ∃ (B T BH TH : ℕ → Set ℂ) (c : ℕ → ℂ) (r : ℕ → ℝ) (K : ℕ → Set (ℂ × ℂ)),
      (∀ j, IsOpen (B j) ∧ IsOpen (T j) ∧ IsOpen (BH j) ∧ IsOpen (TH j)) ∧
      (∀ j, IsCompact (K j) ∧ K j ⊆ W ∧ B j ×ˢ T j ⊆ K j) ∧
      (∀ j, BH j ⊆ B j ∧ TH j ⊆ T j) ∧
      (⋃ j, BH j ×ˢ TH j) = W ∧
      (∀ j, 0 < r j) ∧
      (∀ j, ∀ z ∈ BH j, closedBall z (r j / 4) ⊆ B j) ∧
      (∀ j, (B j).Nonempty → IsConnected (B j) ∧ c j ∈ B j) ∧
      (∀ j, (T j).Nonempty → (B j).Nonempty) := by
  classical
  let K : ℕ → Set (ℂ × ℂ) := fun j ↦
    if boxValid W j then closedBall (boxCenterB j) (boxRadB j) ×ˢ
      closedBall (boxCenterT j) (boxRadT j) else ∅
  let r : ℕ → ℝ := fun j ↦ if boxValid W j then boxRadB j else 1
  refine ⟨boxBase W, boxTrans W, boxHalfBase W, boxHalfTrans W, boxCenterB, r, K, ?_, ?_, ?_,
    iUnion_boxHalfProd_eq hW, ?_, ?_, ?_, ?_⟩
  · exact fun j ↦ ⟨isOpen_boxBase W j, isOpen_boxTrans W j,
      isOpen_boxHalfBase W j, isOpen_boxHalfTrans W j⟩
  · intro j
    by_cases hv : boxValid W j
    · refine ⟨?_, ?_, ?_⟩
      · simp only [K, ite_eq_left_iff.mpr fun hn ↦ absurd hv hn]
        exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
      · simp only [K, ite_eq_left_iff.mpr fun hn ↦ absurd hv hn]; exact hv.2.2
      · rintro ⟨z, α⟩ ⟨hz, hα⟩
        simp only [K, ite_eq_left_iff.mpr fun hn ↦ absurd hv hn]
        exact ⟨ball_subset_closedBall hz.2, ball_subset_closedBall hα.2⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp only [K, ite_eq_right_iff.mpr fun hp ↦ absurd hp hv]; exact isCompact_empty
      · simp only [K, ite_eq_right_iff.mpr fun hp ↦ absurd hp hv]; exact empty_subset _
      · rintro ⟨z, α⟩ ⟨hz, _⟩; exact False.elim (hv hz.1)
  · intro j
    refine ⟨fun z hz ↦ ?_, fun α hα ↦ ?_⟩
    · have hrb : 0 < boxRadB j := Rat.cast_pos.mpr hz.1.1
      exact ⟨hz.1, ball_subset_ball (by linarith) hz.2⟩
    · have hrt : 0 < boxRadT j := Rat.cast_pos.mpr hα.1.2.1
      exact ⟨hα.1, ball_subset_ball (by linarith) hα.2⟩
  · intro j; dsimp only [r]; split_ifs with hv
    · exact Rat.cast_pos.mpr hv.1
    · exact one_pos
  · intro j z hz w hw
    have hv : boxValid W j := hz.1
    have hrb : 0 < boxRadB j := Rat.cast_pos.mpr hv.1
    have hrz : r j = boxRadB j := ite_eq_left_iff.mpr fun hn ↦ absurd hv hn
    rw [hrz, mem_closedBall] at hw
    refine ⟨hv, ?_⟩
    rw [mem_ball]
    have hdz : dist z (boxCenterB j) < boxRadB j / 2 := hz.2
    linarith [dist_triangle w z (boxCenterB j)]
  · rintro j ⟨z, hz⟩
    have hv : boxValid W j := hz.1
    have hrb : 0 < boxRadB j := Rat.cast_pos.mpr hv.1
    have hB : boxBase W j = ball (boxCenterB j) (boxRadB j) := by ext w; simp [boxBase, hv]
    refine ⟨?_, ⟨hv, mem_ball_self hrb⟩⟩
    rw [hB]; exact ⟨⟨boxCenterB j, mem_ball_self hrb⟩, (convex_ball _ _).isPreconnected⟩
  · rintro j ⟨α, hα⟩
    have hv : boxValid W j := hα.1
    exact ⟨boxCenterB j, hv, mem_ball_self (Rat.cast_pos.mpr hv.1)⟩

/-! ### Uniqueness on Varying-Basepoint Open Domains -/

/-- Local flow-box uniqueness on any open base `B ×ˢ S` contained in `W₁ ∩ W₂`. -/
theorem flowBox_uniqueness_on_prod_subset {B S : Set ℂ} {W₁ W₂ : Set (ℂ × ℂ)}
    (hB : IsOpen B) (hS : MeasurableSet S) (hW₁ : MeasurableSet W₁) (hW₂ : MeasurableSet W₂)
    {c₀ : ℂ} (hc₀ : c₀ ∈ B) (hBW₁ : B ×ˢ S ⊆ W₁) (hBW₂ : B ×ˢ S ⊆ W₂)
    {ν : Measure (ℂ × ℂ)} {μ₁ μ₂ : Measure ℂ} {h₁ h₂ : ℂ → ℂ → ℝ} [SigmaFinite μ₁]
    (hh₁_meas : Measurable (fun p : ℂ × ℂ ↦ h₁ p.2 p.1))
    (hh₂_meas : Measurable (fun p : ℂ × ℂ ↦ h₂ p.2 p.1))
    (hh₁_harm : ∀ α ∈ S, HarmonicOnNhd (h₁ α) B)
    (hh₂_harm : ∀ α ∈ S, HarmonicOnNhd (h₂ α) B)
    (hh₁_nn : ∀ α ∈ S, ∀ ζ ∈ B, 0 ≤ h₁ α ζ)
    (hh₂_nn : ∀ α ∈ S, ∀ ζ ∈ B, 0 ≤ h₂ α ζ)
    (hh₁_dich : ∀ α ∈ S, h₁ α c₀ = 0 → EqOn (h₁ α) 0 B)
    (hh₂_dich : ∀ α ∈ S, h₂ α c₀ = 0 → EqOn (h₂ α) 0 B)
    (h_dis₁ : ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂(ν.restrict (B ×ˢ S)) =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W₁},
          (B ×ˢ S).indicator f (ζ, α) * ENNReal.ofReal (h₁ α ζ) ∂volume) ∂μ₁)
    (h_dis₂ : ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂(ν.restrict (B ×ˢ S)) =
        ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W₂},
          (B ×ˢ S).indicator f (ζ, α) * ENNReal.ofReal (h₂ α ζ) ∂volume) ∂μ₂) :
    let μ₁_j := (μ₁.restrict S).withDensity (fun α ↦ ENNReal.ofReal (h₁ α c₀))
    let μ₂_j := (μ₂.restrict S).withDensity (fun α ↦ ENNReal.ofReal (h₂ α c₀))
    let hb₁ : ℂ → ℂ → ℝ := fun α ζ ↦ if 0 < h₁ α c₀ then (h₁ α c₀)⁻¹ * h₁ α ζ else 1
    let hb₂ : ℂ → ℂ → ℝ := fun α ζ ↦ if 0 < h₂ α c₀ then (h₂ α c₀)⁻¹ * h₂ α ζ else 1
    μ₁_j = μ₂_j ∧ ∀ᵐ α ∂μ₁_j, EqOn (hb₁ α) (hb₂ α) B := by
  classical
  intro μ₁_j μ₂_j hb₁ hb₂
  have hhb_meas : ∀ h : ℂ → ℂ → ℝ, Measurable (fun p : ℂ × ℂ ↦ h p.2 p.1) →
      Measurable (fun p : ℂ × ℂ ↦ if 0 < h p.2 c₀ then (h p.2 c₀)⁻¹ * h p.2 p.1 else 1) :=
    fun h hh_m ↦ Measurable.ite (measurableSet_lt measurable_const
        ((hh_m.comp (measurable_const.prodMk measurable_id)).comp measurable_snd))
      (((hh_m.comp (measurable_const.prodMk measurable_id)).comp measurable_snd).inv.mul hh_m)
      measurable_const
  have hhb₁_meas : Measurable (fun p : ℂ × ℂ ↦ hb₁ p.2 p.1) := hhb_meas h₁ hh₁_meas
  have hhb₂_meas : Measurable (fun p : ℂ × ℂ ↦ hb₂ p.2 p.1) := hhb_meas h₂ hh₂_meas
  have _ : SigmaFinite μ₁_j := sigmaFinite_withDensity_ofReal (μ₁.restrict S)
    (hh₁_meas.comp (measurable_const.prodMk measurable_id))
  have h_compl : ∀ (μ : Measure ℂ) (h : ℂ → ℂ → ℝ),
      ((μ.restrict S).withDensity (fun α ↦ ENNReal.ofReal (h α c₀))) Sᶜ = 0 :=
    fun μ h ↦ by
      rw [withDensity_apply _ hS.compl, Measure.restrict_restrict hS.compl,
        compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have h_hb_props : ∀ (h hb : ℂ → ℂ → ℝ),
      (∀ α ∈ S, HarmonicOnNhd (h α) B) →
      (∀ α ∈ S, ∀ ζ ∈ B, 0 ≤ h α ζ) →
      (∀ α, hb α = fun ζ ↦ if 0 < h α c₀ then (h α c₀)⁻¹ * h α ζ else 1) →
      (∀ α ∈ S, HarmonicOnNhd (hb α) B) ∧
      (∀ α ∈ S, ∀ ζ ∈ B, 0 ≤ hb α ζ) ∧
      (∀ α ∈ S, hb α c₀ = 1) := fun h hb hh_h hh_n h_eq ↦ by
    refine ⟨fun α hα ↦ ?_, fun α hα ζ hζ ↦ ?_, fun α hα ↦ ?_⟩
    · by_cases hp : 0 < h α c₀
      · rw [h_eq α, show (fun ζ ↦ if 0 < h α c₀ then (h α c₀)⁻¹ * h α ζ else 1) =
            (h α c₀)⁻¹ • h α from funext fun _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hp hn]
        exact (hh_h α hα).const_smul
      · rw [h_eq α, show (fun ζ ↦ if 0 < h α c₀ then (h α c₀)⁻¹ * h α ζ else 1) =
            fun _ ↦ 1 from funext fun _ ↦ ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hp]
        exact harmonicOnNhd_const 1
    · rw [h_eq α]; dsimp only; split_ifs with hp
      · exact mul_nonneg (inv_nonneg.mpr hp.le) (hh_n α hα ζ hζ)
      · exact zero_le_one
    · rw [h_eq α]; dsimp only; split_ifs with hp
      · exact inv_mul_cancel₀ hp.ne'
      · rfl
  obtain ⟨hhb₁_h, hhb₁_nn, hhb₁_n⟩ := h_hb_props h₁ hb₁ hh₁_harm hh₁_nn fun _ ↦ rfl
  obtain ⟨hhb₂_h, hhb₂_nn, hhb₂_n⟩ := h_hb_props h₂ hb₂ hh₂_harm hh₂_nn fun _ ↦ rfl
  have hbox_dis : ∀ (W' : Set (ℂ × ℂ)) (μ : Measure ℂ) (h hb : ℂ → ℂ → ℝ),
      MeasurableSet W' → B ×ˢ S ⊆ W' → Measurable (fun p : ℂ × ℂ ↦ h p.2 p.1) →
      (∀ α ∈ S, ∀ ζ ∈ B, 0 ≤ h α ζ) →
      (∀ α ∈ S, h α c₀ = 0 → EqOn (h α) 0 B) →
      (∀ α, hb α = fun ζ ↦ if 0 < h α c₀ then (h α c₀)⁻¹ * h α ζ else 1) →
      (∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
        ∫⁻ p, f p ∂(ν.restrict (B ×ˢ S)) =
          ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W'},
            (B ×ˢ S).indicator f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ) →
      ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f →
        ∫⁻ p, f p ∂(ν.restrict (B ×ˢ S)) =
          ∫⁻ α, (∫⁻ ζ in B, f (ζ, α) * ENNReal.ofReal (hb α ζ) ∂volume)
            ∂((μ.restrict S).withDensity (fun α ↦ ENNReal.ofReal (h α c₀))) := by
    intro W' μ h hb hW' hBW' hh_m hh_n hh_d h_eq h_d f hf
    have hhc_m : Measurable (fun α ↦ ENNReal.ofReal (h α c₀)) :=
      (hh_m.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have hhb_m : Measurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal (hb p.2 p.1)) := by
      have : hb = fun α ζ ↦ if 0 < h α c₀ then (h α c₀)⁻¹ * h α ζ else 1 := funext h_eq
      rw [this]; exact (hhb_meas h hh_m).ennreal_ofReal
    have hinner_m : Measurable
        (fun α ↦ ∫⁻ ζ in B, f (ζ, α) * ENNReal.ofReal (hb α ζ) ∂volume) := by
      rw [show (fun α ↦ ∫⁻ ζ in B, f (ζ, α) * ENNReal.ofReal (hb α ζ) ∂volume) =
          fun α ↦ ∫⁻ ζ, (B ×ˢ Set.univ).indicator
            (fun p ↦ f p * ENNReal.ofReal (hb p.2 p.1)) (ζ, α) ∂volume by
        ext α; rw [← lintegral_indicator hB.measurableSet]
        exact lintegral_congr fun ζ ↦ by by_cases hζ : ζ ∈ B <;> simp [hζ]]
      exact Measurable.lintegral_prod_left'
        ((hf.mul hhb_m).indicator (hB.measurableSet.prod MeasurableSet.univ))
    rw [h_d f hf, lintegral_withDensity_eq_lintegral_mul _ hhc_m hinner_m,
      show (∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W'},
          (B ×ˢ S).indicator f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ) =
        ∫⁻ α in S, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W'},
          (B ×ˢ S).indicator f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume) ∂μ by
      rw [← lintegral_indicator hS]
      exact lintegral_congr fun α ↦ by by_cases hα : α ∈ S <;> simp [hα]]
    refine setLIntegral_congr_fun hS fun α hα ↦ ?_
    dsimp only [Pi.mul_apply]
    have hslice_eq : ∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W'},
        (B ×ˢ S).indicator f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume =
        ∫⁻ ζ in B, f (ζ, α) * ENNReal.ofReal (h α ζ) ∂volume := by
      have hW'α : MeasurableSet {ζ : ℂ | (ζ, α) ∈ W'} := hW'.preimage measurable_prodMk_right
      rw [← lintegral_indicator hW'α, ← lintegral_indicator hB.measurableSet]
      refine lintegral_congr fun ζ ↦ ?_
      by_cases hζB : ζ ∈ B
      · have hζW : (ζ, α) ∈ W' := hBW' ⟨hζB, hα⟩
        simp [hζB, hζW, hα]
      · simp [hζB]
    rw [hslice_eq]
    have hc_nn : 0 ≤ h α c₀ := hh_n α hα _ hc₀
    rcases hc_nn.eq_or_lt with hc0 | hcpos
    · have h_all0 : EqOn (h α) 0 B := hh_d α hα hc0.symm
      rw [← hc0, ENNReal.ofReal_zero, zero_mul,
        setLIntegral_congr_fun hB.measurableSet (g := fun _ ↦ 0) fun ζ hζ ↦ by
          simp [h_all0 hζ]]
      simp
    · rw [← lintegral_const_mul _ (f := fun ζ ↦ f (ζ, α) * ENNReal.ofReal (hb α ζ))
        ((hf.comp measurable_prodMk_right).mul (hhb_m.comp measurable_prodMk_right))]
      refine setLIntegral_congr_fun hB.measurableSet fun ζ hζ ↦ ?_
      have h_val : hb α ζ = (h α c₀)⁻¹ * h α ζ := by
        rw [h_eq α]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hcpos hn
      rw [h_val, mul_left_comm, ← ENNReal.ofReal_mul hcpos.le, mul_inv_cancel_left₀ hcpos.ne']
  have h1 := hbox_dis W₁ μ₁ h₁ hb₁ hW₁ hBW₁ hh₁_meas hh₁_nn hh₁_dich (fun _ ↦ rfl) h_dis₁
  have h2 := hbox_dis W₂ μ₂ h₂ hb₂ hW₂ hBW₂ hh₂_meas hh₂_nn hh₂_dich (fun _ ↦ rfl) h_dis₂
  exact unique_flowBox_harmonic_disintegration hB hS hc₀
    (h_compl μ₁ h₁) (h_compl μ₂ h₂) hhb₁_meas hhb₂_meas hhb₁_h hhb₂_h hhb₁_nn hhb₂_nn
    hhb₁_n hhb₂_n h1 h2

/-- **Uniqueness of varying-basepoint normalized leafwise harmonic disintegrations**.
Let `W ⊆ ℂ × ℂ` be open with preconnected horizontal slices `{ζ : ℂ | (ζ, α) ∈ W}` for `α ∈ T_dom`
and a basepoint section `b₀ : ℂ → ℂ` with `(b₀ α, α) ∈ W` on `T_dom`. If two transversal Borel
measures `μ₁, μ₂` supported on `T_dom` (with `μ₁` σ-finite) and jointly measurable leafwise
harmonic densities `h₁, h₂` normalized by `hᵢ α (b₀ α) = 1` disintegrate the same Borel measure
`ν` on `ℂ × ℂ`, then `μ₁ = μ₂` and `h₁ α` agrees with `h₂ α` everywhere on `{ζ | (ζ, α) ∈ W}` for
`μ₁`-almost every `α`. -/
theorem unique_flowBox_harmonic_disintegration_varying {W : Set (ℂ × ℂ)} {T_dom : Set ℂ}
    (hW : IsOpen W) (hT : MeasurableSet T_dom)
    (hW_conn : ∀ α ∈ T_dom, IsPreconnected {ζ : ℂ | (ζ, α) ∈ W})
    {b₀ : ℂ → ℂ} (hb₀ : ∀ α ∈ T_dom, (b₀ α, α) ∈ W)
    {ν : Measure (ℂ × ℂ)} {μ₁ μ₂ : Measure ℂ} {h₁ h₂ : ℂ → ℂ → ℝ} [SigmaFinite μ₁]
    (hμ₁ : μ₁ T_domᶜ = 0) (hμ₂ : μ₂ T_domᶜ = 0)
    (hh₁_meas : Measurable (fun p : ℂ × ℂ ↦ h₁ p.2 p.1))
    (hh₂_meas : Measurable (fun p : ℂ × ℂ ↦ h₂ p.2 p.1))
    (hh₁_harm : ∀ α ∈ T_dom, HarmonicOnNhd (h₁ α) {ζ : ℂ | (ζ, α) ∈ W})
    (hh₂_harm : ∀ α ∈ T_dom, HarmonicOnNhd (h₂ α) {ζ : ℂ | (ζ, α) ∈ W})
    (hh₁_nn : ∀ α ∈ T_dom, ∀ ζ, (ζ, α) ∈ W → 0 ≤ h₁ α ζ)
    (hh₂_nn : ∀ α ∈ T_dom, ∀ ζ, (ζ, α) ∈ W → 0 ≤ h₂ α ζ)
    (hh₁_norm : ∀ α ∈ T_dom, h₁ α (b₀ α) = 1) (hh₂_norm : ∀ α ∈ T_dom, h₂ α (b₀ α) = 1)
    (h_dis₁ : ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂ν =
      ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W}, f (ζ, α) * ENNReal.ofReal (h₁ α ζ) ∂volume) ∂μ₁)
    (h_dis₂ : ∀ f : ℂ × ℂ → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂ν =
      ∫⁻ α, (∫⁻ ζ in {ζ : ℂ | (ζ, α) ∈ W}, f (ζ, α) * ENNReal.ofReal (h₂ α ζ) ∂volume) ∂μ₂) :
    μ₁ = μ₂ ∧ ∀ᵐ α ∂μ₁, EqOn (h₁ α) (h₂ α) {ζ : ℂ | (ζ, α) ∈ W} := by
  classical
  obtain ⟨B, T, BH, TH, c, _, K, h_open, hK_props, h_sub_BT, h_cov, _, _, hB_conn, hT_ne⟩ :=
    exists_countable_open_box_cover hW
  have hBT_sub_W : ∀ j, B j ×ˢ T j ⊆ W := fun j ↦
    (hK_props j).2.2.trans (hK_props j).2.1
  have hBT_cov : (⋃ j, B j ×ˢ T j) = W := Subset.antisymm (iUnion_subset hBT_sub_W)
    (h_cov ▸ iUnion_mono fun j ↦ prod_mono (h_sub_BT j).1 (h_sub_BT j).2)
  have hW_α : ∀ α, IsOpen {ζ : ℂ | (ζ, α) ∈ W} := fun _ ↦
    hW.preimage (continuous_id.prodMk continuous_const)
  have h_pos₁ : ∀ α ∈ T_dom, ∀ ζ, (ζ, α) ∈ W → 0 < h₁ α ζ := fun α hα ζ hζ ↦
    harmonic_pos_on_slice_of_base (hW_α α) (hW_conn α hα) (hh₁_harm α hα) (hh₁_nn α hα)
      (hb₀ α hα) (by rw [hh₁_norm α hα]; exact zero_lt_one) ζ hζ
  have h_pos₂ : ∀ α ∈ T_dom, ∀ ζ, (ζ, α) ∈ W → 0 < h₂ α ζ := fun α hα ζ hζ ↦
    harmonic_pos_on_slice_of_base (hW_α α) (hW_conn α hα) (hh₂_harm α hα) (hh₂_nn α hα)
      (hb₀ α hα) (by rw [hh₂_norm α hα]; exact zero_lt_one) ζ hζ
  have h_box : ∀ j : ℕ, (T j).Nonempty →
      (μ₁.restrict (T_dom ∩ T j)).withDensity (fun α ↦ ENNReal.ofReal (h₁ α (c j))) =
        (μ₂.restrict (T_dom ∩ T j)).withDensity (fun α ↦ ENNReal.ofReal (h₂ α (c j))) ∧
      ∀ᵐ α ∂μ₁, α ∈ T_dom ∩ T j →
        EqOn (fun ζ ↦ (h₁ α (c j))⁻¹ * h₁ α ζ) (fun ζ ↦ (h₂ α (c j))⁻¹ * h₂ α ζ) (B j) := by
    intro j hTj_ne
    obtain ⟨_, hc_mem⟩ := hB_conn j (hT_ne j hTj_ne)
    have hS_m : MeasurableSet (T_dom ∩ T j) := hT.inter (h_open j).2.1.measurableSet
    have hBS_m : MeasurableSet (B j ×ˢ (T_dom ∩ T j)) := (h_open j).1.measurableSet.prod hS_m
    have hBW : B j ×ˢ (T_dom ∩ T j) ⊆ W :=
      (prod_mono Subset.rfl inter_subset_right).trans (hBT_sub_W j)
    obtain ⟨h_eq_μ, h_ae_box⟩ := flowBox_uniqueness_on_prod_subset
      (h_open j).1 hS_m hW.measurableSet hW.measurableSet hc_mem hBW hBW hh₁_meas hh₂_meas
      (fun α hα ↦ (hh₁_harm α hα.1).mono fun _ hζ ↦ hBW ⟨hζ, hα⟩)
      (fun α hα ↦ (hh₂_harm α hα.1).mono fun _ hζ ↦ hBW ⟨hζ, hα⟩)
      (fun α hα ζ hζ ↦ hh₁_nn α hα.1 ζ (hBW ⟨hζ, hα⟩))
      (fun α hα ζ hζ ↦ hh₂_nn α hα.1 ζ (hBW ⟨hζ, hα⟩))
      (fun α hα h0 ↦ False.elim ((h_pos₁ α hα.1 _ (hBW ⟨hc_mem, hα⟩)).ne' h0))
      (fun α hα h0 ↦ False.elim ((h_pos₂ α hα.1 _ (hBW ⟨hc_mem, hα⟩)).ne' h0))
      (fun f hf ↦ by
        rw [← lintegral_indicator hBS_m]; exact h_dis₁ _ (hf.indicator hBS_m))
      (fun f hf ↦ by
        rw [← lintegral_indicator hBS_m]; exact h_dis₂ _ (hf.indicator hBS_m))
    refine ⟨h_eq_μ, ?_⟩
    rw [ae_iff] at h_ae_box ⊢
    let B_set : Set ℂ := {α | ¬ EqOn (fun ζ ↦ if 0 < h₁ α (c j) then
        (h₁ α (c j))⁻¹ * h₁ α ζ else 1)
      (fun ζ ↦ if 0 < h₂ α (c j) then (h₂ α (c j))⁻¹ * h₂ α ζ else 1) (B j)}
    have h_null_res : μ₁ (B_set ∩ (T_dom ∩ T j)) = 0 :=
      measure_null_of_withDensity_pos (hh₁_meas.comp (measurable_const.prodMk measurable_id))
        hS_m inter_subset_right
        (fun α hα ↦ h_pos₁ α hα.1 _ (hBT_sub_W j ⟨hc_mem, hα.2⟩))
        (le_antisymm ((measure_mono inter_subset_left).trans_eq h_ae_box) bot_le)
    refine measure_mono_null (fun α hα ↦ ?_) h_null_res
    simp only [Set.mem_ofPred_eq, not_imp] at hα
    obtain ⟨hαS, hne⟩ := hα
    refine ⟨?_, hαS⟩
    intro heq; apply hne; intro ζ hζ
    have hp1 := h_pos₁ α hαS.1 _ (hBT_sub_W j ⟨hc_mem, hαS.2⟩)
    have hp2 := h_pos₂ α hαS.1 _ (hBT_sub_W j ⟨hc_mem, hαS.2⟩)
    have heq' := heq hζ
    dsimp only at heq'
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hp1 hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd hp2 hn] at heq'
    exact heq'
  have h_ae_eqOn : ∀ᵐ α ∂μ₁, EqOn (h₁ α) (h₂ α) {ζ : ℂ | (ζ, α) ∈ W} := by
    have h_all : ∀ᵐ α ∂μ₁, ∀ j : ℕ, (T j).Nonempty → α ∈ T_dom ∩ T j →
        EqOn (fun ζ ↦ (h₁ α (c j))⁻¹ * h₁ α ζ) (fun ζ ↦ (h₂ α (c j))⁻¹ * h₂ α ζ) (B j) :=
      ae_all_iff.mpr fun j : ℕ ↦ by
        by_cases hne : (T j).Nonempty
        · exact (h_box j hne).2.mono fun _ hα _ ↦ hα
        · exact ae_of_all μ₁ fun _ hne' ↦ False.elim (hne hne')
    filter_upwards [ae_iff.mpr hμ₁, h_all] with α hαT hα_boxes
    have hαT' : α ∈ T_dom := by simpa using hαT
    have h_ratio_loc : ∀ j : ℕ, α ∈ T j → ∀ ζ ∈ B j,
        h₁ α ζ / h₂ α ζ = h₁ α (c j) / h₂ α (c j) := fun j hαt ζ hζ ↦ by
      have hne : (T j).Nonempty := ⟨α, hαt⟩
      have hc_mem : c j ∈ B j := (hB_conn j (hT_ne j hne)).2
      have heq := hα_boxes j hne ⟨hαT', hαt⟩ hζ
      have hp1 : 0 < h₁ α (c j) := h_pos₁ α hαT' _ (hBT_sub_W j ⟨hc_mem, hαt⟩)
      have hp2 : 0 < h₂ α (c j) := h_pos₂ α hαT' _ (hBT_sub_W j ⟨hc_mem, hαt⟩)
      have hpζ2 : 0 < h₂ α ζ := h_pos₂ α hαT' ζ (hBT_sub_W j ⟨hζ, hαt⟩)
      dsimp only at heq
      rw [div_eq_div_iff hpζ2.ne' hp2.ne']
      calc h₁ α ζ * h₂ α (c j)
          = (h₁ α (c j) * ((h₁ α (c j))⁻¹ * h₁ α ζ)) * h₂ α (c j) := by
            rw [mul_inv_cancel_left₀ hp1.ne']
        _ = (h₁ α (c j) * ((h₂ α (c j))⁻¹ * h₂ α ζ)) * h₂ α (c j) := by rw [heq]
        _ = h₁ α (c j) * h₂ α ζ := by field_simp [hp2.ne']
    let E₁ : Set ℂ := {ζ ∈ {z | (z, α) ∈ W} | h₁ α ζ = h₂ α ζ}
    let E₂ : Set ℂ := {ζ ∈ {z | (z, α) ∈ W} | h₁ α ζ ≠ h₂ α ζ}
    have hE₁_open : IsOpen E₁ := by
      rw [isOpen_iff_forall_mem_open]; intro ζ ⟨hζW, hζ_eq⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hBT_cov.symm ▸ hζW)
      refine ⟨B j, fun z hz ↦ ⟨hBT_sub_W j ⟨hz, hj.2⟩, ?_⟩, (h_open j).1, hj.1⟩
      have hr := h_ratio_loc j hj.2
      have h_c : h₁ α (c j) / h₂ α (c j) = 1 := by
        rw [← hr ζ hj.1, hζ_eq, div_self (h_pos₂ α hαT' ζ hζW).ne']
      have hz_r := (hr z hz).trans h_c
      exact (div_eq_one_iff_eq (h_pos₂ α hαT' z (hBT_sub_W j ⟨hz, hj.2⟩)).ne').mp hz_r
    have hE₂_open : IsOpen E₂ := by
      rw [isOpen_iff_forall_mem_open]; intro ζ ⟨hζW, hζ_ne⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hBT_cov.symm ▸ hζW)
      refine ⟨B j, fun z hz ↦ ⟨hBT_sub_W j ⟨hz, hj.2⟩, ?_⟩, (h_open j).1, hj.1⟩
      have hr := h_ratio_loc j hj.2
      have h_c : h₁ α (c j) / h₂ α (c j) ≠ 1 := fun h1 ↦
        hζ_ne ((div_eq_one_iff_eq (h_pos₂ α hαT' ζ hζW).ne').mp ((hr ζ hj.1).trans h1))
      intro heq_z
      apply h_c; rw [← hr z hz, heq_z, div_self (h_pos₂ α hαT' z (hBT_sub_W j ⟨hz, hj.2⟩)).ne']
    have h_sub : {ζ : ℂ | (ζ, α) ∈ W} ⊆ E₁ :=
      (hW_conn α hαT').subset_left_of_subset_union hE₁_open hE₂_open
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
        (fun ζ hζ ↦ by by_cases h : h₁ α ζ = h₂ α ζ; exacts [Or.inl ⟨hζ, h⟩, Or.inr ⟨hζ, h⟩])
        ⟨b₀ α, hb₀ α hαT', hb₀ α hαT', (hh₁_norm α hαT').trans (hh₂_norm α hαT').symm⟩
    exact fun ζ hζ ↦ (h_sub hζ).2
  have hμ_eq_box : ∀ j : ℕ, μ₁.restrict (T_dom ∩ T j) = μ₂.restrict (T_dom ∩ T j) := fun j ↦ by
    by_cases hne : (T j).Nonempty
    · obtain ⟨h_dens_eq, -⟩ := h_box j hne
      have hc_mem : c j ∈ B j := (hB_conn j (hT_ne j hne)).2
      let Sj := T_dom ∩ T j
      have hS_meas : MeasurableSet Sj := hT.inter (h_open j).2.1.measurableSet
      have h_ae_c : ∀ᵐ α ∂(μ₁.restrict Sj),
          ENNReal.ofReal (h₁ α (c j)) = ENNReal.ofReal (h₂ α (c j)) := by
        filter_upwards [ae_restrict_of_ae h_ae_eqOn, ae_restrict_mem hS_meas] with α h_eq hαS
        exact congrArg ENNReal.ofReal (h_eq (hBT_sub_W j ⟨hc_mem, hαS.2⟩))
      have h_wd_eq : (μ₁.restrict Sj).withDensity (fun α ↦ ENNReal.ofReal (h₂ α (c j))) =
          (μ₂.restrict Sj).withDensity (fun α ↦ ENNReal.ofReal (h₂ α (c j))) :=
        (withDensity_congr_ae (h_ae_c.mono fun _ h ↦ h.symm)).trans h_dens_eq
      refine measure_eq_of_withDensity_ofReal_eq (S := Sj) ?_ ?_
        (hh₂_meas.comp (measurable_const.prodMk measurable_id)) ?_ h_wd_eq
      · rw [Measure.restrict_apply' hS_meas]; simp
      · rw [Measure.restrict_apply' hS_meas]; simp
      · exact fun α hα ↦ h_pos₂ α hα.1 _ (hBT_sub_W j ⟨hc_mem, hα.2⟩)
    · have hemp : T j = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [hemp]
  have h_eq : μ₁ = μ₂ := by
    let Sj : ℕ → Set ℂ := fun j ↦ T_dom ∩ T j
    have hS_meas : ∀ j, MeasurableSet (Sj j) := fun j ↦ hT.inter (h_open j).2.1.measurableSet
    have hS_cov : T_dom ⊆ ⋃ j : ℕ, Sj j := fun α hα ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hBT_cov.symm ▸ hb₀ α hα)
      exact mem_iUnion.mpr ⟨j, hα, hj.2⟩
    let D := disjointed Sj
    have hD_meas : ∀ j, MeasurableSet (D j) := MeasurableSet.disjointed hS_meas
    have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed Sj
    have hD_cov : (⋃ j, D j) = ⋃ j, Sj j := iUnion_disjointed
    ext A hA
    rw [← measure_inter_add_sdiff A hT, measure_mono_null (sdiff_subset_compl A T_dom) hμ₁,
      add_zero, ← measure_inter_add_sdiff (μ := μ₂) A hT,
      measure_mono_null (sdiff_subset_compl A T_dom) hμ₂, add_zero,
      ← inter_eq_left.mpr ((inter_subset_right.trans hS_cov).trans hD_cov.symm.subset),
      inter_iUnion, measure_iUnion (fun i j hij ↦
        (hD_disj hij).mono inter_subset_right inter_subset_right)
        (fun j ↦ (hA.inter hT).inter (hD_meas j)),
      measure_iUnion (fun i j hij ↦
        (hD_disj hij).mono inter_subset_right inter_subset_right)
        (fun j ↦ (hA.inter hT).inter (hD_meas j))]
    refine tsum_congr fun j ↦ ?_
    have h1 := congrArg (fun m : Measure ℂ ↦ m ((A ∩ T_dom) ∩ D j)) (hμ_eq_box j)
    rw [Measure.restrict_apply ((hA.inter hT).inter (hD_meas j)),
      Measure.restrict_apply ((hA.inter hT).inter (hD_meas j)),
      inter_eq_left.mpr (inter_subset_right.trans (disjointed_subset Sj j))] at h1
    exact h1
  exact ⟨h_eq, h_ae_eqOn⟩

end Papers.arxiv_2011_05909
end
