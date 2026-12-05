module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zuzana Došlá, Serena Matucci, and Pavel Řehák, "Decaying positive global solutions of second order
difference equations with mean curvature operator", arXiv:2011.12048 (v1),
https://arxiv.org/abs/2011.12048, DOI 10.14232/ejqtde.2020.1.72. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Sturm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Continuous Principal Solutions and Linearized Comparison Theory

Admissibility conditions `(C₁)`, `(C₂)`, `(C₃)` (Eq. (27)), the continuous Kneser BVP
Eq. (P), integral characterization of principal solutions, Banach tail contraction, and
normalized principal solutions for Section 5 of Došlá–Matucci–Řehák (`arXiv:2011.12048`).

## Main declarations

- `Papers.arxiv_2011_12048.IsContAdmissibleA`, `Papers.arxiv_2011_12048.contTailInt`,
  `Papers.arxiv_2011_12048.IsContAdmissibleB`, `Papers.arxiv_2011_12048.IsContAdmissibleF`,
  `Papers.arxiv_2011_12048.contAlpha`, `Papers.arxiv_2011_12048.contSupRatio`
- `Papers.arxiv_2011_12048.IsContMeanCurvBVP`, `Papers.arxiv_2011_12048.IsContLinearODESol`,
  `Papers.arxiv_2011_12048.IsPrincipalSol`,
  `Papers.arxiv_2011_12048.isPrincipalSol_iff_not_integrableOn`,
  `Papers.arxiv_2011_12048.isPrincipalSol_contTailInt`,
  `Papers.arxiv_2011_12048.isPrincipalSol_sq_inv`,
  `Papers.arxiv_2011_12048.exists_isPrincipalSol_of_majorant`
- `Papers.arxiv_2011_12048.exists_normalized_principal_sol`,
  `Papers.arxiv_2011_12048.eq_of_normalized_principal_sol`

## Source correspondence

- `main.tex`, Section 5 (lines 829–891):
  Eq. (P), `(C₁)`–`(C₃)` (Eq. (27)), principal solutions, and linearized comparison.
-/

public section

open Filter MeasureTheory Set Topology
open scoped intervalIntegral

namespace Papers.arxiv_2011_12048

/-! ### 1. Continuous Kneser BVP, Admissibility Conditions, and Principal Solutions -/

/-- Condition `(C₁)` for the continuous BVP. -/
def IsContAdmissibleA (a : ℝ → ℝ) : Prop :=
  ContinuousOn a (Ici (1 : ℝ)) ∧ (∀ t ≥ (1 : ℝ), 0 < a t) ∧
    IntegrableOn (fun s ↦ (a s)⁻¹) (Ici (1 : ℝ))

/-- Definitional unfolding of `IsContAdmissibleA`. -/
theorem isContAdmissibleA_def (a : ℝ → ℝ) :
    IsContAdmissibleA a = (ContinuousOn a (Ici (1 : ℝ)) ∧ (∀ t ≥ (1 : ℝ), 0 < a t) ∧
      IntegrableOn (fun s ↦ (a s)⁻¹) (Ici (1 : ℝ))) := by rfl

/-- Characterization of `IsContAdmissibleA`. -/
@[simp, grind =]
theorem isContAdmissibleA_iff {a : ℝ → ℝ} :
    IsContAdmissibleA a ↔ ContinuousOn a (Ici (1 : ℝ)) ∧ (∀ t ≥ (1 : ℝ), 0 < a t) ∧
      IntegrableOn (fun s ↦ (a s)⁻¹) (Ici (1 : ℝ)) := by rfl

/-- Tail integral `A(t) = ∫_t^∞ (1 / a(s)) ds`. -/
noncomputable def contTailInt (a : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Ici t, (a s)⁻¹

/-- Definitional unfolding of `contTailInt`. -/
theorem contTailInt_def (a : ℝ → ℝ) : contTailInt a = fun t ↦ ∫ s in Ici t, (a s)⁻¹ := by rfl

/-- Pointwise evaluation of `contTailInt`. -/
@[simp, grind =]
theorem contTailInt_apply (a : ℝ → ℝ) (t : ℝ) : contTailInt a t = ∫ s in Ici t, (a s)⁻¹ := by rfl

/-- Condition `(C₂)` for the continuous BVP. -/
def IsContAdmissibleB (a b : ℝ → ℝ) : Prop :=
  ContinuousOn b (Ici (1 : ℝ)) ∧ (∀ t ≥ (1 : ℝ), 0 ≤ b t) ∧
    IntegrableOn (fun t ↦ b t * contTailInt a t) (Ici (1 : ℝ))

/-- Definitional unfolding of `IsContAdmissibleB`. -/
theorem isContAdmissibleB_def (a b : ℝ → ℝ) :
    IsContAdmissibleB a b = (ContinuousOn b (Ici (1 : ℝ)) ∧ (∀ t ≥ (1 : ℝ), 0 ≤ b t) ∧
      IntegrableOn (fun t ↦ b t * contTailInt a t) (Ici (1 : ℝ))) := by rfl

/-- Characterization of `IsContAdmissibleB`. -/
@[simp, grind =]
theorem isContAdmissibleB_iff {a b : ℝ → ℝ} :
    IsContAdmissibleB a b ↔ ContinuousOn b (Ici (1 : ℝ)) ∧ (∀ t ≥ (1 : ℝ), 0 ≤ b t) ∧
      IntegrableOn (fun t ↦ b t * contTailInt a t) (Ici (1 : ℝ)) := by rfl

/-- Condition `(C₃)` (Eq. (27)) for the continuous BVP. -/
def IsContAdmissibleF (F : ℝ → ℝ) : Prop :=
  Continuous F ∧ (∀ u : ℝ, u ≠ 0 → 0 < F u * u) ∧
    IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun u ↦ F u / u)

/-- Definitional unfolding of `IsContAdmissibleF`. -/
theorem isContAdmissibleF_def (F : ℝ → ℝ) :
    IsContAdmissibleF F = (Continuous F ∧ (∀ u : ℝ, u ≠ 0 → 0 < F u * u) ∧
      IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun u ↦ F u / u)) := by rfl

/-- The constant `α = inf_{t ≥ 1} a(t) A(t)` in Theorem 4. -/
noncomputable def contAlpha (a : ℝ → ℝ) : ℝ :=
  sInf ((fun t ↦ a t * contTailInt a t) '' Ici (1 : ℝ))

/-- Definitional unfolding of `contAlpha`. -/
theorem contAlpha_def (a : ℝ → ℝ) :
    contAlpha a = sInf ((fun t ↦ a t * contTailInt a t) '' Ici (1 : ℝ)) := by rfl

/-- The constant `L = sup_{u ∈ (0, 1]} F(u) / u` in Theorem 4. -/
noncomputable def contSupRatio (F : ℝ → ℝ) : ℝ := sSup ((fun u ↦ F u / u) '' Ioc (0 : ℝ) 1)

/-- Definitional unfolding of `contSupRatio`. -/
theorem contSupRatio_def (F : ℝ → ℝ) :
    contSupRatio F = sSup ((fun u ↦ F u / u) '' Ioc (0 : ℝ) 1) := by rfl

/-- The continuous Kneser boundary value problem Eq. (P) with Euclidean mean curvature
operator on `[1, ∞)`. -/
def IsContMeanCurvBVP (a b F x : ℝ → ℝ) : Prop :=
  (∃ x' : ℝ → ℝ,
    (∀ t ≥ (1 : ℝ), HasDerivWithinAt x (x' t) (Ici 1) t) ∧
    (∀ t ≥ (1 : ℝ),
      HasDerivWithinAt (fun s ↦ a s * (x' s / Real.sqrt (1 + x' s ^ 2)))
        (-(b t * F (x t))) (Ici 1) t) ∧
    (∀ t ≥ (1 : ℝ), x' t ≤ 0)) ∧
  x 1 = 1 ∧ (∀ t ≥ (1 : ℝ), 0 < x t) ∧ Tendsto x atTop (𝓝 0)

/-- Definitional unfolding of `IsContMeanCurvBVP`. -/
theorem isContMeanCurvBVP_def (a b F x : ℝ → ℝ) :
    IsContMeanCurvBVP a b F x = ((∃ x' : ℝ → ℝ,
      (∀ t ≥ (1 : ℝ), HasDerivWithinAt x (x' t) (Ici 1) t) ∧
      (∀ t ≥ (1 : ℝ),
        HasDerivWithinAt (fun s ↦ a s * (x' s / Real.sqrt (1 + x' s ^ 2)))
          (-(b t * F (x t))) (Ici 1) t) ∧
      (∀ t ≥ (1 : ℝ), x' t ≤ 0)) ∧
      x 1 = 1 ∧ (∀ t ≥ (1 : ℝ), 0 < x t) ∧ Tendsto x atTop (𝓝 0)) := by rfl

/-- Characterization of `IsContMeanCurvBVP`. -/
@[simp, grind =]
theorem isContMeanCurvBVP_iff {a b F x : ℝ → ℝ} :
    IsContMeanCurvBVP a b F x ↔ (∃ x' : ℝ → ℝ,
      (∀ t ≥ (1 : ℝ), HasDerivWithinAt x (x' t) (Ici 1) t) ∧
      (∀ t ≥ (1 : ℝ),
        HasDerivWithinAt (fun s ↦ a s * (x' s / Real.sqrt (1 + x' s ^ 2)))
          (-(b t * F (x t))) (Ici 1) t) ∧
      (∀ t ≥ (1 : ℝ), x' t ≤ 0)) ∧
      x 1 = 1 ∧ (∀ t ≥ (1 : ℝ), 0 < x t) ∧ Tendsto x atTop (𝓝 0) := by rfl

/-- A solution `z` of `(a(t) z'(t))' + q(t) z(t) = 0` on `[1, ∞)`. -/
def IsContLinearODESol (a q z : ℝ → ℝ) : Prop :=
  ∃ z' : ℝ → ℝ,
    (∀ t ≥ (1 : ℝ), HasDerivWithinAt z (z' t) (Ici 1) t) ∧
    (∀ t ≥ (1 : ℝ), HasDerivWithinAt (fun s ↦ a s * z' s) (-(q t * z t)) (Ici 1) t)

/-- Definitional unfolding of `IsContLinearODESol`. -/
theorem isContLinearODESol_def (a q z : ℝ → ℝ) :
    IsContLinearODESol a q z = (∃ z' : ℝ → ℝ,
      (∀ t ≥ (1 : ℝ), HasDerivWithinAt z (z' t) (Ici 1) t) ∧
      (∀ t ≥ (1 : ℝ), HasDerivWithinAt (fun s ↦ a s * z' s) (-(q t * z t)) (Ici 1) t)) := by rfl

/-- Characterization of `IsContLinearODESol`. -/
@[simp, grind =]
theorem isContLinearODESol_iff {a q z : ℝ → ℝ} :
    IsContLinearODESol a q z ↔ ∃ z' : ℝ → ℝ,
      (∀ t ≥ (1 : ℝ), HasDerivWithinAt z (z' t) (Ici 1) t) ∧
      (∀ t ≥ (1 : ℝ), HasDerivWithinAt (fun s ↦ a s * z' s) (-(q t * z t)) (Ici 1) t) := by rfl

/-- A principal solution `z` of `(a(t) z'(t))' + q(t) z(t) = 0` on `[1, ∞)`. -/
def IsPrincipalSol (a q z : ℝ → ℝ) : Prop :=
  IsContLinearODESol a q z ∧ (∃ T ≥ (1 : ℝ), ∀ t ≥ T, z t ≠ 0) ∧
    ∀ y, IsContLinearODESol a q y →
      (∀ c₁ c₂ : ℝ, (∀ t ≥ (1 : ℝ), c₁ * z t + c₂ * y t = 0) → c₁ = 0 ∧ c₂ = 0) →
      Tendsto (fun t ↦ z t / y t) atTop (𝓝 0)

/-- Definitional unfolding of `IsPrincipalSol`. -/
theorem isPrincipalSol_def (a q z : ℝ → ℝ) :
    IsPrincipalSol a q z = (IsContLinearODESol a q z ∧ (∃ T ≥ (1 : ℝ), ∀ t ≥ T, z t ≠ 0) ∧
      ∀ y, IsContLinearODESol a q y →
        (∀ c₁ c₂ : ℝ, (∀ t ≥ (1 : ℝ), c₁ * z t + c₂ * y t = 0) → c₁ = 0 ∧ c₂ = 0) →
        Tendsto (fun t ↦ z t / y t) atTop (𝓝 0)) := by rfl

/-- Characterization of `IsPrincipalSol`. -/
@[simp, grind =]
theorem isPrincipalSol_iff {a q z : ℝ → ℝ} :
    IsPrincipalSol a q z ↔ IsContLinearODESol a q z ∧ (∃ T ≥ (1 : ℝ), ∀ t ≥ T, z t ≠ 0) ∧
      ∀ y, IsContLinearODESol a q y →
        (∀ c₁ c₂ : ℝ, (∀ t ≥ (1 : ℝ), c₁ * z t + c₂ * y t = 0) → c₁ = 0 ∧ c₂ = 0) →
        Tendsto (fun t ↦ z t / y t) atTop (𝓝 0) := by rfl

/-! ### 2. Basic Properties of `contTailInt`, `contSupRatio`, and `contAlpha` -/

section BasicProps

private lemma hasDerivWithinAt_integral_Icc {c d : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc c d)) {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc c d) (ht : t ∈ Icc c d) :
    HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (Icc c d) t := by
  have : Fact (t ∈ Icc c d) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hg.mono (ordConnected_Icc.uIcc_subset ht₀ ht)).intervalIntegrable
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

/-- Within-ray derivative of `u ↦ ∫ s in t₀..u, g s` on `[c, ∞)`. -/
theorem hasDerivWithinAt_integral_Ici {c : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici c)) {t₀ t : ℝ} (ht₀ : c ≤ t₀) (ht : c ≤ t) :
    HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (Ici c) t := by
  set R := max t₀ t + 1
  have htR : t < R := by linarith [le_max_right t₀ t]
  exact (hasDerivWithinAt_integral_Icc (hg.mono Icc_subset_Ici_self)
    ⟨ht₀, by linarith [le_max_left t₀ t]⟩ ⟨ht, htR.le⟩).mono_of_mem_nhdsWithin <|
    mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, htR, fun s ⟨hs₁, hs₂⟩ ↦ ⟨hs₂, hs₁.le⟩⟩

/-- Derivative of `contTailInt a` on `[1, ∞)` equals `-(a t)⁻¹`. -/
theorem hasDerivWithinAt_contTailInt {a : ℝ → ℝ} (ha : IsContAdmissibleA a)
    {t : ℝ} (ht : 1 ≤ t) : HasDerivWithinAt (contTailInt a) (-(a t)⁻¹) (Ici 1) t := by
  have hcont_inv : ContinuousOn (fun s ↦ (a s)⁻¹) (Ici 1) :=
    ha.1.inv₀ fun s hs ↦ (ha.2.1 s hs).ne'
  have hsplit : ∀ r ∈ Ici (1 : ℝ),
      contTailInt a r = contTailInt a 1 - ∫ s in (1 : ℝ)..r, (a s)⁻¹ := fun r hr ↦ by
    have hsum : ∫ s in Ioi (1 : ℝ), (a s)⁻¹ =
        (∫ s in Ioc (1 : ℝ) r, (a s)⁻¹) + ∫ s in Ioi r, (a s)⁻¹ := by
      rw [← Ioc_union_Ioi_eq_Ioi hr, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (ha.2.2.mono_set fun s hs ↦ hs.1.le) (ha.2.2.mono_set fun s hs ↦ hr.trans hs.le)]
    rw [contTailInt, contTailInt, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
      intervalIntegral.integral_of_le hr]; linarith
  exact ((hasDerivWithinAt_const t (Ici 1) (contTailInt a 1)).sub
    (hasDerivWithinAt_integral_Ici hcont_inv le_rfl ht)).congr_deriv (by ring)
    |>.congr hsplit (hsplit t ht)

/-- Strict positivity of `contTailInt a t` for `t ≥ 1`. -/
theorem contTailInt_pos {a : ℝ → ℝ} (ha : IsContAdmissibleA a) {t : ℝ} (ht : 1 ≤ t) :
    0 < contTailInt a t := by
  rw [contTailInt, integral_Ici_eq_integral_Ioi]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : t < s) ↦
      inv_nonneg.mpr (ha.2.1 s (ht.trans hs.le)).le)
    (ha.2.2.mono_set fun s (hs : t < s) ↦ ht.trans hs.le)).mpr ?_
  have hsub : Ioi t ⊆ Function.support (fun s ↦ (a s)⁻¹) ∩ Ioi t :=
    fun s hs ↦ ⟨inv_ne_zero (ha.2.1 s (ht.trans hs.le)).ne', hs⟩
  exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono hsub)

/-- `contTailInt a` is antitone on `[1, ∞)`. -/
theorem contTailInt_antitone {a : ℝ → ℝ} (ha : IsContAdmissibleA a) :
    AntitoneOn (contTailInt a) (Ici (1 : ℝ)) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
    (fun _ ht ↦ (hasDerivWithinAt_contTailInt ha ht).continuousWithinAt)
    (fun _ ht ↦ (hasDerivWithinAt_contTailInt ha (interior_subset ht)).mono interior_subset)
    fun t ht ↦ neg_nonpos.mpr (inv_nonneg.mpr (ha.2.1 t (interior_subset ht)).le)

/-- `contTailInt a t → 0` as `t → ∞`. -/
theorem tendsto_contTailInt_zero {a : ℝ → ℝ} (_ha : IsContAdmissibleA a) :
    Tendsto (contTailInt a) atTop (𝓝 0) :=
  tendsto_integral_Ici_zero (f := fun s ↦ (a s)⁻¹) tendsto_id

/-- Pointwise bound `contAlpha a ≤ a t * contTailInt a t` for `t ≥ 1`. -/
theorem contAlpha_le {a : ℝ → ℝ} (ha : IsContAdmissibleA a) {t : ℝ} (ht : 1 ≤ t) :
    contAlpha a ≤ a t * contTailInt a t :=
  csInf_le ⟨0, by
      rintro _ ⟨s, hs, rfl⟩; exact mul_nonneg (ha.2.1 s hs).le (contTailInt_pos ha hs).le⟩
    ⟨t, ht, rfl⟩

/-- Under `(C₃)`, `F(u) / u` is bounded above on `(0, 1]`. -/
theorem contSupRatio_bddAbove {F : ℝ → ℝ} (hF : IsContAdmissibleF F) :
    BddAbove ((fun u ↦ F u / u) '' Ioc (0 : ℝ) 1) := by
  rcases hF.2.2 with ⟨M, hM⟩
  rw [eventually_map, eventually_nhdsWithin_iff] at hM
  rcases Metric.mem_nhds_iff.mp hM with ⟨δ, hδ, hball⟩
  set δ' := min (δ / 2) 1
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) zero_lt_one
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn
    (hF.1.continuousOn.div continuousOn_id fun u hu ↦ (hδ'_pos.trans_le hu.1).ne')).bddAbove
  refine ⟨max M M₂, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  by_cases hlt : u < δ'
  · have hmem : u ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
      exact hlt.trans_le ((min_le_left _ _).trans (half_lt_self hδ).le)
    exact (hball hmem hu.1).trans (le_max_left _ _)
  · exact (hM₂ ⟨u, ⟨le_of_not_gt hlt, hu.2⟩, rfl⟩).trans (le_max_right _ _)

/-- Explicit characterization of `IsContAdmissibleF` with `∃ M, ∀ᶠ u in 𝓝[>] 0, F u / u ≤ M`. -/
@[simp, grind =]
theorem isContAdmissibleF_iff {F : ℝ → ℝ} :
    IsContAdmissibleF F ↔ Continuous F ∧ (∀ u : ℝ, u ≠ 0 → 0 < F u * u) ∧
      (∃ M : ℝ, ∀ᶠ u in 𝓝[>] (0 : ℝ), F u / u ≤ M) := by
  simp [IsContAdmissibleF, IsBoundedUnder, IsBounded, eventually_map]

/-- Strict positivity of `L = contSupRatio F` under `(C₃)`. -/
theorem contSupRatio_pos {F : ℝ → ℝ} (hF : IsContAdmissibleF F) : 0 < contSupRatio F :=
  (by simpa using hF.2.1 1 one_ne_zero : 0 < F 1 / 1).trans_le
    (le_csSup (contSupRatio_bddAbove hF) ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩)

/-- Bound `F u / u ≤ contSupRatio F` for `u ∈ (0, 1]`. -/
theorem div_le_contSupRatio {F : ℝ → ℝ} (hF : IsContAdmissibleF F)
    {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1) : F u / u ≤ contSupRatio F :=
  le_csSup (contSupRatio_bddAbove hF) ⟨u, ⟨hu₀, hu₁⟩, rfl⟩

/-- Linear upper bound `F u ≤ contSupRatio F * u` for `u ∈ (0, 1]`. -/
theorem apply_le_contSupRatio_mul {F : ℝ → ℝ} (hF : IsContAdmissibleF F)
    {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1) : F u ≤ contSupRatio F * u :=
  (div_le_iff₀ hu₀).mp (div_le_contSupRatio hF hu₀ hu₁)

/-- Positivity `F u > 0` for `u > 0` under `(C₃)`. -/
theorem apply_pos_of_pos {F : ℝ → ℝ} (hF : IsContAdmissibleF F) {u : ℝ} (hu : 0 < u) :
    0 < F u := by have := hF.2.1 u hu.ne'; nlinarith

end BasicProps

/-! ### 3. Global Linear ODEs, Sturm–Liouville Helpers, and Principal Solution Characterization -/

section LinearODETheory

/-- Construct a global Sturm–Liouville solution `(u, u₁)` of `(r u')' + p u = 0` on `[1, ∞)` with
initial condition `(u t₀, u₁ t₀) = (y₀, y₁)` at `t₀ ≥ 1`, by gluing `ODE.nonautFlow` on `[1, N]`. -/
theorem exists_sturmLiouville_Ici {r p : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Ici (1 : ℝ))) (hr_pos : ∀ t ≥ (1 : ℝ), 0 < r t)
    (hp_cont : ContinuousOn p (Ici (1 : ℝ)))
    {t₀ : ℝ} (ht₀ : 1 ≤ t₀) (y₀ y₁ : ℝ) :
    ∃ u u₁ : ℝ → ℝ, ODE.IsSturmLiouvilleSolOn r p u u₁ (Ici 1) ∧
      u t₀ = y₀ ∧ u₁ t₀ = y₁ := by
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun t v ↦ (v.2 / r t, -(p t * v.1))
  have hF_cont : ∀ R ≥ t₀, ContinuousOn (Function.uncurry F) (Icc 1 R ×ˢ univ) := fun R _ ↦
    ((continuous_snd.comp continuous_snd).continuousOn.div
      (hr_cont.comp continuousOn_fst fun z (hz : z ∈ Icc 1 R ×ˢ univ) ↦ hz.1.1)
      fun z (hz : z ∈ Icc 1 R ×ˢ univ) ↦ (hr_pos z.1 hz.1.1).ne').prodMk
      (((hp_cont.comp continuousOn_fst fun z (hz : z ∈ Icc 1 R ×ˢ univ) ↦ hz.1.1).mul
        (continuous_fst.comp continuous_snd).continuousOn).neg)
  have hF_lip : ∀ R ≥ t₀, ∃ K : ℝ,
      ∀ t ∈ Icc (1 : ℝ) R, ∀ x y : ℝ × ℝ, ‖F t x - F t y‖ ≤ K * ‖x - y‖ := fun R _ ↦ by
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image_of_continuousOn
      ((hr_cont.mono Icc_subset_Ici_self).inv₀ fun t ht ↦ (hr_pos t ht.1).ne')).bddAbove
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn
      (hp_cont.mono Icc_subset_Ici_self).abs).bddAbove
    refine ⟨max (max M₁ M₂) 0, fun t ht x y ↦ ?_⟩
    have hr_le : |(r t)⁻¹| ≤ max (max M₁ M₂) 0 := by
      rw [abs_of_pos (inv_pos.mpr (hr_pos t ht.1))]
      exact (hM₁ ⟨t, ht, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hp_le : |p t| ≤ max (max M₁ M₂) 0 :=
      (hM₂ ⟨t, ht, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · change |x.2 / r t - y.2 / r t| ≤ _; rw [← sub_div, div_eq_mul_inv, abs_mul, mul_comm]
      exact mul_le_mul hr_le (le_max_right _ _) (abs_nonneg _) (le_max_right _ _)
    · change |-(p t * x.1) - -(p t * y.1)| ≤ _
      rw [show -(p t * x.1) - -(p t * y.1) = -(p t * (x.1 - y.1)) by ring, abs_neg, abs_mul]
      exact mul_le_mul hp_le (le_max_left _ _) (abs_nonneg _) (le_max_right _ _)
  let Rof : ℝ → ℝ := fun t ↦ max t₀ t + 1
  let γ : ℝ → ℝ × ℝ := fun t ↦ ODE.nonautFlow F 1 (Rof t) t₀ (y₀, y₁) t
  have hagree : ∀ {R₁ R₂ : ℝ}, t₀ ≤ R₁ → R₁ ≤ R₂ →
      ∀ t ∈ Icc (1 : ℝ) R₁,
        ODE.nonautFlow F 1 R₁ t₀ (y₀, y₁) t = ODE.nonautFlow F 1 R₂ t₀ (y₀, y₁) t := by
    intro R₁ R₂ hR₁ hR₁₂ t ht
    obtain ⟨K₁, hK₁⟩ := hF_lip R₁ hR₁; obtain ⟨K₂, hK₂⟩ := hF_lip R₂ (hR₁.trans hR₁₂)
    have ht₀_2 : t₀ ∈ Icc 1 R₂ := ⟨ht₀, hR₁.trans hR₁₂⟩
    have hsub : Icc (1 : ℝ) R₁ ⊆ Icc 1 R₂ := Icc_subset_Icc_right hR₁₂
    exact (ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨ht₀, hR₁⟩ (hF_cont R₁ hR₁) hK₁
      ((ODE.continuousOn_nonautFlow ht₀_2 (hF_cont R₂ (hR₁.trans hR₁₂)) hK₂ (y₀, y₁)).mono hsub)
      (ODE.nonautFlow_init F ht₀_2 (y₀, y₁))
      (fun s hs ↦ (ODE.hasDerivWithinAt_nonautFlow ht₀_2 (hF_cont R₂ (hR₁.trans hR₁₂)) hK₂
        (y₀, y₁) (hsub hs)).mono hsub) ht).symm
  have hγ_eq : ∀ {R : ℝ}, t₀ ≤ R → ∀ t ∈ Icc (1 : ℝ) R,
      γ t = ODE.nonautFlow F 1 R t₀ (y₀, y₁) t := fun {R} hR t ht ↦
    (le_total (Rof t) R).elim
      (fun hle ↦ hagree (by dsimp [Rof]; linarith [le_max_left t₀ t]) hle t
        ⟨ht.1, by dsimp [Rof]; linarith [le_max_right t₀ t]⟩)
      (fun hle ↦ (hagree hR hle t ht).symm)
  refine ⟨fun t ↦ (γ t).1, fun t ↦ (γ t).2, ?_, ?_, ?_⟩
  · rw [ODE.isSturmLiouvilleSolOn_iff]; intro t ht
    set R := max t₀ t + 1
    have hR : t₀ ≤ R := by linarith [le_max_left t₀ t]
    have htR : t < R := by linarith [le_max_right t₀ t]
    obtain ⟨K, hK⟩ := hF_lip R hR
    have hderiv_Icc := ODE.hasDerivWithinAt_nonautFlow ⟨ht₀, hR⟩ (hF_cont R hR) hK (y₀, y₁)
      ⟨ht, htR.le⟩
    have hnhds : Icc (1 : ℝ) R ∈ 𝓝[Ici 1] t :=
      mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, htR, fun s ⟨hs₁, hs₂⟩ ↦ ⟨hs₂, hs₁.le⟩⟩
    have hderiv_Ici : HasDerivWithinAt γ (F t (γ t)) (Ici 1) t := by
      have h1 := hderiv_Icc.mono_of_mem_nhdsWithin hnhds
      rw [← hγ_eq hR t ⟨ht, htR.le⟩] at h1
      exact h1.congr_of_eventuallyEq (by filter_upwards [hnhds] with s hs using hγ_eq hR s hs)
        (hγ_eq hR t ⟨ht, htR.le⟩)
    exact ⟨hr_pos t ht,
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivWithinAt t hderiv_Ici,
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivWithinAt t hderiv_Ici⟩
  · simpa [ODE.nonautFlow_init F ⟨ht₀, le_rfl⟩] using
      congrArg Prod.fst (hγ_eq le_rfl t₀ ⟨ht₀, le_rfl⟩)
  · simpa [ODE.nonautFlow_init F ⟨ht₀, le_rfl⟩] using
      congrArg Prod.snd (hγ_eq le_rfl t₀ ⟨ht₀, le_rfl⟩)

/-- Uniqueness of Sturm–Liouville solutions on `[1, ∞)` with matching initial data at `t₀ ≥ 1`. -/
theorem eq_on_Ici_of_isSturmLiouvilleSolOn {r p u u₁ v v₁ : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Ici (1 : ℝ))) (hp_cont : ContinuousOn p (Ici (1 : ℝ)))
    (hu : ODE.IsSturmLiouvilleSolOn r p u u₁ (Ici 1))
    (hv : ODE.IsSturmLiouvilleSolOn r p v v₁ (Ici 1))
    {t₀ : ℝ} (ht₀ : 1 ≤ t₀) (h0 : u t₀ = v t₀) (h1 : u₁ t₀ = v₁ t₀) :
    ∀ t ≥ (1 : ℝ), u t = v t ∧ u₁ t = v₁ t := fun t ht ↦ by
  set R := max t₀ t
  have hsub : Icc (1 : ℝ) R ⊆ Ici 1 := Icc_subset_Ici_self
  exact ODE.eq_on_Icc_of_isSturmLiouvilleSolOn (hr_cont.mono hsub) (hp_cont.mono hsub)
    (hu.mono hsub) (hv.mono hsub) ⟨ht₀, le_max_left _ _⟩ h0 h1 t ⟨ht, le_max_right _ _⟩

/-- Convert `IsContLinearODESol` to `ODE.IsSturmLiouvilleSolOn` on `[1, ∞)`. -/
theorem isContLinearODESol_iff_sturm {a q z : ℝ → ℝ} (ha : ∀ t ≥ (1 : ℝ), 0 < a t) :
    IsContLinearODESol a q z ↔ ∃ z₁ : ℝ → ℝ, ODE.IsSturmLiouvilleSolOn a q z z₁ (Ici 1) := by
  refine ⟨fun ⟨z', hz', haz'⟩ ↦ ⟨fun t ↦ a t * z' t, ODE.isSturmLiouvilleSolOn_iff.mpr fun t ht ↦
    ⟨ha t ht, by simpa [mul_div_cancel_left₀ _ (ha t ht).ne'] using hz' t ht, haz' t ht⟩⟩,
    fun ⟨z₁, hz⟩ ↦ ⟨fun t ↦ z₁ t / a t, fun t ht ↦ hz.hasDerivWithinAt_left ht, fun t ht ↦
      (hz.hasDerivWithinAt_right ht).congr (fun s hs ↦ mul_div_cancel₀ (z₁ s) (ha s hs).ne')
        (mul_div_cancel₀ (z₁ t) (ha t ht).ne')⟩⟩

private lemma hasDerivWithinAt_div_of_sturm {r p u u₁ v v₁ : ℝ → ℝ} {S : Set ℝ}
    (hu : ODE.IsSturmLiouvilleSolOn r p u u₁ S) (hv : ODE.IsSturmLiouvilleSolOn r p v v₁ S)
    {t : ℝ} (ht : t ∈ S) (hut : u t ≠ 0) :
    HasDerivWithinAt (fun s ↦ v s / u s)
      (TauCeti.scalarWronskian u u₁ v v₁ t / (r t * u t ^ 2)) S t := by
  refine ((hv.hasDerivWithinAt_left ht).div (hu.hasDerivWithinAt_left ht) hut).congr_deriv ?_
  rw [TauCeti.scalarWronskian_apply]; field_simp [hu.ne_zero_weight ht, hut]

private lemma div_eq_add_wronskian_integral {r p u u₁ v v₁ : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Ici (1 : ℝ)))
    (hu : ODE.IsSturmLiouvilleSolOn r p u u₁ (Ici 1))
    (hv : ODE.IsSturmLiouvilleSolOn r p v v₁ (Ici 1))
    {T t : ℝ} (hT : 1 ≤ T) (hTt : T ≤ t) (hu_ne : ∀ s ≥ T, u s ≠ 0) :
    v t / u t = v T / u T +
      TauCeti.scalarWronskian u u₁ v v₁ T * ∫ s in T..t, (r s * u s ^ 2)⁻¹ := by
  have hsub : Icc T t ⊆ Ici 1 := fun s hs ↦ hT.trans hs.1
  have hcont_inv : ContinuousOn (fun s ↦ (r s * u s ^ 2)⁻¹) (Icc T t) :=
    ((hr_cont.mono hsub).mul ((hu.continuousOn_left.mono hsub).pow 2)).inv₀ fun s hs ↦
      mul_ne_zero (hu.ne_zero_weight (hsub hs)) (pow_ne_zero 2 (hu_ne s hs.1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTt
    ((hv.continuousOn_left.mono hsub).div (hu.continuousOn_left.mono hsub) fun s hs ↦ hu_ne s hs.1)
    (fun s hs ↦ by
      have hd := (hasDerivWithinAt_div_of_sturm hu hv (hT.trans hs.1.le)
        (hu_ne s hs.1.le)).hasDerivAt (Ici_mem_nhds (hT.trans_lt hs.1))
      rw [hu.scalarWronskian_eq hv ordConnected_Ici hT (hT.trans hs.1.le), div_eq_mul_inv] at hd
      exact hd)
    ((hcont_inv.const_mul _).intervalIntegrable_of_Icc hTt)
  rw [intervalIntegral.integral_const_mul, Pi.div_apply, Pi.div_apply] at hftc; linarith

/-- Integral characterization of principal solutions: a nonvanishing solution `z` on `[T, ∞)` is a
principal solution of `(a z')' + q z = 0` on `[1, ∞)` if and only if
`∫_T^∞ (a(t) z(t)²)⁻¹ dt = ∞`. -/
theorem isPrincipalSol_iff_not_integrableOn {a q z : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Ici (1 : ℝ))) (ha_pos : ∀ t ≥ (1 : ℝ), 0 < a t)
    (hq_cont : ContinuousOn q (Ici (1 : ℝ)))
    (hz_sol : IsContLinearODESol a q z) {T : ℝ} (hT : 1 ≤ T) (hz_ne : ∀ t ≥ T, z t ≠ 0) :
    IsPrincipalSol a q z ↔ ¬ IntegrableOn (fun t ↦ (a t * z t ^ 2)⁻¹) (Ici T) := by
  obtain ⟨z₁, hz⟩ := (isContLinearODESol_iff_sturm ha_pos).mp hz_sol
  have hnonneg : ∀ t ≥ T, 0 ≤ (a t * z t ^ 2)⁻¹ := fun t ht ↦
    inv_nonneg.mpr (mul_nonneg (ha_pos t (hT.trans ht)).le (sq_nonneg _))
  have hcont_inv : ContinuousOn (fun t ↦ (a t * z t ^ 2)⁻¹) (Ici T) :=
    ((ha_cont.mono (Ici_subset_Ici.mpr hT)).mul
      ((hz.continuousOn_left.mono (Ici_subset_Ici.mpr hT)).pow 2)).inv₀ fun t ht ↦
      mul_ne_zero (ha_pos t (hT.trans ht)).ne' (pow_ne_zero 2 (hz_ne t ht))
  constructor
  · intro hprinc hint
    obtain ⟨v, v₁, hv, hvT, hv₁T⟩ := exists_sturmLiouville_Ici ha_cont ha_pos hq_cont hT 0 1
    have hv_sol : IsContLinearODESol a q v := (isContLinearODESol_iff_sturm ha_pos).mpr ⟨v₁, hv⟩
    have hWT : TauCeti.scalarWronskian z z₁ v v₁ T = z T := by
      simp [TauCeti.scalarWronskian_apply, hvT, hv₁T]
    have hlin : ∀ c₁ c₂ : ℝ, (∀ t ≥ (1 : ℝ), c₁ * z t + c₂ * v t = 0) → c₁ = 0 ∧ c₂ = 0 := by
      intro c₁ c₂ hcomb
      have hc₁ : c₁ = 0 := (mul_eq_zero.mp (by simpa [hvT] using hcomb T hT)).resolve_right
        (hz_ne T le_rfl)
      subst hc₁; by_contra hne
      have hv0 : ∀ t ≥ (1 : ℝ), v t = 0 := fun t ht ↦
        (mul_eq_zero.mp (by simpa using hcomb t ht)).resolve_left fun h ↦ hne ⟨rfl, h⟩
      have huniq := (uniqueDiffOn_Ici 1 T hT).eq_deriv _ (hv.hasDerivWithinAt_left hT)
        ((hasDerivWithinAt_const T (Ici 1) (0 : ℝ)).congr (fun s hs ↦ hv0 s hs) (hv0 T hT))
      rw [hv₁T, one_div] at huniq; exact (inv_pos.mpr (ha_pos T hT)).ne' huniq
    have hvu_lim : Tendsto (fun t ↦ v t / z t) atTop
        (𝓝 (z T * ∫ s in Ioi T, (a s * z s ^ 2)⁻¹)) := by
      refine ((intervalIntegral_tendsto_integral_Ioi T (hint.mono_set Ioi_subset_Ici_self)
        tendsto_id).const_mul (z T)).congr' ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      have hdiv := div_eq_add_wronskian_integral ha_cont hz hv hT ht hz_ne
      rw [hvT, zero_div, zero_add, hWT] at hdiv; exact hdiv.symm
    have hprod : Tendsto (fun t ↦ (z t / v t) * (v t / z t)) atTop (𝓝 0) := by
      simpa using (hprinc.2.2 v hv_sol hlin).mul hvu_lim
    have hI_pos : 0 < ∫ s in Ioi T, (a s * z s ^ 2)⁻¹ :=
      (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hnonneg s hs.le)
        (hint.mono_set Ioi_subset_Ici_self)).mpr <|
      lt_of_lt_of_le (by simp [Real.volume_Ioi])
        (measure_mono (s := Ioi T) fun s hs ↦
          ⟨inv_ne_zero (mul_ne_zero (ha_pos s (hT.trans hs.le)).ne'
            (pow_ne_zero 2 (hz_ne s hs.le))), hs⟩)
    have hvev : ∀ᶠ t in atTop, v t ≠ 0 := by
      filter_upwards [hvu_lim.eventually (isOpen_ne.mem_nhds
        (mul_ne_zero (hz_ne T le_rfl) hI_pos.ne')), eventually_ge_atTop T] with t ht _
      exact fun hvt ↦ ht (by simp [hvt])
    have hev1 : (fun t ↦ (z t / v t) * (v t / z t)) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hvev, eventually_ge_atTop T] with t hvt hTt
      field_simp [hvt, hz_ne t hTt]
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' hev1.symm) hprod)
  · intro hnotint
    refine ⟨hz_sol, ⟨T, hT, hz_ne⟩, ?_⟩
    intro y hy_sol hlin
    obtain ⟨y₁, hy⟩ := (isContLinearODESol_iff_sturm ha_pos).mp hy_sol
    have hWT_ne : TauCeti.scalarWronskian z z₁ y y₁ T ≠ 0 := by
      intro hW0; rw [TauCeti.scalarWronskian_apply] at hW0
      set c₁ := -y T; set c₂ := z T
      have hcomb : ∀ t ≥ (1 : ℝ), c₁ * z t + c₂ * y t = 0 := fun t ht ↦ by
        have hsol := (hz.const_mul c₁).add (hy.const_mul c₂)
        exact (eq_on_Ici_of_isSturmLiouvilleSolOn ha_cont hq_cont hsol
          (ODE.isSturmLiouvilleSolOn_zero ha_pos) hT (by dsimp [c₁, c₂]; ring)
          (by dsimp [c₁, c₂]; linarith) t ht).1
      exact hz_ne T le_rfl (hlin c₁ c₂ hcomb).2
    have hI_atTop : Tendsto (fun t ↦ ∫ s in T..t, (a s * z s ^ 2)⁻¹) atTop atTop := by
      rw [tendsto_atTop]; intro M; by_contra hnot; rw [Filter.not_eventually] at hnot
      have hle : ∀ t ≥ T, ∫ s in T..t, (a s * z s ^ 2)⁻¹ ≤ M := fun t ht ↦ by
        obtain ⟨R, hRt, hRM⟩ := Filter.frequently_atTop.mp hnot t
        rw [intervalIntegral.integral_of_le ht]
        exact (setIntegral_mono_set
          ((hcont_inv.mono (Icc_subset_Ici_self : Icc T R ⊆ Ici T)).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hnonneg s hs.1.le)
          (Eventually.of_forall (Ioc_subset_Ioc_right hRt))).trans
          (by rw [← intervalIntegral.integral_of_le (ht.trans hRt)]; exact le_of_not_ge hRM)
      have hint : IntegrableOn (fun s ↦ (a s * z s ^ 2)⁻¹) (Ioi T) := by
        refine integrableOn_Ioi_of_intervalIntegral_norm_bounded M T
          (fun t ↦ (hcont_inv.mono
            (Icc_subset_Ici_self : Icc T t ⊆ Ici T)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          tendsto_id ?_
        filter_upwards [eventually_ge_atTop T] with t ht
        change ∫ s in T..t, ‖(a s * z s ^ 2)⁻¹‖ ≤ M
        rw [intervalIntegral.integral_of_le ht, setIntegral_congr_fun measurableSet_Ioc
          fun s hs ↦ Real.norm_of_nonneg (hnonneg s hs.1.le), ← intervalIntegral.integral_of_le ht]
        exact hle t ht
      exact hnotint ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hint)
    have hdiv_eq : ∀ᶠ t in atTop, y t / z t =
        y T / z T + TauCeti.scalarWronskian z z₁ y y₁ T * ∫ s in T..t, (a s * z s ^ 2)⁻¹ :=
      (eventually_ge_atTop T).mono fun t ht ↦
        div_eq_add_wronskian_integral ha_cont hz hy hT ht hz_ne
    have hinv_tend : Tendsto (fun t ↦ (y t / z t)⁻¹) atTop (𝓝 0) := by
      rcases lt_or_gt_of_ne hWT_ne with hneg | hpos
      · exact tendsto_inv_atBot_zero.comp ((tendsto_atBot_add_const_left atTop (y T / z T)
          (hI_atTop.const_mul_atTop_of_neg hneg)).congr' (hdiv_eq.mono fun _ ht ↦ ht.symm))
      · exact tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_left atTop (y T / z T)
          (hI_atTop.const_mul_atTop hpos)).congr' (hdiv_eq.mono fun _ ht ↦ ht.symm))
    exact hinv_tend.congr fun t ↦ inv_div (y t) (z t)

end LinearODETheory

/-! ### 4. Riccati/Sturm Comparison and Tail Contraction for Linearized Equations -/

section LinearizedPrincipal

private lemma riccati_div_le {r p R P u u₁ v v₁ : ℝ → ℝ} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hr_cont : ContinuousOn r (Icc t₀ t₁))
    (hrR : ∀ t ∈ Icc t₀ t₁, R t ≤ r t) (hpP : ∀ t ∈ Icc t₀ t₁, p t ≤ P t)
    (hu : ODE.IsSturmLiouvilleSolOn r p u u₁ (Icc t₀ t₁))
    (hv : ODE.IsSturmLiouvilleSolOn R P v v₁ (Icc t₀ t₁))
    (hu_pos : ∀ t ∈ Icc t₀ t₁, 0 < u t) (hv_pos : ∀ t ∈ Icc t₀ t₁, 0 < v t)
    (hinit : v₁ t₀ / v t₀ ≤ u₁ t₀ / u t₀) :
    ∀ t ∈ Icc t₀ t₁, v₁ t / v t ≤ u₁ t / u t := by
  let q₁ : ℝ → ℝ := fun t ↦ u₁ t / u t; let q₂ : ℝ → ℝ := fun t ↦ v₁ t / v t
  let d : ℝ → ℝ := fun t ↦ q₁ t - q₂ t; let g : ℝ → ℝ := fun t ↦ (q₁ t + q₂ t) / r t
  have hg_cont : ContinuousOn g (Icc t₀ t₁) :=
    ((hu.continuousOn_right.div hu.continuousOn_left fun t ht ↦ (hu_pos t ht).ne').add
      (hv.continuousOn_right.div hv.continuousOn_left fun t ht ↦ (hv_pos t ht).ne')).div
      hr_cont fun t ht ↦ hu.ne_zero_weight ht
  let E : ℝ → ℝ := fun t ↦ Real.exp (∫ s in t₀..t, g s)
  have hE_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt E (g t * E t) (Icc t₀ t₁) t := fun t ht ↦
    ((hasDerivWithinAt_integral_Icc hg_cont ⟨le_rfl, ht₀₁⟩ ht).exp).congr_deriv (by ring)
  have hq₁_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt q₁ (-p t - q₁ t ^ 2 / r t) (Icc t₀ t₁) t := fun t ht ↦ by
    refine ((hu.hasDerivWithinAt_right ht).div (hu.hasDerivWithinAt_left ht)
      (hu_pos t ht).ne').congr_deriv ?_
    dsimp [q₁]; field_simp [(hu_pos t ht).ne', hu.ne_zero_weight ht]
  have hq₂_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt q₂ (-P t - q₂ t ^ 2 / R t) (Icc t₀ t₁) t := fun t ht ↦ by
    refine ((hv.hasDerivWithinAt_right ht).div (hv.hasDerivWithinAt_left ht)
      (hv_pos t ht).ne').congr_deriv ?_
    dsimp [q₂]; field_simp [(hv_pos t ht).ne', hv.ne_zero_weight ht]
  have hprod_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun s ↦ E s * d s)
        (E t * ((P t - p t) + q₂ t ^ 2 * ((R t)⁻¹ - (r t)⁻¹))) (Icc t₀ t₁) t := fun t ht ↦ by
    refine ((hE_deriv t ht).mul ((hq₁_deriv t ht).sub (hq₂_deriv t ht))).congr_deriv ?_
    dsimp [d, g]; field_simp [hu.ne_zero_weight ht, hv.ne_zero_weight ht]; ring
  have hmono : MonotoneOn (fun s ↦ E s * d s) (Icc t₀ t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁)
      (fun t ht ↦ (hprod_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hprod_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
    have hmem : t ∈ Icc t₀ t₁ := interior_subset ht
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg (sub_nonneg.mpr (hpP t hmem))
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (inv_anti₀ (hv.pos_weight hmem) (hrR t hmem)))))
  intro t ht
  have h0 : 0 ≤ E t₀ * d t₀ := mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hinit)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (h0.trans (hmono ⟨le_rfl, ht₀₁⟩ ht ht.1)) (Real.exp_pos _))

/-- Any positive nonincreasing solution `y` of `(r y')' + p y = 0` on `[1, ∞)` with `p ≥ 0`,
`0 < r ≤ a`, `y(t) → 0` satisfies `-y(t) ≤ r(t) y'(t) A(t)` for all `t ≥ 1`. -/
theorem neg_le_quasiDeriv_mul_contTailInt {a r p y y₁ : ℝ → ℝ}
    (ha : IsContAdmissibleA a) (hr_le : ∀ t ≥ (1 : ℝ), r t ≤ a t)
    (hp_nn : ∀ t ≥ (1 : ℝ), 0 ≤ p t)
    (hy : ODE.IsSturmLiouvilleSolOn r p y y₁ (Ici 1))
    (hy_pos : ∀ t ≥ (1 : ℝ), 0 < y t) (hy₁_np : ∀ t ≥ (1 : ℝ), y₁ t ≤ 0)
    (hy_lim : Tendsto y atTop (𝓝 0)) {t : ℝ} (ht : 1 ≤ t) :
    -y t ≤ y₁ t * contTailInt a t := by
  have hy₁_anti : AntitoneOn y₁ (Ici (1 : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1) hy.continuousOn_right
      (fun s hs ↦ (hy.hasDerivWithinAt_right (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ neg_nonpos.mpr (mul_nonneg (hp_nn s (interior_subset hs))
        (hy_pos s (interior_subset hs)).le))
  have hbound : ∀ T ≥ t, y T - y t ≤ y₁ t * ∫ s in t..T, (a s)⁻¹ := fun T hTt ↦ by
    have hcont_inv : ContinuousOn (fun s ↦ (a s)⁻¹) (Ici (1 : ℝ)) :=
      ha.1.inv₀ (fun s hs ↦ (ha.2.1 s hs).ne')
    let g : ℝ → ℝ := fun s ↦ y s - y₁ t * ∫ τ in t..s, (a τ)⁻¹
    have hg_deriv : ∀ s ∈ Icc t T,
        HasDerivWithinAt g (y₁ s / r s - y₁ t * (a s)⁻¹) (Icc t T) s := fun s hs ↦ by
      have hsIci : s ∈ Ici (1 : ℝ) := ht.trans hs.1
      have hsub : Icc t T ⊆ Ici 1 := fun τ hτ ↦ ht.trans hτ.1
      have hI := hasDerivWithinAt_integral_Icc (hcont_inv.mono hsub) ⟨le_rfl, hTt⟩ hs
      exact ((hy.hasDerivWithinAt_left hsIci).mono hsub).sub (hI.const_mul (y₁ t))
    have hg_anti : AntitoneOn g (Icc t T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t T)
        (fun s hs ↦ (hg_deriv s hs).continuousWithinAt)
        (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset) fun s hs ↦ ?_
      have hsIcc : s ∈ Icc t T := interior_subset hs
      have hsIci : s ∈ Ici (1 : ℝ) := ht.trans hsIcc.1
      have h2 : y₁ s / r s ≤ y₁ t / r s :=
        div_le_div_of_nonneg_right (hy₁_anti ht hsIci hsIcc.1) (hy.pos_weight hsIci).le
      have h3 : y₁ t / r s ≤ y₁ t / a s := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_left
          (inv_anti₀ (hy.pos_weight hsIci) (hr_le s hsIci)) (hy₁_np t ht)
      rw [← div_eq_mul_inv]; linarith
    have hgt : g T ≤ g t := hg_anti ⟨le_rfl, hTt⟩ ⟨hTt, le_rfl⟩ hTt
    dsimp [g] at hgt
    rw [intervalIntegral.integral_same, mul_zero, sub_zero] at hgt; linarith
  have hlim_lhs : Tendsto (fun T ↦ y T - y t) atTop (𝓝 (-y t)) := by
    simpa using hy_lim.sub_const (y t)
  have hlim_rhs : Tendsto (fun T ↦ y₁ t * ∫ s in t..T, (a s)⁻¹) atTop
      (𝓝 (y₁ t * contTailInt a t)) := by
    rw [contTailInt, integral_Ici_eq_integral_Ioi]
    exact (intervalIntegral_tendsto_integral_Ioi t
      (ha.2.2.mono_set (fun s hs ↦ ht.trans hs.le)) tendsto_id).const_mul (y₁ t)
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    ((eventually_ge_atTop t).mono fun T hTt ↦ hbound T hTt)

/-- If `z > 0` is nonincreasing and continuous on `[1, ∞)` and `∫_1^∞ (a z²)⁻¹ = ∞` with
`∫_1^∞ a⁻¹ < ∞`, then `z(t) → 0` as `t → ∞`. -/
theorem tendsto_zero_of_not_integrableOn {a z : ℝ → ℝ}
    (ha : IsContAdmissibleA a) (hz_cont : ContinuousOn z (Ici (1 : ℝ)))
    (hz_pos : ∀ t ≥ (1 : ℝ), 0 < z t) (hz_anti : AntitoneOn z (Ici (1 : ℝ)))
    (hnotint : ¬ IntegrableOn (fun t ↦ (a t * z t ^ 2)⁻¹) (Ici (1 : ℝ))) :
    Tendsto z atTop (𝓝 0) := by
  have hbdd : BddBelow (z '' Ici (1 : ℝ)) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hz_pos t ht).le⟩
  set c := sInf (z '' Ici (1 : ℝ))
  have hc_nn : 0 ≤ c := le_csInf ⟨z 1, ⟨1, le_rfl, rfl⟩⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact (hz_pos t ht).le)
  have hc_le : ∀ t ≥ (1 : ℝ), c ≤ z t := fun t ht ↦ csInf_le hbdd ⟨t, ht, rfl⟩
  have hc_zero : c = 0 := by
    by_contra hne
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hne)
    refine hnotint ((ha.2.2.const_mul (c ^ 2)⁻¹).mono'
      (((ha.1.mul (hz_cont.pow 2)).inv₀ fun t ht ↦
        mul_ne_zero (ha.2.1 t ht).ne' (pow_ne_zero 2 (hz_pos t ht).ne')).aestronglyMeasurable
        measurableSet_Ici)
      (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ ?_))
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (ha.2.1 t ht).le (sq_nonneg _))),
      mul_inv, mul_comm (a t)⁻¹]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (sq_pos_of_pos hc_pos) (sq_le_sq' (by linarith [hc_le t ht]) (hc_le t ht)))
      (inv_nonneg.mpr (ha.2.1 t ht).le)
  rw [Metric.tendsto_atTop]; intro ε hε
  have hlt_eps : sInf (z '' Ici (1 : ℝ)) < ε := by
    change c < ε
    rw [hc_zero]
    exact hε
  have hne_img : (z '' Ici (1 : ℝ)).Nonempty := ⟨z 1, 1, le_rfl, rfl⟩
  obtain ⟨_, ⟨T, hT, rfl⟩, hTz⟩ := exists_lt_of_csInf_lt hne_img hlt_eps
  refine ⟨T, fun t hTt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (hz_pos t (hT.trans hTt))]
  exact (hz_anti hT (hT.trans hTt) hTt).trans_lt hTz

/-- Divergence of `∫_T^∞ (r(t) y(t)²)⁻¹` whenever `0 < y(t) ≤ N * A(t)` and `r ≤ a` on `[T, ∞)`. -/
theorem not_integrableOn_of_le_mul_contTailInt {a r y : ℝ → ℝ} {T N : ℝ}
    (ha : IsContAdmissibleA a) (hT : 1 ≤ T) (hN : 0 < N)
    (hr_pos : ∀ t ≥ T, 0 < r t) (hr_le : ∀ t ≥ T, r t ≤ a t)
    (hy_pos : ∀ t ≥ T, 0 < y t) (hy_le : ∀ t ≥ T, y t ≤ N * contTailInt a t) :
    ¬ IntegrableOn (fun t ↦ (r t * y t ^ 2)⁻¹) (Ici T) := by
  intro hint
  have hdom : IntegrableOn (fun t ↦ (N ^ 2)⁻¹ * ((a t)⁻¹ / contTailInt a t ^ 2)) (Ici T) := by
    refine hint.mono' ?_ ?_
    · have h1 : ContinuousOn (fun t ↦ (a t)⁻¹) (Ici T) :=
        (ha.1.mono (Ici_subset_Ici.mpr hT)).inv₀ fun t ht ↦ (ha.2.1 t (hT.trans ht)).ne'
      have h2 : ContinuousOn (contTailInt a) (Ici T) := fun t ht ↦
        (hasDerivWithinAt_contTailInt ha (hT.trans ht)).continuousWithinAt.mono
          (Ici_subset_Ici.mpr hT)
      exact (((h1.div (h2.pow 2) fun t ht ↦
        pow_ne_zero 2 (contTailInt_pos ha (hT.trans ht)).ne').const_mul _).aestronglyMeasurable
        measurableSet_Ici)
    · refine ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ ?_
      have hAt : 0 < contTailInt a t := contTailInt_pos ha (hT.trans ht)
      have hat : 0 < a t := ha.2.1 t (hT.trans ht)
      have hpos1 : 0 ≤ (N ^ 2)⁻¹ * ((a t)⁻¹ / contTailInt a t ^ 2) := by positivity
      rw [Real.norm_of_nonneg hpos1]
      have hsq : y t ^ 2 ≤ N ^ 2 * contTailInt a t ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (hy_pos t ht).le (hy_le t ht) 2
      have hmul : r t * y t ^ 2 ≤ a t * (N ^ 2 * contTailInt a t ^ 2) :=
        mul_le_mul (hr_le t ht) hsq (sq_nonneg _) hat.le
      have hinv := inv_anti₀ (mul_pos (hr_pos t ht) (sq_pos_of_pos (hy_pos t ht))) hmul
      refine le_trans (le_of_eq ?_) hinv
      field_simp [hN.ne', hat.ne', hAt.ne']
  have hdom' : IntegrableOn (fun t ↦ (a t)⁻¹ / contTailInt a t ^ 2) (Ici T) :=
    IntegrableOn.congr_fun (hdom.const_mul (N ^ 2)) (fun t _ ↦ by field_simp [hN.ne'])
      measurableSet_Ici
  have heval : ∀ t ≥ T, ∫ s in T..t, (a s)⁻¹ / contTailInt a s ^ 2 =
      (contTailInt a t)⁻¹ - (contTailInt a T)⁻¹ := fun t ht ↦ by
    have hsub : Icc T t ⊆ Ici 1 := fun s hs ↦ hT.trans hs.1
    have hcontA : ContinuousOn (contTailInt a) (Icc T t) := fun s hs ↦
      (hasDerivWithinAt_contTailInt ha (hsub hs)).continuousWithinAt.mono hsub
    have hcont_f : ContinuousOn (fun s ↦ (a s)⁻¹ / contTailInt a s ^ 2) (Icc T t) :=
      ((ha.1.mono hsub).inv₀ fun s hs ↦ (ha.2.1 s (hsub hs)).ne').div (hcontA.pow 2)
        fun s hs ↦ pow_ne_zero 2 (contTailInt_pos ha (hsub hs)).ne'
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hcontA.inv₀ fun s hs ↦ (contTailInt_pos ha (hsub hs)).ne')
      (fun s hs ↦ (((hasDerivWithinAt_contTailInt ha (hT.trans hs.1.le)).hasDerivAt
        (Ici_mem_nhds (hT.trans_lt hs.1))).inv
        (contTailInt_pos ha (hT.trans hs.1.le)).ne').congr_deriv (by ring))
      (hcont_f.intervalIntegrable_of_Icc ht)
  have hdiv : Tendsto (fun t ↦ (contTailInt a t)⁻¹ - (contTailInt a T)⁻¹) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_contTailInt_zero ha)
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ contTailInt_pos ha ht))).atTop_add
      tendsto_const_nhds
  exact not_tendsto_nhds_of_tendsto_atTop
    (hdiv.congr' ((eventually_ge_atTop T).mono fun t ht ↦ (heval t ht).symm)) _
    (intervalIntegral_tendsto_integral_Ioi T (hdom'.mono_set Ioi_subset_Ici_self) tendsto_id)

/-- For any admissible coefficient `a`, the tail integral `A(t) = ∫_t^∞ a(s)⁻¹ ds` is a
principal solution of `(a(t) z'(t))' = 0` on `[1, ∞)`. -/
theorem isPrincipalSol_contTailInt {a : ℝ → ℝ} (ha : IsContAdmissibleA a) :
    IsPrincipalSol a (fun _ ↦ 0) (contTailInt a) := by
  have hz_sol : IsContLinearODESol a (fun _ ↦ 0) (contTailInt a) := by
    rw [isContLinearODESol_iff]
    refine ⟨fun t ↦ -(a t)⁻¹, fun t ht ↦ hasDerivWithinAt_contTailInt ha ht, fun t ht ↦ ?_⟩
    have hconst : ∀ s ∈ Ici (1 : ℝ), a s * -(a s)⁻¹ = -1 := fun s hs ↦ by
      rw [mul_neg, mul_inv_cancel₀ (ha.2.1 s hs).ne']
    have hd : HasDerivWithinAt (fun s ↦ a s * -(a s)⁻¹) 0 (Ici 1) t :=
      (hasDerivWithinAt_const t (Ici (1 : ℝ)) (-1 : ℝ)).congr hconst (hconst t ht)
    simpa only [zero_mul, neg_zero] using hd
  exact (isPrincipalSol_iff_not_integrableOn ha.1 ha.2.1 continuousOn_const hz_sol le_rfl
    fun t ht ↦ (contTailInt_pos ha ht).ne').mpr
    (not_integrableOn_of_le_mul_contTailInt (N := 1) ha le_rfl one_pos ha.2.1
      (fun _ _ ↦ le_rfl) (fun t ht ↦ contTailInt_pos ha ht) fun t _ ↦ by linarith)

/-- Concrete principal solution: `z(t) = t⁻¹` is a principal solution of `(t² z'(t))' = 0` on
`[1, ∞)`. -/
theorem isPrincipalSol_sq_inv :
    IsPrincipalSol (fun t : ℝ ↦ t ^ 2) (fun _ ↦ 0) (fun t : ℝ ↦ t⁻¹) := by
  have ha_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Ici (1 : ℝ)) := (continuous_pow 2).continuousOn
  have ha_pos : ∀ t ≥ (1 : ℝ), 0 < t ^ 2 := fun t ht ↦ sq_pos_of_pos (zero_lt_one.trans_le ht)
  have hz_sol : IsContLinearODESol (fun t : ℝ ↦ t ^ 2) (fun _ ↦ 0) (fun t : ℝ ↦ t⁻¹) := by
    rw [isContLinearODESol_iff]
    refine ⟨fun t ↦ -(t ^ 2)⁻¹, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact (((hasDerivAt_id t).inv (zero_lt_one.trans_le ht).ne').hasDerivWithinAt
        (s := Ici 1)).congr_deriv (by simp only [id_eq]; ring)
    · have hconst : ∀ s ∈ Ici (1 : ℝ), s ^ 2 * -(s ^ 2)⁻¹ = -1 := fun s hs ↦ by
        rw [mul_neg, mul_inv_cancel₀ (ha_pos s hs).ne']
      have hd : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2 * -(s ^ 2)⁻¹) 0 (Ici 1) t :=
        (hasDerivWithinAt_const t (Ici (1 : ℝ)) (-1 : ℝ)).congr hconst (hconst t ht)
      simpa only [zero_mul, neg_zero] using hd
  refine (isPrincipalSol_iff_not_integrableOn ha_cont ha_pos continuousOn_const hz_sol le_rfl
    fun t ht ↦ inv_ne_zero (zero_lt_one.trans_le ht).ne').mpr fun hint ↦ ?_
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici (1 : ℝ)) :=
    hint.congr_fun (fun t ht ↦ by
      dsimp only; rw [inv_pow, mul_inv_cancel₀ (ha_pos t ht).ne', inv_one]) measurableSet_Ici
  have hdiv : Tendsto (fun t : ℝ ↦ ∫ _ in (1 : ℝ)..t, (1 : ℝ)) atTop atTop := by
    have heq : (fun t : ℝ ↦ ∫ _ in (1 : ℝ)..t, (1 : ℝ)) = fun t : ℝ ↦ t - 1 := by ext t; simp
    rw [heq]; exact tendsto_id.atTop_add tendsto_const_nhds
  exact not_tendsto_nhds_of_tendsto_atTop hdiv _
    (intervalIntegral_tendsto_integral_Ioi 1 (h1.mono_set Ioi_subset_Ici_self) tendsto_id)

/-- Any continuous `r` on `[1, ∞)` with `a(t) / γ ≤ r(t)` (`γ ≥ 1`) inherits `IsContAdmissibleA`. -/
private lemma isContAdmissibleA_of_lo {a r : ℝ → ℝ} {γ : ℝ} (ha : IsContAdmissibleA a)
    (hγ : 1 ≤ γ) (hr_cont : ContinuousOn r (Ici (1 : ℝ)))
    (hr_lo : ∀ t ≥ (1 : ℝ), a t / γ ≤ r t) : IsContAdmissibleA r := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hr_pos : ∀ t ≥ (1 : ℝ), 0 < r t := fun t ht ↦
    (div_pos (ha.2.1 t ht) hγ_pos).trans_le (hr_lo t ht)
  refine ⟨hr_cont, hr_pos, (ha.2.2.const_mul γ).mono' ?_ ?_⟩
  · exact (hr_cont.inv₀ fun t ht ↦ (hr_pos t ht).ne').aestronglyMeasurable measurableSet_Ici
  · refine ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos t ht).le)]
    have h1 := inv_anti₀ (div_pos (ha.2.1 t ht) hγ_pos) (hr_lo t ht)
    rwa [inv_div, div_eq_mul_inv] at h1

/-- Tail Banach contraction on `[T₀, ∞)` for `(r w')' + p w = 0`. -/
private lemma exists_tail_principal_sol {a b r p : ℝ → ℝ} {γ L T₀ : ℝ}
    (ha : IsContAdmissibleA a) (hb : IsContAdmissibleB a b)
    (hγ : 1 ≤ γ) (hL : 0 < L) (hT₀ : 1 ≤ T₀)
    (hsmall : γ * L * ∫ τ in Ici T₀, b τ * contTailInt a τ ≤ 1 / 2)
    (hr_cont : ContinuousOn r (Ici (1 : ℝ)))
    (hr_lo : ∀ t ≥ (1 : ℝ), a t / γ ≤ r t) (hr_hi : ∀ t ≥ (1 : ℝ), r t ≤ a t)
    (hp_cont : ContinuousOn p (Ici (1 : ℝ)))
    (hp_nn : ∀ t ≥ (1 : ℝ), 0 ≤ p t) (hp_hi : ∀ t ≥ (1 : ℝ), p t ≤ L * b t) :
    ∃ w w₁ : ℝ → ℝ, ODE.IsSturmLiouvilleSolOn r p w w₁ (Ici T₀) ∧
      (∀ t ≥ T₀, contTailInt a t ≤ w t ∧ w t ≤ 2 * γ * contTailInt a t) ∧
      (∀ t ≥ T₀, w₁ t ≤ 0) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hr_adm : IsContAdmissibleA r := isContAdmissibleA_of_lo ha hγ hr_cont hr_lo
  have hr_pos := hr_adm.2.1
  let Ar : ℝ → ℝ := contTailInt r
  have hAr_pos : ∀ t ≥ (1 : ℝ), 0 < Ar t := fun t ht ↦ contTailInt_pos hr_adm ht
  have hAr_lo : ∀ t ≥ (1 : ℝ), contTailInt a t ≤ Ar t := fun t ht ↦
    setIntegral_mono_on (ha.2.2.mono_set (Ici_subset_Ici.mpr ht))
      (hr_adm.2.2.mono_set (Ici_subset_Ici.mpr ht)) measurableSet_Ici fun s hs ↦
      inv_anti₀ (hr_pos s (ht.trans hs)) (hr_hi s (ht.trans hs))
  have hAr_hi : ∀ t ≥ (1 : ℝ), Ar t ≤ γ * contTailInt a t := fun t ht ↦ by
    have hmul : γ * contTailInt a t = ∫ s in Ici t, γ * (a s)⁻¹ := by
      rw [contTailInt, integral_const_mul]
    rw [hmul]
    refine setIntegral_mono_on (hr_adm.2.2.mono_set (Ici_subset_Ici.mpr ht))
      ((ha.2.2.mono_set (Ici_subset_Ici.mpr ht)).const_mul γ) measurableSet_Ici fun s hs ↦ ?_
    have h1 : (r s)⁻¹ ≤ (a s / γ)⁻¹ :=
      inv_anti₀ (div_pos (ha.2.1 s (ht.trans hs)) hγ_pos) (hr_lo s (ht.trans hs))
    rwa [inv_div, div_eq_mul_inv] at h1
  have hAr_anti : AntitoneOn Ar (Ici (1 : ℝ)) := contTailInt_antitone hr_adm
  have hAr_cont : ContinuousOn Ar (Ici (1 : ℝ)) := fun t ht ↦
    (hasDerivWithinAt_contTailInt hr_adm ht).continuousWithinAt
  have hpAr_le : ∀ τ ≥ T₀, p τ * Ar τ ≤ γ * L * (b τ * contTailInt a τ) := fun τ hτ ↦ by
    have hτ1 : 1 ≤ τ := hT₀.trans hτ
    calc p τ * Ar τ ≤ (L * b τ) * (γ * contTailInt a τ) :=
          mul_le_mul (hp_hi τ hτ1) (hAr_hi τ hτ1) (hAr_pos τ hτ1).le
            (mul_nonneg hL.le (hb.2.1 τ hτ1))
      _ = γ * L * (b τ * contTailInt a τ) := by ring
  have hpAr_int : IntegrableOn (fun τ ↦ p τ * Ar τ) (Ici T₀) :=
    ((hb.2.2.mono_set (Ici_subset_Ici.mpr hT₀)).const_mul (γ * L)).mono'
      (((hp_cont.mono (Ici_subset_Ici.mpr hT₀)).mul
        (hAr_cont.mono (Ici_subset_Ici.mpr hT₀))).aestronglyMeasurable measurableSet_Ici)
      (ae_restrict_of_forall_mem measurableSet_Ici fun τ hτ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hp_nn τ (hT₀.trans hτ))
          (hAr_pos τ (hT₀.trans hτ)).le)]
        exact hpAr_le τ hτ)
  have hpAr_small : ∫ τ in Ici T₀, p τ * Ar τ ≤ 1 / 2 :=
    (setIntegral_mono_on hpAr_int
      ((hb.2.2.mono_set (Ici_subset_Ici.mpr hT₀)).const_mul (γ * L)) measurableSet_Ici
      fun τ hτ ↦ hpAr_le τ hτ).trans <| by rw [integral_const_mul]; exact hsmall
  let X := BoundedContinuousFunction (Ici T₀) ℝ
  let evalH : X → ℝ → ℝ := fun h τ ↦ h ⟨max τ T₀, le_max_right τ T₀⟩
  have hevalH_eq : ∀ (h : X) {τ : ℝ} (hτ : T₀ ≤ τ), evalH h τ = h ⟨τ, hτ⟩ := fun h {τ} hτ ↦ by
    dsimp [evalH]; congr 1; exact Subtype.ext (max_eq_left hτ)
  have hevalH_cont : ∀ h : X, Continuous (evalH h) := fun h ↦
    h.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)
  have hevalH_norm : ∀ (h : X) (τ : ℝ), |evalH h τ| ≤ ‖h‖ := fun h τ ↦
    BoundedContinuousFunction.norm_coe_le_norm h ⟨max τ T₀, le_max_right τ T₀⟩
  have hbd1 : ∀ (h : X) {τ : ℝ}, T₀ ≤ τ → ‖p τ * evalH h τ * Ar τ‖ ≤ ‖h‖ * (p τ * Ar τ) := by
    intro h τ hτ; have hτ1 : 1 ≤ τ := hT₀.trans hτ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp_nn τ hτ1),
      abs_of_nonneg (hAr_pos τ hτ1).le]
    calc p τ * |evalH h τ| * Ar τ ≤ p τ * ‖h‖ * Ar τ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hevalH_norm h τ) (hp_nn τ hτ1)) (hAr_pos τ hτ1).le
      _ = ‖h‖ * (p τ * Ar τ) := by ring
  have hbd2 : ∀ (h : X) {t τ : ℝ}, T₀ ≤ t → t ≤ τ →
      ‖p τ * evalH h τ * (Ar τ ^ 2 / Ar t)‖ ≤ ‖h‖ * (p τ * Ar τ) := by
    intro h t τ ht hτ; have hτ1 : 1 ≤ τ := hT₀.trans (ht.trans hτ)
    have hAt : 0 < Ar t := hAr_pos t (hT₀.trans ht); have hAτ : 0 < Ar τ := hAr_pos τ hτ1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp_nn τ hτ1),
      abs_of_nonneg (div_nonneg (sq_nonneg _) hAt.le)]
    have hfrac : Ar τ ^ 2 / Ar t ≤ Ar τ := by
      rw [div_le_iff₀ hAt, sq]
      exact mul_le_mul_of_nonneg_left (hAr_anti (hT₀.trans ht) hτ1 hτ) hAτ.le
    calc p τ * |evalH h τ| * (Ar τ ^ 2 / Ar t) ≤ p τ * ‖h‖ * Ar τ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hevalH_norm h τ) (hp_nn τ hτ1))
            hfrac (div_nonneg (sq_nonneg _) hAt.le) (mul_nonneg (hp_nn τ hτ1) (norm_nonneg h))
      _ = ‖h‖ * (p τ * Ar τ) := by ring
  have hterm1_int : ∀ h : X, IntegrableOn (fun τ ↦ p τ * evalH h τ * Ar τ) (Ici T₀) := fun h ↦
    (hpAr_int.const_mul ‖h‖).mono'
      ((((hp_cont.mono (Ici_subset_Ici.mpr hT₀)).mul (hevalH_cont h).continuousOn).mul
        (hAr_cont.mono (Ici_subset_Ici.mpr hT₀))).aestronglyMeasurable measurableSet_Ici)
      (ae_restrict_of_forall_mem measurableSet_Ici fun τ hτ ↦ hbd1 h hτ)
  have hterm2_int : ∀ (h : X) (t : ℝ), T₀ ≤ t →
      IntegrableOn (fun τ ↦ p τ * evalH h τ * (Ar τ ^ 2 / Ar t)) (Ici t) := fun h t ht ↦
    ((hpAr_int.mono_set (Ici_subset_Ici.mpr ht)).const_mul ‖h‖).mono'
      ((((hp_cont.mono (Ici_subset_Ici.mpr (hT₀.trans ht))).mul (hevalH_cont h).continuousOn).mul
        (((hAr_cont.mono
          (Ici_subset_Ici.mpr (hT₀.trans ht))).pow 2).div_const _)).aestronglyMeasurable
        measurableSet_Ici)
      (ae_restrict_of_forall_mem measurableSet_Ici fun τ hτ ↦ hbd2 h ht hτ)
  let Φfun : X → ℝ → ℝ := fun h t ↦
    1 + (∫ τ in T₀..t, p τ * evalH h τ * Ar τ) +
      (Ar t)⁻¹ * ∫ τ in Ici t, p τ * evalH h τ * Ar τ ^ 2
  have hΦ_int2 : ∀ (h : X) {t : ℝ} (ht : T₀ ≤ t),
      IntegrableOn (fun τ ↦ p τ * evalH h τ * Ar τ ^ 2) (Ici t) := fun h {t} ht ↦ by
    have h1 : IntegrableOn (fun τ ↦ Ar t * (p τ * evalH h τ * (Ar τ ^ 2 / Ar t))) (Ici t) :=
      (hterm2_int h t ht).const_mul (Ar t)
    refine h1.congr_fun (fun τ _ ↦ ?_) measurableSet_Ici
    field_simp [(hAr_pos t (hT₀.trans ht)).ne']
  have hΦ_deriv : ∀ (h : X) {t : ℝ} (ht : T₀ ≤ t),
      HasDerivWithinAt (fun s ↦ Ar s * Φfun h s)
        (-(r t)⁻¹ * (1 + ∫ τ in T₀..t, p τ * evalH h τ * Ar τ)) (Ici T₀) t := fun h {t} ht ↦ by
    have hprod_eq : ∀ s ∈ Ici T₀, Ar s * Φfun h s =
        Ar s * (1 + ∫ τ in T₀..s, p τ * evalH h τ * Ar τ) +
        (∫ τ in Ici T₀, p τ * evalH h τ * Ar τ ^ 2) -
        ∫ τ in T₀..s, p τ * evalH h τ * Ar τ ^ 2 := fun s hs ↦ by
      have hAs : Ar s ≠ 0 := (hAr_pos s (hT₀.trans hs)).ne'
      have hsplit : ∫ τ in Ici T₀, p τ * evalH h τ * Ar τ ^ 2 =
          (∫ τ in T₀..s, p τ * evalH h τ * Ar τ ^ 2) +
          ∫ τ in Ici s, p τ * evalH h τ * Ar τ ^ 2 := by
        have h1 : IntegrableOn (fun τ ↦ p τ * evalH h τ * Ar τ ^ 2) (Ioc T₀ s) :=
          (hΦ_int2 h le_rfl).mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)
        have h2 : IntegrableOn (fun τ ↦ p τ * evalH h τ * Ar τ ^ 2) (Ioi s) :=
          (hΦ_int2 h hs).mono_set Ioi_subset_Ici_self
        rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
          intervalIntegral.integral_of_le hs, ← Ioc_union_Ioi_eq_Ioi hs,
          setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2]
      dsimp [Φfun]
      have hmul : Ar s * (1 + (∫ τ in T₀..s, p τ * evalH h τ * Ar τ) +
          (Ar s)⁻¹ * ∫ τ in Ici s, p τ * evalH h τ * Ar τ ^ 2) =
          Ar s * (1 + ∫ τ in T₀..s, p τ * evalH h τ * Ar τ) +
          ∫ τ in Ici s, p τ * evalH h τ * Ar τ ^ 2 := by field_simp [hAs]
      linarith
    have hcont1 : ContinuousOn (fun τ ↦ p τ * evalH h τ * Ar τ) (Ici T₀) :=
      ((hp_cont.mono (Ici_subset_Ici.mpr hT₀)).mul (hevalH_cont h).continuousOn).mul
        (hAr_cont.mono (Ici_subset_Ici.mpr hT₀))
    have hcont2 : ContinuousOn (fun τ ↦ p τ * evalH h τ * Ar τ ^ 2) (Ici T₀) :=
      ((hp_cont.mono (Ici_subset_Ici.mpr hT₀)).mul (hevalH_cont h).continuousOn).mul
        ((hAr_cont.mono (Ici_subset_Ici.mpr hT₀)).pow 2)
    have hdAr := (hasDerivWithinAt_contTailInt hr_adm (hT₀.trans ht)).mono (Ici_subset_Ici.mpr hT₀)
    have hdI1 := (hasDerivWithinAt_integral_Ici hcont1 le_rfl ht).const_add 1
    have hdI2 := hasDerivWithinAt_integral_Ici hcont2 le_rfl ht
    exact ((((hdAr.mul hdI1).add_const _).sub hdI2).congr_deriv (by ring)).congr
      hprod_eq (hprod_eq t ht)
  have hΦ_cont : ∀ h : X, ContinuousOn (Φfun h) (Ici T₀) := fun h ↦ by
    have hprod_cont : ContinuousOn (fun s ↦ Ar s * Φfun h s) (Ici T₀) := fun s hs ↦
      (hΦ_deriv h hs).continuousWithinAt
    exact (hprod_cont.div (hAr_cont.mono (Ici_subset_Ici.mpr hT₀))
      fun s hs ↦ (hAr_pos s (hT₀.trans hs)).ne').congr fun s hs ↦
      (mul_div_cancel_left₀ (Φfun h s) (hAr_pos s (hT₀.trans hs)).ne').symm
  have hΦ_diff : ∀ (h₁ h₂ : X) {t : ℝ} (ht : T₀ ≤ t),
      |Φfun h₁ t - Φfun h₂ t| ≤ (1 / 2) * ‖h₁ - h₂‖ := fun h₁ h₂ {t} ht ↦ by
    have hAt : 0 < Ar t := hAr_pos t (hT₀.trans ht)
    have hsub : Φfun h₁ t - Φfun h₂ t =
        (∫ τ in T₀..t, p τ * evalH (h₁ - h₂) τ * Ar τ) +
        ∫ τ in Ici t, p τ * evalH (h₁ - h₂) τ * (Ar τ ^ 2 / Ar t) := by
      have hi : ∀ h : X, IntervalIntegrable (fun τ ↦ p τ * evalH h τ * Ar τ) volume T₀ t := fun h ↦
        (((hp_cont.mono (Ici_subset_Ici.mpr hT₀)).mul (hevalH_cont h).continuousOn).mul
          (hAr_cont.mono (Ici_subset_Ici.mpr hT₀))).mono Icc_subset_Ici_self
          |>.intervalIntegrable_of_Icc ht
      have h1 : (∫ τ in T₀..t, p τ * evalH h₁ τ * Ar τ) -
          (∫ τ in T₀..t, p τ * evalH h₂ τ * Ar τ) =
          ∫ τ in T₀..t, p τ * evalH (h₁ - h₂) τ * Ar τ := by
        rw [← intervalIntegral.integral_sub (hi h₁) (hi h₂)]
        exact intervalIntegral.integral_congr fun τ _ ↦ by
          dsimp [evalH]; simp only [FunLike.coe_sub, Pi.sub_apply]; ring
      have h2 : (Ar t)⁻¹ * (∫ τ in Ici t, p τ * evalH h₁ τ * Ar τ ^ 2) -
          (Ar t)⁻¹ * (∫ τ in Ici t, p τ * evalH h₂ τ * Ar τ ^ 2) =
          ∫ τ in Ici t, p τ * evalH (h₁ - h₂) τ * (Ar τ ^ 2 / Ar t) := by
        rw [← mul_sub, ← integral_sub (hΦ_int2 h₁ ht) (hΦ_int2 h₂ ht), ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
        dsimp [evalH]; simp only [FunLike.coe_sub, Pi.sub_apply]; field_simp [hAt.ne']
      dsimp [Φfun]; linarith
    rw [hsub]
    have hsub_oc : Ioc T₀ t ⊆ Ici T₀ := Ioc_subset_Icc_self.trans Icc_subset_Ici_self
    have hnorm1 : |∫ τ in T₀..t, p τ * evalH (h₁ - h₂) τ * Ar τ| ≤
        ∫ τ in Ioc T₀ t, ‖h₁ - h₂‖ * (p τ * Ar τ) := by
      rw [intervalIntegral.integral_of_le ht, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans <|
        setIntegral_mono_on ((hterm1_int (h₁ - h₂)).mono_set hsub_oc).norm
          ((hpAr_int.mono_set hsub_oc).const_mul ‖h₁ - h₂‖) measurableSet_Ioc
          fun τ hτ ↦ hbd1 (h₁ - h₂) hτ.1.le
    have hnorm2 : |∫ τ in Ici t, p τ * evalH (h₁ - h₂) τ * (Ar τ ^ 2 / Ar t)| ≤
        ∫ τ in Ioi t, ‖h₁ - h₂‖ * (p τ * Ar τ) := by
      rw [integral_Ici_eq_integral_Ioi, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans <|
        setIntegral_mono_on ((hterm2_int (h₁ - h₂) t ht).mono_set Ioi_subset_Ici_self).norm
          ((hpAr_int.mono_set (Ioi_subset_Ici ht)).const_mul ‖h₁ - h₂‖) measurableSet_Ioi
          fun τ hτ ↦ hbd2 (h₁ - h₂) ht hτ.le
    have hsum_int : (∫ τ in Ioc T₀ t, ‖h₁ - h₂‖ * (p τ * Ar τ)) +
        (∫ τ in Ioi t, ‖h₁ - h₂‖ * (p τ * Ar τ)) =
        ‖h₁ - h₂‖ * ∫ τ in Ici T₀, p τ * Ar τ := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((hpAr_int.mono_set hsub_oc).const_mul _)
        ((hpAr_int.mono_set (Ioi_subset_Ici ht)).const_mul _),
        Ioc_union_Ioi_eq_Ioi ht, ← integral_Ici_eq_integral_Ioi, integral_const_mul]
    calc |(_ : ℝ) + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ ‖h₁ - h₂‖ * ∫ τ in Ici T₀, p τ * Ar τ := by linarith
      _ ≤ ‖h₁ - h₂‖ * (1 / 2) := mul_le_mul_of_nonneg_left hpAr_small (norm_nonneg _)
      _ = (1 / 2) * ‖h₁ - h₂‖ := mul_comm _ _
  have hΦ_bdd : ∀ h : X, ∀ t : Ici T₀, |Φfun h t| ≤ 1 + (1 / 2) * ‖h‖ := fun h t ↦ by
    have h0 : Φfun 0 t = 1 := by dsimp [Φfun, evalH]; simp
    have hdiff := hΦ_diff h 0 t.2; rw [sub_zero, h0] at hdiff
    have := abs_sub_abs_le_abs_sub (Φfun h t) 1; rw [abs_one] at this; linarith
  let Φ : X → X := fun h ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun t : Ici T₀ ↦ Φfun h t.1, (hΦ_cont h).comp_continuous continuous_subtype_val fun t ↦ t.2⟩
      (2 * (1 + (1 / 2) * ‖h‖)) fun t s ↦ by
        rw [Real.dist_eq]
        calc |Φfun h t.1 - Φfun h s.1| ≤ |Φfun h t.1| + |Φfun h s.1| := abs_sub _ _
          _ ≤ (1 + (1 / 2) * ‖h‖) + (1 + (1 / 2) * ‖h‖) := add_le_add (hΦ_bdd h t) (hΦ_bdd h s)
          _ = 2 * (1 + (1 / 2) * ‖h‖) := by ring
  have hΦ_contr : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun h₁ h₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t ↦ by
      simpa [Φ, Real.norm_eq_abs] using hΦ_diff h₁ h₂ t.2
  let hStar : X := hΦ_contr.fixedPoint Φ
  have hhStar_fix : Φ hStar = hStar := hΦ_contr.fixedPoint_isFixedPt
  have hhStar_bounds : ∀ t : Ici T₀, 1 ≤ hStar t ∧ hStar t ≤ 2 := by
    let S : Set X := {h : X | ∀ t : Ici T₀, 1 ≤ h t ∧ h t ≤ 2}
    have hS_closed : IsClosed S := by
      have hEq : S = ⋂ t : Ici T₀, {h : X | 1 ≤ h t} ∩ {h : X | h t ≤ 2} := by ext h; simp [S]
      rw [hEq]
      exact isClosed_iInter fun t ↦ (isClosed_le continuous_const (continuous_eval_const t)).inter
        (isClosed_le (continuous_eval_const t) continuous_const)
    have hS_maps : ∀ h ∈ S, Φ h ∈ S := fun h hh t ↦ by
      have hnn : ∀ τ ≥ T₀, 0 ≤ p τ * evalH h τ * Ar τ := fun τ hτ ↦ by
        have hτ1 : 1 ≤ τ := hT₀.trans hτ
        have hh1 : 0 ≤ evalH h τ := by rw [hevalH_eq h hτ]; linarith [(hh ⟨τ, hτ⟩).1]
        exact mul_nonneg (mul_nonneg (hp_nn τ hτ1) hh1) (hAr_pos τ hτ1).le
      have h1 : 0 ≤ ∫ τ in T₀..t.1, p τ * evalH h τ * Ar τ :=
        intervalIntegral.integral_nonneg t.2 fun τ hτ ↦ hnn τ hτ.1
      have h2 : 0 ≤ ∫ τ in Ici t.1, p τ * evalH h τ * Ar τ ^ 2 :=
        setIntegral_nonneg measurableSet_Ici fun τ hτ ↦ by
          have hτ1 : 1 ≤ τ := hT₀.trans (t.2.trans hτ)
          have hh1 : 0 ≤ evalH h τ := by
            rw [hevalH_eq h (t.2.trans hτ)]; linarith [(hh ⟨τ, t.2.trans hτ⟩).1]
          exact mul_nonneg (mul_nonneg (hp_nn τ hτ1) hh1) (sq_nonneg _)
      have hlo : 1 ≤ Φ h t := by
        change 1 ≤ Φfun h t.1; dsimp [Φfun]
        have := mul_nonneg (inv_nonneg.mpr (hAr_pos t.1 (hT₀.trans t.2)).le) h2; linarith
      have hnorm_le2 : ‖h‖ ≤ 2 := (BoundedContinuousFunction.norm_le (by norm_num)).mpr fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hh s).1])]; exact (hh s).2
      have hhi : Φ h t ≤ 2 := by
        have hb1 := hΦ_bdd h t; have hb2 := le_abs_self (Φfun h t.1)
        change Φfun h t.1 ≤ 2; linarith
      exact ⟨hlo, hhi⟩
    let h0 : X := 1
    have hiter_mem : ∀ n : ℕ, Φ^[n] h0 ∈ S := fun n ↦ by
      induction n with
      | zero => exact fun _ ↦ ⟨le_rfl, by norm_num⟩
      | succ n ih => rw [Function.iterate_succ_apply']; exact hS_maps _ ih
    exact hS_closed.mem_of_tendsto (hΦ_contr.tendsto_iterate_fixedPoint h0)
      (Eventually.of_forall hiter_mem)
  let w : ℝ → ℝ := fun t ↦ Ar t * evalH hStar t
  let w₁ : ℝ → ℝ := fun t ↦ -(1 + ∫ τ in T₀..t, p τ * evalH hStar τ * Ar τ)
  refine ⟨w, w₁, ODE.isSturmLiouvilleSolOn_iff.mpr fun t ht ↦
    ⟨hr_pos t (hT₀.trans ht), ?_, ?_⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have heq : ∀ s ∈ Ici T₀, w s = Ar s * Φfun hStar s := fun s hs ↦ by
      rw [show Φfun hStar s = hStar ⟨s, hs⟩ from congrArg (fun f : X ↦ f ⟨s, hs⟩) hhStar_fix]
      dsimp [w]; rw [hevalH_eq hStar hs]
    exact ((hΦ_deriv hStar ht).congr heq (heq t ht)).congr_deriv (by dsimp [w₁]; ring)
  · have hcont_int : ContinuousOn (fun τ ↦ p τ * evalH hStar τ * Ar τ) (Ici T₀) :=
      ((hp_cont.mono (Ici_subset_Ici.mpr hT₀)).mul (hevalH_cont hStar).continuousOn).mul
        (hAr_cont.mono (Ici_subset_Ici.mpr hT₀))
    exact (((hasDerivWithinAt_integral_Ici hcont_int le_rfl ht).const_add 1).neg).congr_deriv
      (by dsimp [w]; ring)
  · have hbd := hhStar_bounds ⟨t, ht⟩
    dsimp [w]; rw [hevalH_eq hStar ht]
    refine ⟨(hAr_lo t (hT₀.trans ht)).trans
      (by simpa using mul_le_mul_of_nonneg_left hbd.1 (hAr_pos t (hT₀.trans ht)).le), ?_⟩
    calc Ar t * hStar ⟨t, ht⟩ ≤ Ar t * 2 :=
          mul_le_mul_of_nonneg_left hbd.2 (hAr_pos t (hT₀.trans ht)).le
      _ ≤ (γ * contTailInt a t) * 2 :=
          mul_le_mul_of_nonneg_right (hAr_hi t (hT₀.trans ht)) (by norm_num)
      _ = 2 * γ * contTailInt a t := by ring
  · dsimp [w₁]
    have hnn : 0 ≤ ∫ τ in T₀..t, p τ * evalH hStar τ * Ar τ :=
      intervalIntegral.integral_nonneg ht fun τ hτ ↦ by
        have hτ1 : 1 ≤ τ := hT₀.trans hτ.1
        have hh1 : 0 ≤ evalH hStar τ := by
          rw [hevalH_eq hStar hτ.1]; linarith [(hhStar_bounds ⟨τ, hτ.1⟩).1]
        exact mul_nonneg (mul_nonneg (hp_nn τ hτ1) hh1) (hAr_pos τ hτ1).le
    linarith

private lemma isClosed_Icc_inter_le_zero {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    IsClosed {s ∈ Icc a b | f s ≤ 0} := by
  have hsub : IsClosed {s : Icc a b | (Icc a b).domRestrict f s ≤ 0} :=
    isClosed_le (continuousOn_iff_continuous_domRestrict.mp hf) continuous_const
  have himg : Subtype.val '' {s : Icc a b | (Icc a b).domRestrict f s ≤ 0} =
      {s ∈ Icc a b | f s ≤ 0} := by ext s; simp [domRestrict]; tauto
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [← himg]
  exact (hsub.isCompact.image continuous_subtype_val).isClosed

/-- Existence and uniform bounds for the normalized principal solution `(y, y₁)` of
`(r y')' + p y = 0` on `[1, ∞)` with `y(1) = 1`. -/
theorem exists_normalized_principal_sol {a b r p z₀ z₀₁ : ℝ → ℝ} {γ L T₀ : ℝ}
    (ha : IsContAdmissibleA a) (hb : IsContAdmissibleB a b)
    (hγ : 1 ≤ γ) (hL : 0 < L) (hT₀ : 1 ≤ T₀)
    (hsmall : γ * L * ∫ τ in Ici T₀, b τ * contTailInt a τ ≤ 1 / 2)
    (hz₀ : ODE.IsSturmLiouvilleSolOn (fun t ↦ a t / γ) (fun t ↦ L * b t) z₀ z₀₁ (Ici 1))
    (hz₀_init : z₀ 1 = 1) (hz₀_pos : ∀ t ≥ (1 : ℝ), 0 < z₀ t)
    (hz₀₁_np : ∀ t ≥ (1 : ℝ), z₀₁ t ≤ 0)
    (hr_cont : ContinuousOn r (Ici (1 : ℝ)))
    (hr_lo : ∀ t ≥ (1 : ℝ), a t / γ ≤ r t) (hr_hi : ∀ t ≥ (1 : ℝ), r t ≤ a t)
    (hp_cont : ContinuousOn p (Ici (1 : ℝ)))
    (hp_nn : ∀ t ≥ (1 : ℝ), 0 ≤ p t) (hp_hi : ∀ t ≥ (1 : ℝ), p t ≤ L * b t) :
    ∃ y y₁ : ℝ → ℝ,
      ODE.IsSturmLiouvilleSolOn r p y y₁ (Ici 1) ∧ y 1 = 1 ∧
      (∀ t ≥ (1 : ℝ), 0 < y t) ∧ (∀ t ≥ (1 : ℝ), y₁ t ≤ 0) ∧
      ¬ IntegrableOn (fun t ↦ (r t * y t ^ 2)⁻¹) (Ici 1) ∧ Tendsto y atTop (𝓝 0) ∧
      (∀ t ≥ T₀, y t ≤ (2 * γ / contTailInt a T₀) * contTailInt a t) ∧
      (∀ t ≥ (1 : ℝ), (contTailInt a t / contTailInt a 1) ^ γ ≤ y t ∧ y t ≤ z₀ t ^ γ⁻¹) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hr_pos : ∀ t ≥ (1 : ℝ), 0 < r t := fun t ht ↦
    (div_pos (ha.2.1 t ht) hγ_pos).trans_le (hr_lo t ht)
  obtain ⟨wt, wt₁, hwt, hwt_bd, _⟩ :=
    exists_tail_principal_sol ha hb hγ hL hT₀ hsmall hr_cont hr_lo hr_hi hp_cont hp_nn hp_hi
  obtain ⟨w, w₁, hw, hwT₀, hw₁T₀⟩ :=
    exists_sturmLiouville_Ici hr_cont hr_pos hp_cont hT₀ (wt T₀) (wt₁ T₀)
  have hw_eq_tail : ∀ t ≥ T₀, w t = wt t ∧ w₁ t = wt₁ t := fun t ht ↦ by
    have hsub : Icc T₀ t ⊆ Ici 1 := fun s hs ↦ hT₀.trans hs.1
    exact ODE.eq_on_Icc_of_isSturmLiouvilleSolOn (hr_cont.mono hsub) (hp_cont.mono hsub)
      (hw.mono hsub) (hwt.mono Icc_subset_Ici_self) ⟨le_rfl, ht⟩ hwT₀ hw₁T₀ t ⟨ht, le_rfl⟩
  have hw_pos_tail : ∀ t ≥ T₀, 0 < w t := fun t ht ↦ by
    rw [(hw_eq_tail t ht).1]; exact (contTailInt_pos ha (hT₀.trans ht)).trans_le (hwt_bd t ht).1
  have hw_not_int_T₀ : ¬ IntegrableOn (fun t ↦ (r t * w t ^ 2)⁻¹) (Ici T₀) := by
    refine not_integrableOn_of_le_mul_contTailInt (N := 2 * γ) ha hT₀ (by positivity)
      (fun t ht ↦ hr_pos t (hT₀.trans ht)) (fun t ht ↦ hr_hi t (hT₀.trans ht)) hw_pos_tail
      fun t ht ↦ ?_
    rw [(hw_eq_tail t ht).1]; exact (hwt_bd t ht).2
  have hricc_upper : ∀ t₀ ≥ (1 : ℝ), (∀ t ≥ t₀, 0 < w t) →
      w₁ t₀ / w t₀ ≤ z₀₁ t₀ / z₀ t₀ := by
    intro t₀ ht₀ hw_pos_t₀
    by_contra hgt
    push Not at hgt
    obtain ⟨h, h₁, hh, hh_t₀, hh₁_t₀⟩ :=
      exists_sturmLiouville_Ici hr_cont hr_pos hp_cont ht₀ 1 (z₀₁ t₀ / z₀ t₀)
    have hh_pos : ∀ t ≥ t₀, 0 < h t := by
      intro t htt₀
      by_contra hnp
      let Z : Set ℝ := {s ∈ Icc t₀ t | h s ≤ 0}
      have hZ_ne : Z.Nonempty := ⟨t, ⟨htt₀, le_rfl⟩, le_of_not_gt hnp⟩
      have hZ_bdd : BddBelow Z := ⟨t₀, fun s hs ↦ hs.1.1⟩
      have hZ_cl : IsClosed Z :=
        isClosed_Icc_inter_le_zero (hh.continuousOn_left.mono fun s hs ↦ ht₀.trans hs.1)
      set s₁ := sInf Z
      have hs₁_mem : s₁ ∈ Z := hZ_cl.csInf_mem hZ_ne hZ_bdd
      have hs₁_gt : t₀ < s₁ := lt_of_le_of_ne hs₁_mem.1.1 fun heq ↦ by
        have := hs₁_mem.2; rw [← heq, hh_t₀] at this; norm_num at this
      have hs₁_pos_lt : ∀ s ∈ Ico t₀ s₁, 0 < h s := fun s hs ↦ by
        by_contra hsnp
        exact hs.2.not_ge (csInf_le hZ_bdd ⟨⟨hs.1, hs.2.le.trans hs₁_mem.1.2⟩, le_of_not_gt hsnp⟩)
      have hsub_co : Ico t₀ s₁ ⊆ Ici 1 := fun s hs ↦ ht₀.trans hs.1
      have hneBot : (𝓝[Ico t₀ s₁] s₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
        rw [closure_Ico hs₁_gt.ne]; exact ⟨hs₁_gt.le, le_rfl⟩
      have hs₁_zero : h s₁ = 0 := le_antisymm hs₁_mem.2 <| ge_of_tendsto
        (((hh.continuousOn_left s₁ (ht₀.trans hs₁_mem.1.1)).mono hsub_co).tendsto)
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hs₁_pos_lt s hs).le)
      have hge_z₀ : ∀ s ∈ Ico t₀ s₁, z₀ s / z₀ t₀ ≤ h s := fun s hs ↦ by
        have hsub : Icc t₀ s ⊆ Ici 1 := fun τ hτ ↦ ht₀.trans hτ.1
        have hric := riccati_div_le hs.1 (hr_cont.mono hsub)
          (fun τ hτ ↦ hr_lo τ (hsub hτ)) (fun τ hτ ↦ hp_hi τ (hsub hτ))
          (hh.mono hsub) (hz₀.mono hsub)
          (fun τ hτ ↦ hs₁_pos_lt τ ⟨hτ.1, hτ.2.trans_lt hs.2⟩)
          (fun τ hτ ↦ hz₀_pos τ (hsub hτ)) (by rw [hh_t₀, hh₁_t₀, div_one])
        let qf : ℝ → ℝ := fun τ ↦ h τ / z₀ τ
        have hqf_deriv : ∀ τ ∈ Icc t₀ s, HasDerivWithinAt qf
            ((h₁ τ / (r τ * z₀ τ)) - h τ * z₀₁ τ / ((a τ / γ) * z₀ τ ^ 2)) (Icc t₀ s) τ := by
          intro τ hτ
          have hτ1 : 1 ≤ τ := hsub hτ
          refine (((hh.hasDerivWithinAt_left hτ1).mono hsub).div
            ((hz₀.hasDerivWithinAt_left hτ1).mono hsub) (hz₀_pos τ hτ1).ne').congr_deriv ?_
          field_simp [(hz₀_pos τ hτ1).ne', (hr_pos τ hτ1).ne',
            (div_pos (ha.2.1 τ hτ1) hγ_pos).ne']
        have hqf_mono : MonotoneOn qf (Icc t₀ s) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ s)
            (fun τ hτ ↦ (hqf_deriv τ hτ).continuousWithinAt)
            (fun τ hτ ↦ (hqf_deriv τ (interior_subset hτ)).mono interior_subset) fun τ hτ ↦ ?_
          have hτm : τ ∈ Icc t₀ s := interior_subset hτ
          have hτ1 : 1 ≤ τ := hsub hτm
          have hhh : 0 < h τ := hs₁_pos_lt τ ⟨hτm.1, hτm.2.trans_lt hs.2⟩
          have hzz : 0 < z₀ τ := hz₀_pos τ hτ1
          have hrp : 0 < r τ := hr_pos τ hτ1
          have hRp : 0 < a τ / γ := div_pos (ha.2.1 τ hτ1) hγ_pos
          have h2 : z₀₁ τ / (r τ * z₀ τ) ≤ h₁ τ / (r τ * h τ) := by
            simpa [div_div, mul_comm (r τ)] using div_le_div_of_nonneg_right (hric τ hτm) hrp.le
          have h3 : z₀₁ τ / ((a τ / γ) * z₀ τ) ≤ z₀₁ τ / (r τ * z₀ τ) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonpos_left
              (inv_anti₀ (mul_pos hRp hzz) (mul_le_mul_of_nonneg_right (hr_lo τ hτ1) hzz.le))
              (hz₀₁_np τ hτ1)
          have h5 := mul_le_mul_of_nonneg_left (h3.trans h2) (div_nonneg hhh.le hzz.le)
          have heqL : (h τ / z₀ τ) * (z₀₁ τ / ((a τ / γ) * z₀ τ)) =
              h τ * z₀₁ τ / ((a τ / γ) * z₀ τ ^ 2) := by field_simp [hzz.ne', hRp.ne']
          have heqR : (h τ / z₀ τ) * (h₁ τ / (r τ * h τ)) = h₁ τ / (r τ * z₀ τ) := by
            field_simp [hhh.ne', hzz.ne', hrp.ne']
          linarith
        have hle_qf : qf t₀ ≤ qf s := hqf_mono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
        dsimp [qf] at hle_qf; rw [hh_t₀, one_div] at hle_qf
        have hmul := mul_le_mul_of_nonneg_right hle_qf (hz₀_pos s (hsub ⟨hs.1, le_rfl⟩)).le
        rwa [div_mul_cancel₀ _ (hz₀_pos s (hsub ⟨hs.1, le_rfl⟩)).ne', inv_mul_eq_div] at hmul
      have hlim_h : Tendsto h (𝓝[Ico t₀ s₁] s₁) (𝓝 0) := by
        simpa [hs₁_zero] using
          ((hh.continuousOn_left s₁ (ht₀.trans hs₁_mem.1.1)).mono hsub_co).tendsto
      have hlim_z : Tendsto (fun s ↦ z₀ s / z₀ t₀) (𝓝[Ico t₀ s₁] s₁) (𝓝 (z₀ s₁ / z₀ t₀)) :=
        (((hz₀.continuousOn_left s₁ (ht₀.trans hs₁_mem.1.1)).mono hsub_co).tendsto).div_const _
      linarith [le_of_tendsto_of_tendsto hlim_z hlim_h (eventually_nhdsWithin_of_forall hge_z₀),
        div_pos (hz₀_pos s₁ (ht₀.trans hs₁_mem.1.1)) (hz₀_pos t₀ ht₀)]
    have hW_pos : 0 < TauCeti.scalarWronskian h h₁ w w₁ t₀ := by
      rw [TauCeti.scalarWronskian_apply, hh_t₀, hh₁_t₀, one_mul]
      have hw0_pos : 0 < w t₀ := hw_pos_t₀ t₀ le_rfl
      have hmul := mul_lt_mul_of_pos_right hgt hw0_pos
      rw [div_mul_cancel₀ _ hw0_pos.ne'] at hmul
      linarith
    set T' := max t₀ T₀
    have hT'1 : 1 ≤ T' := ht₀.trans (le_max_left _ _)
    have hw_ne_T' : ∀ s ≥ T', w s ≠ 0 := fun s hs ↦
      (hw_pos_t₀ s ((le_max_left _ _).trans hs)).ne'
    have hW_T' : TauCeti.scalarWronskian w w₁ h h₁ T' = -TauCeti.scalarWronskian h h₁ w w₁ t₀ := by
      rw [hw.scalarWronskian_eq hh ordConnected_Ici ht₀ hT'1]
      simp [TauCeti.scalarWronskian_apply]; ring
    have hint_T' : IntegrableOn (fun s ↦ (r s * w s ^ 2)⁻¹) (Ioi T') := by
      have hcont_inv : ContinuousOn (fun s ↦ (r s * w s ^ 2)⁻¹) (Ici T') :=
        ((hr_cont.mono (Ici_subset_Ici.mpr hT'1)).mul
          ((hw.continuousOn_left.mono (Ici_subset_Ici.mpr hT'1)).pow 2)).inv₀ fun s hs ↦
          mul_ne_zero (hr_pos s (hT'1.trans hs)).ne' (pow_ne_zero 2 (hw_ne_T' s hs))
      set W₀ := TauCeti.scalarWronskian h h₁ w w₁ t₀
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded ((h T' / w T') / W₀) T'
        (fun t ↦ (hcont_inv.mono
          (Icc_subset_Ici_self : Icc T' t ⊆ Ici T')).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self) tendsto_id ?_
      filter_upwards [eventually_ge_atTop T'] with t ht
      have hdiv := div_eq_add_wronskian_integral hr_cont hw hh hT'1 ht hw_ne_T'
      rw [hW_T'] at hdiv
      have hht_pos : 0 < h t / w t :=
        div_pos (hh_pos t ((le_max_left _ _).trans ht)) (hw_pos_t₀ t ((le_max_left _ _).trans ht))
      change ∫ s in T'..t, ‖(r s * w s ^ 2)⁻¹‖ ≤ (h T' / w T') / W₀
      have heq_norm : ∫ s in T'..t, ‖(r s * w s ^ 2)⁻¹‖ = ∫ s in T'..t, (r s * w s ^ 2)⁻¹ := by
        rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ Real.norm_of_nonneg
          (inv_nonneg.mpr (mul_nonneg (hr_pos s (hT'1.trans hs.1.le)).le (sq_nonneg _)))
      rw [heq_norm, le_div_iff₀ hW_pos]; linarith
    have hint_T₀ : IntegrableOn (fun s ↦ (r s * w s ^ 2)⁻¹) (Ici T₀) := by
      have hsub_cc : Icc T₀ T' ⊆ Ici 1 := fun s hs ↦ hT₀.trans hs.1
      have h1 : IntegrableOn (fun s ↦ (r s * w s ^ 2)⁻¹) (Icc T₀ T') :=
        (((hr_cont.mono hsub_cc).mul ((hw.continuousOn_left.mono hsub_cc).pow 2)).inv₀ fun s hs ↦
          mul_ne_zero (hr_pos s (hsub_cc hs)).ne'
            (pow_ne_zero 2 (hw_pos_tail s hs.1).ne')).integrableOn_Icc
      rw [← Icc_union_Ioi_eq_Ici (le_max_right t₀ T₀)]
      exact h1.union hint_T'
    exact hw_not_int_T₀ hint_T₀
  have hw_pos : ∀ t ≥ (1 : ℝ), 0 < w t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t_bad, ht_bad1, ht_bad_np⟩ := hnot
    have ht_bad_lt : t_bad < T₀ := by
      by_contra hge; linarith [hw_pos_tail t_bad (le_of_not_gt hge)]
    let Z : Set ℝ := {s ∈ Icc 1 T₀ | w s ≤ 0}
    have hZ_ne : Z.Nonempty := ⟨t_bad, ⟨ht_bad1, ht_bad_lt.le⟩, ht_bad_np⟩
    have hZ_bdd : BddAbove Z := ⟨T₀, fun s hs ↦ hs.1.2⟩
    have hZ_cl : IsClosed Z :=
      isClosed_Icc_inter_le_zero (hw.continuousOn_left.mono Icc_subset_Ici_self)
    set s₁ := sSup Z
    have hs₁_mem : s₁ ∈ Z := hZ_cl.csSup_mem hZ_ne hZ_bdd
    have hs₁_lt : s₁ < T₀ := lt_of_le_of_ne hs₁_mem.1.2 fun heq ↦ by
      have := hs₁_mem.2; rw [heq] at this; linarith [hw_pos_tail T₀ le_rfl]
    have hw_pos_gt : ∀ t > s₁, 0 < w t := fun t ht ↦ by
      by_cases htT₀ : t ≤ T₀
      · by_contra hnp
        exact ht.not_ge (le_csSup hZ_bdd ⟨⟨hs₁_mem.1.1.trans ht.le, htT₀⟩, le_of_not_gt hnp⟩)
      · exact hw_pos_tail t (le_of_not_ge htT₀)
    have hsub_oi : Ioi s₁ ⊆ Ici 1 := fun s hs ↦ hs₁_mem.1.1.trans hs.le
    have hneBot : (𝓝[Ioi s₁] s₁).NeBot := nhdsGT_neBot s₁
    have hs₁_zero : w s₁ = 0 := le_antisymm hs₁_mem.2 <| ge_of_tendsto
      (((hw.continuousOn_left s₁ hs₁_mem.1.1).mono hsub_oi).tendsto)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hw_pos_gt s hs).le)
    have hw_anti_on : AntitoneOn w (Icc s₁ T₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₁ T₀)
        (hw.continuousOn_left.mono (fun s hs ↦ hs₁_mem.1.1.trans hs.1))
        (fun s hs ↦ (hw.hasDerivWithinAt_left
          (hs₁_mem.1.1.trans (interior_subset hs).1)).mono
          (fun τ (hτ : τ ∈ interior (Icc s₁ T₀)) ↦ hs₁_mem.1.1.trans (interior_subset hτ).1))
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hs1 : 1 ≤ s := hs₁_mem.1.1.trans hs.1.le
      have hric_s := hricc_upper s hs1 (fun t ht ↦ hw_pos_gt t (hs.1.trans_le ht))
      have hnp_rhs : z₀₁ s / z₀ s ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hz₀₁_np s hs1) (hz₀_pos s hs1).le
      have hw₁_np : w₁ s ≤ 0 := by
        have := mul_le_mul_of_nonneg_right (hric_s.trans hnp_rhs) (hw_pos_gt s hs.1).le
        rwa [div_mul_cancel₀ _ (hw_pos_gt s hs.1).ne', zero_mul] at this
      exact div_nonpos_of_nonpos_of_nonneg hw₁_np (hr_pos s hs1).le
    linarith [hw_anti_on ⟨le_rfl, hs₁_lt.le⟩ ⟨hs₁_lt.le, le_rfl⟩ hs₁_lt.le, hw_pos_tail T₀ le_rfl]
  have hw1_pos : 0 < w 1 := hw_pos 1 le_rfl
  let c := (w 1)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hw1_pos
  let y : ℝ → ℝ := fun t ↦ c * w t
  let y₁ : ℝ → ℝ := fun t ↦ c * w₁ t
  have hy : ODE.IsSturmLiouvilleSolOn r p y y₁ (Ici 1) := hw.const_mul c
  have hy_init : y 1 = 1 := inv_mul_cancel₀ hw1_pos.ne'
  have hy_pos : ∀ t ≥ (1 : ℝ), 0 < y t := fun t ht ↦ mul_pos hc_pos (hw_pos t ht)
  have hy_ricc_upper : ∀ t ≥ (1 : ℝ), y₁ t / y t ≤ z₀₁ t / z₀ t := fun t ht ↦ by
    have heq : y₁ t / y t = w₁ t / w t := by dsimp [y, y₁]; rw [mul_div_mul_left _ _ hc_pos.ne']
    rw [heq]; exact hricc_upper t ht (fun s hs ↦ hw_pos s (ht.trans hs))
  have hy₁_np : ∀ t ≥ (1 : ℝ), y₁ t ≤ 0 := fun t ht ↦ by
    have h2 : z₀₁ t / z₀ t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hz₀₁_np t ht) (hz₀_pos t ht).le
    have h3 := mul_le_mul_of_nonneg_right ((hy_ricc_upper t ht).trans h2) (hy_pos t ht).le
    rwa [div_mul_cancel₀ _ (hy_pos t ht).ne', zero_mul] at h3
  have hy_anti : AntitoneOn y (Ici (1 : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1) hy.continuousOn_left
      (fun t ht ↦ (hy.hasDerivWithinAt_left (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ div_nonpos_of_nonpos_of_nonneg (hy₁_np t (interior_subset ht))
        (hr_pos t (interior_subset ht)).le)
  have hy_tail_bd : ∀ t ≥ T₀, y t ≤ (2 * γ / contTailInt a T₀) * contTailInt a t := fun t ht ↦ by
    have hyT₀_le1 : y T₀ ≤ 1 := by rw [← hy_init]; exact hy_anti le_rfl hT₀ hT₀
    have hwT₀_ge : contTailInt a T₀ ≤ w T₀ := by
      rw [(hw_eq_tail T₀ le_rfl).1]; exact (hwt_bd T₀ le_rfl).1
    have hc_le : c ≤ (contTailInt a T₀)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (contTailInt_pos ha hT₀)]
      calc c * contTailInt a T₀ ≤ c * w T₀ := mul_le_mul_of_nonneg_left hwT₀_ge hc_pos.le
        _ ≤ 1 := hyT₀_le1
    have hwt_hi : w t ≤ 2 * γ * contTailInt a t := by
      rw [(hw_eq_tail t ht).1]; exact (hwt_bd t ht).2
    calc y t = c * w t := rfl
      _ ≤ (contTailInt a T₀)⁻¹ * (2 * γ * contTailInt a t) :=
          mul_le_mul hc_le hwt_hi (hw_pos t (hT₀.trans ht)).le
            (inv_nonneg.mpr (contTailInt_pos ha hT₀).le)
      _ = (2 * γ / contTailInt a T₀) * contTailInt a t := by ring
  have hy_not_int_T₀ : ¬ IntegrableOn (fun t ↦ (r t * y t ^ 2)⁻¹) (Ici T₀) :=
    not_integrableOn_of_le_mul_contTailInt ha hT₀
      (div_pos (by positivity) (contTailInt_pos ha hT₀))
      (fun t ht ↦ hr_pos t (hT₀.trans ht)) (fun t ht ↦ hr_hi t (hT₀.trans ht))
      (fun t ht ↦ hy_pos t (hT₀.trans ht)) hy_tail_bd
  have hy_not_int : ¬ IntegrableOn (fun t ↦ (r t * y t ^ 2)⁻¹) (Ici 1) :=
    fun hint ↦ hy_not_int_T₀ (hint.mono_set (Ici_subset_Ici.mpr hT₀))
  have hy_lim : Tendsto y atTop (𝓝 0) :=
    tendsto_zero_of_not_integrableOn (isContAdmissibleA_of_lo ha hγ hr_cont hr_lo)
      hy.continuousOn_left hy_pos hy_anti hy_not_int
  have hy_two_sided : ∀ t ≥ (1 : ℝ), (contTailInt a t / contTailInt a 1) ^ γ ≤ y t ∧
      y t ≤ z₀ t ^ γ⁻¹ := by
    have hlo_deriv : ∀ s ≥ (1 : ℝ), -(γ / (a s * contTailInt a s)) ≤ y₁ s / (r s * y s) := by
      intro s hs
      have hneg := neg_le_quasiDeriv_mul_contTailInt ha hr_hi hp_nn hy hy_pos hy₁_np hy_lim hs
      have hAt := contTailInt_pos ha hs; have hys := hy_pos s hs
      have hrs := hr_pos s hs; have has := ha.2.1 s hs
      have h1 : -(contTailInt a s)⁻¹ ≤ y₁ s / y s := by
        rw [inv_eq_one_div, neg_div', div_le_div_iff₀ hAt hys]; linarith
      have h2 : -(contTailInt a s)⁻¹ / (a s / γ) ≤ -(contTailInt a s)⁻¹ / r s := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_left (inv_anti₀ (div_pos has hγ_pos) (hr_lo s hs))
          (neg_nonpos.mpr (inv_nonneg.mpr hAt.le))
      refine le_trans (by field_simp [has.ne', hAt.ne', hγ_pos.ne']; exact le_rfl)
        ((h2.trans (div_le_div_of_nonneg_right h1 hrs.le)).trans_eq
          (by field_simp [hys.ne', hrs.ne']))
    have hhi_deriv : ∀ s ≥ (1 : ℝ), y₁ s / (r s * y s) ≤
        γ⁻¹ * (z₀₁ s / ((a s / γ) * z₀ s)) := fun s hs ↦ by
      have hys := hy_pos s hs; have hzs := hz₀_pos s hs
      have hrs := hr_pos s hs; have has := ha.2.1 s hs
      have h2 : (z₀₁ s / z₀ s) / r s ≤ (z₀₁ s / z₀ s) / a s := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_left (inv_anti₀ hrs (hr_hi s hs))
          (div_nonpos_of_nonpos_of_nonneg (hz₀₁_np s hs) hzs.le)
      refine le_trans (by field_simp [hys.ne', hrs.ne']; exact le_rfl)
        (((div_le_div_of_nonneg_right (hy_ricc_upper s hs) hrs.le).trans h2).trans_eq
          (by field_simp [hzs.ne', has.ne', hγ_pos.ne']))
    intro t ht; constructor
    · let g₁ : ℝ → ℝ := fun s ↦ Real.log (y s) - γ * Real.log (contTailInt a s / contTailInt a 1)
      have hg₁_deriv : ∀ s ∈ Ici (1 : ℝ),
          HasDerivWithinAt g₁ (y₁ s / (r s * y s) + γ / (a s * contTailInt a s)) (Ici 1) s := by
        intro s hs
        have hAt := contTailInt_pos ha hs; have hA1 := contTailInt_pos ha le_rfl
        refine (((hy.hasDerivWithinAt_left hs).log (hy_pos s hs).ne').sub
          ((((hasDerivWithinAt_contTailInt ha hs).div_const (contTailInt a 1)).log
            (div_pos hAt hA1).ne').const_mul γ)).congr_deriv ?_
        field_simp [(ha.2.1 s hs).ne', (hr_pos s hs).ne', (hy_pos s hs).ne', hAt.ne', hA1.ne']
        ring
      have hge := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
        (fun s hs ↦ (hg₁_deriv s hs).continuousWithinAt)
        (fun s hs ↦ (hg₁_deriv s (interior_subset hs)).mono interior_subset)
        (fun s hs ↦ by linarith [hlo_deriv s (interior_subset hs)]) le_rfl ht ht
      dsimp [g₁] at hge
      rw [hy_init, div_self (contTailInt_pos ha le_rfl).ne', Real.log_one, mul_zero,
        sub_zero] at hge
      exact (Real.log_le_log_iff
        (Real.rpow_pos_of_pos (div_pos (contTailInt_pos ha ht) (contTailInt_pos ha le_rfl)) γ)
        (hy_pos t ht)).mp (by
          rw [Real.log_rpow (div_pos (contTailInt_pos ha ht) (contTailInt_pos ha le_rfl))]
          linarith)
    · let g₂ : ℝ → ℝ := fun s ↦ Real.log (y s) - γ⁻¹ * Real.log (z₀ s)
      have hg₂_deriv : ∀ s ∈ Ici (1 : ℝ),
          HasDerivWithinAt g₂ (y₁ s / (r s * y s) - γ⁻¹ * (z₀₁ s / ((a s / γ) * z₀ s)))
            (Ici 1) s := fun s hs ↦ by
        refine (((hy.hasDerivWithinAt_left hs).log (hy_pos s hs).ne').sub
          (((hz₀.hasDerivWithinAt_left hs).log (hz₀_pos s hs).ne').const_mul γ⁻¹)).congr_deriv ?_
        field_simp [(hr_pos s hs).ne', (hy_pos s hs).ne', (hz₀_pos s hs).ne',
          (div_pos (ha.2.1 s hs) hγ_pos).ne']
      have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
        (fun s hs ↦ (hg₂_deriv s hs).continuousWithinAt)
        (fun s hs ↦ (hg₂_deriv s (interior_subset hs)).mono interior_subset)
        (fun s hs ↦ by linarith [hhi_deriv s (interior_subset hs)]) le_rfl ht ht
      dsimp [g₂] at hle; rw [hy_init, hz₀_init, Real.log_one, mul_zero, sub_zero] at hle
      exact (Real.log_le_log_iff (hy_pos t ht) (Real.rpow_pos_of_pos (hz₀_pos t ht) γ⁻¹)).mp
        (by rw [Real.log_rpow (hz₀_pos t ht)]; linarith)
  exact ⟨y, y₁, hy, hy_init, hy_pos, hy₁_np, hy_not_int, hy_lim, hy_tail_bd, hy_two_sided⟩

/-- Existence of a normalized positive nonincreasing principal solution of `(r y')' + p y = 0`
on `[1, ∞)` under the majorant hypotheses of `exists_normalized_principal_sol`. -/
theorem exists_isPrincipalSol_of_majorant {a b r p z₀ z₀₁ : ℝ → ℝ} {γ L T₀ : ℝ}
    (ha : IsContAdmissibleA a) (hb : IsContAdmissibleB a b)
    (hγ : 1 ≤ γ) (hL : 0 < L) (hT₀ : 1 ≤ T₀)
    (hsmall : γ * L * ∫ τ in Ici T₀, b τ * contTailInt a τ ≤ 1 / 2)
    (hz₀ : ODE.IsSturmLiouvilleSolOn (fun t ↦ a t / γ) (fun t ↦ L * b t) z₀ z₀₁ (Ici 1))
    (hz₀_init : z₀ 1 = 1) (hz₀_pos : ∀ t ≥ (1 : ℝ), 0 < z₀ t)
    (hz₀₁_np : ∀ t ≥ (1 : ℝ), z₀₁ t ≤ 0)
    (hr_cont : ContinuousOn r (Ici (1 : ℝ)))
    (hr_lo : ∀ t ≥ (1 : ℝ), a t / γ ≤ r t) (hr_hi : ∀ t ≥ (1 : ℝ), r t ≤ a t)
    (hp_cont : ContinuousOn p (Ici (1 : ℝ)))
    (hp_nn : ∀ t ≥ (1 : ℝ), 0 ≤ p t) (hp_hi : ∀ t ≥ (1 : ℝ), p t ≤ L * b t) :
    ∃ y : ℝ → ℝ, IsPrincipalSol r p y ∧ y 1 = 1 ∧ (∀ t ≥ (1 : ℝ), 0 < y t) ∧
      AntitoneOn y (Ici (1 : ℝ)) ∧ Tendsto y atTop (𝓝 0) := by
  obtain ⟨y, y₁, hy, hy_init, hy_pos, hy₁_np, hy_not_int, hy_lim, _, _⟩ :=
    exists_normalized_principal_sol ha hb hγ hL hT₀ hsmall hz₀ hz₀_init hz₀_pos hz₀₁_np
      hr_cont hr_lo hr_hi hp_cont hp_nn hp_hi
  have hr_pos : ∀ t ≥ (1 : ℝ), 0 < r t := fun t ht ↦ hy.pos_weight ht
  exact ⟨y,
    (isPrincipalSol_iff_not_integrableOn hr_cont hr_pos hp_cont
      ((isContLinearODESol_iff_sturm hr_pos).mpr ⟨y₁, hy⟩) le_rfl
      fun t ht ↦ (hy_pos t ht).ne').mpr hy_not_int,
    hy_init, hy_pos,
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1) hy.continuousOn_left
      (fun t ht ↦ (hy.hasDerivWithinAt_left (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ div_nonpos_of_nonpos_of_nonneg (hy₁_np t (interior_subset ht))
        (hr_pos t (interior_subset ht)).le),
    hy_lim⟩

/-- Uniqueness of the normalized principal solution on `[1, ∞)`. -/
theorem eq_of_normalized_principal_sol {r p y y₁ yt yt₁ : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Ici (1 : ℝ))) (hp_cont : ContinuousOn p (Ici (1 : ℝ)))
    (hy : ODE.IsSturmLiouvilleSolOn r p y y₁ (Ici 1))
    (hyt : ODE.IsSturmLiouvilleSolOn r p yt yt₁ (Ici 1))
    (hy_init : y 1 = 1) (hyt_init : yt 1 = 1)
    (hy_pos : ∀ t ≥ (1 : ℝ), 0 < y t) (hyt_pos : ∀ t ≥ (1 : ℝ), 0 < yt t)
    (hy_not_int : ¬ IntegrableOn (fun t ↦ (r t * y t ^ 2)⁻¹) (Ici 1))
    (hyt_not_int : ¬ IntegrableOn (fun t ↦ (r t * yt t ^ 2)⁻¹) (Ici 1)) :
    ∀ t ≥ (1 : ℝ), y t = yt t ∧ y₁ t = yt₁ t := by
  have hr_pos : ∀ t ≥ (1 : ℝ), 0 < r t := fun t ht ↦ hy.pos_weight ht
  have hy_princ := (isPrincipalSol_iff_not_integrableOn hr_cont hr_pos hp_cont
    ((isContLinearODESol_iff_sturm hr_pos).mpr ⟨y₁, hy⟩) le_rfl
    fun t ht ↦ (hy_pos t ht).ne').mpr hy_not_int
  have hyt_princ := (isPrincipalSol_iff_not_integrableOn hr_cont hr_pos hp_cont
    ((isContLinearODESol_iff_sturm hr_pos).mpr ⟨yt₁, hyt⟩) le_rfl
    fun t ht ↦ (hyt_pos t ht).ne').mpr hyt_not_int
  have hy₁_eq : y₁ 1 = yt₁ 1 := by
    by_contra hne
    have hlin1 : ∀ c₁ c₂ : ℝ, (∀ t ≥ (1 : ℝ), c₁ * y t + c₂ * yt t = 0) → c₁ = 0 ∧ c₂ = 0 := by
      intro c₁ c₂ hcomb
      have hc12 : c₁ + c₂ = 0 := by simpa [hy_init, hyt_init] using hcomb 1 le_rfl
      have hsol := (hy.const_mul c₁).add (hyt.const_mul c₂)
      have huniq := (uniqueDiffOn_Ici 1 1 le_rfl).eq_deriv _ (hsol.hasDerivWithinAt_left le_rfl)
        ((hasDerivWithinAt_const (1 : ℝ) (Ici 1) (0 : ℝ)).congr (fun s hs ↦ hcomb s hs)
          (hcomb 1 le_rfl))
      have hnum : c₁ * y₁ 1 + c₂ * yt₁ 1 = 0 :=
        (div_eq_zero_iff.mp huniq).resolve_right (hr_pos 1 le_rfl).ne'
      have hc₁ : c₁ = 0 := by
        have : c₂ = -c₁ := by linarith
        rw [this] at hnum
        exact (mul_eq_zero.mp (by linarith : c₁ * (y₁ 1 - yt₁ 1) = 0)).resolve_right
          (sub_ne_zero.mpr hne)
      exact ⟨hc₁, by linarith⟩
    have ht1 := hy_princ.2.2 yt ((isContLinearODESol_iff_sturm hr_pos).mpr ⟨yt₁, hyt⟩) hlin1
    have ht2 := hyt_princ.2.2 y ((isContLinearODESol_iff_sturm hr_pos).mpr ⟨y₁, hy⟩)
      fun c₁ c₂ hcomb ↦ (hlin1 c₂ c₁ fun t ht ↦ by linarith [hcomb t ht]).symm
    have hprod : Tendsto (fun t ↦ (y t / yt t) * (yt t / y t)) atTop (𝓝 0) := by
      simpa using ht1.mul ht2
    have hev1 : (fun t ↦ (y t / yt t) * (yt t / y t)) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      field_simp [(hy_pos t ht).ne', (hyt_pos t ht).ne']
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' hev1.symm) hprod)
  exact eq_on_Ici_of_isSturmLiouvilleSolOn hr_cont hp_cont hy hyt le_rfl
    (hy_init.trans hyt_init.symm) hy₁_eq

end LinearizedPrincipal

end Papers.arxiv_2011_12048
