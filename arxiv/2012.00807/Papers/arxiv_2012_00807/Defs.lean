module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Chinot, Matthias Löffler, Sara van
   de Geer, "On the robustness of minimum norm interpolators and regularized empirical risk
   minimizers", arXiv:2012.00807, https://arxiv.org/abs/2012.00807, DOI:
   https://doi.org/10.1214/22-aos2190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Core Definitions for Minimum Norm Interpolators and Regularized Empirical Risk Minimizers

Foundational definitions and API lemmas on a real inner product space `H` equipped with a
regularization seminorm `N : Seminorm ℝ H` and a covariate probability measure `μ : Measure H`:

- Dual norm `dualNorm`, norm subdifferential `normSubdiff`, and $L_2(\mu)$ / $L_4(\mu)$ prediction
  norms `predNormSq`, `predNorm`, `l4Norm`.
- Minimum norm interpolator `IsMinNormInterpolator`, minimum norm noise interpolator
  `IsNoiseInterpolator`, regularized empirical risk objective `rermObjective`, and RERM `IsRERM`.
- Small-ball assumption `HasSmallBall`, local Rademacher set/complexity/fixed point
  `localRadSet`, `localRadComplexity`, `localRadFixedPoint`, small-ball cone `smallBallCone`,
  and subdifferential constants `subdiffLower` and `subdiffUpper`.

## Main declarations

- `Papers.arxiv_2012_00807.dualNorm`, `Papers.arxiv_2012_00807.normSubdiff`,
  `Papers.arxiv_2012_00807.predNormSq`, `Papers.arxiv_2012_00807.predNorm`,
  `Papers.arxiv_2012_00807.l4Norm`.
- `Papers.arxiv_2012_00807.IsMinNormInterpolator`,
  `Papers.arxiv_2012_00807.IsNoiseInterpolator`, `Papers.arxiv_2012_00807.rermObjective`,
  `Papers.arxiv_2012_00807.IsRERM`.
- `Papers.arxiv_2012_00807.HasSmallBall`, `Papers.arxiv_2012_00807.localRadSet`,
  `Papers.arxiv_2012_00807.localRadComplexity`, `Papers.arxiv_2012_00807.localRadFixedPoint`,
  `Papers.arxiv_2012_00807.smallBallCone`, `Papers.arxiv_2012_00807.subdiffLowerSet`,
  `Papers.arxiv_2012_00807.subdiffLower`, `Papers.arxiv_2012_00807.subdiffUpperSet`,
  `Papers.arxiv_2012_00807.subdiffUpper`.

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`),
Notation and Section 2 (`lines 232–425`).

## Formalization Notes

None in this module (see `DualityAndLowerBound.lean` and `GeneralTheory.lean` for statement
discrepancies).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Pointwise

namespace Papers.arxiv_2012_00807

/-! ### Dual Norm and Subdifferential -/
section DualNormAndSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The dual norm `‖g‖* := sup {⟨g, x⟩ | N x ≤ 1}` associated to a seminorm `N` on a real inner
product space `H`. -/
def dualNorm (N : Seminorm ℝ H) (g : H) : ℝ :=
  sSup {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ}

lemma dualNorm_def (N : Seminorm ℝ H) (g : H) :
    dualNorm N g = sSup {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ} := by rfl

lemma dualNorm_set_nonempty (N : Seminorm ℝ H) (g : H) :
    ({t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ}).Nonempty :=
  ⟨0, 0, by simp, by simp⟩

/-- If `N` dominates a positive multiple of the Hilbert norm, the dual-norm supremum set is
bounded above for every `g : H`. -/
lemma dualNorm_bddAbove_of_coercive {N : Seminorm ℝ H}
    (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x) (g : H) :
    BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ} := by
  obtain ⟨c, hc, hN⟩ := hcoerc
  refine ⟨‖g‖ / c, ?_⟩
  rintro t ⟨x, hx, rfl⟩
  have hxnorm : ‖x‖ ≤ 1 / c := by
    rw [le_div_iff₀ hc, mul_comm]; exact (hN x).trans hx
  calc ⟪g, x⟫_ℝ ≤ ‖g‖ * ‖x‖ := real_inner_le_norm g x
    _ ≤ ‖g‖ * (1 / c) := mul_le_mul_of_nonneg_left hxnorm (norm_nonneg g)
    _ = ‖g‖ / c := by ring

/-- If `⟪g, x⟫_ℝ ≤ M * N x` for all `x`, the dual-norm supremum set for `g` is bounded above. -/
lemma dualNorm_bddAbove_of_forall_inner_le {N : Seminorm ℝ H} {g : H} {M : ℝ}
    (hM : ∀ x : H, ⟪g, x⟫_ℝ ≤ M * N x) :
    BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ} := by
  refine ⟨max M 0, ?_⟩
  rintro t ⟨x, hx, rfl⟩
  calc ⟪g, x⟫_ℝ ≤ M * N x := hM x
    _ ≤ max M 0 * N x := mul_le_mul_of_nonneg_right (le_max_left M 0) (apply_nonneg N x)
    _ ≤ max M 0 * 1 := mul_le_mul_of_nonneg_left hx (le_max_right M 0)
    _ = max M 0 := mul_one _

/-- If `⟪g, x⟫_ℝ ≤ M` for all `x` with `N x ≤ 1`, then `dualNorm N g ≤ M`. -/
lemma dualNorm_le_of_forall_le {N : Seminorm ℝ H} {g : H} {M : ℝ}
    (hM : ∀ x : H, N x ≤ 1 → ⟪g, x⟫_ℝ ≤ M) :
    dualNorm N g ≤ M := by
  rw [dualNorm_def]
  exact csSup_le (dualNorm_set_nonempty N g) fun _ ⟨x, hx, ht⟩ ↦ ht ▸ hM x hx

/-- If `N x ≤ 1` and the dual-norm supremum set is bounded above, then `⟪g, x⟫_ℝ ≤ dualNorm N g`. -/
lemma le_dualNorm_of_le_one {N : Seminorm ℝ H} {g x : H}
    (hbdd : BddAbove {t : ℝ | ∃ y : H, N y ≤ 1 ∧ t = ⟪g, y⟫_ℝ}) (hx : N x ≤ 1) :
    ⟪g, x⟫_ℝ ≤ dualNorm N g :=
  le_csSup hbdd ⟨x, hx, rfl⟩

@[simp]
lemma dualNorm_nonneg (N : Seminorm ℝ H) (g : H) : 0 ≤ dualNorm N g := by
  by_cases hbdd : BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ}
  · exact le_csSup hbdd ⟨0, by simp, by simp⟩
  · simp [dualNorm_def, Real.sSup_of_not_bddAbove hbdd]

@[simp]
lemma dualNorm_zero (N : Seminorm ℝ H) : dualNorm N 0 = 0 := by
  have hset : {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪(0 : H), x⟫_ℝ} = {0} := by
    ext t
    simp only [inner_zero_left, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, ht⟩ ↦ ht, fun ht ↦ ⟨0, by simp, ht⟩⟩
  rw [dualNorm_def, hset, csSup_singleton]

@[simp]
lemma dualNorm_neg (N : Seminorm ℝ H) (g : H) : dualNorm N (-g) = dualNorm N g := by
  have hset : {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪-g, x⟫_ℝ} =
      {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ} := by
    ext t
    exact ⟨fun ⟨x, hx, ht⟩ ↦ ⟨-x, by simpa using hx, by simpa using ht⟩,
      fun ⟨x, hx, ht⟩ ↦ ⟨-x, by simpa using hx, by simpa using ht⟩⟩
  rw [dualNorm_def, dualNorm_def, hset]

lemma dualNorm_smul (N : Seminorm ℝ H) (c : ℝ) (g : H) :
    dualNorm N (c • g) = |c| * dualNorm N g := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hpos : ∀ a : ℝ, 0 < a → dualNorm N (a • g) = a * dualNorm N g := by
    intro a ha
    have hset : {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪a • g, x⟫_ℝ} =
        a • {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ} := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟪g, x⟫_ℝ, ⟨x, hx, rfl⟩, by simp [smul_eq_mul, real_inner_smul_left]⟩
      · rintro ⟨s, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by simp [smul_eq_mul, real_inner_smul_left]⟩
    rw [dualNorm_def, dualNorm_def, hset, Real.sSup_smul_of_nonneg ha.le, smul_eq_mul]
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · have hneg : c • g = -((-c) • g) := by simp
    rw [hneg, dualNorm_neg, hpos (-c) (neg_pos.mpr hlt), abs_of_neg hlt]
  · rw [hpos c hgt, abs_of_pos hgt]

lemma dualNorm_add_le {N : Seminorm ℝ H} {g₁ g₂ : H}
    (h₁ : BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g₁, x⟫_ℝ})
    (h₂ : BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g₂, x⟫_ℝ}) :
    dualNorm N (g₁ + g₂) ≤ dualNorm N g₁ + dualNorm N g₂ := by
  rw [dualNorm_def]
  refine csSup_le (dualNorm_set_nonempty N (g₁ + g₂)) ?_
  rintro t ⟨x, hx, rfl⟩
  rw [inner_add_left]
  exact add_le_add (le_csSup h₁ ⟨x, hx, rfl⟩) (le_csSup h₂ ⟨x, hx, rfl⟩)

lemma inner_le_dualNorm_mul {N : Seminorm ℝ H} {g : H}
    (hbdd : BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ}) (x : H) :
    ⟪g, x⟫_ℝ ≤ dualNorm N g * N x := by
  rcases eq_or_lt_of_le (apply_nonneg N x) with h0 | hpos
  · have hzero : ⟪g, x⟫_ℝ ≤ 0 := by
      by_contra hlt; push Not at hlt
      obtain ⟨M, hM⟩ := hbdd
      let c : ℝ := (max M 0 + 1) / ⟪g, x⟫_ℝ
      have hNc : N (c • x) ≤ 1 := by
        rw [map_smul_eq_mul, ← h0, mul_zero]; exact zero_le_one
      have hle : ⟪g, c • x⟫_ℝ ≤ M := hM ⟨c • x, hNc, rfl⟩
      rw [real_inner_smul_right] at hle
      have hval : c * ⟪g, x⟫_ℝ = max M 0 + 1 := div_mul_cancel₀ _ hlt.ne'
      linarith [le_max_left M 0]
    rw [← h0, mul_zero]; exact hzero
  · have hunit : N ((N x)⁻¹ • x) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have hle : ⟪g, (N x)⁻¹ • x⟫_ℝ ≤ dualNorm N g := le_csSup hbdd ⟨(N x)⁻¹ • x, hunit, rfl⟩
    rw [real_inner_smul_right] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    rw [inv_mul_eq_div, div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith

lemma abs_inner_le_dualNorm_mul {N : Seminorm ℝ H} {g : H}
    (hbdd : BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ}) (x : H) :
    |⟪g, x⟫_ℝ| ≤ dualNorm N g * N x := by
  rw [abs_le]
  refine ⟨?_, inner_le_dualNorm_mul hbdd x⟩
  have hneg := inner_le_dualNorm_mul hbdd (-x)
  rw [inner_neg_right, map_neg_eq_map] at hneg
  linarith

lemma inner_le_mul_of_dualNorm_le {N : Seminorm ℝ H} {g : H} {M : ℝ}
    (hbdd : BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ})
    (hM : dualNorm N g ≤ M) (x : H) :
    ⟪g, x⟫_ℝ ≤ M * N x :=
  (inner_le_dualNorm_mul hbdd x).trans (mul_le_mul_of_nonneg_right hM (apply_nonneg N x))

/-- The subdifferential of a seminorm `N` at `hStar`:
`∂N(hStar) = {g : H | ‖g‖* ≤ 1 ∧ ⟨g, hStar⟩ = N hStar}`. -/
def normSubdiff (N : Seminorm ℝ H) (hStar : H) : Set H :=
  {g : H | dualNorm N g ≤ 1 ∧ ⟪g, hStar⟫_ℝ = N hStar}

@[simp]
lemma mem_normSubdiff_iff (N : Seminorm ℝ H) (hStar g : H) :
    g ∈ normSubdiff N hStar ↔ dualNorm N g ≤ 1 ∧ ⟪g, hStar⟫_ℝ = N hStar := Iff.rfl

lemma dualNorm_eq_one_of_mem_normSubdiff {N : Seminorm ℝ H} {hStar g : H}
    (hg : g ∈ normSubdiff N hStar) (hN : N hStar ≠ 0)
    (hbdd : BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ}) :
    dualNorm N g = 1 := by
  have hpos : 0 < N hStar := lt_of_le_of_ne (apply_nonneg N hStar) hN.symm
  have h1 : N hStar ≤ dualNorm N g * N hStar := by
    have hmul := inner_le_dualNorm_mul hbdd hStar
    rwa [hg.2] at hmul
  exact le_antisymm hg.1 (by nlinarith)

lemma inner_sub_le_norm_sub_of_mem_normSubdiff {N : Seminorm ℝ H} {hStar g : H}
    (hg : g ∈ normSubdiff N hStar)
    (hbdd : BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ}) (h : H) :
    ⟪g, h - hStar⟫_ℝ ≤ N h - N hStar := by
  rw [inner_sub_right, hg.2]
  have hle : ⟪g, h⟫_ℝ ≤ N h := by simpa using inner_le_mul_of_dualNorm_le hbdd hg.1 h
  linarith

lemma norm_sub_le_inner_sub_of_mem_normSubdiff {N : Seminorm ℝ H} {hStar g : H}
    (hg : g ∈ normSubdiff N hStar)
    (hbdd : BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ}) (h : H) :
    N hStar - N h ≤ ⟪g, hStar - h⟫_ℝ := by
  have h1 := inner_sub_le_norm_sub_of_mem_normSubdiff hg hbdd h
  rw [show hStar - h = -(h - hStar) by abel, inner_neg_right]; linarith

/-- On a complete real Hilbert space, every continuous seminorm `N` has nonempty subdifferential
at every point `hStar : H` (via Hahn–Banach and Riesz representation). -/
lemma normSubdiff_nonempty_of_continuous [CompleteSpace H] {N : Seminorm ℝ H}
    (hN_cont : Continuous N) (hStar : H) :
    (normSubdiff N hStar).Nonempty := by
  by_cases h0 : N hStar = 0
  · exact ⟨0, by simp, by simp [h0]⟩
  have hpos : 0 < N hStar := lt_of_le_of_ne (apply_nonneg N hStar) (Ne.symm h0)
  have hne : hStar ≠ 0 := fun heq ↦ h0 (by rw [heq, map_zero])
  let S : Submodule ℝ H := Submodule.span ℝ {hStar}
  have hlin : ∀ x : S, ∃ c : ℝ, c • hStar = (x : H) := fun x ↦
    Submodule.mem_span_singleton.mp x.2
  let f : Module.Dual ℝ S :=
    { toFun := fun x ↦ (⟪hStar, (x : H)⟫_ℝ / ‖hStar‖ ^ 2) * N hStar
      map_add' := fun x y ↦ by simp only [Submodule.coe_add, inner_add_right, add_div, add_mul]
      map_smul' := fun r x ↦ by
        simp only [Submodule.coe_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
  have hf_le : ∀ x : S, f x ≤ N x := by
    intro x
    obtain ⟨c, hc⟩ := hlin x
    have hfval : f x = c * N hStar := by
      change (⟪hStar, (x : H)⟫_ℝ / ‖hStar‖ ^ 2) * N hStar = c * N hStar
      rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))]
    rw [hfval, ← hc, map_smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_abs_self c) hpos.le
  obtain ⟨L, hL_ext, hL_bound⟩ :=
    Module.Dual.exists_continuous_extension_of_le_seminorm_real S f hN_cont hf_le
  let g : H := (InnerProductSpace.toDual ℝ H).symm L
  have hg_inner : ∀ x : H, ⟪g, x⟫_ℝ = L x := fun x ↦ by simp [g]
  refine ⟨g, ?_, ?_⟩
  · rw [dualNorm_def]
    refine csSup_le (dualNorm_set_nonempty N g) ?_
    rintro t ⟨x, hx, rfl⟩
    rw [hg_inner x]
    exact ((le_abs_self (L x)).trans (hL_bound x)).trans hx
  · rw [hg_inner hStar, hL_ext ⟨hStar, Submodule.subset_span (Set.mem_singleton hStar)⟩]
    change (⟪hStar, hStar⟫_ℝ / ‖hStar‖ ^ 2) * N hStar = N hStar
    rw [real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)), one_mul]

end DualNormAndSubdiff

/-! ### $L_2(\mu)$ and $L_4(\mu)$ Prediction Norms -/
section PredictionNorms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

/-- Squared $L_2(\mu)$ prediction norm `‖⟨h, X⟩‖_{L₂(μ)}² = ∫ ⟨h, x⟩² dμ(x)`. -/
def predNormSq (μ : Measure H) (h : H) : ℝ :=
  ∫ x, ⟪h, x⟫_ℝ ^ 2 ∂μ

/-- $L_2(\mu)$ prediction seminorm `‖⟨h, X⟩‖_{L₂(μ)} = √(∫ ⟨h, x⟩² dμ(x))`. -/
def predNorm (μ : Measure H) (h : H) : ℝ :=
  Real.sqrt (predNormSq μ h)

/-- $L_4(\mu)$ moment quantity `‖⟨h, X⟩‖_{L₄(μ)} = (∫ ⟨h, x⟩⁴ dμ(x))^{1/4}`. -/
def l4Norm (μ : Measure H) (h : H) : ℝ :=
  (∫ x, ⟪h, x⟫_ℝ ^ 4 ∂μ) ^ ((1 : ℝ) / 4)

lemma predNormSq_def (μ : Measure H) (h : H) :
    predNormSq μ h = ∫ x, ⟪h, x⟫_ℝ ^ 2 ∂μ := by rfl

lemma predNorm_def (μ : Measure H) (h : H) :
    predNorm μ h = Real.sqrt (predNormSq μ h) := by rfl

lemma l4Norm_def (μ : Measure H) (h : H) :
    l4Norm μ h = (∫ x, ⟪h, x⟫_ℝ ^ 4 ∂μ) ^ ((1 : ℝ) / 4) := by rfl

@[simp]
lemma predNormSq_nonneg (μ : Measure H) (h : H) : 0 ≤ predNormSq μ h :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp]
lemma predNorm_nonneg (μ : Measure H) (h : H) : 0 ≤ predNorm μ h :=
  Real.sqrt_nonneg _

@[simp]
lemma predNorm_sq (μ : Measure H) (h : H) : predNorm μ h ^ 2 = predNormSq μ h :=
  Real.sq_sqrt (predNormSq_nonneg μ h)

@[simp]
lemma predNormSq_zero (μ : Measure H) : predNormSq μ 0 = 0 := by
  simp [predNormSq_def]

@[simp]
lemma predNorm_zero (μ : Measure H) : predNorm μ 0 = 0 := by
  simp [predNorm_def]

@[simp]
lemma l4Norm_nonneg (μ : Measure H) (h : H) : 0 ≤ l4Norm μ h :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _

lemma l4Norm_pow_four (μ : Measure H) (h : H) :
    l4Norm μ h ^ 4 = ∫ x, ⟪h, x⟫_ℝ ^ 4 ∂μ := by
  rw [l4Norm_def]
  have hnn : 0 ≤ ∫ x, ⟪h, x⟫_ℝ ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num

lemma predNormSq_smul (μ : Measure H) (c : ℝ) (h : H) :
    predNormSq μ (c • h) = c ^ 2 * predNormSq μ h := by
  rw [predNormSq_def, predNormSq_def]
  have heq : (fun x ↦ ⟪c • h, x⟫_ℝ ^ 2) = fun x ↦ c ^ 2 * ⟪h, x⟫_ℝ ^ 2 := by
    ext x; rw [real_inner_smul_left, mul_pow]
  rw [heq, integral_const_mul]

lemma predNorm_smul (μ : Measure H) (c : ℝ) (h : H) :
    predNorm μ (c • h) = |c| * predNorm μ h := by
  rw [predNorm_def, predNorm_def, predNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

@[simp]
lemma predNormSq_neg (μ : Measure H) (h : H) : predNormSq μ (-h) = predNormSq μ h := by
  simpa using predNormSq_smul μ (-1) h

@[simp]
lemma predNorm_neg (μ : Measure H) (h : H) : predNorm μ (-h) = predNorm μ h := by
  simpa using predNorm_smul μ (-1) h

/-- Quadratic Cauchy–Schwarz / Minkowski inequality for `predNormSq` under $L^2(\mu)$
integrability. -/
lemma predNormSq_add_le {μ : Measure H} {h₁ h₂ : H}
    (h1 : Integrable (fun x ↦ ⟪h₁, x⟫_ℝ ^ 2) μ)
    (h2 : Integrable (fun x ↦ ⟪h₂, x⟫_ℝ ^ 2) μ)
    (h12 : Integrable (fun x ↦ ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ) μ) :
    predNormSq μ (h₁ + h₂) ≤ (predNorm μ h₁ + predNorm μ h₂) ^ 2 := by
  have hexp : (fun x ↦ ⟪h₁ + h₂, x⟫_ℝ ^ 2) =
      fun x ↦ (⟪h₁, x⟫_ℝ ^ 2 + ⟪h₂, x⟫_ℝ ^ 2) + 2 * (⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ) := by
    ext x; rw [inner_add_left]; ring
  have hsum : predNormSq μ (h₁ + h₂) =
      predNormSq μ h₁ + predNormSq μ h₂ + 2 * ∫ x, ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ ∂μ := by
    rw [predNormSq_def, hexp, integral_add (f := fun x ↦ ⟪h₁, x⟫_ℝ ^ 2 + ⟪h₂, x⟫_ℝ ^ 2)
      (g := fun x ↦ 2 * (⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ)) (h1.add h2) (h12.const_mul 2),
      integral_add h1 h2, integral_const_mul]; rfl
  have hquad : ∀ t : ℝ, 0 ≤ predNormSq μ h₁ * t ^ 2 +
      2 * (∫ x, ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ ∂μ) * t + predNormSq μ h₂ := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * ⟪h₁, x⟫_ℝ + ⟪h₂, x⟫_ℝ) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hrew : (fun x ↦ (t * ⟪h₁, x⟫_ℝ + ⟪h₂, x⟫_ℝ) ^ 2) =
        fun x ↦ (t ^ 2 * ⟪h₁, x⟫_ℝ ^ 2 + 2 * t * (⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ)) + ⟪h₂, x⟫_ℝ ^ 2 := by
      ext x; ring
    rw [hrew, integral_add (f := fun x ↦ t ^ 2 * ⟪h₁, x⟫_ℝ ^ 2 + 2 * t * (⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ))
      (g := fun x ↦ ⟪h₂, x⟫_ℝ ^ 2) ((h1.const_mul (t ^ 2)).add (h12.const_mul (2 * t))) h2,
      integral_add (f := fun x ↦ t ^ 2 * ⟪h₁, x⟫_ℝ ^ 2)
        (g := fun x ↦ 2 * t * (⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ))
        (h1.const_mul (t ^ 2)) (h12.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    rw [predNormSq_def, predNormSq_def]; linarith
  have hcs : ∫ x, ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ ∂μ ≤ predNorm μ h₁ * predNorm μ h₂ := by
    by_cases ha : predNormSq μ h₁ = 0
    · have hzero : ∫ x, ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ ∂μ = 0 := by
        by_contra hne
        let t := -(predNormSq μ h₂ + 1) / (2 * ∫ x, ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ ∂μ)
        have ht : 0 ≤ 2 * (∫ x, ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ ∂μ) * t + predNormSq μ h₂ := by
          simpa [ha] using hquad t
        have hmul : 2 * (∫ x, ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ ∂μ) * t = -(predNormSq μ h₂ + 1) :=
          mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)
        linarith
      rw [hzero, predNorm_def, ha, Real.sqrt_zero, zero_mul]
    · have ha_pos : 0 < predNormSq μ h₁ := lt_of_le_of_ne (predNormSq_nonneg μ h₁) (Ne.symm ha)
      have hdisc := mul_nonneg
        (hquad (-(∫ x, ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ ∂μ) / predNormSq μ h₁)) ha_pos.le
      have halg : (predNormSq μ h₁ *
          (-(∫ x, ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ ∂μ) / predNormSq μ h₁) ^ 2 +
          2 * (∫ x, ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ ∂μ) *
            (-(∫ x, ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ ∂μ) / predNormSq μ h₁) +
          predNormSq μ h₂) * predNormSq μ h₁ =
          predNormSq μ h₁ * predNormSq μ h₂ - (∫ x, ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ ∂μ) ^ 2 := by
        field_simp [ha]; ring
      have hsq : (∫ x, ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ ∂μ) ^ 2 ≤ (predNorm μ h₁ * predNorm μ h₂) ^ 2 := by
        rw [mul_pow, predNorm_sq, predNorm_sq]; linarith
      exact le_of_sq_le_sq hsq (mul_nonneg (predNorm_nonneg μ h₁) (predNorm_nonneg μ h₂))
  rw [hsum, add_sq, predNorm_sq, predNorm_sq]; linarith

lemma predNorm_add_le {μ : Measure H} {h₁ h₂ : H}
    (h1 : Integrable (fun x ↦ ⟪h₁, x⟫_ℝ ^ 2) μ)
    (h2 : Integrable (fun x ↦ ⟪h₂, x⟫_ℝ ^ 2) μ)
    (h12 : Integrable (fun x ↦ ⟪h₁, x⟫_ℝ * ⟪h₂, x⟫_ℝ) μ) :
    predNorm μ (h₁ + h₂) ≤ predNorm μ h₁ + predNorm μ h₂ :=
  Real.sqrt_le_iff.mpr
    ⟨add_nonneg (predNorm_nonneg μ h₁) (predNorm_nonneg μ h₂), predNormSq_add_le h1 h2 h12⟩

lemma predNorm_add_le_of_memLp {μ : Measure H} {h₁ h₂ : H}
    (h1 : MemLp (fun x ↦ ⟪h₁, x⟫_ℝ) 2 μ) (h2 : MemLp (fun x ↦ ⟪h₂, x⟫_ℝ) 2 μ) :
    predNorm μ (h₁ + h₂) ≤ predNorm μ h₁ + predNorm μ h₂ :=
  predNorm_add_le h1.integrable_sq h2.integrable_sq (h1.integrable_mul h2)

lemma predNormSq_add_le_two_mul_add {μ : Measure H} {h₁ h₂ : H}
    (h1 : Integrable (fun x ↦ ⟪h₁, x⟫_ℝ ^ 2) μ)
    (h2 : Integrable (fun x ↦ ⟪h₂, x⟫_ℝ ^ 2) μ)
    (h12_sq : Integrable (fun x ↦ ⟪h₁ + h₂, x⟫_ℝ ^ 2) μ) :
    predNormSq μ (h₁ + h₂) ≤ 2 * (predNormSq μ h₁ + predNormSq μ h₂) := by
  rw [predNormSq_def, predNormSq_def, predNormSq_def, ← integral_add h1 h2, ← integral_const_mul]
  refine integral_mono h12_sq ((h1.add h2).const_mul 2) fun x ↦ ?_
  rw [inner_add_left]; nlinarith [sq_nonneg (⟪h₁, x⟫_ℝ - ⟪h₂, x⟫_ℝ)]

end PredictionNorms

/-! ### Estimators: Minimum Norm Interpolator, Noise Interpolator, and RERM -/
section Estimators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Predicate asserting that `hHat` is a minimum `N`-norm interpolator of `(X, Y)`. -/
def IsMinNormInterpolator {n : ℕ} (N : Seminorm ℝ H) (X : Fin n → H) (Y : Fin n → ℝ)
    (hHat : H) : Prop :=
  (∀ i, ⟪X i, hHat⟫_ℝ = Y i) ∧ ∀ h, (∀ i, ⟪X i, h⟫_ℝ = Y i) → N hHat ≤ N h

@[simp]
lemma isMinNormInterpolator_iff {n : ℕ} (N : Seminorm ℝ H) (X : Fin n → H) (Y : Fin n → ℝ)
    (hHat : H) :
    IsMinNormInterpolator N X Y hHat ↔
      (∀ i, ⟪X i, hHat⟫_ℝ = Y i) ∧ ∀ h, (∀ i, ⟪X i, h⟫_ℝ = Y i) → N hHat ≤ N h := Iff.rfl

/-- Predicate asserting that `νHat` is a minimum `N`-norm interpolator of the error vector `ξ`. -/
def IsNoiseInterpolator {n : ℕ} (N : Seminorm ℝ H) (X : Fin n → H) (ξ : Fin n → ℝ)
    (νHat : H) : Prop :=
  IsMinNormInterpolator N X ξ νHat

@[simp]
lemma isNoiseInterpolator_iff {n : ℕ} (N : Seminorm ℝ H) (X : Fin n → H) (ξ : Fin n → ℝ)
    (νHat : H) :
    IsNoiseInterpolator N X ξ νHat ↔ IsMinNormInterpolator N X ξ νHat := Iff.rfl

/-- Objective function of the regularized empirical risk minimizer (RERM):
`n⁻¹ ∑ i, (Y i - ⟨X i, h⟩)² + 2 λ N h`. -/
def rermObjective {n : ℕ} (N : Seminorm ℝ H) (X : Fin n → H) (Y : Fin n → ℝ) (lam : ℝ)
    (h : H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (Y i - ⟪X i, h⟫_ℝ) ^ 2 + 2 * lam * N h

lemma rermObjective_def {n : ℕ} (N : Seminorm ℝ H) (X : Fin n → H) (Y : Fin n → ℝ) (lam : ℝ)
    (h : H) :
    rermObjective N X Y lam h =
      (n : ℝ)⁻¹ * ∑ i, (Y i - ⟪X i, h⟫_ℝ) ^ 2 + 2 * lam * N h := by rfl

/-- Predicate asserting that `hLam` minimizes `rermObjective N X Y lam` over `H`. -/
def IsRERM {n : ℕ} (N : Seminorm ℝ H) (X : Fin n → H) (Y : Fin n → ℝ) (lam : ℝ)
    (hLam : H) : Prop :=
  ∀ h, rermObjective N X Y lam hLam ≤ rermObjective N X Y lam h

@[simp]
lemma isRERM_iff {n : ℕ} (N : Seminorm ℝ H) (X : Fin n → H) (Y : Fin n → ℝ) (lam : ℝ)
    (hLam : H) :
    IsRERM N X Y lam hLam ↔ ∀ h, rermObjective N X Y lam hLam ≤ rermObjective N X Y lam h :=
  Iff.rfl

end Estimators

/-! ### Small-Ball Condition, Local Rademacher Complexity, Cone, and Subdifferential Constants -/
section ComplexityAndGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

/-- The small-ball assumption (SB) with parameters `κ, δ`:
`∀ h : H, δ ≤ μ.real {x : H | κ * predNorm μ h ≤ |⟪x, h⟫_ℝ|}`. -/
def HasSmallBall (μ : Measure H) (κ δ : ℝ) : Prop :=
  ∀ h : H, δ ≤ μ.real {x : H | κ * predNorm μ h ≤ |⟪x, h⟫_ℝ|}

@[simp]
lemma hasSmallBall_iff (μ : Measure H) (κ δ : ℝ) :
    HasSmallBall μ κ δ ↔ ∀ h : H, δ ≤ μ.real {x : H | κ * predNorm μ h ≤ |⟪x, h⟫_ℝ|} :=
  Iff.rfl

/-- Localized unit `N`-ball with $L_2(\mu)$ radius `r`. -/
def localRadSet (N : Seminorm ℝ H) (μ : Measure H) (r : ℝ) : Set H :=
  {h : H | N h ≤ 1 ∧ predNorm μ h ≤ r}

@[simp]
lemma mem_localRadSet_iff (N : Seminorm ℝ H) (μ : Measure H) (r : ℝ) (h : H) :
    h ∈ localRadSet N μ r ↔ N h ≤ 1 ∧ predNorm μ h ≤ r := Iff.rfl

lemma zero_mem_localRadSet {N : Seminorm ℝ H} {μ : Measure H} {r : ℝ} (hr : 0 ≤ r) :
    (0 : H) ∈ localRadSet N μ r := by simp [hr]

lemma localRadSet_mono {N : Seminorm ℝ H} {μ : Measure H} {r₁ r₂ : ℝ} (hle : r₁ ≤ r₂) :
    localRadSet N μ r₁ ⊆ localRadSet N μ r₂ :=
  fun _ hh ↦ ⟨hh.1, hh.2.trans hle⟩

/-- Unnormalized local Rademacher complexity over `localRadSet N μ r`. -/
def localRadComplexity (N : Seminorm ℝ H) (μ : Measure H) (n : ℕ) (r : ℝ) : ℝ :=
  ∫ x : Fin n → H,
    (𝔼 ε : Fin n → ℤˣ,
      sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r))
    ∂(Measure.pi fun _ : Fin n ↦ μ)

lemma localRadComplexity_def (N : Seminorm ℝ H) (μ : Measure H) (n : ℕ) (r : ℝ) :
    localRadComplexity N μ n r =
      ∫ x : Fin n → H,
        (𝔼 ε : Fin n → ℤˣ,
          sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r))
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by rfl

/-- Local Rademacher complexity fixed point `r*(γ)`. -/
def localRadFixedPoint (N : Seminorm ℝ H) (μ : Measure H) (n : ℕ) (γ : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ localRadComplexity N μ n r ≤ γ * (n : ℝ) * r}

lemma localRadFixedPoint_def (N : Seminorm ℝ H) (μ : Measure H) (n : ℕ) (γ : ℝ) :
    localRadFixedPoint N μ n γ =
      sInf {r : ℝ | 0 < r ∧ localRadComplexity N μ n r ≤ γ * (n : ℝ) * r} := by rfl

@[simp]
lemma localRadFixedPoint_nonneg (N : Seminorm ℝ H) (μ : Measure H) (n : ℕ) (γ : ℝ) :
    0 ≤ localRadFixedPoint N μ n γ :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

lemma localRadFixedPoint_le_of_le {N : Seminorm ℝ H} {μ : Measure H} {n : ℕ} {γ r : ℝ}
    (hr : 0 < r) (hcomp : localRadComplexity N μ n r ≤ γ * (n : ℝ) * r) :
    localRadFixedPoint N μ n γ ≤ r :=
  csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ⟨hr, hcomp⟩

lemma le_localRadFixedPoint_of_forall_lt {N : Seminorm ℝ H} {μ : Measure H} {n : ℕ} {γ r₀ : ℝ}
    (hne : ({r : ℝ | 0 < r ∧ localRadComplexity N μ n r ≤ γ * (n : ℝ) * r}).Nonempty)
    (hgt : ∀ r, 0 < r → r < r₀ → γ * (n : ℝ) * r < localRadComplexity N μ n r) :
    r₀ ≤ localRadFixedPoint N μ n γ := by
  rw [localRadFixedPoint_def]
  refine le_csInf hne fun r hr ↦ ?_
  by_contra hlt; push Not at hlt
  exact not_lt_of_ge hr.2 (hgt r hr.1 hlt)

lemma smul_mem_localRadSet_of_le {N : Seminorm ℝ H} {μ : Measure H} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) {h : H} (hh : h ∈ localRadSet N μ r₂) :
    (r₁ / r₂) • h ∈ localRadSet N μ r₁ := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hle
  have hrat_pos : 0 < r₁ / r₂ := div_pos hr₁ hr₂
  refine ⟨?_, ?_⟩
  · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hrat_pos]
    calc (r₁ / r₂) * N h ≤ (r₁ / r₂) * 1 := mul_le_mul_of_nonneg_left hh.1 hrat_pos.le
      _ ≤ 1 := by rw [mul_one]; exact (div_le_one hr₂).mpr hle
  · rw [predNorm_smul, abs_of_pos hrat_pos]
    calc (r₁ / r₂) * predNorm μ h ≤ (r₁ / r₂) * r₂ :=
          mul_le_mul_of_nonneg_left hh.2 hrat_pos.le
      _ = r₁ := div_mul_cancel₀ _ hr₂.ne'

lemma localRadComplexity_mono {N : Seminorm ℝ H} {μ : Measure H} {n : ℕ}
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂)
    (hbdd₂ : ∀ x : Fin n → H, ∀ ε : Fin n → ℤˣ,
      BddAbove ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r₂))
    (hint₁ : Integrable (fun x : Fin n → H ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r₁))
      (Measure.pi fun _ : Fin n ↦ μ))
    (hint₂ : Integrable (fun x : Fin n → H ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r₂))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    localRadComplexity N μ n r₁ ≤ localRadComplexity N μ n r₂ := by
  rw [localRadComplexity_def, localRadComplexity_def]
  refine integral_mono hint₁ hint₂ fun x ↦ Finset.expect_le_expect fun ε _ ↦ ?_
  exact csSup_le_csSup (hbdd₂ x ε) ⟨0, 0, zero_mem_localRadSet hr₁, by simp⟩
    (Set.image_mono (localRadSet_mono hle))

lemma sSup_rademacher_div_antitone {N : Seminorm ℝ H} {μ : Measure H} {n : ℕ}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) (x : Fin n → H) (ε : Fin n → ℤˣ)
    (hbdd₁ : BddAbove ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r₁)) :
    sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r₂) / r₂ ≤
      sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r₁) / r₁ := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hle
  have hne₂ : ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r₂).Nonempty :=
    ⟨0, 0, zero_mem_localRadSet hr₂.le, by simp⟩
  rw [div_le_iff₀ hr₂]
  refine csSup_le hne₂ ?_
  rintro t ⟨h, hh, rfl⟩
  have hval : ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, (r₁ / r₂) • h⟫_ℝ =
      (r₁ / r₂) * ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ := by
    simp_rw [real_inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsup : (r₁ / r₂) * ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ ≤
      sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r₁) := by
    rw [← hval]
    exact le_csSup hbdd₁ ⟨(r₁ / r₂) • h, smul_mem_localRadSet_of_le hr₁ hle hh, rfl⟩
  have hmul := mul_le_mul_of_nonneg_left hsup (div_nonneg hr₂.le hr₁.le)
  have hcancel : (r₂ / r₁) * (r₁ / r₂) = 1 := by field_simp [hr₁.ne', hr₂.ne']
  calc ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ
      = (r₂ / r₁) * ((r₁ / r₂) * ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (r₂ / r₁) *
          sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r₁) := hmul
    _ = sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r₁) / r₁ * r₂ := by
        ring

/-- Monotonicity of `r ↦ localRadComplexity N μ n r / r` on `(0, ∞)` by star-shapedness. -/
lemma localRadComplexity_div_antitone {N : Seminorm ℝ H} {μ : Measure H} {n : ℕ}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (hbdd₁ : ∀ x : Fin n → H, ∀ ε : Fin n → ℤˣ,
      BddAbove ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r₁))
    (hint₁ : Integrable (fun x : Fin n → H ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r₁))
      (Measure.pi fun _ : Fin n ↦ μ))
    (hint₂ : Integrable (fun x : Fin n → H ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r₂))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    localRadComplexity N μ n r₂ / r₂ ≤ localRadComplexity N μ n r₁ / r₁ := by
  rw [localRadComplexity_def, localRadComplexity_def, ← integral_div, ← integral_div]
  refine integral_mono (hint₂.div_const r₂) (hint₁.div_const r₁) fun x ↦ ?_
  simp only [div_eq_inv_mul, Finset.mul_expect]
  refine Finset.expect_le_expect fun ε _ ↦ ?_
  simpa only [div_eq_inv_mul] using sSup_rademacher_div_antitone hr₁ hle x ε (hbdd₁ x ε)

/-- For every `r > localRadFixedPoint N μ n γ`, `localRadComplexity N μ n r ≤ γ * n * r`. -/
lemma localRadComplexity_le_of_gt_localRadFixedPoint {N : Seminorm ℝ H} {μ : Measure H} {n : ℕ}
    {γ r : ℝ} (hne : ({s : ℝ | 0 < s ∧ localRadComplexity N μ n s ≤ γ * (n : ℝ) * s}).Nonempty)
    (hr : localRadFixedPoint N μ n γ < r)
    (hbdd : ∀ s > 0, ∀ x : Fin n → H, ∀ ε : Fin n → ℤˣ,
      BddAbove ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s))
    (hint : ∀ s > 0, Integrable (fun x : Fin n → H ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    localRadComplexity N μ n r ≤ γ * (n : ℝ) * r := by
  rw [localRadFixedPoint_def] at hr
  obtain ⟨s, ⟨hs_pos, hs_le⟩, hsr⟩ := exists_lt_of_csInf_lt hne hr
  have hr_pos : 0 < r := hs_pos.trans hsr
  have hanti := localRadComplexity_div_antitone hs_pos hsr.le (hbdd s hs_pos)
    (hint s hs_pos) (hint r hr_pos)
  exact (div_le_iff₀ hr_pos).mp (hanti.trans ((div_le_iff₀ hs_pos).mpr hs_le))

/-- The fixed-point inequality `localRadComplexity N μ n (r*(γ)) ≤ γ * n * r*(γ)` holds at
`r = localRadFixedPoint N μ n γ` itself whenever `0 < r*(γ)` and the defining set is nonempty. -/
lemma localRadComplexity_le_at_localRadFixedPoint {N : Seminorm ℝ H} {μ : Measure H} {n : ℕ}
    {γ : ℝ} (hγ : 0 < γ)
    (hne : ({s : ℝ | 0 < s ∧ localRadComplexity N μ n s ≤ γ * (n : ℝ) * s}).Nonempty)
    (hr_pos : 0 < localRadFixedPoint N μ n γ)
    (hbdd : ∀ s > 0, ∀ x : Fin n → H, ∀ ε : Fin n → ℤˣ,
      BddAbove ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s))
    (hint : ∀ s > 0, Integrable (fun x : Fin n → H ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    localRadComplexity N μ n (localRadFixedPoint N μ n γ) ≤
      γ * (n : ℝ) * localRadFixedPoint N μ n γ := by
  set rStar := localRadFixedPoint N μ n γ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (γ * (n : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hr_lt : rStar < rStar + δ := by linarith
  have hmono := localRadComplexity_mono hr_pos.le hr_lt.le (hbdd (rStar + δ) (by linarith))
    (hint rStar hr_pos) (hint (rStar + δ) (by linarith))
  have hgt := localRadComplexity_le_of_gt_localRadFixedPoint hne hr_lt hbdd hint
  have hγn : γ * (n : ℝ) * δ ≤ ε := by
    dsimp [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hγ.le (Nat.cast_nonneg n)]
  linarith

/-- The cone `𝒞_r = {h : H | r * N h ≤ predNorm μ h}`. -/
def smallBallCone (N : Seminorm ℝ H) (μ : Measure H) (r : ℝ) : Set H :=
  {h : H | r * N h ≤ predNorm μ h}

@[simp]
lemma mem_smallBallCone_iff (N : Seminorm ℝ H) (μ : Measure H) (r : ℝ) (h : H) :
    h ∈ smallBallCone N μ r ↔ r * N h ≤ predNorm μ h := Iff.rfl

/-- Domain `H_{r}` for the lower subdifferential constant `Δ`. -/
def subdiffLowerSet (N : Seminorm ℝ H) (μ : Measure H) (r : ℝ) : Set H :=
  {h : H | predNorm μ h ≤ r ∧ N h = 1}

@[simp]
lemma mem_subdiffLowerSet_iff (N : Seminorm ℝ H) (μ : Measure H) (r : ℝ) (h : H) :
    h ∈ subdiffLowerSet N μ r ↔ predNorm μ h ≤ r ∧ N h = 1 := Iff.rfl

/-- Lower subdifferential constant `Δ(r, h*)`. -/
def subdiffLower (N : Seminorm ℝ H) (μ : Measure H) (r : ℝ) (hStar : H) : ℝ :=
  sInf ((fun h ↦ sSup ((fun g ↦ ⟪g, h⟫_ℝ) '' normSubdiff N hStar)) '' subdiffLowerSet N μ r)

lemma subdiffLower_def (N : Seminorm ℝ H) (μ : Measure H) (r : ℝ) (hStar : H) :
    subdiffLower N μ r hStar =
      sInf ((fun h ↦ sSup ((fun g ↦ ⟪g, h⟫_ℝ) '' normSubdiff N hStar)) ''
        subdiffLowerSet N μ r) := by rfl

/-- Domain `H̄_{r}` for the upper subdifferential constant `Δ̄`. -/
def subdiffUpperSet (N : Seminorm ℝ H) (μ : Measure H) (r : ℝ) : Set H :=
  {h : H | predNorm μ h = r ∧ N h ≤ 1}

@[simp]
lemma mem_subdiffUpperSet_iff (N : Seminorm ℝ H) (μ : Measure H) (r : ℝ) (h : H) :
    h ∈ subdiffUpperSet N μ r ↔ predNorm μ h = r ∧ N h ≤ 1 := Iff.rfl

/-- Upper subdifferential constant `Δ̄(r, h*)`. -/
def subdiffUpper (N : Seminorm ℝ H) (μ : Measure H) (r : ℝ) (hStar : H) : ℝ :=
  sSup ((fun h ↦ sInf ((fun g ↦ ⟪g, h⟫_ℝ) '' normSubdiff N hStar)) '' subdiffUpperSet N μ r)

lemma subdiffUpper_def (N : Seminorm ℝ H) (μ : Measure H) (r : ℝ) (hStar : H) :
    subdiffUpper N μ r hStar =
      sSup ((fun h ↦ sInf ((fun g ↦ ⟪g, h⟫_ℝ) '' normSubdiff N hStar)) ''
        subdiffUpperSet N μ r) := by rfl

lemma le_sSup_inner_of_le_subdiffLower {N : Seminorm ℝ H} {μ : Measure H} {r ζ : ℝ} {hStar h : H}
    (hζ : ζ ≤ subdiffLower N μ r hStar)
    (hbdd : BddBelow ((fun u ↦ sSup ((fun g ↦ ⟪g, u⟫_ℝ) '' normSubdiff N hStar)) ''
      subdiffLowerSet N μ r))
    (hh : h ∈ subdiffLowerSet N μ r) :
    ζ ≤ sSup ((fun g ↦ ⟪g, h⟫_ℝ) '' normSubdiff N hStar) :=
  hζ.trans (csInf_le hbdd ⟨h, hh, rfl⟩)

lemma sInf_inner_le_of_subdiffUpper_le {N : Seminorm ℝ H} {μ : Measure H} {r ζBar : ℝ}
    {hStar h : H} (hζ : subdiffUpper N μ r hStar ≤ ζBar)
    (hbdd : BddAbove ((fun u ↦ sInf ((fun g ↦ ⟪g, u⟫_ℝ) '' normSubdiff N hStar)) ''
      subdiffUpperSet N μ r))
    (hh : h ∈ subdiffUpperSet N μ r) :
    sInf ((fun g ↦ ⟪g, h⟫_ℝ) '' normSubdiff N hStar) ≤ ζBar :=
  (le_csSup hbdd ⟨h, hh, rfl⟩).trans hζ

/-- Pointwise certificate for `ζ ≤ subdiffLower N μ r hStar`. -/
lemma le_subdiffLower_of_forall_exists {N : Seminorm ℝ H} {μ : Measure H} {r ζ : ℝ} {hStar : H}
    (hne : (subdiffLowerSet N μ r).Nonempty)
    (hdual_bdd : ∀ g ∈ normSubdiff N hStar,
      BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ})
    (hcert : ∀ h ∈ subdiffLowerSet N μ r, ∃ g ∈ normSubdiff N hStar, ζ ≤ ⟪g, h⟫_ℝ) :
    ζ ≤ subdiffLower N μ r hStar := by
  rw [subdiffLower_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨g, hg, hgh⟩ := hcert h hh
  have hbdd_h : BddAbove ((fun g' ↦ ⟪g', h⟫_ℝ) '' normSubdiff N hStar) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨g', hg', rfl⟩
    have h1 := inner_le_mul_of_dualNorm_le (hdual_bdd g' hg') hg'.1 h
    rw [hh.2, mul_one] at h1; exact h1
  exact hgh.trans (le_csSup hbdd_h ⟨g, hg, rfl⟩)

/-- Pointwise certificate for `subdiffUpper N μ r hStar ≤ ζBar` when `0 ≤ ζBar`. -/
lemma subdiffUpper_le_of_forall_exists {N : Seminorm ℝ H} {μ : Measure H} {r ζBar : ℝ} {hStar : H}
    (hζ_nonneg : 0 ≤ ζBar)
    (hdual_bdd : ∀ g ∈ normSubdiff N hStar,
      BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ})
    (hcert : ∀ h ∈ subdiffUpperSet N μ r, ∃ g ∈ normSubdiff N hStar, ⟪g, h⟫_ℝ ≤ ζBar) :
    subdiffUpper N μ r hStar ≤ ζBar := by
  rw [subdiffUpper_def]
  rcases (subdiffUpperSet N μ r).eq_empty_or_nonempty with hemp | hne
  · simp [hemp, hζ_nonneg]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨g, hg, hgh⟩ := hcert h hh
  have hbdd_h : BddBelow ((fun g' ↦ ⟪g', h⟫_ℝ) '' normSubdiff N hStar) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨g', hg', rfl⟩
    have h1 := abs_inner_le_dualNorm_mul (hdual_bdd g' hg') h
    have h2 : dualNorm N g' * N h ≤ 1 := by
      calc dualNorm N g' * N h ≤ 1 * N h := mul_le_mul_of_nonneg_right hg'.1 (apply_nonneg N h)
        _ = N h := one_mul _
        _ ≤ 1 := hh.2
    linarith [(abs_le.mp (h1.trans h2)).1]
  exact (csInf_le hbdd_h ⟨g, hg, rfl⟩).trans hgh

/-- Boundedness below of the inner-supremum set defining `subdiffLower` whenever `normSubdiff` is
nonempty and every `g ∈ normSubdiff N hStar` has finite dual norm. -/
lemma bddBelow_subdiffLower_image {N : Seminorm ℝ H} {μ : Measure H} {r : ℝ} {hStar : H}
    (hsub_ne : (normSubdiff N hStar).Nonempty)
    (hdual_bdd : ∀ g ∈ normSubdiff N hStar,
      BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ}) :
    BddBelow ((fun u ↦ sSup ((fun g ↦ ⟪g, u⟫_ℝ) '' normSubdiff N hStar)) ''
      subdiffLowerSet N μ r) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨g₀, hg₀⟩ := hsub_ne
  have hbdd_u : BddAbove ((fun g ↦ ⟪g, u⟫_ℝ) '' normSubdiff N hStar) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have h1 := inner_le_mul_of_dualNorm_le (hdual_bdd g hg) hg.1 u
    rw [hu.2, mul_one] at h1; exact h1
  have hlow : -1 ≤ ⟪g₀, u⟫_ℝ := by
    have h1 := abs_inner_le_dualNorm_mul (hdual_bdd g₀ hg₀) u
    rw [hu.2, mul_one] at h1
    linarith [(abs_le.mp (h1.trans hg₀.1)).1]
  exact hlow.trans (le_csSup hbdd_u ⟨g₀, hg₀, rfl⟩)

/-- Boundedness above of the inner-infimum set defining `subdiffUpper` whenever `normSubdiff` is
nonempty and every `g ∈ normSubdiff N hStar` has finite dual norm. -/
lemma bddAbove_subdiffUpper_image {N : Seminorm ℝ H} {μ : Measure H} {r : ℝ} {hStar : H}
    (hsub_ne : (normSubdiff N hStar).Nonempty)
    (hdual_bdd : ∀ g ∈ normSubdiff N hStar,
      BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ}) :
    BddAbove ((fun u ↦ sInf ((fun g ↦ ⟪g, u⟫_ℝ) '' normSubdiff N hStar)) ''
      subdiffUpperSet N μ r) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨g₀, hg₀⟩ := hsub_ne
  have hbdd_u : BddBelow ((fun g ↦ ⟪g, u⟫_ℝ) '' normSubdiff N hStar) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have h1 := abs_inner_le_dualNorm_mul (hdual_bdd g hg) u
    have h2 : dualNorm N g * N u ≤ 1 := by
      calc dualNorm N g * N u ≤ 1 * N u := mul_le_mul_of_nonneg_right hg.1 (apply_nonneg N u)
        _ = N u := one_mul _
        _ ≤ 1 := hu.2
    linarith [(abs_le.mp (h1.trans h2)).1]
  have hup : ⟪g₀, u⟫_ℝ ≤ 1 := by
    have h1 := inner_le_mul_of_dualNorm_le (hdual_bdd g₀ hg₀) hg₀.1 u
    linarith [hu.2]
  exact (csInf_le hbdd_u ⟨g₀, hg₀, rfl⟩).trans hup

/-- Lower bound on `N h - N hStar` outside `smallBallCone N μ r` from `subdiffLower`. -/
lemma sub_le_norm_sub_of_le_subdiffLower {N : Seminorm ℝ H} {μ : Measure H} {r ζ : ℝ}
    {hStar h : H} (hnotcone : h - hStar ∉ smallBallCone N μ r)
    (hζ : ζ ≤ subdiffLower N μ r hStar)
    (hsub_ne : (normSubdiff N hStar).Nonempty)
    (hdual_bdd : ∀ g ∈ normSubdiff N hStar,
      BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ}) :
    ζ * N (h - hStar) ≤ N h - N hStar := by
  have hlt : predNorm μ (h - hStar) < r * N (h - hStar) := by
    simpa [mem_smallBallCone_iff] using hnotcone
  have hNpos : 0 < N (h - hStar) := by
    by_contra hle
    have h0 : N (h - hStar) = 0 := le_antisymm (not_lt.mp hle) (apply_nonneg N _)
    rw [h0, mul_zero] at hlt; exact not_lt_of_ge (predNorm_nonneg μ _) hlt
  let u : H := (N (h - hStar))⁻¹ • (h - hStar)
  have hu_mem : u ∈ subdiffLowerSet N μ r := by
    refine ⟨?_, ?_⟩
    · rw [predNorm_smul, abs_of_pos (inv_pos.mpr hNpos), inv_mul_le_iff₀ hNpos]; linarith
    · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos),
        inv_mul_cancel₀ hNpos.ne']
  have hbdd := bddBelow_subdiffLower_image (μ := μ) (r := r) hsub_ne hdual_bdd
  have hsup_ge := le_sSup_inner_of_le_subdiffLower hζ hbdd hu_mem
  have hsup_le : sSup ((fun g ↦ ⟪g, u⟫_ℝ) '' normSubdiff N hStar) ≤
      (N h - N hStar) / N (h - hStar) := by
    refine csSup_le (hsub_ne.image _) ?_
    rintro t ⟨g, hg, rfl⟩
    change ⟪g, u⟫_ℝ ≤ (N h - N hStar) / N (h - hStar)
    rw [show ⟪g, u⟫_ℝ = ⟪g, h - hStar⟫_ℝ / N (h - hStar) by
      simp [u, real_inner_smul_right, div_eq_inv_mul]]
    exact div_le_div_of_nonneg_right
      (inner_sub_le_norm_sub_of_mem_normSubdiff hg (hdual_bdd g hg) h) hNpos.le
  exact (le_div_iff₀ hNpos).mp (hsup_ge.trans hsup_le)

/-- Upper bound on `N hStar - N h` inside `smallBallCone N μ r` from `subdiffUpper`. -/
lemma norm_sub_le_of_subdiffUpper_le {N : Seminorm ℝ H} {μ : Measure H} {r ζBar : ℝ}
    {hStar h : H} (hr : 0 < r) (hcone : h - hStar ∈ smallBallCone N μ r)
    (hζ : subdiffUpper N μ r hStar ≤ ζBar)
    (hsub_ne : (normSubdiff N hStar).Nonempty)
    (hdual_bdd : ∀ g ∈ normSubdiff N hStar,
      BddAbove {t : ℝ | ∃ x : H, N x ≤ 1 ∧ t = ⟪g, x⟫_ℝ}) :
    N hStar - N h ≤ ζBar * (predNorm μ (h - hStar) / r) := by
  have hcone' : r * N (h - hStar) ≤ predNorm μ (h - hStar) := hcone
  rcases eq_or_lt_of_le (predNorm_nonneg μ (h - hStar)) with hp0 | hp_pos
  · have hN0 : N (h - hStar) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hr) (apply_nonneg N _)
    have htri : N hStar ≤ N h + N (h - hStar) := by
      calc N hStar = N (h - (h - hStar)) := by abel_nf
        _ ≤ N h + N (h - hStar) := map_sub_le_add N h (h - hStar)
    rw [← hp0, zero_div, mul_zero]; linarith
  · let u : H := (r / predNorm μ (h - hStar)) • (hStar - h)
    have hrat_pos : 0 < r / predNorm μ (h - hStar) := div_pos hr hp_pos
    have hu_mem : u ∈ subdiffUpperSet N μ r := by
      refine ⟨?_, ?_⟩
      · rw [predNorm_smul, abs_of_pos hrat_pos, show hStar - h = -(h - hStar) by abel,
          predNorm_neg, div_mul_cancel₀ _ hp_pos.ne']
      · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hrat_pos,
          show hStar - h = -(h - hStar) by abel, map_neg_eq_map,
          div_mul_eq_mul_div, div_le_one hp_pos]
        exact hcone'
    have hbdd := bddAbove_subdiffUpper_image (μ := μ) (r := r) hsub_ne hdual_bdd
    have hinf_le := sInf_inner_le_of_subdiffUpper_le hζ hbdd hu_mem
    have hlow : (N hStar - N h) * (r / predNorm μ (h - hStar)) ≤
        sInf ((fun g ↦ ⟪g, u⟫_ℝ) '' normSubdiff N hStar) := by
      refine le_csInf (hsub_ne.image _) ?_
      rintro t ⟨g, hg, rfl⟩
      change (N hStar - N h) * (r / predNorm μ (h - hStar)) ≤ ⟪g, u⟫_ℝ
      rw [show ⟪g, u⟫_ℝ = ⟪g, hStar - h⟫_ℝ * (r / predNorm μ (h - hStar)) by
        simp [u, real_inner_smul_right, mul_comm]]
      exact mul_le_mul_of_nonneg_right
        (norm_sub_le_inner_sub_of_mem_normSubdiff hg (hdual_bdd g hg) h) hrat_pos.le
    have hmul := mul_le_mul_of_nonneg_right (hlow.trans hinf_le) (div_nonneg hp_pos.le hr.le)
    have hcancel : (r / predNorm μ (h - hStar)) * (predNorm μ (h - hStar) / r) = 1 := by
      field_simp [hr.ne', hp_pos.ne']
    calc N hStar - N h
        = (N hStar - N h) * ((r / predNorm μ (h - hStar)) * (predNorm μ (h - hStar) / r)) := by
          rw [hcancel, mul_one]
      _ = (N hStar - N h) * (r / predNorm μ (h - hStar)) * (predNorm μ (h - hStar) / r) := by ring
      _ ≤ ζBar * (predNorm μ (h - hStar) / r) := hmul

end ComplexityAndGeometry

end Papers.arxiv_2012_00807
