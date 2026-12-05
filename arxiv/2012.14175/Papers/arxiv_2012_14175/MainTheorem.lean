module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Li, David Sauzin, Shanzhong Sun,
   "Hadamard Product and Resurgence Theory", arXiv:2012.14175v1, https://arxiv.org/abs/2012.14175v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2012_14175.Continuability
public import Papers.arxiv_2012_14175.ContourDeformation
public import Papers.arxiv_2012_14175.HadamardProduct
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Papers.arxiv_2012_14175.PathReduction
import Papers.arxiv_2012_14175.VectorFieldFlow

/-!
# Theorem A, Resurgence Corollary, and Vector-Field Construction

This module completes the proof of Theorem A, the resurgence stability corollary
(`main.tex:1015-1025`), the cutoff vector-field construction from Section 3.2 (Eqs. `(3.7)`,
`(3.8)`, `(3.9)`, `(3.12)`), the finite-`B` remark (`main.tex:1794-1821`), and concrete
`{α}`-continuable / `{α}`-resurgent non-vacuity witnesses for *Hadamard Product and Resurgence
Theory* (`arXiv:2012.14175v1`).

## Main declarations

* `Papers.«arxiv-2012.14175».exists_delta_M_of_path_avoiding`: bounds Eq. `(3.7)`
  along a path avoiding `{0} ∪ A * B`.
* `Papers.«arxiv-2012.14175».exists_eps_ineq`,
  `Papers.«arxiv-2012.14175».infDist_div_ge_of_eps`: Lemma 3.3 (Eqs. `(3.8)`–`(3.9)`).
* `Papers.«arxiv-2012.14175».cutoffEta`, `Papers.«arxiv-2012.14175».adaptedCoeffField`:
  Lipschitz cutoff Eq. `(3.12)` and coefficient field `c(t, ζ) = η(ζ) * (ζ / γ t)`.
* `Papers.«arxiv-2012.14175».adaptedDeformation_of_c1Lip_path`: adapted deformation construction
  via `flow_of_localLip_c_adapted`.
* `Papers.«arxiv-2012.14175».isOmContinuable_hadamardMul`: Theorem A, stated in full generality
  for arbitrary closed discrete subsets `A, B ⊆ ℂ` (cleanly generalizing the nonempty case of the
  paper by handling `A \ {0} = ∅` and `B \ {0} = ∅` via entire series).
* `Papers.«arxiv-2012.14175».isOmResurgent_expOne_hadamardMul`: Section 1 resurgence corollary.
* `Papers.«arxiv-2012.14175».finiteBCoeffField`,
  `Papers.«arxiv-2012.14175».adaptedDeformation_of_c1Lip_path_finiteB`: finite-`B` remark
  (`main.tex:1794-1821`).
* `Papers.«arxiv-2012.14175».isOmContinuable_geomSeries`,
  `Papers.«arxiv-2012.14175».isOmResurgent_borelGeomSeries`: concrete non-vacuity witnesses.

## Source correspondence

* Section 1 (`arXiv:2012.14175v1`, lines 927–940, 1015–1025) and Section 3 (lines 1628–1821).
-/

public section

open Complex Filter Metric PowerSeries Set Topology unitInterval
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2012_14175

section LipschitzFieldAux

private lemma locallyLipschitz_mul {α 𝕜 : Type*} [PseudoMetricSpace α] [NormedRing 𝕜]
    {f g : α → 𝕜} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x * g x) := by
  intro x₀
  obtain ⟨Kf, u₁, hu₁, hfu⟩ := hf x₀
  obtain ⟨Kg, u₂, hu₂, hgu⟩ := hg x₀
  have hf_bd : ∀ᶠ x in 𝓝 x₀, ‖f x‖ < ‖f x₀‖ + 1 :=
    hf.continuous.continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one _))
  have hg_bd : ∀ᶠ x in 𝓝 x₀, ‖g x‖ < ‖g x₀‖ + 1 :=
    hg.continuous.continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one _))
  let Mf : ℝ := ‖f x₀‖ + 1
  let Mg : ℝ := ‖g x₀‖ + 1
  let u : Set α := u₁ ∩ u₂ ∩ {x | ‖f x‖ < Mf} ∩ {x | ‖g x‖ < Mg}
  have hu : u ∈ 𝓝 x₀ :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hu₁ hu₂) hf_bd) hg_bd
  let K : ℝ≥0 := Kf * Real.toNNReal Mg + Real.toNNReal Mf * Kg
  refine ⟨K, u, hu, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rcases hx with ⟨⟨⟨hx₁, hx₂⟩, _⟩, hxg⟩
  rcases hy with ⟨⟨⟨hy₁, hy₂⟩, hyf⟩, _⟩
  rw [dist_eq_norm, ← sub_add_sub_cancel (f x * g x) (f y * g x) (f y * g y),
    ← sub_mul, ← mul_sub]
  have hMg : (Real.toNNReal Mg : ℝ) = Mg := Real.coe_toNNReal Mg (by positivity)
  have hMf : (Real.toNNReal Mf : ℝ) = Mf := Real.coe_toNNReal Mf (by positivity)
  have hfx : ‖f x - f y‖ ≤ (Kf : ℝ) * dist x y := by
    simpa only [dist_eq_norm] using hfu.dist_le_mul x hx₁ y hy₁
  have hgx : ‖g x - g y‖ ≤ (Kg : ℝ) * dist x y := by
    simpa only [dist_eq_norm] using hgu.dist_le_mul x hx₂ y hy₂
  calc ‖(f x - f y) * g x + f y * (g x - g y)‖
      ≤ ‖(f x - f y) * g x‖ + ‖f y * (g x - g y)‖ := norm_add_le _ _
    _ ≤ ‖f x - f y‖ * ‖g x‖ + ‖f y‖ * ‖g x - g y‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ((Kf : ℝ) * dist x y) * Mg + Mf * ((Kg : ℝ) * dist x y) := by
        gcongr; exacts [hxg.le, hyf.le]
    _ = (K : ℝ) * dist x y := by simp only [K, NNReal.coe_add, NNReal.coe_mul, hMg, hMf]; ring

private lemma locallyLipschitz_inv_of_norm_ge {α 𝕜 : Type*} [PseudoMetricSpace α] [NormedField 𝕜]
    {f : α → 𝕜} (hf : LocallyLipschitz f) {δ : ℝ} (hδ : 0 < δ) (hfδ : ∀ x, δ ≤ ‖f x‖) :
    LocallyLipschitz (fun x ↦ (f x)⁻¹) := by
  intro x₀
  obtain ⟨K, u, hu, hKu⟩ := hf x₀
  let L : ℝ≥0 := Real.toNNReal (1 / δ ^ 2) * K
  refine ⟨L, u, hu, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hsub : (f x)⁻¹ - (f y)⁻¹ = (f y - f x) / (f x * f y) := by
    have hx0 : f x ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hfδ x))
    have hy0 : f y ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hfδ y))
    field_simp [hx0, hy0]
  have hden : δ ^ 2 ≤ ‖f x * f y‖ := by
    rw [norm_mul, sq]; exact mul_le_mul (hfδ x) (hfδ y) hδ.le (norm_nonneg _)
  have h1 : ‖f y - f x‖ ≤ (K : ℝ) * dist x y := by
    rw [← dist_eq_norm, dist_comm]; exact hKu.dist_le_mul x hx y hy
  have hLcoe : (Real.toNNReal (1 / δ ^ 2) : ℝ) = 1 / δ ^ 2 := Real.coe_toNNReal _ (by positivity)
  rw [dist_eq_norm, hsub, norm_div]
  calc ‖f y - f x‖ / ‖f x * f y‖
      ≤ ((K : ℝ) * dist x y) / δ ^ 2 := div_le_div₀ (by positivity) h1 (by positivity) hden
    _ = (L : ℝ) * dist x y := by simp only [L, NNReal.coe_mul, hLcoe]; ring

private lemma lipschitzWith_norm : LipschitzWith 1 (norm : ℂ → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y

private lemma locallyLipschitz_gamma_div {γ : ℝ → ℂ} (hγ_cd : ContDiff ℝ 1 γ) (β : ℂ) :
    LocallyLipschitz (fun p : I × ℂ ↦ γ (p.1 : ℝ) / β) := by
  have hγ_loc : LocallyLipschitz (fun p : I × ℂ ↦ γ (p.1 : ℝ)) :=
    hγ_cd.locallyLipschitz.comp ((LipschitzWith.subtype_val I).locallyLipschitz.comp
      LipschitzWith.prod_fst.locallyLipschitz)
  simpa only [div_eq_mul_inv] using locallyLipschitz_mul hγ_loc (LocallyLipschitz.const β⁻¹)

end LipschitzFieldAux

section PathSeparation

/-- **Path-avoidance bounds Eq. `(3.7)`**: along a continuous path `γ : [0, 1] → ℂ`
avoiding the closed set `{0} ∪ A * B`, there exist `δ > 0` and `M > 0` such that
`δ ≤ ‖γ t‖ ≤ M` and `δ ≤ ‖γ t - α * β‖` for all `t ∈ I`, `α ∈ A`, and `β ∈ B`. -/
theorem exists_delta_M_of_path_avoiding {A B : Set ℂ}
    (hΩ_cl : IsClosed ({(0 : ℂ)} ∪ A * B)) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hγ_avoid : ∀ t : I, γ (t : ℝ) ∉ {(0 : ℂ)} ∪ A * B) :
    ∃ δ > 0, ∃ M > 0, ∀ t : I,
      (δ ≤ ‖γ (t : ℝ)‖ ∧ ‖γ (t : ℝ)‖ ≤ M) ∧ ∀ α ∈ A, ∀ β ∈ B, δ ≤ ‖γ (t : ℝ) - α * β‖ := by
  let Ω : Set ℂ := {(0 : ℂ)} ∪ A * B
  have hΩ_ne : Ω.Nonempty := ⟨0, Or.inl rfl⟩
  have hγ_cont : Continuous (fun t : I ↦ γ (t : ℝ)) :=
    continuousOn_iff_continuous_domRestrict.mp hγ
  have hdist_cont : Continuous (fun t : I ↦ Metric.infDist (γ (t : ℝ)) Ω) :=
    (Metric.lipschitz_infDist_pt Ω).continuous.comp hγ_cont
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hdist_cont.continuousOn
  have hδ : 0 < Metric.infDist (γ (t₀ : ℝ)) Ω :=
    (hΩ_cl.notMem_iff_infDist_pos hΩ_ne).mp (hγ_avoid t₀)
  obtain ⟨t₁, -, ht₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hγ_cont.norm.continuousOn
  let δ : ℝ := Metric.infDist (γ (t₀ : ℝ)) Ω
  let M : ℝ := ‖γ (t₁ : ℝ)‖ + 1
  refine ⟨δ, hδ, M, by positivity, fun t ↦ ⟨⟨?_, ?_⟩, fun α hα β hβ ↦ ?_⟩⟩
  · exact (ht₀ (mem_univ t)).trans ((Metric.infDist_le_dist_of_mem (Or.inl rfl)).trans_eq
      (dist_zero_right _))
  · exact (ht₁ (mem_univ t)).trans (lt_add_one _).le
  · exact (ht₀ (mem_univ t)).trans ((Metric.infDist_le_dist_of_mem
      (Or.inr ⟨α, hα, β, hβ, rfl⟩)).trans_eq (dist_eq_norm _ _))

/-- **Parameter choice Eq. `(3.8)`**: for `a, δ, M > 0`, there exists `ε > 0`
such that `ε < a / 2` and `M + 2 * M / a * ε < a * δ / ε`. -/
theorem exists_eps_ineq {a δ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hM : 0 < M) :
    ∃ ε : ℝ, 0 < ε ∧ ε < a / 2 ∧ M + 2 * M / a * ε < a * δ / ε := by
  let ε : ℝ := min (a / 4) (a * δ / (4 * M))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_a : ε < a / 2 := (min_le_left _ _).trans_lt (by linarith)
  have h1 : M + 2 * M / a * ε < 2 * M := by
    have hmul : 2 * M / a * ε < 2 * M / a * (a / 2) := mul_lt_mul_of_pos_left hε_a (by positivity)
    have heq : 2 * M / a * (a / 2) = M := by field_simp [ha.ne']
    linarith
  have h2 : 2 * M < a * δ / ε := by
    have hmul : 4 * M * ε ≤ a * δ := by
      have h := mul_le_mul_of_nonneg_left (min_le_right (a / 4) (a * δ / (4 * M)))
        (by positivity : 0 ≤ 4 * M)
      rwa [show 4 * M * (a * δ / (4 * M)) = a * δ by field_simp [hM.ne']] at h
    exact (lt_div_iff₀ hε_pos).mpr (by nlinarith [mul_pos hM hε_pos])
  exact ⟨ε, hε_pos, hε_a, h1.trans h2⟩

/-- **Separation lemma (Lemma 3.3, Eq. `(3.9)`)**: under Eqs. `(3.7)` and `(3.8)`, every
quotient `γ t / β` (`β ∈ B \ {0}`) stays at distance at least `ε` from `A \ {0}`. -/
theorem infDist_div_ge_of_eps {A B : Set ℂ} {γ : ℝ → ℂ} {a δ M ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hA' : (A \ {0}).Nonempty)
    (hA_min : ∀ α ∈ A \ {0}, a ≤ ‖α‖) (hγ_M : ∀ t : I, ‖γ (t : ℝ)‖ ≤ M)
    (hγ_δ : ∀ t : I, ∀ α ∈ A \ {0}, ∀ β ∈ B \ {0}, δ ≤ ‖γ (t : ℝ) - α * β‖)
    (hε1 : ε < a / 2) (hε2 : M + 2 * M / a * ε < a * δ / ε) :
    ∀ t : I, ∀ β ∈ B \ {0},
      (∀ α ∈ A \ {0}, ε ≤ ‖γ (t : ℝ) / β - α‖) ∧
        ε ≤ Metric.infDist (γ (t : ℝ) / β) (A \ {0}) := by
  intro t β hβ
  have hpt : ∀ α ∈ A \ {0}, ε ≤ ‖γ (t : ℝ) / β - α‖ := by
    intro α hα
    by_contra hlt
    push Not at hlt
    have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ.2
    have h_diff_eq : γ (t : ℝ) - α * β = (γ (t : ℝ) / β - α) * β := by
      rw [sub_mul, div_mul_cancel₀ _ hβ.2]
    have hδ_lt : δ < ε * ‖β‖ := by
      calc δ ≤ ‖γ (t : ℝ) - α * β‖ := hγ_δ t α hα β hβ
        _ = ‖γ (t : ℝ) / β - α‖ * ‖β‖ := by rw [h_diff_eq, norm_mul]
        _ < ε * ‖β‖ := mul_lt_mul_of_pos_right hlt hβ_pos
    have htr : a * ‖β‖ ≤ ε * ‖β‖ + M := by
      have h1 : a * ‖β‖ ≤ ‖α * β‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hA_min α hα) hβ_pos.le
      have hsub : α * β = γ (t : ℝ) - (γ (t : ℝ) - α * β) := by ring
      have h2 : ‖α * β‖ ≤ ‖γ (t : ℝ) - α * β‖ + ‖γ (t : ℝ)‖ := by
        calc ‖α * β‖ = ‖γ (t : ℝ) - (γ (t : ℝ) - α * β)‖ := congrArg norm hsub
          _ ≤ ‖γ (t : ℝ)‖ + ‖γ (t : ℝ) - α * β‖ := norm_sub_le _ _
          _ = ‖γ (t : ℝ) - α * β‖ + ‖γ (t : ℝ)‖ := add_comm _ _
      have h3 : ‖γ (t : ℝ) - α * β‖ < ε * ‖β‖ := by
        rw [h_diff_eq, norm_mul]
        exact mul_lt_mul_of_pos_right hlt hβ_pos
      linarith [hγ_M t]
    rcases le_or_gt (2 * M / a) ‖β‖ with hbig | hsmall
    · have hM_le : M ≤ (a / 2) * ‖β‖ := by
        have h := mul_le_mul_of_nonneg_left hbig (by positivity : 0 ≤ a / 2)
        rwa [show (a / 2) * (2 * M / a) = M by field_simp [ha.ne']] at h
      have h_lt : a * ‖β‖ < (ε + a / 2) * ‖β‖ := by nlinarith [hε1]
      have h_le : (ε + a / 2) * ‖β‖ ≤ a * ‖β‖ := by nlinarith [hε1, hβ_pos]
      nlinarith
    · have haδ_lt : a * δ / ε < a * ‖β‖ := by
        have h := mul_lt_mul_of_pos_left hδ_lt (div_pos ha hε)
        rwa [show a / ε * (ε * ‖β‖) = a * ‖β‖ by field_simp [hε.ne'],
          show a / ε * δ = a * δ / ε by ring] at h
      have h_rhs : ε * ‖β‖ + M < M + 2 * M / a * ε := by
        have h := mul_lt_mul_of_pos_left hsmall hε
        linarith [show ε * (2 * M / a) = 2 * M / a * ε by ring]
      linarith
  refine ⟨hpt, (Metric.le_infDist hA').mpr fun α hα ↦ ?_⟩
  simpa only [dist_eq_norm] using hpt α hα

end PathSeparation

section CutoffAndCoeffField

/-- **Lipschitz cutoff Eq. `(3.12)`**: `η(ζ) = max 0 (min (infDist ζ A' / ε) 1)`. -/
noncomputable def cutoffEta (ε : ℝ) (A' : Set ℂ) (ζ : ℂ) : ℝ :=
  max 0 (min (Metric.infDist ζ A' / ε) 1)

/-- Defining equation for `cutoffEta`. -/
theorem cutoffEta_def (ε : ℝ) (A' : Set ℂ) :
    cutoffEta ε A' = fun ζ ↦ max 0 (min (Metric.infDist ζ A' / ε) 1) := by unfold cutoffEta; rfl

/-- Evaluation lemma for `cutoffEta`. -/
@[simp]
theorem cutoffEta_apply (ε : ℝ) (A' : Set ℂ) (ζ : ℂ) :
    cutoffEta ε A' ζ = max 0 (min (Metric.infDist ζ A' / ε) 1) := by unfold cutoffEta; rfl

/-- `cutoffEta` is nonnegative everywhere. -/
theorem cutoffEta_nonneg (ε : ℝ) (A' : Set ℂ) (ζ : ℂ) : 0 ≤ cutoffEta ε A' ζ := le_max_left _ _

/-- `cutoffEta` is bounded above by `1`. -/
theorem cutoffEta_le_one (ε : ℝ) (A' : Set ℂ) (ζ : ℂ) : cutoffEta ε A' ζ ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)

/-- `cutoffEta` vanishes on `A'`. -/
theorem cutoffEta_eq_zero_of_mem (ε : ℝ) {A' : Set ℂ} {α : ℂ} (hα : α ∈ A') :
    cutoffEta ε A' α = 0 := by rw [cutoffEta_apply, Metric.infDist_zero_of_mem hα]; simp

/-- `cutoffEta` equals `1` wherever `ε ≤ infDist ζ A'`. -/
theorem cutoffEta_eq_one_of_le_infDist {ε : ℝ} (hε : 0 < ε) {A' : Set ℂ} {ζ : ℂ}
    (hζ : ε ≤ Metric.infDist ζ A') : cutoffEta ε A' ζ = 1 := by
  have h1 : 1 ≤ Metric.infDist ζ A' / ε := (one_le_div hε).mpr hζ
  simp [min_eq_right h1]

/-- `cutoffEta ε A'` is `(1 / ε)`-Lipschitz when `0 < ε`. -/
theorem lipschitzWith_cutoffEta {ε : ℝ} (hε : 0 < ε) (A' : Set ℂ) :
    LipschitzWith (Real.toNNReal (1 / ε)) (cutoffEta ε A') := by
  have hdiv : LipschitzWith (Real.toNNReal (1 / ε)) (fun ζ : ℂ ↦ Metric.infDist ζ A' / ε) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hcoe : (Real.toNNReal (1 / ε) : ℝ) = 1 / ε := Real.coe_toNNReal _ (by positivity)
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hε, hcoe, one_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt A').dist_le_mul x y)
      (inv_nonneg.mpr hε.le)
  simpa only [cutoffEta_def] using (hdiv.min_const 1).const_max 0

/-- **Adapted coefficient field**: `c (t, ζ) = cutoffEta ε A' ζ * (ζ / γ t)`. -/
noncomputable def adaptedCoeffField (ε : ℝ) (A' : Set ℂ) (γ : ℝ → ℂ) (p : I × ℂ) : ℂ :=
  (cutoffEta ε A' p.2 : ℂ) * (p.2 / γ (p.1 : ℝ))

/-- Defining equation for `adaptedCoeffField`. -/
theorem adaptedCoeffField_def (ε : ℝ) (A' : Set ℂ) (γ : ℝ → ℂ) :
    adaptedCoeffField ε A' γ =
      fun p : I × ℂ ↦ (cutoffEta ε A' p.2 : ℂ) * (p.2 / γ (p.1 : ℝ)) := by
  unfold adaptedCoeffField; rfl

/-- Evaluation lemma for `adaptedCoeffField`. -/
@[simp]
theorem adaptedCoeffField_apply (ε : ℝ) (A' : Set ℂ) (γ : ℝ → ℂ) (p : I × ℂ) :
    adaptedCoeffField ε A' γ p = (cutoffEta ε A' p.2 : ℂ) * (p.2 / γ (p.1 : ℝ)) := by
  unfold adaptedCoeffField; rfl

/-- `adaptedCoeffField ε A' γ` is locally Lipschitz on `I × ℂ` when `0 < ε`, `γ` is `C^1`, and
`δ ≤ ‖γ t‖` (`0 < δ`) on `I`. -/
theorem locallyLipschitz_adaptedCoeffField {ε : ℝ} (hε : 0 < ε) (A' : Set ℂ)
    {γ : ℝ → ℂ} (hγ_cd : ContDiff ℝ 1 γ) {δ : ℝ} (hδ : 0 < δ)
    (hγ_δ : ∀ t : I, δ ≤ ‖γ (t : ℝ)‖) :
    LocallyLipschitz (adaptedCoeffField ε A' γ) := by
  have hη : LocallyLipschitz (fun p : I × ℂ ↦ (cutoffEta ε A' p.2 : ℂ)) :=
    ((Complex.isometry_ofReal.lipschitzWith.comp (lipschitzWith_cutoffEta hε A')).comp
      LipschitzWith.prod_snd).locallyLipschitz
  have hζ : LocallyLipschitz (fun p : I × ℂ ↦ p.2) := LipschitzWith.prod_snd.locallyLipschitz
  have hγ_loc : LocallyLipschitz (fun p : I × ℂ ↦ γ (p.1 : ℝ)) :=
    hγ_cd.locallyLipschitz.comp ((LipschitzWith.subtype_val I).locallyLipschitz.comp
      LipschitzWith.prod_fst.locallyLipschitz)
  have hγ_inv : LocallyLipschitz (fun p : I × ℂ ↦ (γ (p.1 : ℝ))⁻¹) :=
    locallyLipschitz_inv_of_norm_ge hγ_loc hδ fun p ↦ hγ_δ p.1
  simpa only [adaptedCoeffField_def, div_eq_mul_inv] using
    locallyLipschitz_mul hη (locallyLipschitz_mul hζ hγ_inv)

/-- Linear growth bound `‖adaptedCoeffField ε A' γ (t, ζ)‖ ≤ (1 / δ) * ‖ζ‖`. -/
theorem norm_adaptedCoeffField_le (ε : ℝ) (A' : Set ℂ) {γ : ℝ → ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hγ_δ : ∀ t : I, δ ≤ ‖γ (t : ℝ)‖) (t : I) (ζ : ℂ) :
    ‖adaptedCoeffField ε A' γ (t, ζ)‖ ≤ (1 / δ) * ‖ζ‖ := by
  rw [adaptedCoeffField_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (cutoffEta_nonneg ε A' ζ), norm_div]
  calc cutoffEta ε A' ζ * (‖ζ‖ / ‖γ (t : ℝ)‖)
      ≤ 1 * (‖ζ‖ / δ) :=
        mul_le_mul (cutoffEta_le_one ε A' ζ)
          (div_le_div_of_nonneg_left (norm_nonneg _) hδ (hγ_δ t))
          (by positivity) zero_le_one
    _ = (1 / δ) * ‖ζ‖ := by ring

/-- `adaptedCoeffField` vanishes on `{0} ∪ (A \ {0})`. -/
theorem adaptedCoeffField_fix_A (ε : ℝ) (A : Set ℂ) (γ : ℝ → ℂ) {α : ℂ}
    (hα : α ∈ ({(0 : ℂ)} ∪ (A \ {0}))) (t : I) :
    adaptedCoeffField ε (A \ {0}) γ (t, α) = 0 := by
  rw [adaptedCoeffField_apply]
  rcases hα with rfl | hα'
  · simp
  · rw [cutoffEta_eq_zero_of_mem ε hα', Complex.ofReal_zero, zero_mul]

/-- Along `ζ = γ t / β` (`β ∈ B \ {0}`), `adaptedCoeffField` equals `1 / β`. -/
theorem adaptedCoeffField_map_B {ε : ℝ} (hε : 0 < ε) {A B : Set ℂ} {γ : ℝ → ℂ}
    (hγ_ne : ∀ t : I, γ (t : ℝ) ≠ 0)
    (hdist : ∀ t : I, ∀ β ∈ B \ {0}, ε ≤ Metric.infDist (γ (t : ℝ) / β) (A \ {0}))
    {β : ℂ} (hβ : β ∈ B \ {0}) (t : I) :
    adaptedCoeffField ε (A \ {0}) γ (t, γ (t : ℝ) / β) = 1 / β := by
  rw [adaptedCoeffField_apply, cutoffEta_eq_one_of_le_infDist hε (hdist t β hβ),
    Complex.ofReal_one, one_mul]
  field_simp [hγ_ne t]

end CutoffAndCoeffField

section MainTheoremAndResurgence

/-- **Existence of an adapted deformation** for any `C^1` path `γ` with Lipschitz derivative
avoiding `{0} ∪ A * B`, constructed as the flow of `adaptedCoeffField ε (A \ {0}) γ * deriv γ`. -/
theorem adaptedDeformation_of_c1Lip_path {A B : Set ℂ} (hAc : IsClosed A)
    (hAd : DiscreteTopology A) (hBc : IsClosed B) (hBd : DiscreteTopology B)
    (hA' : (A \ {0}).Nonempty) {a : ℝ} (ha : 0 < a) (hA_min : ∀ α ∈ A \ {0}, a ≤ ‖α‖)
    {γ : ℝ → ℂ} {L : ℝ≥0} (hγ_cd : ContDiff ℝ 1 γ) (hγ_lip : LipschitzWith L (deriv γ))
    (hγ_avoid : ∀ t : I, γ (t : ℝ) ∉ {(0 : ℂ)} ∪ A * B) :
    ∃ Ψ : I → ℂ ≃ₜ ℂ, IsAdaptedDeformation A B (fun t : I ↦ γ (t : ℝ)) Ψ := by
  have hΩ_cl : IsClosed ({(0 : ℂ)} ∪ A * B) :=
    (closed_discrete_zero_union_mul hAc hAd hBc hBd).2.1
  obtain ⟨δ, hδ, M, hM, hbounds⟩ :=
    exists_delta_M_of_path_avoiding hΩ_cl hγ_cd.continuous.continuousOn hγ_avoid
  obtain ⟨ε, hε, hε1, hε2⟩ := exists_eps_ineq ha hδ hM
  have hγ_δ : ∀ t : I, δ ≤ ‖γ (t : ℝ)‖ := fun t ↦ (hbounds t).1.1
  have hγ_M : ∀ t : I, ‖γ (t : ℝ)‖ ≤ M := fun t ↦ (hbounds t).1.2
  have hγ_sep : ∀ t : I, ∀ α ∈ A \ {0}, ∀ β ∈ B \ {0}, δ ≤ ‖γ (t : ℝ) - α * β‖ :=
    fun t α hα β hβ ↦ (hbounds t).2 α hα.1 β hβ.1
  have hdist := infDist_div_ge_of_eps ha hε hA' hA_min hγ_M hγ_sep hε1 hε2
  have hγ_ne : ∀ t : I, γ (t : ℝ) ≠ 0 := fun t ↦ norm_pos_iff.mp (hδ.trans_le (hγ_δ t))
  let c : I × ℂ → ℂ := adaptedCoeffField ε (A \ {0}) γ
  obtain ⟨-, -, hloc, hcont, hinit, hfix, hmap⟩ := flow_of_localLip_c_adapted hγ_cd hγ_lip
    (locallyLipschitz_adaptedCoeffField hε (A \ {0}) hγ_cd hδ hγ_δ) (one_div_pos.mpr hδ)
    (norm_adaptedCoeffField_le ε (A \ {0}) hδ hγ_δ)
    (fun α hα t ↦ adaptedCoeffField_fix_A ε A γ hα t)
    (fun β hβ t ↦ adaptedCoeffField_map_B hε hγ_ne (fun s β' hβ' ↦ (hdist s β' hβ').2) hβ t)
  exact ⟨fun t ↦ localLipFlowHomeomorph (fun p ↦ c p * deriv γ (p.1 : ℝ)) 0 t,
    ⟨hloc, hcont, hinit, hfix, hmap⟩⟩

private lemma isOmContinuable_hadamardMul_of_entire {A B : Set ℂ} {f g : PowerSeries ℂ}
    (hf_entire : f.radius = ⊤) (hg_pos : 0 < g.radius) :
    IsOmContinuable ({(0 : ℂ)} ∪ A * B) (hadamardMul f g) := by
  have hfg_top : (hadamardMul f g).radius = ⊤ := by
    refine eq_top_iff.mpr ?_
    calc (⊤ : ℝ≥0∞) = f.radius * g.radius := by rw [hf_entire, ENNReal.top_mul hg_pos.ne']
      _ ≤ (hadamardMul f g).radius := mul_radius_le_radius_hadamardMul f g
  refine ⟨by rw [hfg_top]; simp, fun γ hγc _ _ ↦ ?_⟩
  refine TauCeti.ContinuesAlong.of_analyticAt hγc fun t ↦ ?_
  refine analyticOnNhd_evalAt_openDiscOfConvergence (hadamardMul f g) (γ t) ?_
  simp [mem_openDiscOfConvergence, hfg_top]

/-- **Theorem A (Eq. `(1.3)`)**: for closed discrete subsets
`A, B ⊆ ℂ`, if `f` is `A`-continuable and `g` is `B`-continuable, then `Ω = {0} ∪ A * B` is
nonempty, closed, and discrete, and `hadamardMul f g` is `Ω`-continuable. (The statement cleanly
generalizes the nonempty case in `main.tex` to arbitrary closed discrete `A, B`, handling
`A \ {0} = ∅` and `B \ {0} = ∅` via entire power series.) -/
theorem isOmContinuable_hadamardMul {A B : Set ℂ} (hAc : IsClosed A) (hAd : DiscreteTopology A)
    (hBc : IsClosed B) (hBd : DiscreteTopology B) {f g : PowerSeries ℂ}
    (hf : IsOmContinuable A f) (hg : IsOmContinuable B g) :
    ({(0 : ℂ)} ∪ A * B).Nonempty ∧ IsClosed ({(0 : ℂ)} ∪ A * B) ∧
      DiscreteTopology ↥({(0 : ℂ)} ∪ A * B) ∧
      IsOmContinuable ({(0 : ℂ)} ∪ A * B) (hadamardMul f g) := by
  have hΩ := closed_discrete_zero_union_mul hAc hAd hBc hBd
  refine ⟨hΩ.1, hΩ.2.1, hΩ.2.2, ?_⟩
  by_cases hA' : (A \ {0}).Nonempty
  · by_cases hB' : (B \ {0}).Nonempty
    · obtain ⟨a, ha, -, hA_min⟩ := exists_min_norm_of_closed_discrete hAc hAd hA'
      obtain ⟨b, hb, -, hB_min⟩ := exists_min_norm_of_closed_discrete hBc hBd hB'
      have hfg_pos : 0 < (hadamardMul f g).radius := radius_hadamardMul_pos hf.1 hg.1
      refine continuesAlong_of_continuesAlong_c1Lip_near_zero hfg_pos hΩ.2.1 hΩ.2.2
        (mul_pos ha hb) fun γ _ hγ_cd hγ_lip hγ_avoid _ hγ0_lt _ ↦ ?_
      obtain ⟨Ψ, hΨ⟩ := adaptedDeformation_of_c1Lip_path hAc hAd hBc hBd hA' ha hA_min
        hγ_cd hγ_lip hγ_avoid
      have hγ_cont : Continuous (fun t : I ↦ γ (t : ℝ)) :=
        hγ_cd.continuous.comp continuous_subtype_val
      have hγ_ne : ∀ t : I, γ (t : ℝ) ≠ 0 := fun t ht ↦ hγ_avoid t (Or.inl (by simpa using ht))
      exact continuesAlong_hadamardMul_of_isAdaptedDeformation hf hg hγ_cont hγ_ne ha hb
        hA_min hB_min hγ0_lt hΨ
    · have hB_sub : B ⊆ {0} := fun β hβ ↦ by_contra fun h0 ↦ hB' ⟨β, hβ, h0⟩
      rw [hadamardMul_comm]
      simpa only [mul_comm A B] using isOmContinuable_hadamardMul_of_entire
        (radius_eq_top_of_isOmContinuable_subset_singleton_zero hg hB_sub) hf.1
  · have hA_sub : A ⊆ {0} := fun α hα ↦ by_contra fun h0 ↦ hA' ⟨α, hα, h0⟩
    exact isOmContinuable_hadamardMul_of_entire
      (radius_eq_top_of_isOmContinuable_subset_singleton_zero hf hA_sub) hg.1

/-- **Section 1 Resurgence Corollary (`main.tex:1015-1025`)**: if `f₁` is `A`-resurgent and
`f₂` is `B`-resurgent for closed discrete `A, B ⊆ ℂ`, then `e₁ ⊙ f₁ ⊙ f₂` is
`({0} ∪ A * B)`-resurgent, where `e₁ = expOneSeries ℂ = t * exp t`. -/
theorem isOmResurgent_expOne_hadamardMul {A B : Set ℂ} (hAc : IsClosed A)
    (hAd : DiscreteTopology A) (hBc : IsClosed B) (hBd : DiscreteTopology B)
    {f₁ f₂ : PowerSeries ℂ} (hf₁ : IsOmResurgent A f₁) (hf₂ : IsOmResurgent B f₂) :
    IsOmResurgent ({(0 : ℂ)} ∪ A * B) (hadamardMul (expOneSeries ℂ) (hadamardMul f₁ f₂)) := by
  rw [isOmResurgent_def, coeff_hadamardMul, coeff_zero_expOneSeries, zero_mul,
    ← hadamardMul_shiftedBorelTransform]
  exact ⟨rfl, (isOmContinuable_hadamardMul hAc hAd hBc hBd hf₁.2 hf₂.2).2.2.2⟩

end MainTheoremAndResurgence

section FiniteBRemark

private lemma locallyLipschitz_finset_inf' {α : Type*} [PseudoMetricSpace α] (F : Finset ℂ)
    (hF : F.Nonempty) (f : ℂ → α → ℝ) (hf : ∀ β ∈ F, LocallyLipschitz (f β)) :
    LocallyLipschitz (fun x ↦ F.inf' hF (fun β ↦ f β x)) := by
  classical
  induction F using Finset.induction with
  | empty => exact absurd rfl hF.ne_empty
  | insert β s hβs ih =>
    by_cases hs : s.Nonempty
    · have h_eq : (fun x ↦ (insert β s).inf' hF (fun b ↦ f b x)) =
          fun x ↦ min (f β x) (s.inf' hs fun b ↦ f b x) := by
        ext x
        exact Finset.inf'_insert hs (fun b ↦ f b x)
      rw [h_eq]
      exact (hf β (Finset.mem_insert_self _ _)).min
        (ih hs fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs_empty
      simpa using hf β (Finset.mem_insert_self _ _)

private lemma infDist_union_of_nonempty {α : Type*} [PseudoMetricSpace α] {s t : Set α}
    (hs : s.Nonempty) (ht : t.Nonempty) (x : α) :
    Metric.infDist x (s ∪ t) = min (Metric.infDist x s) (Metric.infDist x t) := by
  refine le_antisymm
    (le_min (Metric.infDist_le_infDist_of_subset subset_union_left hs)
      (Metric.infDist_le_infDist_of_subset subset_union_right ht))
    ((Metric.le_infDist (hs.mono subset_union_left)).mpr fun y hy ↦ ?_)
  rcases hy with hy | hy
  · exact (min_le_left _ _).trans (Metric.infDist_le_dist_of_mem hy)
  · exact (min_le_right _ _).trans (Metric.infDist_le_dist_of_mem hy)

private lemma infDist_image_finset_eq_inf' {x : ℂ} {F : Finset ℂ} (hF : F.Nonempty) (g : ℂ → ℂ) :
    Metric.infDist x (g '' (F : Set ℂ)) = F.inf' hF (fun β ↦ ‖x - g β‖) := by
  refine le_antisymm ?_ ((Metric.le_infDist (hF.to_set.image g)).mpr ?_)
  · rw [Finset.le_inf'_iff]
    intro β hβ
    simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (mem_image_of_mem g hβ)
  · rintro _ ⟨β, hβ, rfl⟩
    simpa only [dist_eq_norm] using Finset.inf'_le (fun b ↦ ‖x - g b‖) hβ

/-- Distance function `η_{β₁}(ζ, t) = dist(ζ, {0} ∪ A' ∪ {γ t / β₂ | β₂ ∈ B' \ {β₁}})` from the
finite-`B` Remark (`main.tex:1794-1821`). -/
noncomputable def finiteBEta (A : Set ℂ) (B' : Finset ℂ) (γ : ℝ → ℂ) (β₁ : ℂ) (t : I)
    (ζ : ℂ) : ℝ :=
  Metric.infDist ζ ({(0 : ℂ)} ∪ (A \ {0}) ∪
    (fun β₂ ↦ γ (t : ℝ) / β₂) '' ((B'.erase β₁ : Finset ℂ) : Set ℂ))

/-- Finite-`B` alternative coefficient field `c(t, ζ)` from the Remark (`main.tex:1799-1817`). -/
noncomputable def finiteBCoeffField (A : Set ℂ) (B' : Finset ℂ) (γ : ℝ → ℂ) (p : I × ℂ) : ℂ :=
  ∑ β₁ ∈ B',
    ((finiteBEta A B' γ β₁ p.1 p.2 /
      (finiteBEta A B' γ β₁ p.1 p.2 + ‖p.2 - γ (p.1 : ℝ) / β₁‖) : ℝ) : ℂ) * (1 / β₁)

/-- Defining equation for `finiteBEta`. -/
theorem finiteBEta_def (A : Set ℂ) (B' : Finset ℂ) (γ : ℝ → ℂ) (β₁ : ℂ) (t : I) (ζ : ℂ) :
    finiteBEta A B' γ β₁ t ζ = Metric.infDist ζ ({(0 : ℂ)} ∪ (A \ {0}) ∪
      (fun β₂ ↦ γ (t : ℝ) / β₂) '' ((B'.erase β₁ : Finset ℂ) : Set ℂ)) := by
  unfold finiteBEta; rfl

/-- Defining equation for `finiteBCoeffField`. -/
theorem finiteBCoeffField_def (A : Set ℂ) (B' : Finset ℂ) (γ : ℝ → ℂ) (p : I × ℂ) :
    finiteBCoeffField A B' γ p = ∑ β₁ ∈ B',
      ((finiteBEta A B' γ β₁ p.1 p.2 /
        (finiteBEta A B' γ β₁ p.1 p.2 + ‖p.2 - γ (p.1 : ℝ) / β₁‖) : ℝ) : ℂ) * (1 / β₁) := by
  unfold finiteBCoeffField; rfl

private lemma finiteBEta_nonneg (A : Set ℂ) (B' : Finset ℂ) (γ : ℝ → ℂ) (β₁ : ℂ) (t : I)
    (ζ : ℂ) : 0 ≤ finiteBEta A B' γ β₁ t ζ := by
  rw [finiteBEta_def]; exact Metric.infDist_nonneg

private lemma locallyLipschitz_finiteBEta (A : Set ℂ) (B' : Finset ℂ) {γ : ℝ → ℂ}
    (hγ_cd : ContDiff ℝ 1 γ) (β₁ : ℂ) :
    LocallyLipschitz (fun p : I × ℂ ↦ finiteBEta A B' γ β₁ p.1 p.2) := by
  let S₁ : Set ℂ := {(0 : ℂ)} ∪ (A \ {0})
  have hS₁_lip : LocallyLipschitz (fun p : I × ℂ ↦ Metric.infDist p.2 S₁) :=
    ((Metric.lipschitz_infDist_pt S₁).comp LipschitzWith.prod_snd).locallyLipschitz
  by_cases hF : (B'.erase β₁).Nonempty
  · have h_eq : (fun p : I × ℂ ↦ finiteBEta A B' γ β₁ p.1 p.2) =
        fun p : I × ℂ ↦ min (Metric.infDist p.2 S₁)
          ((B'.erase β₁).inf' hF fun β₂ ↦ ‖p.2 - γ (p.1 : ℝ) / β₂‖) := by
      ext p
      rw [finiteBEta_def, infDist_union_of_nonempty ⟨0, Or.inl rfl⟩ (hF.to_set.image _),
        infDist_image_finset_eq_inf' hF]
    rw [h_eq]
    refine hS₁_lip.min (locallyLipschitz_finset_inf' (B'.erase β₁) hF _ fun β₂ _ ↦ ?_)
    exact lipschitzWith_norm.locallyLipschitz.comp
      (LipschitzWith.prod_snd.locallyLipschitz.sub (locallyLipschitz_gamma_div hγ_cd β₂))
  · have h_empty : B'.erase β₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    have h_eq : (fun p : I × ℂ ↦ finiteBEta A B' γ β₁ p.1 p.2) =
        fun p : I × ℂ ↦ Metric.infDist p.2 S₁ := by
      ext p; simp [finiteBEta_def, S₁, h_empty]
    rwa [h_eq]

private lemma locallyLipschitz_finiteBDenom (A : Set ℂ) (B' : Finset ℂ) {γ : ℝ → ℂ}
    (hγ_cd : ContDiff ℝ 1 γ) (β₁ : ℂ) :
    LocallyLipschitz (fun p : I × ℂ ↦ finiteBEta A B' γ β₁ p.1 p.2 + ‖p.2 - γ (p.1 : ℝ) / β₁‖) :=
  (locallyLipschitz_finiteBEta A B' hγ_cd β₁).add
    (lipschitzWith_norm.locallyLipschitz.comp
      (LipschitzWith.prod_snd.locallyLipschitz.sub (locallyLipschitz_gamma_div hγ_cd β₁)))

private lemma finiteBCoeffField_props {A B : Set ℂ} (hAc : IsClosed A) (hBfin : B.Finite)
    {γ : ℝ → ℂ} (hγ_cd : ContDiff ℝ 1 γ)
    (hγ_avoid : ∀ t : I, γ (t : ℝ) ∉ {(0 : ℂ)} ∪ A * B) :
    let B' : Finset ℂ := (hBfin.subset (Set.sdiff_subset : B \ {0} ⊆ B)).toFinset
    let c : I × ℂ → ℂ := finiteBCoeffField A B' γ
    LocallyLipschitz c ∧ (∃ K > 0, ∀ t : I, ∀ ζ : ℂ, ‖c (t, ζ)‖ ≤ K * ‖ζ‖) ∧
      (∀ α ∈ ({(0 : ℂ)} ∪ (A \ {0})), ∀ t : I, c (t, α) = 0) ∧
      (∀ β ∈ B \ {0}, ∀ t : I, c (t, γ (t : ℝ) / β) = 1 / β) := by
  intro B' c
  have hB'_mem : ∀ β, β ∈ B' ↔ β ∈ B \ {0} := fun β ↦ Set.Finite.mem_toFinset _
  have hγ_cont : Continuous (fun t : I ↦ γ (t : ℝ)) :=
    hγ_cd.continuous.comp continuous_subtype_val
  have hS_cl : ∀ β₁ (t : I), IsClosed ({(0 : ℂ)} ∪ (A \ {0}) ∪
      (fun β₂ ↦ γ (t : ℝ) / β₂) '' ((B'.erase β₁ : Finset ℂ) : Set ℂ)) := fun β₁ t ↦ by
    have h0A : {(0 : ℂ)} ∪ (A \ {0}) = {(0 : ℂ)} ∪ A := by
      ext x; simp only [mem_union, mem_singleton_iff, Set.mem_sdiff]; tauto
    rw [h0A]
    exact (isClosed_singleton.union hAc).union (((B'.erase β₁).finite_toSet.image _).isClosed)
  have hterm : ∀ β₁ ∈ B', ∃ d > 0, ∀ (t : I) (ζ : ℂ),
      d ≤ finiteBEta A B' γ β₁ t ζ + ‖ζ - γ (t : ℝ) / β₁‖ := fun β₁ hβ₁ ↦ by
    let D : I × ℂ → ℝ := fun p ↦ finiteBEta A B' γ β₁ p.1 p.2 + ‖p.2 - γ (p.1 : ℝ) / β₁‖
    have hD_lip : LocallyLipschitz D := locallyLipschitz_finiteBDenom A B' hγ_cd β₁
    have hD_pos : ∀ p : I × ℂ, 0 < D p := fun ⟨t, ζ⟩ ↦ by
      have h1_nn : 0 ≤ finiteBEta A B' γ β₁ t ζ := finiteBEta_nonneg _ _ _ _ _ _
      have h2_nn : 0 ≤ ‖ζ - γ (t : ℝ) / β₁‖ := norm_nonneg _
      refine lt_of_le_of_ne (add_nonneg h1_nn h2_nn) (fun heq ↦ ?_)
      have h2_0 : ‖ζ - γ (t : ℝ) / β₁‖ = 0 := by linarith
      have h1_0 : finiteBEta A B' γ β₁ t ζ = 0 := by linarith
      have hζ_eq : ζ = γ (t : ℝ) / β₁ := sub_eq_zero.mp (norm_eq_zero.mp h2_0)
      have hmem : ζ ∈ {(0 : ℂ)} ∪ (A \ {0}) ∪
          (fun β₂ ↦ γ (t : ℝ) / β₂) '' ((B'.erase β₁ : Finset ℂ) : Set ℂ) := by
        by_contra hnot
        exact absurd h1_0
          (((hS_cl β₁ t).notMem_iff_infDist_pos ⟨0, Or.inl (Or.inl rfl)⟩).mp hnot).ne'
      have hβ₁_mem := (hB'_mem β₁).mp hβ₁
      have hγ_ne : γ (t : ℝ) ≠ 0 := fun h0 ↦ hγ_avoid t (Or.inl h0)
      rcases hmem with (rfl | hα) | ⟨β₂, hβ₂, hdiv⟩
      · rcases div_eq_zero_iff.mp hζ_eq.symm with h0 | h0
        · exact hγ_ne h0
        · exact hβ₁_mem.2 h0
      · have hprod : γ (t : ℝ) = ζ * β₁ := (div_eq_iff hβ₁_mem.2).mp hζ_eq.symm
        exact hγ_avoid t (Or.inr ⟨ζ, hα.1, β₁, hβ₁_mem.1, hprod.symm⟩)
      · have hβ₂' := Finset.mem_erase.mp hβ₂
        have heq_div : γ (t : ℝ) / β₂ = γ (t : ℝ) / β₁ := hdiv.trans hζ_eq
        have hinv : β₂⁻¹ = β₁⁻¹ :=
          mul_left_cancel₀ hγ_ne (by simpa [div_eq_mul_inv] using heq_div)
        exact hβ₂'.1 (inv_injective hinv)
    obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (hγ_cont.div_const β₁).norm.continuousOn
    let R : ℝ := ‖γ (t₀ : ℝ) / β₁‖ + 1
    have hcomp : IsCompact (univ ×ˢ closedBall (0 : ℂ) R : Set (I × ℂ)) :=
      isCompact_univ.prod (isCompact_closedBall 0 R)
    have hne : (univ ×ˢ closedBall (0 : ℂ) R : Set (I × ℂ)).Nonempty :=
      ⟨(0, 0), mem_univ _, mem_closedBall_self (by positivity)⟩
    obtain ⟨p₀, -, hp₀⟩ := hcomp.exists_isMinOn hne hD_lip.continuous.continuousOn
    refine ⟨min (D p₀) 1, lt_min (hD_pos p₀) zero_lt_one, fun t ζ ↦ ?_⟩
    by_cases hζ : ‖ζ‖ ≤ R
    · have hp : D p₀ ≤ D (t, ζ) := hp₀ ⟨mem_univ _, mem_closedBall_zero_iff.mpr hζ⟩
      exact (min_le_left _ _).trans hp
    · push Not at hζ
      have hnorm : 1 ≤ ‖ζ - γ (t : ℝ) / β₁‖ := by
        have h1 : ‖ζ‖ - ‖γ (t : ℝ) / β₁‖ ≤ ‖ζ - γ (t : ℝ) / β₁‖ := norm_sub_norm_le _ _
        have h2 : ‖γ (t : ℝ) / β₁‖ ≤ ‖γ (t₀ : ℝ) / β₁‖ := ht₀ (mem_univ t)
        linarith
      exact (min_le_right _ _).trans
        (hnorm.trans (le_add_of_nonneg_left (finiteBEta_nonneg _ _ _ _ _ _)))
  choose d hd_pos hd_le using fun β₁ (hβ₁ : β₁ ∈ B') ↦ hterm β₁ hβ₁
  have hloc : LocallyLipschitz c := by
    have hind : ∀ F : Finset ℂ, (∀ β₁ ∈ F, β₁ ∈ B') →
        LocallyLipschitz (fun p : I × ℂ ↦ ∑ β₁ ∈ F,
          ((finiteBEta A B' γ β₁ p.1 p.2 /
            (finiteBEta A B' γ β₁ p.1 p.2 + ‖p.2 - γ (p.1 : ℝ) / β₁‖) : ℝ) : ℂ) * (1 / β₁)) := by
      intro F hF
      classical
      induction F using Finset.induction with
      | empty => simpa using LocallyLipschitz.const 0
      | insert β₁ s _ ih =>
        simp only [Finset.sum_insert ‹_›]
        have hβ₁ : β₁ ∈ B' := hF β₁ (Finset.mem_insert_self _ _)
        have hη := locallyLipschitz_finiteBEta A B' hγ_cd β₁
        have hD_inv := locallyLipschitz_inv_of_norm_ge
          (locallyLipschitz_finiteBDenom A B' hγ_cd β₁) (hd_pos β₁ hβ₁) fun ⟨t, ζ⟩ ↦ by
            have hle := hd_le β₁ hβ₁ t ζ
            rwa [Real.norm_of_nonneg ((hd_pos β₁ hβ₁).le.trans hle)]
        have hr : LocallyLipschitz (fun p : I × ℂ ↦ finiteBEta A B' γ β₁ p.1 p.2 /
            (finiteBEta A B' γ β₁ p.1 p.2 + ‖p.2 - γ (p.1 : ℝ) / β₁‖)) := by
          simpa only [div_eq_mul_inv] using locallyLipschitz_mul hη hD_inv
        have hfrac := locallyLipschitz_mul
          (Complex.isometry_ofReal.lipschitzWith.locallyLipschitz.comp hr)
          (LocallyLipschitz.const (1 / β₁))
        exact hfrac.add (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))
    exact hind B' fun _ h ↦ h
  have hK : ∃ K > 0, ∀ t : I, ∀ ζ : ℂ, ‖c (t, ζ)‖ ≤ K * ‖ζ‖ := by
    let K : ℝ := (∑ β₁ ∈ B', if h : β₁ ∈ B' then (1 / d β₁ h) * ‖1 / β₁‖ else 0) + 1
    have hK_pos : 0 < K := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun β₁ hβ₁ ↦ by
      simp only [hβ₁, ↓reduceDIte]
      exact mul_nonneg (one_div_nonneg.mpr (hd_pos β₁ hβ₁).le) (norm_nonneg _)) zero_lt_one
    refine ⟨K, hK_pos, fun t ζ ↦ ?_⟩
    have hη_le : ∀ β₁, finiteBEta A B' γ β₁ t ζ ≤ ‖ζ‖ := fun β₁ ↦
      (Metric.infDist_le_dist_of_mem (Or.inl (Or.inl rfl))).trans_eq (dist_zero_right _)
    calc ‖c (t, ζ)‖
        ≤ ∑ β₁ ∈ B', ‖((finiteBEta A B' γ β₁ t ζ /
            (finiteBEta A B' γ β₁ t ζ + ‖ζ - γ (t : ℝ) / β₁‖) : ℝ) : ℂ) * (1 / β₁)‖ :=
          norm_sum_le _ _
      _ = ∑ β₁ ∈ B', (finiteBEta A B' γ β₁ t ζ /
            (finiteBEta A B' γ β₁ t ζ + ‖ζ - γ (t : ℝ) / β₁‖)) * ‖1 / β₁‖ := by
          refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
          have hη_nn := finiteBEta_nonneg A B' γ β₁ t ζ
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg hη_nn (add_nonneg hη_nn (norm_nonneg _)))]
      _ ≤ ∑ β₁ ∈ B', (if h : β₁ ∈ B' then (1 / d β₁ h) * ‖1 / β₁‖ else 0) * ‖ζ‖ := by
          refine Finset.sum_le_sum fun β₁ hβ₁ ↦ ?_
          simp only [hβ₁, ↓reduceDIte]
          have hdiv := div_le_div₀ (norm_nonneg _) (hη_le β₁) (hd_pos β₁ hβ₁) (hd_le β₁ hβ₁ t ζ)
          calc (finiteBEta A B' γ β₁ t ζ /
                  (finiteBEta A B' γ β₁ t ζ + ‖ζ - γ (t : ℝ) / β₁‖)) * ‖1 / β₁‖
              ≤ (‖ζ‖ / d β₁ hβ₁) * ‖1 / β₁‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
            _ = (1 / d β₁ hβ₁ * ‖1 / β₁‖) * ‖ζ‖ := by ring
      _ = (∑ β₁ ∈ B', if h : β₁ ∈ B' then (1 / d β₁ h) * ‖1 / β₁‖ else 0) * ‖ζ‖ := by
          rw [← Finset.sum_mul]
      _ ≤ K * ‖ζ‖ := mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _)
  have hfix : ∀ α ∈ ({(0 : ℂ)} ∪ (A \ {0})), ∀ t : I, c (t, α) = 0 := fun α hα t ↦
    Finset.sum_eq_zero fun β₁ _ ↦ by
      simp [show finiteBEta A B' γ β₁ t α = 0 from Metric.infDist_zero_of_mem (Or.inl hα)]
  have hmap : ∀ β ∈ B \ {0}, ∀ t : I, c (t, γ (t : ℝ) / β) = 1 / β := fun β hβ t ↦ by
    have hβ' : β ∈ B' := (hB'_mem β).mpr hβ
    dsimp only [c]
    rw [finiteBCoeffField_def, Finset.sum_eq_single_of_mem β hβ']
    · have hη_pos : 0 < finiteBEta A B' γ β t (γ (t : ℝ) / β) := by
        simpa using (hd_pos β hβ').trans_le (hd_le β hβ' t (γ (t : ℝ) / β))
      simp [hη_pos.ne']
    · intro β₁ hβ₁ hne
      have hmem : γ (t : ℝ) / β ∈ (fun β₂ ↦ γ (t : ℝ) / β₂) ''
          ((B'.erase β₁ : Finset ℂ) : Set ℂ) :=
        ⟨β, Finset.mem_erase.mpr ⟨hne.symm, hβ'⟩, rfl⟩
      simp [show finiteBEta A B' γ β₁ t (γ (t : ℝ) / β) = 0 from
        Metric.infDist_zero_of_mem (Or.inr hmem)]
  exact ⟨hloc, hK, hfix, hmap⟩

/-- **Adapted deformation via the finite-`B` Remark (`main.tex:1794-1821`)**: when `B` is finite
(and `A` is closed), the explicit sum `finiteBCoeffField` also produces an adapted deformation via
`flow_of_localLip_c_adapted`. -/
theorem adaptedDeformation_of_c1Lip_path_finiteB {A B : Set ℂ} (hAc : IsClosed A)
    (hBfin : B.Finite) {γ : ℝ → ℂ} {L : ℝ≥0} (hγ_cd : ContDiff ℝ 1 γ)
    (hγ_lip : LipschitzWith L (deriv γ))
    (hγ_avoid : ∀ t : I, γ (t : ℝ) ∉ {(0 : ℂ)} ∪ A * B) :
    ∃ Ψ : I → ℂ ≃ₜ ℂ, IsAdaptedDeformation A B (fun t : I ↦ γ (t : ℝ)) Ψ := by
  let B' : Finset ℂ := (hBfin.subset (Set.sdiff_subset : B \ {0} ⊆ B)).toFinset
  obtain ⟨hc_lip, ⟨K, hK, hc_bd⟩, hc_fix, hc_map⟩ :=
    finiteBCoeffField_props hAc hBfin hγ_cd hγ_avoid
  obtain ⟨-, -, hloc, hcont, hinit, hfix, hmap⟩ :=
    flow_of_localLip_c_adapted hγ_cd hγ_lip hc_lip hK hc_bd hc_fix hc_map
  exact ⟨fun t ↦ localLipFlowHomeomorph
      (fun p ↦ finiteBCoeffField A B' γ p * deriv γ (p.1 : ℝ)) 0 t,
    ⟨hloc, hcont, hinit, hfix, hmap⟩⟩

end FiniteBRemark

section NonVacuityWitnesses

/-- The geometric series `∑ α⁻¹ⁿ ξⁿ` (`α ≠ 0`) is `{α}`-continuable, giving a non-entire
witness to `IsOmContinuable`. -/
theorem isOmContinuable_geomSeries {α : ℂ} (hα : α ≠ 0) :
    IsOmContinuable {α} (PowerSeries.mk fun n : ℕ ↦ α⁻¹ ^ n) := by
  let f : PowerSeries ℂ := PowerSeries.mk fun n : ℕ ↦ α⁻¹ ^ n
  have hrad : f.radius = (‖α‖₊ : ℝ≥0∞) := by
    rw [PowerSeries.radius_mk_pow (α⁻¹), nnNorm_inv, ENNReal.coe_inv (nnNorm_ne_zero_iff.mpr hα),
      inv_inv]
  have hpos : 0 < f.radius := by rw [hrad]; exact ENNReal.coe_pos.mpr (nnNorm_pos.mpr hα)
  refine ⟨hpos, fun γ hγc hγ_avoid hγ0 ↦ ?_⟩
  have hdiff : DifferentiableOn ℂ (fun ξ : ℂ ↦ (1 - ξ / α)⁻¹) ({α}ᶜ) := fun ξ hξ ↦ by
    have hne : 1 - ξ / α ≠ 0 := by
      intro heq
      apply hξ
      have h1 : ξ / α = 1 := (sub_eq_zero.mp heq).symm
      simpa using (div_eq_one_iff_eq hα).mp h1
    have hd : DifferentiableAt ℂ (fun z : ℂ ↦ (1 - z / α)⁻¹) ξ := by
      fun_prop (disch := exact hne)
    exact hd.differentiableWithinAt
  have hcont_inv : TauCeti.ContinuesAlong (fun ξ : ℂ ↦ (1 - ξ / α)⁻¹) γ :=
    TauCeti.ContinuesAlong.of_differentiableOn isClosed_singleton.isOpen_compl hdiff hγc hγ_avoid
  have hev : (fun ξ : ℂ ↦ (1 - ξ / α)⁻¹) =ᶠ[𝓝 (γ 0)] f.evalAt := by
    refine eventuallyEq_of_mem ((isOpen_openDiscOfConvergence f).mem_nhds hγ0) fun ξ hξ ↦ ?_
    have hnorm : ‖ξ / α‖ < 1 := by
      rw [mem_openDiscOfConvergence, hrad, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
        coe_nnNorm, coe_nnNorm] at hξ
      rwa [norm_div, div_lt_one (norm_pos_iff.mpr hα)]
    have hsum1 : HasSum (fun n : ℕ ↦ (ξ / α) ^ n) (1 - ξ / α)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hnorm
    have hsum2 : HasSum (fun n : ℕ ↦ (ξ / α) ^ n) (f.evalAt ξ) := by
      simpa [f, div_eq_inv_mul, mul_pow] using hasSum_evalAt_of_mem_openDisc hξ
    exact hsum1.unique hsum2
  exact hcont_inv.congr hev

/-- The divergent Borel preimage `∑ n! α⁻¹ⁿ tⁿ⁺¹` (`α ≠ 0`) is `{α}`-resurgent. -/
theorem isOmResurgent_borelGeomSeries {α : ℂ} (hα : α ≠ 0) :
    IsOmResurgent {α}
      (PowerSeries.mk fun n : ℕ ↦
        if n = 0 then 0 else ((n - 1).factorial : ℂ) * α⁻¹ ^ (n - 1)) := by
  refine ⟨by simp, ?_⟩
  have hshift : shiftedBorelTransform
      (PowerSeries.mk fun n : ℕ ↦
        if n = 0 then 0 else ((n - 1).factorial : ℂ) * α⁻¹ ^ (n - 1)) =
      PowerSeries.mk fun n : ℕ ↦ α⁻¹ ^ n := by
    ext n
    simp only [coeff_shiftedBorelTransform, coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel, one_div, map_inv₀, map_natCast]
    have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
  rw [hshift]
  exact isOmContinuable_geomSeries hα

/-- Positive non-vacuity witness for Theorem A (`isOmContinuable_hadamardMul`) and the
resurgence corollary (`isOmResurgent_expOne_hadamardMul`) on `{1}` and `{2}`. -/
theorem nonvacuity_hadamard_and_resurgence :
    ({(0 : ℂ)} ∪ ({(1 : ℂ)} : Set ℂ) * {(2 : ℂ)}).Nonempty ∧
      IsOmContinuable ({(0 : ℂ)} ∪ ({(1 : ℂ)} : Set ℂ) * {(2 : ℂ)})
        (hadamardMul (PowerSeries.mk fun n : ℕ ↦ (1 : ℂ)⁻¹ ^ n)
          (PowerSeries.mk fun n : ℕ ↦ (2 : ℂ)⁻¹ ^ n)) ∧
      IsOmResurgent ({(0 : ℂ)} ∪ ({(1 : ℂ)} : Set ℂ) * {(2 : ℂ)})
        (hadamardMul (expOneSeries ℂ)
          (hadamardMul
            (PowerSeries.mk fun n : ℕ ↦
              if n = 0 then 0 else ((n - 1).factorial : ℂ) * (1 : ℂ)⁻¹ ^ (n - 1))
            (PowerSeries.mk fun n : ℕ ↦
              if n = 0 then 0 else ((n - 1).factorial : ℂ) * (2 : ℂ)⁻¹ ^ (n - 1)))) := by
  have hc := isOmContinuable_hadamardMul isClosed_singleton inferInstance
    isClosed_singleton inferInstance
    (isOmContinuable_geomSeries one_ne_zero) (isOmContinuable_geomSeries two_ne_zero)
  have hr := isOmResurgent_expOne_hadamardMul isClosed_singleton inferInstance
    isClosed_singleton inferInstance
    (isOmResurgent_borelGeomSeries one_ne_zero) (isOmResurgent_borelGeomSeries two_ne_zero)
  exact ⟨hc.1, hc.2.2.2, hr⟩

end NonVacuityWitnesses

end Papers.arxiv_2012_14175
