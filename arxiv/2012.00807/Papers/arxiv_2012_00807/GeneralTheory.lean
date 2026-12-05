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

public import Papers.arxiv_2012_00807.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.EmpiricalProcess.Basic
import PaperLib.Probability.EmpiricalProcess.Generalization
import PaperLib.Probability.EmpiricalProcess.Symmetrization
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# General Theory for Minimum Norm Interpolators and Regularized Empirical Risk Minimizers

Formalizes the core general prediction-error theory of minimum norm interpolators and regularized
empirical risk minimizers (RERM) under the small-ball assumption on a real inner product space `H`,
proved under standard Lean axioms:

- Small-ball empirical quadratic process lower bound on the cone `smallBallCone` (covering both
  positive and zero local Rademacher fixed point `localRadFixedPoint`) and Proposition 5.1.
- Deterministic cone-complement bounds for minimum norm interpolators (Proposition 5.2).
- General prediction-error bounds for minimum norm interpolators (Theorem 2.1).
- Deterministic norm and empirical squared-error bounds for RERM (Lemmas 5.1 and 5.2).
- General prediction-error bounds for RERM (Theorem 2.2), together with a counterexample showing
  that the literal probability expression `2 * exp(-δ² n / 16)` in Theorem 2.2 exceeds `1` on a
  standard Gaussian covariate space (confirming the intended `1 - 2 * exp(-δ² n / 16)`).

## Main declarations

- `Papers.arxiv_2012_00807.smallBall_quadratic_process_lower_bound_sharp`
- `Papers.arxiv_2012_00807.smallBall_interpolator_bound_sharp`
- `Papers.arxiv_2012_00807.smallBall_interpolator_bound`
- `Papers.arxiv_2012_00807.minNormInterpolator_predNorm_le_of_not_mem_cone`
- `Papers.arxiv_2012_00807.minNormInterpolator_predNorm_le_of_not_mem_cone_subdiff`
- `Papers.arxiv_2012_00807.minNormInterpolator_error_bound_of_smallBall_event`
- `Papers.arxiv_2012_00807.minNormInterpolator_error_bound_sharp`
- `Papers.arxiv_2012_00807.minNormInterpolator_error_bound`
- `Papers.arxiv_2012_00807.rerm_norm_le`
- `Papers.arxiv_2012_00807.rerm_empirical_sq_le`
- `Papers.arxiv_2012_00807.rerm_error_bound_of_smallBall_event`
- `Papers.arxiv_2012_00807.rerm_error_bound_sharp`
- `Papers.arxiv_2012_00807.rerm_error_bound`
- `Papers.arxiv_2012_00807.exists_rerm_prob_typo_counterexample`

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`),
Theorems 2.1 and 2.2 (`lines 325–425`), Propositions 5.1 and 5.2 (`lines 647–762`), and
Lemmas 5.1 and 5.2 with the proof of Theorem 2.2 (`lines 807–892`).

## Formalization Notes

In Theorem 2.2 (`L1Interpolation.tex`, line 410), the probability is printed as
`2 * exp(-δ² n / 16)` instead of `1 - 2 * exp(-δ² n / 16)` (which the proof on lines 829 and 863
actually establishes). `exists_rerm_prob_typo_counterexample` exhibits a standard Gaussian model
satisfying all hypotheses where `2 * exp(-δ² n / 16) > 1`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2012_00807

/-! ### Auxiliary Helpers -/
section Helpers

private lemma one_sub_two_exp_le_one_sub_exp (δ : ℝ) (n : ℕ) :
    1 - 2 * Real.exp (-δ ^ 2 * (n : ℝ) / 16) ≤ 1 - Real.exp (-δ ^ 2 * (n : ℝ) / 8) := by
  have hnn : 0 ≤ δ ^ 2 * (n : ℝ) / 16 := by positivity
  have hexp : Real.exp (-δ ^ 2 * (n : ℝ) / 8) ≤ Real.exp (-δ ^ 2 * (n : ℝ) / 16) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith [Real.exp_pos (-δ ^ 2 * (n : ℝ) / 16)]

private lemma lp2_norm_sq_eq_sum_sq {n : ℕ} (ξ : Fin n → ℝ) :
    ‖WithLp.toLp 2 ξ‖ ^ 2 = ∑ i : Fin n, ξ i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma prob_measureReal_univ {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] : ν.real Set.univ = 1 := by
  simp [Measure.real]

private lemma rademacher_image_bddAbove {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {N : Seminorm ℝ H} {μ : Measure H}
    (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x) {n : ℕ} (s : ℝ)
    (x : Fin n → H) (ε : Fin n → ℤˣ) :
    BddAbove ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s) := by
  obtain ⟨c, hc, hN⟩ := hcoerc
  refine ⟨∑ i : Fin n, ‖x i‖ / c, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  rw [mem_localRadSet_iff] at hh
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hnorm : ‖h‖ ≤ 1 / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (hN h).trans hh.1
  have habs_eps : |((ε i : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (ε i) with h1 | h1 <;> simp [h1]
  calc ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ
      ≤ |((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ| := le_abs_self _
    _ = |⟪x i, h⟫_ℝ| := by rw [abs_mul, habs_eps, one_mul]
    _ ≤ ‖x i‖ * ‖h‖ := abs_real_inner_le_norm (x i) h
    _ ≤ ‖x i‖ * (1 / c) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg (x i))
    _ = ‖x i‖ / c := by ring

/-- Piecewise linear truncation `φ(t) = max 0 (min 1 (t - 1))`. -/
private def sbPhi (t : ℝ) : ℝ := max 0 (min 1 (t - 1))

private lemma sbPhi_nonneg (t : ℝ) : 0 ≤ sbPhi t := le_max_left _ _

private lemma sbPhi_le_one (t : ℝ) : sbPhi t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma sbPhi_zero : sbPhi 0 = 0 := by
  simp [sbPhi]

private lemma sbPhi_eq_zero_of_le_one {t : ℝ} (ht : t ≤ 1) : sbPhi t = 0 := by
  simp only [sbPhi]
  have hmin : min 1 (t - 1) ≤ 0 := (min_le_right _ _).trans (by linarith)
  exact max_eq_left hmin

private lemma sbPhi_eq_one_of_two_le {t : ℝ} (ht : 2 ≤ t) : sbPhi t = 1 := by
  simp only [sbPhi]
  have hmin : min 1 (t - 1) = 1 := min_eq_left (by linarith)
  rw [hmin]
  exact max_eq_right zero_le_one

private lemma sbPhi_lipschitz (a b : ℝ) : |sbPhi a - sbPhi b| ≤ |a - b| := by
  have hmono : ∀ x y : ℝ, x ≤ y → sbPhi y - sbPhi x ≤ y - x := fun x y hxy ↦ by
    simp only [sbPhi]
    rcases le_total (min 1 (x - 1)) 0 with hx0 | hx0
    · rw [max_eq_left hx0]
      rcases le_total (min 1 (y - 1)) 0 with hy0 | hy0
      · rw [max_eq_left hy0]; linarith
      · rw [max_eq_right hy0]
        have hx1 : x - 1 ≤ 0 := by
          rcases le_total 1 (x - 1) with h1 | h1
          · rw [min_eq_left h1] at hx0; linarith
          · rwa [min_eq_right h1] at hx0
        linarith [min_le_right (1 : ℝ) (y - 1)]
    · rw [max_eq_right hx0]
      have hy0 : 0 ≤ min 1 (y - 1) := hx0.trans (min_le_min_left 1 (by linarith))
      rw [max_eq_right hy0]
      rcases le_total 1 (x - 1) with hx1 | hx1
      · rw [min_eq_left hx1, min_eq_left (by linarith)]; linarith
      · rw [min_eq_right hx1]; linarith [min_le_right (1 : ℝ) (y - 1)]
  rcases le_total a b with hab | hba
  · have hge : sbPhi a ≤ sbPhi b := max_le_max_left 0 (min_le_min_left 1 (by linarith))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hmono a b hab
  · have hge : sbPhi b ≤ sbPhi a := max_le_max_left 0 (min_le_min_left 1 (by linarith))
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hmono b a hba

private lemma continuous_sbPhi : Continuous sbPhi :=
  continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))

/-- Scaled symmetric truncation `ψ(u) = φ(|u| / s)` for `s > 0`. -/
private def sbPsi (s u : ℝ) : ℝ := sbPhi (|u| / s)

private lemma sbPsi_nonneg (s u : ℝ) : 0 ≤ sbPsi s u := sbPhi_nonneg _

private lemma sbPsi_le_one (s u : ℝ) : sbPsi s u ≤ 1 := sbPhi_le_one _

private lemma sbPsi_zero (s : ℝ) : sbPsi s 0 = 0 := by
  simp [sbPsi, sbPhi_zero]

private lemma sbPsi_abs_le_one (s u : ℝ) : |sbPsi s u| ≤ 1 :=
  abs_le.mpr ⟨by linarith [sbPsi_nonneg s u], sbPsi_le_one s u⟩

private lemma sbPsi_osc_le_one (s a b : ℝ) : |sbPsi s a - sbPsi s b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [sbPsi_nonneg s a, sbPsi_le_one s b],
    by linarith [sbPsi_le_one s a, sbPsi_nonneg s b]⟩

private lemma sbPsi_lipschitz {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    |sbPsi s a - sbPsi s b| ≤ (1 / s) * |a - b| := by
  calc |sbPhi (|a| / s) - sbPhi (|b| / s)|
      ≤ |(|a| / s) - (|b| / s)| := sbPhi_lipschitz _ _
    _ = |(|a| - |b|) / s| := by rw [sub_div]
    _ = |(|a| - |b|)| / s := by rw [abs_div, abs_of_pos hs]
    _ ≤ |a - b| / s := div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub a b) hs.le
    _ = (1 / s) * |a - b| := by ring

private lemma continuous_sbPsi (s : ℝ) : Continuous (sbPsi s) :=
  continuous_sbPhi.comp (continuous_abs.div_const s)

private lemma sq_mul_sbPsi_le_sq {s : ℝ} (hs : 0 < s) (u : ℝ) :
    s ^ 2 * sbPsi s u ≤ u ^ 2 := by
  by_cases hu : |u| ≤ s
  · have hdiv : |u| / s ≤ 1 := (div_le_one hs).mpr hu
    rw [sbPsi, sbPhi_eq_zero_of_le_one hdiv, mul_zero]
    exact sq_nonneg u
  · push Not at hu
    calc s ^ 2 * sbPsi s u
        ≤ s ^ 2 * 1 := mul_le_mul_of_nonneg_left (sbPsi_le_one s u) (sq_nonneg s)
      _ = s ^ 2 := mul_one _
      _ ≤ |u| ^ 2 := sq_le_sq' (by linarith) hu.le
      _ = u ^ 2 := sq_abs u

end Helpers

/-! ### Small-Ball Empirical Quadratic Process Lower Bound (Proposition 5.1) -/
section SmallBall

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- Fixed-radius small-ball quadratic lower bound on the sphere `S_r = {h | predNorm μ h = r,
N h ≤ 1}` for any `r > 0` satisfying the local Rademacher fixed-point inequality. -/
private lemma smallBall_sphere_lower_bound {μ : Measure H} [IsProbabilityMeasure μ]
    {N : Seminorm ℝ H} (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x)
    {n : ℕ} (hn : 0 < n) {κ δ r : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hr : 0 < r)
    (hsb : HasSmallBall μ κ δ)
    (hcomp : localRadComplexity N μ n r ≤ (κ * δ / 32) * (n : ℝ) * r)
    (hint : Integrable (fun x : Fin n → H ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    1 - Real.exp (-δ ^ 2 * (n : ℝ) / 8) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        {X : Fin n → H | ∀ h : H, predNorm μ h = r → N h ≤ 1 →
          (δ * κ ^ 2 / 8) * r ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2} := by
  let P : Measure (Fin n → H) := Measure.pi fun _ : Fin n ↦ μ
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let S : Set H := {h : H | predNorm μ h = r ∧ N h ≤ 1}
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · have huniv : {X : Fin n → H | ∀ h : H, predNorm μ h = r → N h ≤ 1 →
        (δ * κ ^ 2 / 8) * r ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2} = Set.univ := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h hp hN
      exact False.elim (Set.eq_empty_iff_forall_notMem.mp hS_empty h ⟨hp, hN⟩)
    rw [huniv]
    change 1 - Real.exp (-δ ^ 2 * (n : ℝ) / 8) ≤ P.real Set.univ
    rw [prob_measureReal_univ]
    linarith [Real.exp_pos (-δ ^ 2 * (n : ℝ) / 8)]
  let η : ℝ := κ / 2
  have hη : 0 < η := by positivity
  have hηr : 0 < η * r := mul_pos hη hr
  let ℱ : Set (H → ℝ) := (fun h x ↦ ⟪x, h⟫_ℝ) '' S
  let 𝒢 : Set (H → ℝ) := (fun f x ↦ sbPsi (η * r) (f x)) '' ℱ
  have h𝒢_eq : 𝒢 = (fun h x ↦ sbPsi (η * r) ⟪x, h⟫_ℝ) '' S := by
    ext g
    simp only [𝒢, ℱ, Set.mem_image]
    constructor
    · rintro ⟨f, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨h, hh, rfl⟩
    · rintro ⟨h, hh, rfl⟩; exact ⟨fun x ↦ ⟪x, h⟫_ℝ, ⟨h, hh, rfl⟩, rfl⟩
  have h𝒢_meas : ∀ g ∈ 𝒢, Measurable g := by
    rw [h𝒢_eq]
    rintro _ ⟨h, _, rfl⟩
    exact ((continuous_sbPsi (η * r)).comp (continuous_id.inner continuous_const)).measurable
  have h𝒢_bdd : ∀ g ∈ 𝒢, ∀ a : H, |g a| ≤ 1 := by
    rw [h𝒢_eq]
    rintro _ ⟨h, _, rfl⟩ a
    exact sbPsi_abs_le_one (η * r) ⟪a, h⟫_ℝ
  have h𝒢_osc : ∀ g ∈ 𝒢, ∀ a b : H, |g a - g b| ≤ 1 := by
    rw [h𝒢_eq]
    rintro _ ⟨h, _, rfl⟩ a b
    exact sbPsi_osc_le_one (η * r) ⟪a, h⟫_ℝ ⟪b, h⟫_ℝ
  have h𝒢_int : ∀ g ∈ 𝒢, Integrable g μ := fun g hg ↦
    Integrable.of_bound (h𝒢_meas g hg).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun a ↦ by simpa [Real.norm_eq_abs] using h𝒢_bdd g hg a)
  have h𝒢_sep : HasCountablePointwiseDense 𝒢 := by
    rw [h𝒢_eq]
    refine hasCountablePointwiseDense_image_of_continuous S (fun h x ↦ sbPsi (η * r) ⟪x, h⟫_ℝ)
      fun x ↦ (continuous_sbPsi (η * r)).comp (continuous_const.inner continuous_id)
  rw [hasCountablePointwiseDense_def] at h𝒢_sep
  obtain ⟨𝒢₀, h𝒢₀_sub, h𝒢₀_count, h𝒢₀_dense⟩ := h𝒢_sep
  have h𝒢₀_meas : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ h𝒢_meas g (h𝒢₀_sub hg)
  have h𝒢₀_bdd : ∀ g ∈ 𝒢₀, ∀ a : H, |g a| ≤ 1 := fun g hg ↦ h𝒢_bdd g (h𝒢₀_sub hg)
  have h𝒢₀_osc : ∀ g ∈ 𝒢₀, ∀ a b : H, |g a - g b| ≤ 1 := fun g hg ↦ h𝒢_osc g (h𝒢₀_sub hg)
  have h𝒢₀_int : ∀ g ∈ 𝒢₀, Integrable g μ := fun g hg ↦ h𝒢_int g (h𝒢₀_sub hg)
  have hsup_eq : ∀ x : Fin n → H,
      empiricalSupDiscrepancy μ 𝒢 x = empiricalSupDiscrepancy μ 𝒢₀ x := fun x ↦
    empiricalSupDiscrepancy_eq_of_pointwiseDense μ h𝒢₀_sub h𝒢_meas h𝒢_bdd h𝒢₀_dense x
  have hℱ_sym : (-·) '' ℱ = ℱ := by
    ext f
    simp only [ℱ, Set.mem_image]
    constructor
    · rintro ⟨g, ⟨h, ⟨hp, hN⟩, rfl⟩, rfl⟩
      refine ⟨-h, ⟨by rw [predNorm_neg]; exact hp, by rw [map_neg_eq_map]; exact hN⟩, ?_⟩
      ext x; simp [inner_neg_right]
    · rintro ⟨h, ⟨hp, hN⟩, rfl⟩
      refine ⟨fun x ↦ ⟪x, -h⟫_ℝ, ⟨-h,
        ⟨by rw [predNorm_neg]; exact hp, by rw [map_neg_eq_map]; exact hN⟩, rfl⟩, ?_⟩
      ext x; simp [inner_neg_right]
  have hℱ_bdd : ∀ x : Fin n → H, ∃ C : ℝ, ∀ f ∈ ℱ, ∀ i : Fin n, |f (x i)| ≤ C := by
    obtain ⟨c, hc, hN⟩ := hcoerc
    intro x
    refine ⟨∑ j : Fin n, ‖x j‖ / c, ?_⟩
    rintro _ ⟨h, ⟨_, hNh⟩, rfl⟩ i
    have hnorm : ‖h‖ ≤ 1 / c := by
      rw [le_div_iff₀ hc, mul_comm]; exact (hN h).trans hNh
    have hle : |⟪x i, h⟫_ℝ| ≤ ‖x i‖ / c := by
      calc |⟪x i, h⟫_ℝ| ≤ ‖x i‖ * ‖h‖ := abs_real_inner_le_norm (x i) h
        _ ≤ ‖x i‖ * (1 / c) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg (x i))
        _ = ‖x i‖ / c := by ring
    exact hle.trans (Finset.single_le_sum (fun j _ ↦ div_nonneg (norm_nonneg (x j)) hc.le)
      (Finset.mem_univ i))
  have hrad_pt : ∀ x : Fin n → H,
      absEmpiricalRademacherComplexity 𝒢 x ≤
        (2 / (η * r)) * ((n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ,
          sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r)) := by
    intro x
    have hcontr := absEmpiricalRademacherComplexity_comp_lipschitz_le (ℱ := ℱ) (x := x)
      (hℱ_bdd x) (L := 1 / (η * r)) (by positivity) (sbPsi (η * r))
      (sbPsi_lipschitz hηr) (sbPsi_zero (η * r))
    rw [absEmpiricalRademacherComplexity_eq_of_neg_eq hℱ_sym x] at hcontr
    have hcomp_x : empiricalRademacherComplexity ℱ x ≤
        (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ,
          sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r) := by
      rw [empiricalRademacherComplexity_def, Finset.mul_expect]
      have hconv : (let _ := Classical.decEq (Fin n);
          𝔼 ε : Fin n → ℤˣ,
            sSup ((fun f : H → ℝ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
              ∑ i, ((ε i : ℤ) : ℝ) * f (x i)) '' ℱ)) =
          𝔼 ε : Fin n → ℤˣ,
            sSup ((fun f : H → ℝ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
              ∑ i, ((ε i : ℤ) : ℝ) * f (x i)) '' ℱ) := by
        dsimp only
        refine Finset.expect_congr ?_ fun _ _ ↦ rfl
        ext ε; simp
      rw [hconv]
      refine Finset.expect_le_expect fun ε _ ↦ ?_
      have hcard : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
      rw [hcard]
      have himg : ((fun f : H → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)) '' ℱ) =
          (n : ℝ)⁻¹ • ((fun h : H ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' S) := by
        ext t
        simp only [ℱ, Set.mem_image, Set.mem_smul_set, smul_eq_mul]
        constructor
        · rintro ⟨f, ⟨h, hh, rfl⟩, rfl⟩
          exact ⟨∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ, ⟨h, hh, rfl⟩, rfl⟩
        · rintro ⟨s, ⟨h, hh, rfl⟩, rfl⟩
          exact ⟨fun a ↦ ⟪a, h⟫_ℝ, ⟨h, hh, rfl⟩, rfl⟩
      rw [himg, Real.sSup_smul_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
      have hSsub : S ⊆ localRadSet N μ r := fun h hh ↦ (mem_localRadSet_iff ..).mpr ⟨hh.2, hh.1.le⟩
      exact csSup_le_csSup (rademacher_image_bddAbove hcoerc r x ε) (hS_ne.image _)
        (Set.image_mono hSsub)
    calc absEmpiricalRademacherComplexity 𝒢 x
        ≤ 2 * (1 / (η * r)) * empiricalRademacherComplexity ℱ x := hcontr
      _ = (2 / (η * r)) * empiricalRademacherComplexity ℱ x := by ring
      _ ≤ (2 / (η * r)) * ((n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ,
            sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r)) :=
          mul_le_mul_of_nonneg_left hcomp_x (by positivity)
  have h𝒢₀_rad_int : Integrable (absEmpiricalRademacherComplexity 𝒢₀) P :=
    integrable_absEmpiricalRademacherComplexity_of_bdd (κ := Fin n) μ h𝒢₀_count h𝒢₀_meas
      zero_le_one h𝒢₀_bdd
  have h𝒢_rad_eq_pt : ∀ x : Fin n → H,
      absEmpiricalRademacherComplexity 𝒢 x = absEmpiricalRademacherComplexity 𝒢₀ x := fun x ↦
    absEmpiricalRademacherComplexity_eq_of_pointwiseDense h𝒢₀_sub h𝒢_bdd h𝒢₀_dense x
  have hrad_int_le : absPopulationRademacherComplexity (Fin n) μ 𝒢₀ ≤ δ / 8 := by
    rw [absPopulationRademacherComplexity_def]
    have hpt : ∀ x : Fin n → H, absEmpiricalRademacherComplexity 𝒢₀ x ≤
        (2 / (η * r)) * (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ,
          sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r) := fun x ↦ by
      rw [← h𝒢_rad_eq_pt x, mul_assoc]; exact hrad_pt x
    have hint_rhs : Integrable (fun x : Fin n → H ↦ (2 / (η * r)) * (n : ℝ)⁻¹ *
        𝔼 ε : Fin n → ℤˣ,
          sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ r)) P :=
      hint.const_mul _
    have hmono := integral_mono h𝒢₀_rad_int hint_rhs hpt
    rw [integral_const_mul, ← localRadComplexity_def] at hmono
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcalc : (2 / (η * r)) * (n : ℝ)⁻¹ * localRadComplexity N μ n r ≤ δ / 8 := by
      calc (2 / (η * r)) * (n : ℝ)⁻¹ * localRadComplexity N μ n r
          ≤ (2 / (η * r)) * (n : ℝ)⁻¹ * ((κ * δ / 32) * (n : ℝ) * r) :=
            mul_le_mul_of_nonneg_left hcomp (by positivity)
        _ = δ / 8 := by
            dsimp only [η]
            field_simp [hκ.ne', hr.ne', hn_pos.ne']
            ring
    exact hmono.trans hcalc
  have hsymm : ∫ y : Fin n → H, empiricalSupDiscrepancy μ 𝒢₀ y ∂P ≤ δ / 4 := by
    have h1 := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) (P := μ)
      h𝒢₀_count h𝒢₀_meas zero_le_one h𝒢₀_bdd
    linarith
  have hmcd := measureReal_empiricalSupDiscrepancy_sub_ge_le_of_osc (κ := Fin n) μ
    h𝒢₀_count h𝒢₀_meas h𝒢₀_int one_pos h𝒢₀_osc (t := δ / 4) (by positivity)
  have hexp_eq : -2 * (Fintype.card (Fin n) : ℝ) * (δ / 4) ^ 2 / 1 ^ 2 =
      -δ ^ 2 * (n : ℝ) / 8 := by
    simp only [Fintype.card_fin]; ring
  rw [hexp_eq] at hmcd
  let Good : Set (Fin n → H) := {X : Fin n → H | empiricalSupDiscrepancy μ 𝒢₀ X ≤ δ / 2}
  have hGood_meas : MeasurableSet Good :=
    measurableSet_le (measurable_empiricalSupDiscrepancy μ h𝒢₀_count h𝒢₀_meas) measurable_const
  have hBad_sub : Goodᶜ ⊆ {X : Fin n → H | δ / 4 ≤ empiricalSupDiscrepancy μ 𝒢₀ X -
      ∫ y : Fin n → H, empiricalSupDiscrepancy μ 𝒢₀ y ∂P} := by
    intro X hX
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hX
    simp only [Set.mem_ofPred_eq]
    linarith
  have hGood_prob : 1 - Real.exp (-δ ^ 2 * (n : ℝ) / 8) ≤ P.real Good := by
    have hcompl : P.real Goodᶜ ≤ Real.exp (-δ ^ 2 * (n : ℝ) / 8) :=
      (measureReal_mono hBad_sub).trans hmcd
    have hsum : P.real Goodᶜ = 1 - P.real Good := by
      rw [measureReal_compl hGood_meas, prob_measureReal_univ]
    linarith
  have hGood_sub : Good ⊆ {X : Fin n → H | ∀ h : H, predNorm μ h = r → N h ≤ 1 →
      (δ * κ ^ 2 / 8) * r ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2} := by
    intro X hX h hp hNh
    have hdisc : empiricalSupDiscrepancy μ 𝒢 X ≤ δ / 2 := by
      rw [hsup_eq X]; exact hX
    let g : H → ℝ := fun x ↦ sbPsi (η * r) ⟪x, h⟫_ℝ
    have hg_mem : g ∈ 𝒢 := by
      rw [h𝒢_eq]; exact ⟨h, ⟨hp, hNh⟩, rfl⟩
    have hbdd_sup : BddAbove ((fun f ↦ |empiricalExpectation X f - ∫ a, f a ∂μ|) '' 𝒢) :=
      bddAbove_empiricalSupDiscrepancy_of_osc μ h𝒢_int h𝒢_osc X
    have habs : |empiricalExpectation X g - ∫ a, g a ∂μ| ≤ δ / 2 :=
      (abs_sub_le_empiricalSupDiscrepancy hbdd_sup hg_mem).trans hdisc
    have hemp_ge : (∫ a, g a ∂μ) - δ / 2 ≤ empiricalExpectation X g := by
      linarith [(abs_le.mp habs).1]
    let A : Set H := {x : H | κ * predNorm μ h ≤ |⟪x, h⟫_ℝ|}
    have hA_meas : MeasurableSet A :=
      isClosed_le continuous_const (continuous_id.inner continuous_const).abs |>.measurableSet
    have hind_le : ∀ x : H, A.indicator (fun _ ↦ (1 : ℝ)) x ≤ g x := by
      intro x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
        have hge2 : 2 ≤ |⟪x, h⟫_ℝ| / (η * r) := by
          rw [le_div_iff₀ hηr]
          have hx' : κ * r ≤ |⟪x, h⟫_ℝ| := by simpa only [A, Set.mem_ofPred_eq, hp] using hx
          have h2η : 2 * (η * r) = κ * r := by dsimp only [η]; ring
          linarith
        change 1 ≤ sbPhi (|⟪x, h⟫_ℝ| / (η * r))
        rw [sbPhi_eq_one_of_two_le hge2]
      · rw [Set.indicator_of_notMem hx]
        exact sbPsi_nonneg (η * r) ⟪x, h⟫_ℝ
    have hint_A : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hA_meas
    have hμA_le : μ.real A ≤ ∫ a, g a ∂μ := by
      calc μ.real A
          = ∫ a, A.indicator (fun _ ↦ (1 : ℝ)) a ∂μ := (integral_indicator_one hA_meas).symm
        _ ≤ ∫ a, g a ∂μ := integral_mono hint_A (h𝒢_int g hg_mem) hind_le
    have hδ_le : δ / 2 ≤ empiricalExpectation X g := by
      have hsb_h := (hasSmallBall_iff ..).mp hsb h
      linarith
    have hquad_le : (η * r) ^ 2 * empiricalExpectation X g ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2 := by
      rw [empiricalExpectation_def, Fintype.card_fin]
      calc (η * r) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, g (X i))
          = (n : ℝ)⁻¹ * ∑ i : Fin n, (η * r) ^ 2 * sbPsi (η * r) ⟪X i, h⟫_ℝ := by
            rw [mul_left_comm, Finset.mul_sum]
        _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ sq_mul_sbPsi_le_sq hηr ⟪X i, h⟫_ℝ)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hconst : (δ * κ ^ 2 / 8) * r ^ 2 = (η * r) ^ 2 * (δ / 2) := by
      dsimp only [η]; ring
    calc (δ * κ ^ 2 / 8) * r ^ 2
        = (η * r) ^ 2 * (δ / 2) := hconst
      _ ≤ (η * r) ^ 2 * empiricalExpectation X g :=
          mul_le_mul_of_nonneg_left hδ_le (sq_nonneg _)
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2 := hquad_le
  exact hGood_prob.trans (measureReal_mono hGood_sub)

/-- Measurability of the fixed-radius sphere lower-bound event via second-countability of `H`. -/
private lemma measurableSet_sphere_event {μ : Measure H} {N : Seminorm ℝ H}
    {n : ℕ} (r c : ℝ) :
    MeasurableSet {X : Fin n → H | ∀ h : H, predNorm μ h = r → N h ≤ 1 →
      c ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2} := by
  let S : Set H := {h : H | predNorm μ h = r ∧ N h ≤ 1}
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense S
  let D' : Set H := Subtype.val '' D
  have hD'_count : D'.Countable := hD_count.image _
  have hD'_sub : D' ⊆ S := by
    rintro _ ⟨⟨h, hh⟩, _, rfl⟩; exact hh
  have hS_sub_cl : S ⊆ closure D' := by
    intro h hh
    have hmem : (⟨h, hh⟩ : S) ∈ closure D := hD_dense ⟨h, hh⟩
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨h, hh⟩, hmem, rfl⟩
  have heq : {X : Fin n → H | ∀ h : H, predNorm μ h = r → N h ≤ 1 →
        c ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2} =
      ⋂ h ∈ D', {X : Fin n → H | c ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hX h hh
      have hhS := hD'_sub hh
      exact hX h hhS.1 hhS.2
    · intro hX h hp hN
      have hcont : Continuous (fun u : H ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, u⟫_ℝ ^ 2) := by
        fun_prop
      have hclosed : IsClosed {u : H | c ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, u⟫_ℝ ^ 2} :=
        isClosed_le continuous_const hcont
      have hsub : D' ⊆ {u : H | c ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, u⟫_ℝ ^ 2} := hX
      exact hclosed.closure_subset_iff.mpr hsub (hS_sub_cl ⟨hp, hN⟩)
  rw [heq]
  refine MeasurableSet.biInter hD'_count fun h _ ↦ ?_
  have hcontX : Continuous (fun X : Fin n → H ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2) := by
    fun_prop
  exact (isClosed_le continuous_const hcontX).measurableSet

/-- Core small-ball empirical quadratic process lower bound over `smallBallCone` with sharp
one-sided McDiarmid probability `1 - exp(-δ² n / 8)`. Handles both positive and zero
`localRadFixedPoint`. -/
theorem smallBall_quadratic_process_lower_bound_sharp {μ : Measure H} [IsProbabilityMeasure μ]
    {N : Seminorm ℝ H} (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x)
    {n : ℕ} (hn : 0 < n) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hsb : HasSmallBall μ κ δ)
    (hne : ({r : ℝ | 0 < r ∧ localRadComplexity N μ n r ≤ (κ * δ / 32) * (n : ℝ) * r}).Nonempty)
    (hint : ∀ s > 0, Integrable (fun x : Fin n → H ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    1 - Real.exp (-δ ^ 2 * (n : ℝ) / 8) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        {X : Fin n → H | ∀ h ∈ smallBallCone N μ (localRadFixedPoint N μ n (κ * δ / 32)),
          predNormSq μ h ≤
            (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2)} := by
  set γ : ℝ := κ * δ / 32
  set rStar : ℝ := localRadFixedPoint N μ n γ
  have hγ : 0 < γ := by positivity
  have hbdd : ∀ s > 0, ∀ x : Fin n → H, ∀ ε : Fin n → ℤˣ,
      BddAbove ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s) :=
    fun s _ x ε ↦ rademacher_image_bddAbove hcoerc s x ε
  have hscale : ∀ {r : ℝ} (hr : 0 < r) (X : Fin n → H) (h : H),
      (∀ u : H, predNorm μ u = r → N u ≤ 1 →
        (δ * κ ^ 2 / 8) * r ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, u⟫_ℝ ^ 2) →
      r * N h ≤ predNorm μ h →
      predNormSq μ h ≤ (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2) := by
    intro r hr X h hS hcone
    rcases eq_or_lt_of_le (predNorm_nonneg μ h) with hp0 | hp_pos
    · have hsq0 : predNormSq μ h = 0 := by rw [← predNorm_sq, ← hp0, zero_pow two_ne_zero]
      rw [hsq0]
      exact mul_nonneg (by positivity)
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    · let u : H := (r / predNorm μ h) • h
      have hrat_pos : 0 < r / predNorm μ h := div_pos hr hp_pos
      have hu_p : predNorm μ u = r := by
        rw [predNorm_smul, abs_of_pos hrat_pos, div_mul_cancel₀ _ hp_pos.ne']
      have hu_N : N u ≤ 1 := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hrat_pos, div_mul_eq_mul_div,
          div_le_one hp_pos]
        exact hcone
      have hSu := hS u hu_p hu_N
      have hsum_u : ∑ i : Fin n, ⟪X i, u⟫_ℝ ^ 2 =
          (r / predNorm μ h) ^ 2 * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [u, real_inner_smul_right, mul_pow]
      rw [hsum_u] at hSu
      have hmul := mul_le_mul_of_nonneg_left hSu
        (by positivity : 0 ≤ (8 / (δ * κ ^ 2)) * (predNorm μ h / r) ^ 2)
      have hlhs : (8 / (δ * κ ^ 2)) * (predNorm μ h / r) ^ 2 * ((δ * κ ^ 2 / 8) * r ^ 2) =
          predNormSq μ h := by
        rw [← predNorm_sq]
        field_simp [hδ.ne', hκ.ne', hr.ne']
      have hrhs : (8 / (δ * κ ^ 2)) * (predNorm μ h / r) ^ 2 *
          ((n : ℝ)⁻¹ * ((r / predNorm μ h) ^ 2 * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2)) =
          (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2) := by
        field_simp [hr.ne', hp_pos.ne']
      linarith
  rcases eq_or_lt_of_le (localRadFixedPoint_nonneg N μ n γ) with hr0 | hr_pos
  · -- Case rStar = 0: take antitone intersection over radii r_k = (k + 1)⁻¹
    let P : Measure (Fin n → H) := Measure.pi fun _ : Fin n ↦ μ
    let rSeq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let F : ℕ → Set (Fin n → H) := fun k ↦
      {X : Fin n → H | ∀ h : H, predNorm μ h = rSeq k → N h ≤ 1 →
        (δ * κ ^ 2 / 8) * rSeq k ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2}
    have hrSeq_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ by dsimp only [rSeq]; positivity
    have hF_meas : ∀ k : ℕ, NullMeasurableSet (F k) P := fun k ↦
      (measurableSet_sphere_event (μ := μ) (N := N) (n := n) (rSeq k)
        ((δ * κ ^ 2 / 8) * rSeq k ^ 2)).nullMeasurableSet
    have hF_anti : Antitone F := by
      intro k m hkm X hXm h hp hN
      have hrm_le : rSeq m ≤ rSeq k := by
        dsimp only [rSeq]
        exact inv_anti₀ (by positivity) (by gcongr)
      have hrat_pos : 0 < rSeq m / rSeq k := div_pos (hrSeq_pos m) (hrSeq_pos k)
      have hrat_le : rSeq m / rSeq k ≤ 1 := (div_le_one (hrSeq_pos k)).mpr hrm_le
      let u : H := (rSeq m / rSeq k) • h
      have hu_p : predNorm μ u = rSeq m := by
        rw [predNorm_smul, abs_of_pos hrat_pos, hp, div_mul_cancel₀ _ (hrSeq_pos k).ne']
      have hu_N : N u ≤ 1 := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hrat_pos]
        calc (rSeq m / rSeq k) * N h ≤ 1 * 1 :=
              mul_le_mul hrat_le hN (apply_nonneg N h) zero_le_one
          _ = 1 := one_mul 1
      have hXm_u := hXm u hu_p hu_N
      have hsum_u : ∑ i : Fin n, ⟪X i, u⟫_ℝ ^ 2 =
          (rSeq m / rSeq k) ^ 2 * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [u, real_inner_smul_right, mul_pow]
      rw [hsum_u] at hXm_u
      have hmul := mul_le_mul_of_nonneg_left hXm_u (sq_nonneg (rSeq k / rSeq m))
      have hlhs : (rSeq k / rSeq m) ^ 2 * ((δ * κ ^ 2 / 8) * rSeq m ^ 2) =
          (δ * κ ^ 2 / 8) * rSeq k ^ 2 := by
        field_simp [(hrSeq_pos m).ne']
      have hrhs : (rSeq k / rSeq m) ^ 2 *
          ((n : ℝ)⁻¹ * ((rSeq m / rSeq k) ^ 2 * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2)) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2 := by
        field_simp [(hrSeq_pos k).ne', (hrSeq_pos m).ne']
      linarith
    have hF_prob : ∀ k : ℕ, 1 - Real.exp (-δ ^ 2 * (n : ℝ) / 8) ≤ P.real (F k) := by
      intro k
      have hgt : localRadFixedPoint N μ n γ < rSeq k := by
        rw [← hr0]; exact hrSeq_pos k
      have hcomp_k := localRadComplexity_le_of_gt_localRadFixedPoint hne hgt hbdd hint
      exact smallBall_sphere_lower_bound hcoerc hn hκ hδ (hrSeq_pos k) hsb hcomp_k
        (hint (rSeq k) (hrSeq_pos k))
    have htend : Tendsto (fun k ↦ P.real (F k)) atTop (𝓝 (P.real (⋂ k, F k))) := by
      have ht := MeasureTheory.tendsto_measure_iInter_atTop hF_meas hF_anti
        ⟨0, measure_ne_top P (F 0)⟩
      exact (ENNReal.tendsto_toReal (measure_ne_top P (⋂ k, F k))).comp ht
    have hinter_prob : 1 - Real.exp (-δ ^ 2 * (n : ℝ) / 8) ≤ P.real (⋂ k, F k) :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hF_prob)
    have hinter_sub : (⋂ k, F k) ⊆
        {X : Fin n → H | ∀ h ∈ smallBallCone N μ rStar,
          predNormSq μ h ≤ (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2)} := by
      intro X hX h _
      rcases eq_or_lt_of_le (predNorm_nonneg μ h) with hp0 | hp_pos
      · have hsq0 : predNormSq μ h = 0 := by rw [← predNorm_sq, ← hp0, zero_pow two_ne_zero]
        rw [hsq0]
        exact mul_nonneg (by positivity)
          (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      · obtain ⟨k, hk⟩ := exists_nat_gt (N h / predNorm μ h)
        have hcone_k : rSeq k * N h ≤ predNorm μ h := by
          dsimp only [rSeq]
          rw [inv_mul_le_iff₀ (by positivity)]
          have h1 : N h / predNorm μ h ≤ (k : ℝ) + 1 := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 hp_pos.le
          rw [div_mul_cancel₀ _ hp_pos.ne'] at h2
          linarith
        exact hscale (hrSeq_pos k) X h (Set.mem_iInter.mp hX k) hcone_k
    exact hinter_prob.trans (measureReal_mono hinter_sub)
  · -- Case 0 < rStar: apply fixed-radius lemma directly at rStar
    have hcomp_star := localRadComplexity_le_at_localRadFixedPoint hγ hne hr_pos hbdd hint
    have hprob := smallBall_sphere_lower_bound hcoerc hn hκ hδ hr_pos hsb hcomp_star
      (hint rStar hr_pos)
    refine hprob.trans (measureReal_mono fun X hX h hcone ↦ ?_)
    exact hscale hr_pos X h hX ((mem_smallBallCone_iff ..).mp hcone)

/-- Proposition 5.1 (sharp probability): inside the small-ball cone, the squared prediction error
of any minimum norm interpolator is bounded by `(8 / (δ κ²)) * (‖ξ‖₂² / n)` with probability at
least `1 - exp(-δ² n / 8)`. -/
theorem smallBall_interpolator_bound_sharp {μ : Measure H} [IsProbabilityMeasure μ]
    {N : Seminorm ℝ H} (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x)
    {n : ℕ} (hn : 0 < n) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hsb : HasSmallBall μ κ δ)
    (hne : ({r : ℝ | 0 < r ∧ localRadComplexity N μ n r ≤ (κ * δ / 32) * (n : ℝ) * r}).Nonempty)
    (hint : ∀ s > 0, Integrable (fun x : Fin n → H ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    1 - Real.exp (-δ ^ 2 * (n : ℝ) / 8) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        {X : Fin n → H | ∀ (hStar : H) (ξ : Fin n → ℝ) (hHat : H),
          IsMinNormInterpolator N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat →
          hHat - hStar ∈ smallBallCone N μ (localRadFixedPoint N μ n (κ * δ / 32)) →
          predNormSq μ (hHat - hStar) ≤
            (8 / (δ * κ ^ 2)) * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ))} := by
  refine (smallBall_quadratic_process_lower_bound_sharp hcoerc hn hκ hδ hsb hne hint).trans
    (measureReal_mono fun X hX hStar ξ hHat hhHat hcone ↦ ?_)
  rw [isMinNormInterpolator_iff] at hhHat
  have hinner : ∀ i : Fin n, ⟪X i, hHat - hStar⟫_ℝ = ξ i := fun i ↦ by
    rw [inner_sub_right, hhHat.1 i]; ring
  have hle := hX (hHat - hStar) hcone
  simp_rw [hinner] at hle
  rwa [← lp2_norm_sq_eq_sum_sq ξ, inv_mul_eq_div] at hle

/-- Proposition 5.1 (`L1Interpolation.tex`, `Proposition \ref{thm_small_ball_gen}`): inside the
small-ball cone, the squared prediction error of any minimum norm interpolator is bounded by
`(8 / (δ κ²)) * (‖ξ‖₂² / n)` with probability at least `1 - 2 * exp(-δ² n / 16)`. -/
theorem smallBall_interpolator_bound {μ : Measure H} [IsProbabilityMeasure μ]
    {N : Seminorm ℝ H} (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x)
    {n : ℕ} (hn : 0 < n) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hsb : HasSmallBall μ κ δ)
    (hne : ({r : ℝ | 0 < r ∧ localRadComplexity N μ n r ≤ (κ * δ / 32) * (n : ℝ) * r}).Nonempty)
    (hint : ∀ s > 0, Integrable (fun x : Fin n → H ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    1 - 2 * Real.exp (-δ ^ 2 * (n : ℝ) / 16) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        {X : Fin n → H | ∀ (hStar : H) (ξ : Fin n → ℝ) (hHat : H),
          IsMinNormInterpolator N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat →
          hHat - hStar ∈ smallBallCone N μ (localRadFixedPoint N μ n (κ * δ / 32)) →
          predNormSq μ (hHat - hStar) ≤
            (8 / (δ * κ ^ 2)) * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ))} :=
  (one_sub_two_exp_le_one_sub_exp δ n).trans
    (smallBall_interpolator_bound_sharp hcoerc hn hκ hδ hsb hne hint)

end SmallBall

/-! ### Deterministic Cone-Complement Bounds (Proposition 5.2) -/
section ConeComplement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

/-- Proposition 5.2, first part (`L1Interpolation.tex`, `Proposition \ref{Sparsity theorem}`):
when `hHat - hStar` lies outside `smallBallCone N μ r`, the prediction error is bounded by
`r * (2 * N hStar + N νHat)`. -/
theorem minNormInterpolator_predNorm_le_of_not_mem_cone {n : ℕ} {N : Seminorm ℝ H}
    {μ : Measure H} {r : ℝ} {X : Fin n → H} {hStar : H} {ξ : Fin n → ℝ} {hHat νHat : H}
    (hnotcone : hHat - hStar ∉ smallBallCone N μ r)
    (hhHat : IsMinNormInterpolator N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat)
    (hνHat : IsNoiseInterpolator N X ξ νHat) :
    predNorm μ (hHat - hStar) ≤ r * (2 * N hStar + N νHat) := by
  rw [isMinNormInterpolator_iff] at hhHat
  rw [isNoiseInterpolator_iff, isMinNormInterpolator_iff] at hνHat
  have hlt : predNorm μ (hHat - hStar) < r * N (hHat - hStar) := by
    simpa [mem_smallBallCone_iff] using hnotcone
  have hr_pos : 0 < r := by
    by_contra hle; push Not at hle
    have hnonpos : r * N (hHat - hStar) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (apply_nonneg N _)
    linarith [predNorm_nonneg μ (hHat - hStar)]
  have hfeas : ∀ i : Fin n, ⟪X i, hStar + νHat⟫_ℝ = ⟪X i, hStar⟫_ℝ + ξ i := fun i ↦ by
    rw [inner_add_right, hνHat.1 i]
  have hN_le : N hHat ≤ N hStar + N νHat :=
    (hhHat.2 (hStar + νHat) hfeas).trans (map_add_le_add N hStar νHat)
  have hN_sub : N (hHat - hStar) ≤ 2 * N hStar + N νHat := by
    have htri : N (hHat - hStar) ≤ N hHat + N hStar := map_sub_le_add N hHat hStar
    linarith
  exact hlt.le.trans (mul_le_mul_of_nonneg_left hN_sub hr_pos.le)

/-- Proposition 5.2, second part (`L1Interpolation.tex`, `Proposition \ref{Sparsity theorem}`):
under a lower bound `ζ ≤ subdiffLower N μ r hStar`, the cone-complement prediction error sharpens
to `r * N νHat / ζ`. -/
theorem minNormInterpolator_predNorm_le_of_not_mem_cone_subdiff {n : ℕ} {N : Seminorm ℝ H}
    {μ : Measure H} {r ζ : ℝ} {X : Fin n → H} {hStar : H} {ξ : Fin n → ℝ} {hHat νHat : H}
    (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x)
    (hnotcone : hHat - hStar ∉ smallBallCone N μ r)
    (hhHat : IsMinNormInterpolator N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat)
    (hνHat : IsNoiseInterpolator N X ξ νHat)
    (hζ_pos : 0 < ζ) (hζ : ζ ≤ subdiffLower N μ r hStar)
    (hsub_ne : (normSubdiff N hStar).Nonempty) :
    predNorm μ (hHat - hStar) ≤ r * N νHat / ζ := by
  rw [isMinNormInterpolator_iff] at hhHat
  rw [isNoiseInterpolator_iff, isMinNormInterpolator_iff] at hνHat
  have hlt : predNorm μ (hHat - hStar) < r * N (hHat - hStar) := by
    simpa [mem_smallBallCone_iff] using hnotcone
  have hr_pos : 0 < r := by
    by_contra hle; push Not at hle
    have hnonpos : r * N (hHat - hStar) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (apply_nonneg N _)
    linarith [predNorm_nonneg μ (hHat - hStar)]
  have hfeas : ∀ i : Fin n, ⟪X i, hStar + νHat⟫_ℝ = ⟪X i, hStar⟫_ℝ + ξ i := fun i ↦ by
    rw [inner_add_right, hνHat.1 i]
  have hN_le : N hHat ≤ N hStar + N νHat :=
    (hhHat.2 (hStar + νHat) hfeas).trans (map_add_le_add N hStar νHat)
  have hsub := sub_le_norm_sub_of_le_subdiffLower hnotcone hζ hsub_ne
    (fun g _ ↦ dualNorm_bddAbove_of_coercive hcoerc g)
  have hN_diff : N (hHat - hStar) ≤ N νHat / ζ := by
    rw [le_div_iff₀ hζ_pos, mul_comm]; linarith
  calc predNorm μ (hHat - hStar)
      ≤ r * N (hHat - hStar) := hlt.le
    _ ≤ r * (N νHat / ζ) := mul_le_mul_of_nonneg_left hN_diff hr_pos.le
    _ = r * N νHat / ζ := by ring

end ConeComplement

/-! ### General Error Bound for Minimum Norm Interpolators (Theorem 2.1) -/
section MinNormTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

/-- Deterministic deduction of both bounds in Theorem 2.1 on a sample `X` satisfying the
small-ball quadratic lower bound on `smallBallCone N μ r`. -/
theorem minNormInterpolator_error_bound_of_smallBall_event {n : ℕ} (hn : 0 < n)
    {N : Seminorm ℝ H} {μ : Measure H} {r κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x)
    {X : Fin n → H}
    (hX : ∀ h ∈ smallBallCone N μ r,
      predNormSq μ h ≤ (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2))
    (hStar : H) (ξ : Fin n → ℝ) (hHat νHat : H)
    (hhHat : IsMinNormInterpolator N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat)
    (hνHat : IsNoiseInterpolator N X ξ νHat) :
    predNorm μ (hHat - hStar) ≤
      max (Real.sqrt 8 / (κ * Real.sqrt δ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
        (r * (2 * N hStar + N νHat)) ∧
    ∀ {ζ : ℝ}, 0 < ζ → (normSubdiff N hStar).Nonempty →
      ζ ≤ subdiffLower N μ r hStar →
      predNorm μ (hHat - hStar) ≤
        max (Real.sqrt 8 / (κ * Real.sqrt δ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
          (r * N νHat / ζ) := by
  have hcone_bound : hHat - hStar ∈ smallBallCone N μ r →
      predNorm μ (hHat - hStar) ≤
        Real.sqrt 8 / (κ * Real.sqrt δ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) := by
    intro hcone
    have hinner : ∀ i : Fin n, ⟪X i, hHat - hStar⟫_ℝ = ξ i := fun i ↦ by
      rw [inner_sub_right, ((isMinNormInterpolator_iff ..).mp hhHat).1 i]; ring
    have hsq := hX (hHat - hStar) hcone
    simp_rw [hinner] at hsq
    rw [← lp2_norm_sq_eq_sum_sq ξ, inv_mul_eq_div] at hsq
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hrhs_nn : 0 ≤ Real.sqrt 8 / (κ * Real.sqrt δ) *
        (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) := by positivity
    rw [predNorm_def, Real.sqrt_le_iff]
    refine ⟨hrhs_nn, ?_⟩
    have hrhs_sq : (Real.sqrt 8 / (κ * Real.sqrt δ) *
        (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 =
        (8 / (δ * κ ^ 2)) * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by
      rw [mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
        Real.sq_sqrt hδ.le, Real.sq_sqrt hn_pos.le]
      ring
    linarith
  refine ⟨?_, ?_⟩
  · by_cases hcone : hHat - hStar ∈ smallBallCone N μ r
    · exact (hcone_bound hcone).trans (le_max_left _ _)
    · exact (minNormInterpolator_predNorm_le_of_not_mem_cone hcone hhHat hνHat).trans
        (le_max_right _ _)
  · intro ζ hζ_pos hsub_ne hζ
    by_cases hcone : hHat - hStar ∈ smallBallCone N μ r
    · exact (hcone_bound hcone).trans (le_max_left _ _)
    · exact (minNormInterpolator_predNorm_le_of_not_mem_cone_subdiff
        hcoerc hcone hhHat hνHat hζ_pos hζ hsub_ne).trans (le_max_right _ _)

/-- Theorem 2.1 (sharp probability `1 - exp(-δ² n / 8)`): simultaneous prediction-error bounds for
all minimum norm interpolators on a single high-probability event. -/
theorem minNormInterpolator_error_bound_sharp [SecondCountableTopology H] [BorelSpace H]
    {μ : Measure H} [IsProbabilityMeasure μ]
    {N : Seminorm ℝ H} (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x)
    {n : ℕ} (hn : 0 < n) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hsb : HasSmallBall μ κ δ)
    (hne : ({r : ℝ | 0 < r ∧ localRadComplexity N μ n r ≤ (κ * δ / 32) * (n : ℝ) * r}).Nonempty)
    (hint : ∀ s > 0, Integrable (fun x : Fin n → H ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    1 - Real.exp (-δ ^ 2 * (n : ℝ) / 8) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        {X : Fin n → H |
          ∀ (hStar : H) (ξ : Fin n → ℝ) (hHat νHat : H),
            IsMinNormInterpolator N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat →
            IsNoiseInterpolator N X ξ νHat →
            predNorm μ (hHat - hStar) ≤
              max (Real.sqrt 8 / (κ * Real.sqrt δ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
                (localRadFixedPoint N μ n (κ * δ / 32) * (2 * N hStar + N νHat)) ∧
            ∀ {ζ : ℝ}, 0 < ζ → (normSubdiff N hStar).Nonempty →
              ζ ≤ subdiffLower N μ (localRadFixedPoint N μ n (κ * δ / 32)) hStar →
              predNorm μ (hHat - hStar) ≤
                max (Real.sqrt 8 / (κ * Real.sqrt δ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
                  (localRadFixedPoint N μ n (κ * δ / 32) * N νHat / ζ)} :=
  (smallBall_quadratic_process_lower_bound_sharp hcoerc hn hκ hδ hsb hne hint).trans
    (measureReal_mono fun _ hX hStar ξ hHat νHat hhHat hνHat ↦
      minNormInterpolator_error_bound_of_smallBall_event hn hκ hδ hcoerc hX hStar ξ hHat νHat
        hhHat hνHat)

/-- Theorem 2.1 (`L1Interpolation.tex`, `Theorem \ref{Main general theorem}`): general
prediction-error bounds for minimum norm interpolators with probability at least
`1 - 2 * exp(-δ² n / 16)`. -/
theorem minNormInterpolator_error_bound [SecondCountableTopology H] [BorelSpace H]
    {μ : Measure H} [IsProbabilityMeasure μ]
    {N : Seminorm ℝ H} (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x)
    {n : ℕ} (hn : 0 < n) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hsb : HasSmallBall μ κ δ)
    (hne : ({r : ℝ | 0 < r ∧ localRadComplexity N μ n r ≤ (κ * δ / 32) * (n : ℝ) * r}).Nonempty)
    (hint : ∀ s > 0, Integrable (fun x : Fin n → H ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    1 - 2 * Real.exp (-δ ^ 2 * (n : ℝ) / 16) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        {X : Fin n → H |
          ∀ (hStar : H) (ξ : Fin n → ℝ) (hHat νHat : H),
            IsMinNormInterpolator N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat →
            IsNoiseInterpolator N X ξ νHat →
            predNorm μ (hHat - hStar) ≤
              max (Real.sqrt 8 / (κ * Real.sqrt δ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
                (localRadFixedPoint N μ n (κ * δ / 32) * (2 * N hStar + N νHat)) ∧
            ∀ {ζ : ℝ}, 0 < ζ → (normSubdiff N hStar).Nonempty →
              ζ ≤ subdiffLower N μ (localRadFixedPoint N μ n (κ * δ / 32)) hStar →
              predNorm μ (hHat - hStar) ≤
                max (Real.sqrt 8 / (κ * Real.sqrt δ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
                  (localRadFixedPoint N μ n (κ * δ / 32) * N νHat / ζ)} :=
  (one_sub_two_exp_le_one_sub_exp δ n).trans
    (minNormInterpolator_error_bound_sharp hcoerc hn hκ hδ hsb hne hint)

end MinNormTheorem

/-! ### RERM Lemmas and General Error Bound (Lemmas 5.1–5.2 and Theorem 2.2) -/
section RERMTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lemma 5.1 (`L1Interpolation.tex`, `Lemma \ref{lemma control norm erm}`): for any `lam > 0`,
the RERM satisfies `N hLam ≤ N hStar + N νHat`. -/
theorem rerm_norm_le {n : ℕ} {N : Seminorm ℝ H} {X : Fin n → H} {hStar : H}
    {ξ : Fin n → ℝ} {lam : ℝ} {hLam νHat : H} (hlam : 0 < lam)
    (hRERM : IsRERM N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) lam hLam)
    (hνHat : IsNoiseInterpolator N X ξ νHat) :
    N hLam ≤ N hStar + N νHat := by
  rw [isNoiseInterpolator_iff, isMinNormInterpolator_iff] at hνHat
  have hopt := (isRERM_iff ..).mp hRERM (hStar + νHat)
  rw [rermObjective_def, rermObjective_def] at hopt
  have hzero : ∑ i : Fin n, (⟪X i, hStar⟫_ℝ + ξ i - ⟪X i, hStar + νHat⟫_ℝ) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_add_right, hνHat.1 i]
    ring
  rw [hzero, mul_zero, zero_add] at hopt
  have hsq_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (⟪X i, hStar⟫_ℝ + ξ i - ⟪X i, hLam⟫_ℝ) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2lam : 2 * lam * N hLam ≤ 2 * lam * N (hStar + νHat) := by linarith
  have hN_le : N hLam ≤ N (hStar + νHat) :=
    le_of_mul_le_mul_left h2lam (by positivity)
  exact hN_le.trans (map_add_le_add N hStar νHat)

/-- Lemma 5.2 (`L1Interpolation.tex`, `Lemma \ref{lemma sum square}`): basic empirical squared
error inequality for the RERM. -/
theorem rerm_empirical_sq_le {n : ℕ} {N : Seminorm ℝ H} {X : Fin n → H} {hStar : H}
    {ξ : Fin n → ℝ} {lam : ℝ} {hLam : H}
    (hRERM : IsRERM N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) lam hLam) :
    ∑ i : Fin n, ⟪X i, hLam - hStar⟫_ℝ ^ 2 ≤
      4 * ‖WithLp.toLp 2 ξ‖ ^ 2 + 4 * lam * (n : ℝ) * (N hStar - N hLam) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lp2_norm_sq_eq_sum_sq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hopt := (isRERM_iff ..).mp hRERM hStar
  rw [rermObjective_def, rermObjective_def] at hopt
  have hmul := mul_le_mul_of_nonneg_left hopt hn_pos.le
  rw [mul_add, mul_add, mul_inv_cancel_left₀ hn_pos.ne', mul_inv_cancel_left₀ hn_pos.ne'] at hmul
  have hlhs_rew : ∑ i : Fin n, (⟪X i, hStar⟫_ℝ + ξ i - ⟪X i, hLam⟫_ℝ) ^ 2 =
      ∑ i : Fin n, ξ i ^ 2 - 2 * ∑ i : Fin n, ξ i * ⟪X i, hLam - hStar⟫_ℝ +
        ∑ i : Fin n, ⟪X i, hLam - hStar⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sub_right]
    ring
  have hrhs_rew : ∑ i : Fin n, (⟪X i, hStar⟫_ℝ + ξ i - ⟪X i, hStar⟫_ℝ) ^ 2 =
      ∑ i : Fin n, ξ i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hlhs_rew, hrhs_rew] at hmul
  have hcross : 2 * ∑ i : Fin n, ξ i * ⟪X i, hLam - hStar⟫_ℝ ≤
      2 * ∑ i : Fin n, ξ i ^ 2 + (1 / 2) * ∑ i : Fin n, ⟪X i, hLam - hStar⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [sq_nonneg (2 * ξ i - ⟪X i, hLam - hStar⟫_ℝ)]
  rw [lp2_norm_sq_eq_sum_sq]
  linarith

/-- Deterministic deduction of both bounds in Theorem 2.2 on a sample `X` satisfying the
small-ball quadratic lower bound on `smallBallCone N μ r`. -/
theorem rerm_error_bound_of_smallBall_event [MeasurableSpace H] {n : ℕ} (hn : 0 < n)
    {N : Seminorm ℝ H} {μ : Measure H} {r κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x)
    {X : Fin n → H}
    (hX : ∀ h ∈ smallBallCone N μ r,
      predNormSq μ h ≤ (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2))
    {lam : ℝ} (hlam : 0 < lam) (hStar : H) (ξ : Fin n → ℝ) (hLam νHat : H)
    (hRERM : IsRERM N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) lam hLam)
    (hνHat : IsNoiseInterpolator N X ξ νHat) :
    predNorm μ (hLam - hStar) ≤
      max (2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
            (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar)))
          (r * (2 * N hStar + N νHat)) ∧
    ∀ {ζ ζBar : ℝ}, 0 < r → 0 < ζ → 0 < ζBar → (normSubdiff N hStar).Nonempty →
      ζ ≤ subdiffLower N μ r hStar → subdiffUpper N μ r hStar ≤ ζBar →
      predNorm μ (hLam - hStar) ≤
        max (4 * Real.sqrt 8 / (Real.sqrt δ * κ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) +
              32 / (δ * κ ^ 2) * (lam * ζBar / r))
            (r * N νHat / ζ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnorm_le : N hLam ≤ N hStar + N νHat := rerm_norm_le hlam hRERM hνHat
  have hsq_le := rerm_empirical_sq_le hRERM
  refine ⟨?_, ?_⟩
  · by_cases hcone : hLam - hStar ∈ smallBallCone N μ r
    · refine le_trans ?_ (le_max_left _ _)
      have hsb := hX (hLam - hStar) hcone
      have hdiff_le : N hStar - N hLam ≤ N hStar := by linarith [apply_nonneg N hLam]
      have hemp : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, hLam - hStar⟫_ℝ ^ 2 ≤
          4 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) + lam * N hStar) := by
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, hLam - hStar⟫_ℝ ^ 2
            ≤ (n : ℝ)⁻¹ * (4 * ‖WithLp.toLp 2 ξ‖ ^ 2 +
                4 * lam * (n : ℝ) * (N hStar - N hLam)) :=
              mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr hn_pos.le)
          _ ≤ (n : ℝ)⁻¹ * (4 * ‖WithLp.toLp 2 ξ‖ ^ 2 + 4 * lam * (n : ℝ) * N hStar) := by
              gcongr
          _ = 4 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) + lam * N hStar) := by
              field_simp [hn_pos.ne']
      have hsq_rhs : ‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) + lam * N hStar ≤
          (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar)) ^ 2 := by
        have h1 : (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) ^ 2 =
            ‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) := by
          rw [div_pow, Real.sq_sqrt hn_pos.le]
        have h2 : Real.sqrt (lam * N hStar) ^ 2 = lam * N hStar :=
          Real.sq_sqrt (mul_nonneg hlam.le (apply_nonneg N hStar))
        have h3 : 0 ≤ 2 * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) *
            Real.sqrt (lam * N hStar) := by positivity
        nlinarith [add_sq (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) (Real.sqrt (lam * N hStar))]
      have hC_sq : (2 * Real.sqrt 8 / (Real.sqrt δ * κ)) ^ 2 = 32 / (δ * κ ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
          Real.sq_sqrt hδ.le]
        ring
      have hpred_sq : predNormSq μ (hLam - hStar) ≤
          (2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
            (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar))) ^ 2 := by
        rw [mul_pow, hC_sq]
        have hstep : predNormSq μ (hLam - hStar) ≤
            (32 / (δ * κ ^ 2)) * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) + lam * N hStar) := by
          calc predNormSq μ (hLam - hStar)
              ≤ (8 / (δ * κ ^ 2)) * (4 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) + lam * N hStar)) :=
                hsb.trans (mul_le_mul_of_nonneg_left hemp (by positivity))
            _ = (32 / (δ * κ ^ 2)) * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) + lam * N hStar) := by ring
        exact hstep.trans (mul_le_mul_of_nonneg_left hsq_rhs (by positivity))
      rw [predNorm_def, Real.sqrt_le_iff]
      exact ⟨by positivity, hpred_sq⟩
    · refine le_trans ?_ (le_max_right _ _)
      have hlt : predNorm μ (hLam - hStar) < r * N (hLam - hStar) := by
        simpa [mem_smallBallCone_iff] using hcone
      have hr_pos : 0 < r := by
        by_contra hle; push Not at hle
        linarith [mul_nonpos_of_nonpos_of_nonneg hle (apply_nonneg N (hLam - hStar)),
          predNorm_nonneg μ (hLam - hStar)]
      have hN_sub : N (hLam - hStar) ≤ 2 * N hStar + N νHat := by
        have htri : N (hLam - hStar) ≤ N hLam + N hStar := map_sub_le_add N hLam hStar
        linarith
      exact hlt.le.trans (mul_le_mul_of_nonneg_left hN_sub hr_pos.le)
  · intro ζ ζBar hr_pos hζ_pos hζBar_pos hsub_ne hζ hζBar
    by_cases hcone : hLam - hStar ∈ smallBallCone N μ r
    · refine le_trans ?_ (le_max_left _ _)
      have hsb := hX (hLam - hStar) hcone
      have hup := norm_sub_le_of_subdiffUpper_le hr_pos hcone hζBar hsub_ne
        (fun g _ ↦ dualNorm_bddAbove_of_coercive hcoerc g)
      set P : ℝ := predNorm μ (hLam - hStar)
      set A : ℝ := 2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
        (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))
      set B : ℝ := 32 / (δ * κ ^ 2) * (lam * ζBar / r)
      have hP_nn : 0 ≤ P := predNorm_nonneg μ _
      have hA_nn : 0 ≤ A := by positivity
      have hB_nn : 0 ≤ B := by positivity
      have hA_sq : A ^ 2 = (32 / (δ * κ ^ 2)) * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by
        dsimp only [A]
        rw [mul_pow, div_pow, mul_pow, mul_pow, div_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sq_sqrt hδ.le, Real.sq_sqrt hn_pos.le]
        ring
      have hquad : P ^ 2 ≤ A ^ 2 + B * P := by
        have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, hLam - hStar⟫_ℝ ^ 2 ≤
            4 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) + 4 * lam * (ζBar * (P / r)) := by
          calc (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, hLam - hStar⟫_ℝ ^ 2
              ≤ (n : ℝ)⁻¹ * (4 * ‖WithLp.toLp 2 ξ‖ ^ 2 +
                  4 * lam * (n : ℝ) * (N hStar - N hLam)) :=
                mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr hn_pos.le)
            _ ≤ (n : ℝ)⁻¹ * (4 * ‖WithLp.toLp 2 ξ‖ ^ 2 +
                  4 * lam * (n : ℝ) * (ζBar * (P / r))) := by
                gcongr
            _ = 4 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) + 4 * lam * (ζBar * (P / r)) := by
                field_simp [hn_pos.ne']
        have h2 := hsb.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        rw [← predNorm_sq] at h2
        change P ^ 2 ≤ _ at h2
        rw [hA_sq]
        have heq : (8 / (δ * κ ^ 2)) *
            (4 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) + 4 * lam * (ζBar * (P / r))) =
            (32 / (δ * κ ^ 2)) * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) + B * P := by
          dsimp only [B]; ring
        linarith
      have hP_le : P ≤ 2 * A + B := by
        by_contra hlt; push Not at hlt
        nlinarith
      have hgoal_eq : 2 * A + B =
          4 * Real.sqrt 8 / (Real.sqrt δ * κ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) +
            32 / (δ * κ ^ 2) * (lam * ζBar / r) := by
        dsimp only [A, B]; ring
      linarith
    · refine le_trans ?_ (le_max_right _ _)
      have hlt : predNorm μ (hLam - hStar) < r * N (hLam - hStar) := by
        simpa [mem_smallBallCone_iff] using hcone
      have hsub := sub_le_norm_sub_of_le_subdiffLower hcone hζ hsub_ne
        (fun g _ ↦ dualNorm_bddAbove_of_coercive hcoerc g)
      have hN_diff : N (hLam - hStar) ≤ N νHat / ζ := by
        rw [le_div_iff₀ hζ_pos, mul_comm]; linarith
      calc predNorm μ (hLam - hStar)
          ≤ r * N (hLam - hStar) := hlt.le
        _ ≤ r * (N νHat / ζ) := mul_le_mul_of_nonneg_left hN_diff hr_pos.le
        _ = r * N νHat / ζ := by ring

/-- Theorem 2.2 (sharp probability `1 - exp(-δ² n / 8)`): simultaneous prediction-error bounds for
all RERMs (`lam > 0`) on a single high-probability event. -/
theorem rerm_error_bound_sharp [MeasurableSpace H] [SecondCountableTopology H] [BorelSpace H]
    {μ : Measure H} [IsProbabilityMeasure μ]
    {N : Seminorm ℝ H} (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x)
    {n : ℕ} (hn : 0 < n) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hsb : HasSmallBall μ κ δ)
    (hne : ({r : ℝ | 0 < r ∧ localRadComplexity N μ n r ≤ (κ * δ / 32) * (n : ℝ) * r}).Nonempty)
    (hint : ∀ s > 0, Integrable (fun x : Fin n → H ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    1 - Real.exp (-δ ^ 2 * (n : ℝ) / 8) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        {X : Fin n → H |
          ∀ (lam : ℝ) (hStar : H) (ξ : Fin n → ℝ) (hLam νHat : H),
            0 < lam →
            IsRERM N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) lam hLam →
            IsNoiseInterpolator N X ξ νHat →
            predNorm μ (hLam - hStar) ≤
              max (2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
                    (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar)))
                  (localRadFixedPoint N μ n (κ * δ / 32) * (2 * N hStar + N νHat)) ∧
            ∀ {ζ ζBar : ℝ}, 0 < localRadFixedPoint N μ n (κ * δ / 32) →
              0 < ζ → 0 < ζBar → (normSubdiff N hStar).Nonempty →
              ζ ≤ subdiffLower N μ (localRadFixedPoint N μ n (κ * δ / 32)) hStar →
              subdiffUpper N μ (localRadFixedPoint N μ n (κ * δ / 32)) hStar ≤ ζBar →
              predNorm μ (hLam - hStar) ≤
                max (4 * Real.sqrt 8 / (Real.sqrt δ * κ) *
                      (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) +
                      32 / (δ * κ ^ 2) *
                        (lam * ζBar / localRadFixedPoint N μ n (κ * δ / 32)))
                    (localRadFixedPoint N μ n (κ * δ / 32) * N νHat / ζ)} :=
  (smallBall_quadratic_process_lower_bound_sharp hcoerc hn hκ hδ hsb hne hint).trans
    (measureReal_mono fun _ hX _ hStar ξ hLam νHat hlam hRERM hνHat ↦
      rerm_error_bound_of_smallBall_event hn hκ hδ hcoerc hX hlam hStar ξ hLam νHat hRERM hνHat)

/-- Theorem 2.2 (`L1Interpolation.tex`, `Theorem \ref{thm RERM}` with repaired probability
`1 - 2 * exp(-δ² n / 16)`): simultaneous prediction-error bounds for all RERMs (`lam > 0`). -/
theorem rerm_error_bound [MeasurableSpace H] [SecondCountableTopology H] [BorelSpace H]
    {μ : Measure H} [IsProbabilityMeasure μ]
    {N : Seminorm ℝ H} (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x)
    {n : ℕ} (hn : 0 < n) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hsb : HasSmallBall μ κ δ)
    (hne : ({r : ℝ | 0 < r ∧ localRadComplexity N μ n r ≤ (κ * δ / 32) * (n : ℝ) * r}).Nonempty)
    (hint : ∀ s > 0, Integrable (fun x : Fin n → H ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    1 - 2 * Real.exp (-δ ^ 2 * (n : ℝ) / 16) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        {X : Fin n → H |
          ∀ (lam : ℝ) (hStar : H) (ξ : Fin n → ℝ) (hLam νHat : H),
            0 < lam →
            IsRERM N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) lam hLam →
            IsNoiseInterpolator N X ξ νHat →
            predNorm μ (hLam - hStar) ≤
              max (2 * Real.sqrt 8 / (Real.sqrt δ * κ) *
                    (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ) + Real.sqrt (lam * N hStar)))
                  (localRadFixedPoint N μ n (κ * δ / 32) * (2 * N hStar + N νHat)) ∧
            ∀ {ζ ζBar : ℝ}, 0 < localRadFixedPoint N μ n (κ * δ / 32) →
              0 < ζ → 0 < ζBar → (normSubdiff N hStar).Nonempty →
              ζ ≤ subdiffLower N μ (localRadFixedPoint N μ n (κ * δ / 32)) hStar →
              subdiffUpper N μ (localRadFixedPoint N μ n (κ * δ / 32)) hStar ≤ ζBar →
              predNorm μ (hLam - hStar) ≤
                max (4 * Real.sqrt 8 / (Real.sqrt δ * κ) *
                      (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) +
                      32 / (δ * κ ^ 2) *
                        (lam * ζBar / localRadFixedPoint N μ n (κ * δ / 32)))
                    (localRadFixedPoint N μ n (κ * δ / 32) * N νHat / ζ)} :=
  (one_sub_two_exp_le_one_sub_exp δ n).trans
    (rerm_error_bound_sharp hcoerc hn hκ hδ hsb hne hint)

/-- Counterexample to the literal probability lower bound `2 * exp(-δ² n / 16)` printed in
Theorem 2.2 (`L1Interpolation.tex`, line 410): on the standard real Gaussian covariate model
`gaussianReal 0 1` with `n = 1`, `κ = 1 / 2`, `δ = 1 / 2`, the small-ball assumption holds, yet
`2 * exp(-δ² n / 16) > 1`, so no event on `Fin n → ℝ` can have probability at least
`2 * exp(-δ² n / 16)`. -/
theorem exists_rerm_prob_typo_counterexample :
    ∃ (κ δ : ℝ) (n : ℕ), 0 < κ ∧ 0 < δ ∧ 0 < n ∧
      HasSmallBall (gaussianReal 0 1) κ δ ∧
      1 < 2 * Real.exp (-δ ^ 2 * (n : ℝ) / 16) ∧
      ∀ A : Set (Fin n → ℝ),
        ¬ (2 * Real.exp (-δ ^ 2 * (n : ℝ) / 16) ≤
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real A) := by
  refine ⟨1 / 2, 1 / 2, 1, by norm_num, by norm_num, Nat.one_pos, ?_, ?_, ?_⟩
  · have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
      have hv := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral aemeasurable_id] at hv
      simpa [integral_id_gaussianReal] using hv
    have hpred : ∀ h : ℝ, predNorm (gaussianReal 0 1) h = |h| := fun h ↦ by
      rw [predNorm_def, predNormSq_def]
      have hsq : ∫ x : ℝ, ⟪h, x⟫_ℝ ^ 2 ∂(gaussianReal 0 1) = h ^ 2 := by
        have heq : (fun x : ℝ ↦ ⟪h, x⟫_ℝ ^ 2) = fun x : ℝ ↦ h ^ 2 * x ^ 2 := by
          ext x; simp [mul_pow, mul_comm]
        rw [heq, integral_const_mul, hvar, mul_one]
      rw [hsq, Real.sqrt_sq_eq_abs]
    have hpdf_le : ∀ x : ℝ, gaussianPDF 0 1 x ≤ ENNReal.ofReal (1 / 2) := fun x ↦ by
      rw [gaussianPDF_def]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hpi : (4 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hsqrt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
        have hlt := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 4) hpi
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        linarith
      have hexp_le : Real.exp (-x ^ 2 / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ x ^ 2 / 2 := by positivity
        linarith
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
        _ ≤ 1 / 2 := hinv
    have hIoo_le : (gaussianReal 0 1).real (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) ≤ 1 / 2 := by
      have hμ : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
        gaussianReal_of_var_ne_zero 0 one_ne_zero
      rw [Measure.real, hμ, withDensity_apply _ measurableSet_Ioo]
      have hle : ∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2), gaussianPDF 0 1 x ∂volume ≤
          ENNReal.ofReal (1 / 2) := by
        calc ∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2), gaussianPDF 0 1 x ∂volume
            ≤ ∫⁻ _ in Set.Ioo (-1 / 2 : ℝ) (1 / 2), ENNReal.ofReal (1 / 2) ∂volume :=
              setLIntegral_mono' measurableSet_Ioo fun x _ ↦ hpdf_le x
          _ = ENNReal.ofReal (1 / 2) * volume (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
              rw [setLIntegral_const]
          _ = ENNReal.ofReal (1 / 2) := by
              rw [Real.volume_Ioo]
              norm_num
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (by norm_num)
    rw [hasSmallBall_iff]
    intro h
    rw [hpred h]
    by_cases hh : h = 0
    · subst hh
      have huniv : {x : ℝ | (1 / 2 : ℝ) * |(0 : ℝ)| ≤ |⟪x, (0 : ℝ)⟫_ℝ|} = Set.univ := by
        ext x; simp
      rw [huniv, prob_measureReal_univ]; norm_num
    · have hset : {x : ℝ | (1 / 2 : ℝ) * |h| ≤ |⟪x, h⟫_ℝ|} =
          (Set.Ioo (-1 / 2 : ℝ) (1 / 2))ᶜ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Ioo, RCLike.inner_apply,
          conj_trivial, abs_mul]
        have hpos : 0 < |h| := abs_pos.mpr hh
        rw [mul_comm |h| |x|, mul_le_mul_iff_left₀ hpos]
        constructor
        · intro hge ⟨h1, h2⟩
          have habs : |x| < 1 / 2 := abs_lt.mpr ⟨by linarith, h2⟩
          linarith
        · intro hnot
          by_contra hlt; push Not at hlt
          have := abs_lt.mp hlt
          exact hnot ⟨by linarith, this.2⟩
      rw [hset, measureReal_compl measurableSet_Ioo, prob_measureReal_univ]
      linarith
  · have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) / 16)
    linarith
  · intro A hle
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) / 16)
    have hprob : (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).real A ≤ 1 := by
      have hmono := measureReal_mono (μ := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)
        (Set.subset_univ A)
      rwa [prob_measureReal_univ] at hmono
    linarith

end RERMTheory

end Papers.arxiv_2012_00807
