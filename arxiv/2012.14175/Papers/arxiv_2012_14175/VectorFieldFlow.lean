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

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Local Lipschitz Vector Field Flows and Adapted Deformations

This module formalizes Section 3 of *Hadamard Product and Resurgence Theory*
(`arXiv:2012.14175v1`, lines 1504–1624): global existence, uniqueness, exponential Grönwall growth
bounds, the flow cocycle, joint local Lipschitzness, and the homeomorphism family for a locally
Lipschitz non-autonomous vector field `X : I × ℂ → ℂ` with linear growth bound
`‖X (t, ζ)‖ ≤ K * ‖ζ‖` (Lemma 3.1, Eq. `(3.1)`), together with the adapted deformation properties
in Corollary 3.2 (`flow_of_localLip_c_adapted`).

## Main declarations

* `Papers.«arxiv-2012.14175».radialCutoffField`: radial cutoff extension of `X : I × ℂ → ℂ` to
  `ℝ × ℂ` supported on `closedBall 0 (2 * R)`.
* `Papers.«arxiv-2012.14175».localLipFlow`: canonical flow map on `I × I × ℂ` defined via
  uniqueness of solutions to `ζ' = X (t, ζ)`.
* `Papers.«arxiv-2012.14175».localLipFlow_init`,
  `Papers.«arxiv-2012.14175».localLipFlow_continuous`,
  `Papers.«arxiv-2012.14175».localLipFlow_hasDerivWithinAt`,
  `Papers.«arxiv-2012.14175».localLipFlow_hasDerivAt`,
  `Papers.«arxiv-2012.14175».eq_localLipFlow_of_hasDerivAt`,
  `Papers.«arxiv-2012.14175».eq_localLipFlow_of_hasDerivWithinAt`,
  `Papers.«arxiv-2012.14175».norm_localLipFlow_le`,
  `Papers.«arxiv-2012.14175».localLipFlow_comp`,
  `Papers.«arxiv-2012.14175».locallyLipschitz_localLipFlow`:
  Lemma 3.1 establishing global existence on `I`, uniqueness, Grönwall growth bound (Eq. `(3.1)`),
  cocycle law, and joint local Lipschitz regularity.
* `Papers.«arxiv-2012.14175».localLipFlowHomeomorph`,
  `Papers.«arxiv-2012.14175».locallyLipschitz_localLipFlowHomeomorph`: family of locally
  Lipschitz homeomorphisms of `ℂ` induced by `localLipFlow`.
* `Papers.«arxiv-2012.14175».flow_of_localLip_c_adapted`: Corollary 3.2, deriving all
  adapted-deformation properties for `Ψ t := localLipFlowHomeomorph X 0 t` when
  `X (t, z) = c (t, z) * deriv γ t`.

## Source correspondence

* Section 3 (`arXiv:2012.14175v1`, lines 1504–1624): Lemma 3.1 and Corollary 3.2.
-/

public section

open Filter Function Metric Real Set Topology unitInterval
open scoped NNReal

namespace Papers.arxiv_2012_14175

section LipschitzAux

private lemma locallyLipschitz_lipschitzOnWith_of_isCompact {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] {f : α → β} (hf : LocallyLipschitz f)
    {s : Set α} (hs : IsCompact s) :
    ∃ L : ℝ≥0, LipschitzOnWith L f s := by
  by_cases hsne : s.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hsne
    have hcov : ∀ x : α, ∃ K : ℝ≥0, ∃ r : ℝ, 0 < r ∧ LipschitzOnWith K f (ball x r) := by
      intro x
      obtain ⟨K, t, ht, hKt⟩ := hf x
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp ht
      exact ⟨K, r, hr_pos, hKt.mono hr_sub⟩
    choose K r hr_pos hLip using hcov
    obtain ⟨F, hFcov⟩ := hs.elim_finite_subcover
      (fun x : s ↦ ball (x : α) (r x / 2))
      (fun _ ↦ isOpen_ball)
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr_pos x))⟩)
    have hFne : F.Nonempty := by
      have hx₀' := hFcov hx₀
      simp only [mem_iUnion, exists_prop] at hx₀'
      rcases hx₀' with ⟨x, hxF, _⟩
      exact ⟨x, hxF⟩
    set δ : ℝ := F.inf' hFne (fun x ↦ r x / 2)
    have hδ : 0 < δ := (Finset.lt_inf'_iff hFne).mpr fun x _ ↦ half_pos (hr_pos x)
    set K_loc : ℝ≥0 := F.sup' hFne (fun x ↦ K x)
    have hs_bd : Bornology.IsBounded (f '' s) := (hs.image hf.continuous).isBounded
    obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hs_bd
    have hD0 : 0 ≤ D := by simpa using hD ⟨x₀, hx₀, rfl⟩ ⟨x₀, hx₀, rfl⟩
    let L : ℝ≥0 := max K_loc (Real.toNNReal (D / δ))
    refine ⟨L, LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    by_cases hlt : dist y₁ y₂ < δ
    · have hy₁' := hFcov hy₁
      simp only [mem_iUnion, exists_prop] at hy₁'
      rcases hy₁' with ⟨x, hxF, hx_ball⟩
      have hδx : δ ≤ r x / 2 := Finset.inf'_le (fun z : s ↦ r z / 2) hxF
      have hy₁_in : y₁ ∈ ball (x : α) (r x) := by
        rw [mem_ball] at hx_ball ⊢
        linarith [hr_pos x]
      have hy₂_in : y₂ ∈ ball (x : α) (r x) := by
        rw [mem_ball] at hx_ball ⊢
        calc dist y₂ (x : α) ≤ dist y₂ y₁ + dist y₁ (x : α) := dist_triangle _ _ _
          _ = dist y₁ y₂ + dist y₁ (x : α) := by rw [dist_comm]
          _ < δ + r x / 2 := add_lt_add hlt hx_ball
          _ ≤ r x / 2 + r x / 2 := add_le_add hδx le_rfl
          _ = r x := add_halves _
      have hdist := (hLip x).dist_le_mul y₁ hy₁_in y₂ hy₂_in
      have hKL : (K x : ℝ) ≤ L := by
        exact_mod_cast (Finset.le_sup' (fun z : s ↦ K z) hxF).trans (le_max_left _ _)
      exact hdist.trans (mul_le_mul_of_nonneg_right hKL dist_nonneg)
    · push Not at hlt
      have hdist : dist (f y₁) (f y₂) ≤ D := hD ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      have hDL : D / δ ≤ L := by
        have hnn : D / δ ≤ (Real.toNNReal (D / δ) : ℝ) := Real.le_coe_toNNReal _
        exact hnn.trans (by exact_mod_cast le_max_right K_loc (Real.toNNReal (D / δ)))
      calc dist (f y₁) (f y₂) ≤ D := hdist
        _ = (D / δ) * δ := by field_simp
        _ ≤ (L : ℝ) * δ := mul_le_mul_of_nonneg_right hDL hδ.le
        _ ≤ (L : ℝ) * dist y₁ y₂ := mul_le_mul_of_nonneg_left hlt L.coe_nonneg
  · rw [Set.not_nonempty_iff_eq_empty.mp hsne]
    exact ⟨0, lipschitzOnWith_empty 0 f⟩

private lemma locallyLipschitz_mul {α : Type*} [PseudoMetricSpace α] {f g : α → ℂ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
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
    _ = ‖f x - f y‖ * ‖g x‖ + ‖f y‖ * ‖g x - g y‖ := by simp only [norm_mul]
    _ ≤ ((Kf : ℝ) * dist x y) * Mg + Mf * ((Kg : ℝ) * dist x y) := by
        gcongr
        · exact hxg.le
        · exact hyf.le
    _ = (K : ℝ) * dist x y := by
        simp only [K, NNReal.coe_add, NNReal.coe_mul, hMg, hMf]
        ring

end LipschitzAux

section RadialCutoff

/-- Radial cutoff extension of `X : I × ℂ → ℂ` to `ℝ × ℂ`, agreeing with `X` inside `‖z‖ ≤ R`
and vanishing for `‖z‖ ≥ 2 * R`. -/
@[expose] noncomputable def radialCutoffField (X : I × ℂ → ℂ) (R : ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  max 0 (min 1 (2 - ‖z‖ / R)) • X (projIcc 0 1 zero_le_one t, z)

/-- Defining equation for `radialCutoffField`. -/
theorem radialCutoffField_def (X : I × ℂ → ℂ) (R : ℝ) (t : ℝ) (z : ℂ) :
    radialCutoffField X R t z =
      max 0 (min 1 (2 - ‖z‖ / R)) • X (projIcc 0 1 zero_le_one t, z) :=
  rfl

private noncomputable def radialCutoff (R : ℝ) (z : ℂ) : ℝ :=
  max 0 (min 1 (2 - ‖z‖ / R))

private lemma radialCutoff_nonneg (R : ℝ) (z : ℂ) : 0 ≤ radialCutoff R z :=
  le_max_left _ _

private lemma radialCutoff_le_one (R : ℝ) (z : ℂ) : radialCutoff R z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma radialCutoff_eq_one {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    radialCutoff R z = 1 := by
  have hdiv : ‖z‖ / R ≤ 1 := (div_le_one hR).mpr hz
  have h2 : 1 ≤ 2 - ‖z‖ / R := by linarith
  simp only [radialCutoff, min_eq_left h2, max_eq_right zero_le_one]

private lemma radialCutoff_eq_zero {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : 2 * R ≤ ‖z‖) :
    radialCutoff R z = 0 := by
  have hdiv : 2 ≤ ‖z‖ / R := (le_div_iff₀ hR).mpr hz
  have h2 : min 1 (2 - ‖z‖ / R) ≤ 0 := (min_le_right _ _).trans (by linarith)
  simp only [radialCutoff, max_eq_left h2]

private lemma lipschitzWith_radialCutoff {R : ℝ} (hR : 0 < R) :
    LipschitzWith (Real.toNNReal (1 / R)) (radialCutoff R) := by
  have hlin : LipschitzWith (Real.toNNReal (1 / R)) (fun z : ℂ ↦ 2 - ‖z‖ / R) := by
    refine LipschitzWith.of_dist_le' fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have heq : (2 - ‖x‖ / R) - (2 - ‖y‖ / R) = (‖y‖ - ‖x‖) / R := by ring
    rw [heq, abs_div, abs_of_pos hR, div_eq_mul_inv, one_div]
    calc |‖y‖ - ‖x‖| * R⁻¹ ≤ ‖y - x‖ * R⁻¹ :=
          mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le y x) (inv_nonneg.mpr hR.le)
      _ = R⁻¹ * ‖x - y‖ := by rw [norm_sub_rev, mul_comm]
  exact ((hlin.const_min 1).const_max 0)

/-- The radial cutoff field agrees with `X` on the closed ball `‖z‖ ≤ R`. -/
theorem radialCutoffField_eq_of_norm_le {X : I × ℂ → ℂ} {R : ℝ} (hR : 0 < R) (t : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ R) :
    radialCutoffField X R t z = X (projIcc 0 1 zero_le_one t, z) := by
  rw [radialCutoffField_def]
  change radialCutoff R z • X (projIcc 0 1 zero_le_one t, z) = _
  rw [radialCutoff_eq_one hR hz, one_smul]

/-- The radial cutoff field vanishes outside the open ball of radius `2 * R`. -/
theorem radialCutoffField_eq_zero_of_le_norm {X : I × ℂ → ℂ} {R : ℝ} (hR : 0 < R) (t : ℝ) {z : ℂ}
    (hz : 2 * R ≤ ‖z‖) :
    radialCutoffField X R t z = 0 := by
  rw [radialCutoffField_def]
  change radialCutoff R z • X (projIcc 0 1 zero_le_one t, z) = 0
  rw [radialCutoff_eq_zero hR hz, zero_smul]

/-- Pointwise norm bound for the radial cutoff field. -/
theorem norm_radialCutoffField_le (X : I × ℂ → ℂ) (R t : ℝ) (z : ℂ) :
    ‖radialCutoffField X R t z‖ ≤ ‖X (projIcc 0 1 zero_le_one t, z)‖ := by
  rw [radialCutoffField_def]
  change ‖radialCutoff R z • X (projIcc 0 1 zero_le_one t, z)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg R z)]
  exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one R z)

/-- Joint continuity of `radialCutoffField X R` on `ℝ × ℂ` when `X` is continuous (in particular,
when `X` is locally Lipschitz). -/
theorem continuous_radialCutoffField {X : I × ℂ → ℂ} (hX : Continuous X) (R : ℝ) :
    Continuous (uncurry (radialCutoffField X R)) := by
  have hcut : Continuous (fun p : ℝ × ℂ ↦ max 0 (min 1 (2 - ‖p.2‖ / R))) := by fun_prop
  have hvec : Continuous (fun p : ℝ × ℂ ↦ X (projIcc 0 1 zero_le_one p.1, p.2)) :=
    hX.comp ((continuous_projIcc (h := zero_le_one)).comp continuous_fst |>.prodMk continuous_snd)
  exact hcut.smul hvec

/-- Global uniform norm bound for `radialCutoffField X R` when `X` is locally Lipschitz and
`0 < R`. -/
theorem exists_norm_le_radialCutoffField {X : I × ℂ → ℂ} (hX : LocallyLipschitz X) {R : ℝ}
    (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ∀ z : ℂ, ‖radialCutoffField X R t z‖ ≤ M := by
  let S : Set (I × ℂ) := (univ : Set I) ×ˢ closedBall (0 : ℂ) (2 * R)
  have hS : IsCompact S := isCompact_univ.prod (isCompact_closedBall 0 (2 * R))
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hX.continuous.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun t z ↦ ?_⟩
  by_cases hz : ‖z‖ ≤ 2 * R
  · have hmem : (projIcc 0 1 zero_le_one t, z) ∈ S :=
      ⟨mem_univ _, mem_closedBall_zero_iff.mpr hz⟩
    exact (norm_radialCutoffField_le X R t z).trans ((hM _ hmem).trans (le_max_left M 0))
  · push Not at hz
    rw [radialCutoffField_eq_zero_of_le_norm hR t hz.le, norm_zero]
    exact le_max_right M 0

/-- Global Lipschitz continuity in `z` uniformly in `t ∈ ℝ` (in particular for `t ∈ Icc 0 1`) for
`radialCutoffField X R` when `X` is locally Lipschitz and `0 < R`. -/
theorem exists_lipschitz_radialCutoffField {X : I × ℂ → ℂ} (hX : LocallyLipschitz X) {R : ℝ}
    (hR : 0 < R) :
    ∃ K_R : ℝ, 0 ≤ K_R ∧
      ∀ t : ℝ, ∀ x y : ℂ,
        ‖radialCutoffField X R t x - radialCutoffField X R t y‖ ≤ K_R * ‖x - y‖ := by
  let S : Set (I × ℂ) := (univ : Set I) ×ˢ closedBall (0 : ℂ) (2 * R)
  have hS : IsCompact S := isCompact_univ.prod (isCompact_closedBall 0 (2 * R))
  obtain ⟨L_X, hL_X⟩ := locallyLipschitz_lipschitzOnWith_of_isCompact hX hS
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hX.continuous.continuousOn
  set M_X : ℝ := max M₀ 0
  have hM_X_nn : 0 ≤ M_X := le_max_right _ _
  have hM_X : ∀ p ∈ S, ‖X p‖ ≤ M_X := fun p hp ↦ (hM₀ p hp).trans (le_max_left _ _)
  refine ⟨(L_X : ℝ) + M_X / R, by positivity, fun t x y ↦ ?_⟩
  set s : I := projIcc 0 1 zero_le_one t
  have hcut_lip : ∀ u v : ℂ, |radialCutoff R u - radialCutoff R v| ≤ (1 / R) * ‖u - v‖ := by
    intro u v
    have h := (lipschitzWith_radialCutoff hR).dist_le_mul u v
    rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal (1 / R) (by positivity)] at h
  have hhalf : ∀ u v : ℂ, ‖u‖ ≤ 2 * R → 2 * R < ‖v‖ →
      ‖radialCutoffField X R t u - radialCutoffField X R t v‖ ≤
        ((L_X : ℝ) + M_X / R) * ‖u - v‖ := by
    intro u v hu hv
    rw [radialCutoffField_eq_zero_of_le_norm hR t hv.le, sub_zero, radialCutoffField_def]
    change ‖radialCutoff R u • X (s, u)‖ ≤ _
    have huv : radialCutoff R u = radialCutoff R u - radialCutoff R v := by
      rw [radialCutoff_eq_zero hR hv.le, sub_zero]
    rw [norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg R u), huv]
    have hnormX : ‖X (s, u)‖ ≤ M_X := hM_X (s, u) ⟨mem_univ _, mem_closedBall_zero_iff.mpr hu⟩
    have hcut_abs : radialCutoff R u - radialCutoff R v ≤ |radialCutoff R u - radialCutoff R v| :=
      le_abs_self _
    calc (radialCutoff R u - radialCutoff R v) * ‖X (s, u)‖
        ≤ |radialCutoff R u - radialCutoff R v| * M_X :=
          mul_le_mul hcut_abs hnormX (norm_nonneg _) (abs_nonneg _)
      _ ≤ ((1 / R) * ‖u - v‖) * M_X := mul_le_mul_of_nonneg_right (hcut_lip u v) hM_X_nn
      _ = (M_X / R) * ‖u - v‖ := by ring
      _ ≤ ((L_X : ℝ) + M_X / R) * ‖u - v‖ := by
          gcongr; linarith [L_X.coe_nonneg]
  by_cases hx : ‖x‖ ≤ 2 * R <;> by_cases hy : ‖y‖ ≤ 2 * R
  · have hxs : (s, x) ∈ S := ⟨mem_univ _, mem_closedBall_zero_iff.mpr hx⟩
    have hys : (s, y) ∈ S := ⟨mem_univ _, mem_closedBall_zero_iff.mpr hy⟩
    have hXxy : ‖X (s, x) - X (s, y)‖ ≤ (L_X : ℝ) * ‖x - y‖ := by
      simpa [dist_eq_norm, dist_prod_same_left] using hL_X.dist_le_mul (s, x) hxs (s, y) hys
    have hsplit : radialCutoffField X R t x - radialCutoffField X R t y =
        radialCutoff R x • (X (s, x) - X (s, y)) +
          (radialCutoff R x - radialCutoff R y) • X (s, y) := by
      simp only [radialCutoffField_def]
      change radialCutoff R x • X (s, x) - radialCutoff R y • X (s, y) = _
      rw [smul_sub, sub_smul]
      abel
    rw [hsplit]
    calc ‖radialCutoff R x • (X (s, x) - X (s, y)) +
            (radialCutoff R x - radialCutoff R y) • X (s, y)‖
        ≤ ‖radialCutoff R x • (X (s, x) - X (s, y))‖ +
            ‖(radialCutoff R x - radialCutoff R y) • X (s, y)‖ := norm_add_le _ _
      _ = radialCutoff R x * ‖X (s, x) - X (s, y)‖ +
            |radialCutoff R x - radialCutoff R y| * ‖X (s, y)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg R x), Real.norm_eq_abs]
      _ ≤ 1 * ((L_X : ℝ) * ‖x - y‖) + ((1 / R) * ‖x - y‖) * M_X := by
          gcongr
          · exact radialCutoff_le_one R x
          · exact hcut_lip x y
          · exact hM_X (s, y) hys
      _ = ((L_X : ℝ) + M_X / R) * ‖x - y‖ := by ring
  · push Not at hy
    exact hhalf x y hx hy
  · push Not at hx
    rw [norm_sub_rev, norm_sub_rev x y]
    exact hhalf y x hy hx
  · push Not at hx hy
    rw [radialCutoffField_eq_zero_of_le_norm hR t hx.le,
      radialCutoffField_eq_zero_of_le_norm hR t hy.le, sub_self, norm_zero]
    positivity

end RadialCutoff

section LocalLipFlow

/-- **Canonical flow of a locally Lipschitz vector field `X : I × ℂ → ℂ` (Lemma 3.1)**:
for `t₀, t ∈ I` and `ζ ∈ ℂ`, `localLipFlow X t₀ t ζ` evaluates the unique solution curve
`φ : I → ℂ` satisfying `φ t₀ = ζ` and `φ' = X (τ, φ τ)` on `I` when one exists, defaulting to
`ζ` otherwise. -/
@[expose] noncomputable def localLipFlow (X : I × ℂ → ℂ) (t₀ t : I) (ζ : ℂ) : ℂ :=
  @dite _ (∃ φ : I → ℂ, Continuous φ ∧ φ t₀ = ζ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r ↦ φ (projIcc 0 1 zero_le_one r))
          (X (projIcc 0 1 zero_le_one τ, φ (projIcc 0 1 zero_le_one τ))) (Icc 0 1) τ)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h t) (fun _ ↦ ζ)

/-- Defining equality for `localLipFlow`. -/
theorem localLipFlow_def (X : I × ℂ → ℂ) (t₀ t : I) (ζ : ℂ) :
    localLipFlow X t₀ t ζ =
      @dite _ (∃ φ : I → ℂ, Continuous φ ∧ φ t₀ = ζ ∧
          ∀ τ ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt (fun r ↦ φ (projIcc 0 1 zero_le_one r))
              (X (projIcc 0 1 zero_le_one τ, φ (projIcc 0 1 zero_le_one τ))) (Icc 0 1) τ)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h t) (fun _ ↦ ζ) :=
  rfl

/-- Initial-time normalization `Φ^{t₀, t₀}(ζ) = ζ`. -/
@[simp]
theorem localLipFlow_init (X : I × ℂ → ℂ) (t₀ : I) (ζ : ℂ) :
    localLipFlow X t₀ t₀ ζ = ζ := by
  rw [localLipFlow_def]
  by_cases h : ∃ φ : I → ℂ, Continuous φ ∧ φ t₀ = ζ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r ↦ φ (projIcc 0 1 zero_le_one r))
          (X (projIcc 0 1 zero_le_one τ, φ (projIcc 0 1 zero_le_one τ))) (Icc 0 1) τ
  · rw [dite_eq_left h]
    exact (Classical.choose_spec h).2.1
  · rw [dite_eq_right h]

private lemma eqOn_nonautFlow_of_hasDerivAt {X : I × ℂ → ℂ} (hX_lip : LocallyLipschitz X)
    {t₀ : I} {ζ : ℂ} {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (Icc 0 1)) (hγ_init : γ (t₀ : ℝ) = ζ)
    (hγ_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (X (projIcc 0 1 zero_le_one τ, γ τ)) τ)
    {R : ℝ} (hR_pos : 0 < R) (hγ_bound : ∀ τ ∈ Icc (0 : ℝ) 1, ‖γ τ‖ ≤ R) :
    EqOn γ (ODE.nonautFlow (radialCutoffField X R) 0 1 (t₀ : ℝ) ζ) (Icc 0 1) := by
  obtain ⟨K_R, _, hF_lip⟩ := exists_lipschitz_radialCutoffField hX_lip hR_pos
  have hF_cont : ContinuousOn (uncurry (radialCutoffField X R)) (Icc 0 1 ×ˢ univ) :=
    (continuous_radialCutoffField hX_lip.continuous R).continuousOn
  refine ODE.eq_nonautFlow_of_hasDerivAt (K := K_R) t₀.2 hF_cont (fun τ _ x y ↦ ?_)
    hγ_cont hγ_init fun τ hτ ↦ ?_
  · simpa only [dist_eq_norm] using hF_lip τ x y
  · have hcut : radialCutoffField X R τ (γ τ) = X (projIcc 0 1 zero_le_one τ, γ τ) :=
      radialCutoffField_eq_of_norm_le hR_pos τ (hγ_bound τ (Ioo_subset_Icc_self hτ))
    rw [hcut]
    exact hγ_deriv τ hτ

private lemma exists_localLipSol_of_hasDerivAt {X : I × ℂ → ℂ} (hX_lip : LocallyLipschitz X)
    {t₀ : I} {ζ : ℂ} {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (Icc 0 1)) (hγ_init : γ (t₀ : ℝ) = ζ)
    (hγ_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (X (projIcc 0 1 zero_le_one τ, γ τ)) τ) :
    ∃ φ : I → ℂ, Continuous φ ∧ φ t₀ = ζ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r ↦ φ (projIcc 0 1 zero_le_one r))
          (X (projIcc 0 1 zero_le_one τ, φ (projIcc 0 1 zero_le_one τ))) (Icc 0 1) τ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ_cont
  let R : ℝ := max M 0 + 1
  have hR_pos : 0 < R := by positivity
  have hγ_bound : ∀ τ ∈ Icc (0 : ℝ) 1, ‖γ τ‖ ≤ R :=
    fun τ hτ ↦ (hM τ hτ).trans ((le_max_left M 0).trans (by linarith))
  have heq := eqOn_nonautFlow_of_hasDerivAt hX_lip hγ_cont hγ_init hγ_deriv hR_pos hγ_bound
  obtain ⟨K_R, _, hF_lip⟩ := exists_lipschitz_radialCutoffField hX_lip hR_pos
  have hF_cont : ContinuousOn (uncurry (radialCutoffField X R)) (Icc 0 1 ×ˢ univ) :=
    (continuous_radialCutoffField hX_lip.continuous R).continuousOn
  let ψ := ODE.nonautFlow (radialCutoffField X R) 0 1 (t₀ : ℝ) ζ
  refine ⟨fun t : I ↦ ψ (t : ℝ),
    (ODE.continuousOn_nonautFlow t₀.2 hF_cont (fun τ _ ↦ hF_lip τ) ζ).comp_continuous
      continuous_subtype_val (fun t ↦ t.2),
    by simp only [ψ, ODE.nonautFlow_init _ t₀.2 ζ], fun τ hτ ↦ ?_⟩
  have hderiv_ψ := ODE.hasDerivWithinAt_nonautFlow t₀.2 hF_cont (fun τ _ ↦ hF_lip τ) ζ hτ
  have hproj_eq : (projIcc 0 1 zero_le_one τ : ℝ) = τ := by
    simp [projIcc_of_mem zero_le_one hτ]
  have hnorm_ψ : ‖ψ τ‖ ≤ R := by
    change ‖ODE.nonautFlow (radialCutoffField X R) 0 1 (t₀ : ℝ) ζ τ‖ ≤ R
    rw [← heq hτ]
    exact hγ_bound τ hτ
  rw [radialCutoffField_eq_of_norm_le hR_pos τ hnorm_ψ] at hderiv_ψ
  have hderiv_ψ' : HasDerivWithinAt ψ
      (X (projIcc 0 1 zero_le_one τ, ψ (projIcc 0 1 zero_le_one τ : ℝ))) (Icc 0 1) τ := by
    simpa only [hproj_eq] using hderiv_ψ
  refine hderiv_ψ'.congr (fun r hr ↦ ?_) ?_
  · simp [projIcc_of_mem zero_le_one hr]
  · simp [hproj_eq]

/-- **Uniqueness from interior derivatives**: any curve `γ : ℝ → ℂ` continuous on `[0, 1]` with
`γ t₀ = ζ` and `γ'(τ) = X(τ, γ(τ))` on `(0, 1)` coincides with `localLipFlow X t₀ · ζ` on `I`. -/
theorem eq_localLipFlow_of_hasDerivAt {X : I × ℂ → ℂ} (hX_lip : LocallyLipschitz X)
    {t₀ : I} {ζ : ℂ} {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (Icc 0 1)) (hγ_init : γ (t₀ : ℝ) = ζ)
    (hγ_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (X (projIcc 0 1 zero_le_one τ, γ τ)) τ) :
    ∀ t : I, γ (t : ℝ) = localLipFlow X t₀ t ζ := by
  have hex := exists_localLipSol_of_hasDerivAt hX_lip hγ_cont hγ_init hγ_deriv
  let φ := Classical.choose hex
  obtain ⟨hφ_cont, hφ_init, hφ_deriv⟩ := Classical.choose_spec hex
  let ψ : ℝ → ℂ := fun r ↦ φ (projIcc 0 1 zero_le_one r)
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    (hφ_cont.comp (continuous_projIcc (h := zero_le_one))).continuousOn
  have hψ_init : ψ (t₀ : ℝ) = ζ := by
    have hp : projIcc 0 1 zero_le_one (t₀ : ℝ) = t₀ := by
      ext; simp [projIcc_of_mem zero_le_one t₀.2]
    dsimp only [ψ]
    rw [hp]
    exact hφ_init
  have hψ_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (X (projIcc 0 1 zero_le_one τ, ψ τ)) τ :=
    fun τ hτ ↦ (hφ_deriv τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ_cont
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont
  let R : ℝ := max (max M₁ M₂) 0 + 1
  have hR_pos : 0 < R := by positivity
  have heq₁ := eqOn_nonautFlow_of_hasDerivAt hX_lip hγ_cont hγ_init hγ_deriv hR_pos
    fun τ hτ ↦ (hM₁ τ hτ).trans ((le_max_left M₁ M₂).trans ((le_max_left _ 0).trans (by linarith)))
  have heq₂ := eqOn_nonautFlow_of_hasDerivAt hX_lip hψ_cont hψ_init hψ_deriv hR_pos
    fun τ hτ ↦ (hM₂ τ hτ).trans ((le_max_right M₁ M₂).trans ((le_max_left _ 0).trans (by linarith)))
  intro t
  rw [localLipFlow_def, dite_eq_left hex]
  have hpt : projIcc 0 1 zero_le_one (t : ℝ) = t := by
    ext; simp [projIcc_of_mem zero_le_one t.2]
  have h1 := heq₁ t.2
  have h2 := heq₂ t.2
  dsimp only [ψ] at h2
  rw [hpt] at h2
  exact h1.trans h2.symm

/-- **Uniqueness from within-interval derivatives** on `[0, 1]`. -/
theorem eq_localLipFlow_of_hasDerivWithinAt {X : I × ℂ → ℂ} (hX_lip : LocallyLipschitz X)
    {t₀ : I} {ζ : ℂ} {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (Icc 0 1)) (hγ_init : γ (t₀ : ℝ) = ζ)
    (hγ_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (X (projIcc 0 1 zero_le_one τ, γ τ)) (Icc 0 1) τ) :
    ∀ t : I, γ (t : ℝ) = localLipFlow X t₀ t ζ :=
  eq_localLipFlow_of_hasDerivAt hX_lip hγ_cont hγ_init fun τ hτ ↦
    (hγ_deriv τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)

private lemma nonneg_of_norm_le_mul {X : I × ℂ → ℂ} {K : ℝ}
    (hX_bound : ∀ t : I, ∀ ζ : ℂ, ‖X (t, ζ)‖ ≤ K * ‖ζ‖) : 0 ≤ K := by
  have h := hX_bound 0 1
  rw [norm_one, mul_one] at h
  exact (norm_nonneg _).trans h

/-- Agreement between `localLipFlow` and `ODE.nonautFlow (radialCutoffField X R)` whenever
`‖ζ‖ * Real.exp K ≤ R` and `0 < R`. -/
theorem localLipFlow_eq_nonautFlow {X : I × ℂ → ℂ} {K R : ℝ} (hX_lip : LocallyLipschitz X)
    (hX_bound : ∀ t : I, ∀ ζ : ℂ, ‖X (t, ζ)‖ ≤ K * ‖ζ‖) (hR_pos : 0 < R) (t₀ : I) {ζ : ℂ}
    (hζR : ‖ζ‖ * Real.exp K ≤ R) (t : I) :
    localLipFlow X t₀ t ζ = ODE.nonautFlow (radialCutoffField X R) 0 1 (t₀ : ℝ) ζ (t : ℝ) := by
  have hK : 0 ≤ K := nonneg_of_norm_le_mul hX_bound
  obtain ⟨K_R, _, hF_lip⟩ := exists_lipschitz_radialCutoffField hX_lip hR_pos
  have hF_cont : ContinuousOn (uncurry (radialCutoffField X R)) (Icc 0 1 ×ˢ univ) :=
    (continuous_radialCutoffField hX_lip.continuous R).continuousOn
  let γ := ODE.nonautFlow (radialCutoffField X R) 0 1 (t₀ : ℝ) ζ
  have hγ_cont : ContinuousOn γ (Icc 0 1) :=
    ODE.continuousOn_nonautFlow t₀.2 hF_cont (fun τ _ ↦ hF_lip τ) ζ
  have hγ_init : γ (t₀ : ℝ) = ζ := ODE.nonautFlow_init _ t₀.2 ζ
  have hγ_derivF : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (radialCutoffField X R τ (γ τ)) τ :=
    fun τ hτ ↦ ODE.hasDerivAt_nonautFlow t₀.2 hF_cont (fun s _ ↦ hF_lip s) ζ hτ
  have hγ_norm : ∀ τ ∈ Icc (0 : ℝ) 1, ‖γ τ‖ ≤ R := by
    intro τ hτ
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (δ := ‖ζ‖) (K := K) (ε := 0)
      t₀.2 hγ_cont hγ_derivF (by simp only [hγ_init, le_rfl]) (fun s _ ↦ by
        rw [add_zero]
        exact (norm_radialCutoffField_le X R s (γ s)).trans
          (hX_bound (projIcc 0 1 zero_le_one s) (γ s))) τ hτ
    rw [gronwallBound_ε0] at hgr
    have habs : |τ - (t₀ : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hτ.1, hτ.2, t₀.2.1, t₀.2.2]
    have hexp : Real.exp (K * |τ - (t₀ : ℝ)|) ≤ Real.exp K :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hK habs)
    exact hgr.trans ((mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans hζR)
  have hγ_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (X (projIcc 0 1 zero_le_one τ, γ τ)) τ :=
    fun τ hτ ↦ by
      have h := hγ_derivF τ hτ
      rwa [radialCutoffField_eq_of_norm_le hR_pos τ (hγ_norm τ (Ioo_subset_Icc_self hτ))] at h
  exact (eq_localLipFlow_of_hasDerivAt hX_lip hγ_cont hγ_init hγ_deriv t).symm

/-- **Exponential Grönwall bound (Lemma 3.1, Eq. `(3.1)`)**:
`‖localLipFlow X t₀ t ζ‖ ≤ ‖ζ‖ * exp K` for all `t₀, t ∈ I` and `ζ ∈ ℂ`. -/
theorem norm_localLipFlow_le {X : I × ℂ → ℂ} {K : ℝ} (hX_lip : LocallyLipschitz X)
    (hX_bound : ∀ t : I, ∀ ζ : ℂ, ‖X (t, ζ)‖ ≤ K * ‖ζ‖) (t₀ t : I) (ζ : ℂ) :
    ‖localLipFlow X t₀ t ζ‖ ≤ ‖ζ‖ * Real.exp K := by
  have hK : 0 ≤ K := nonneg_of_norm_le_mul hX_bound
  let R : ℝ := ‖ζ‖ * Real.exp K + 1
  have hR_pos : 0 < R := by positivity
  rw [localLipFlow_eq_nonautFlow hX_lip hX_bound hR_pos t₀ (by linarith) t]
  obtain ⟨K_R, _, hF_lip⟩ := exists_lipschitz_radialCutoffField hX_lip hR_pos
  have hF_cont : ContinuousOn (uncurry (radialCutoffField X R)) (Icc 0 1 ×ˢ univ) :=
    (continuous_radialCutoffField hX_lip.continuous R).continuousOn
  let γ := ODE.nonautFlow (radialCutoffField X R) 0 1 (t₀ : ℝ) ζ
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (δ := ‖ζ‖) (K := K) (ε := 0) t₀.2
    (ODE.continuousOn_nonautFlow t₀.2 hF_cont (fun τ _ ↦ hF_lip τ) ζ)
    (fun τ hτ ↦ ODE.hasDerivAt_nonautFlow t₀.2 hF_cont (fun s _ ↦ hF_lip s) ζ hτ)
    (by simp only [ODE.nonautFlow_init _ t₀.2 ζ, le_rfl])
    (fun s _ ↦ by
      rw [add_zero]
      exact (norm_radialCutoffField_le X R s (γ s)).trans
        (hX_bound (projIcc 0 1 zero_le_one s) (γ s))) t t.2
  rw [gronwallBound_ε0] at hgr
  have habs : |(t : ℝ) - (t₀ : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [t.2.1, t.2.2, t₀.2.1, t₀.2.2]
  exact hgr.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hK habs)) (norm_nonneg _))

/-- Within-interval derivative of `localLipFlow` on `[0, 1]`. -/
theorem localLipFlow_hasDerivWithinAt {X : I × ℂ → ℂ} {K : ℝ} (hX_lip : LocallyLipschitz X)
    (hX_bound : ∀ t : I, ∀ ζ : ℂ, ‖X (t, ζ)‖ ≤ K * ‖ζ‖) (t₀ : I) (ζ : ℂ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r : ℝ ↦ localLipFlow X t₀ (projIcc 0 1 zero_le_one r) ζ)
      (X (projIcc 0 1 zero_le_one τ, localLipFlow X t₀ (projIcc 0 1 zero_le_one τ) ζ))
      (Icc 0 1) τ := by
  have hK : 0 ≤ K := nonneg_of_norm_le_mul hX_bound
  let R : ℝ := ‖ζ‖ * Real.exp K + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨K_R, _, hF_lip⟩ := exists_lipschitz_radialCutoffField hX_lip hR_pos
  have hF_cont : ContinuousOn (uncurry (radialCutoffField X R)) (Icc 0 1 ×ˢ univ) :=
    (continuous_radialCutoffField hX_lip.continuous R).continuousOn
  have hderiv := ODE.hasDerivWithinAt_nonautFlow t₀.2 hF_cont (fun s _ ↦ hF_lip s) ζ hτ
  have heq : ∀ r ∈ Icc (0 : ℝ) 1,
      localLipFlow X t₀ (projIcc 0 1 zero_le_one r) ζ =
        ODE.nonautFlow (radialCutoffField X R) 0 1 (t₀ : ℝ) ζ r := by
    intro r hr
    rw [localLipFlow_eq_nonautFlow hX_lip hX_bound hR_pos t₀ (by linarith)]
    simp [projIcc_of_mem zero_le_one hr]
  have hnorm : ‖ODE.nonautFlow (radialCutoffField X R) 0 1 (t₀ : ℝ) ζ τ‖ ≤ R := by
    rw [← heq τ hτ]
    exact (norm_localLipFlow_le hX_lip hX_bound t₀ (projIcc 0 1 zero_le_one τ) ζ).trans
      (by linarith)
  rw [radialCutoffField_eq_of_norm_le hR_pos τ hnorm, ← heq τ hτ] at hderiv
  exact hderiv.congr (fun r hr ↦ heq r hr) (heq τ hτ)

/-- Interior derivative of `localLipFlow` on `(0, 1)`. -/
theorem localLipFlow_hasDerivAt {X : I × ℂ → ℂ} {K : ℝ} (hX_lip : LocallyLipschitz X)
    (hX_bound : ∀ t : I, ∀ ζ : ℂ, ‖X (t, ζ)‖ ≤ K * ‖ζ‖) (t₀ : I) (ζ : ℂ) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ ↦ localLipFlow X t₀ (projIcc 0 1 zero_le_one r) ζ)
      (X (projIcc 0 1 zero_le_one τ, localLipFlow X t₀ (projIcc 0 1 zero_le_one τ) ζ)) τ :=
  (localLipFlow_hasDerivWithinAt hX_lip hX_bound t₀ ζ (Ioo_subset_Icc_self hτ)).hasDerivAt
    (Icc_mem_nhds hτ.1 hτ.2)

/-- **Flow cocycle (groupoid) law**: `Φ^{t, t₂} (Φ^{t₀, t}(ζ)) = Φ^{t₀, t₂}(ζ)`. -/
theorem localLipFlow_comp {X : I × ℂ → ℂ} {K : ℝ} (hX_lip : LocallyLipschitz X)
    (hX_bound : ∀ t : I, ∀ ζ : ℂ, ‖X (t, ζ)‖ ≤ K * ‖ζ‖) (t₀ t t₂ : I) (ζ : ℂ) :
    localLipFlow X t t₂ (localLipFlow X t₀ t ζ) = localLipFlow X t₀ t₂ ζ := by
  let γ : ℝ → ℂ := fun r ↦ localLipFlow X t₀ (projIcc 0 1 zero_le_one r) ζ
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    have hK : 0 ≤ K := nonneg_of_norm_le_mul hX_bound
    let R : ℝ := ‖ζ‖ * Real.exp K + 1
    have hR_pos : 0 < R := by positivity
    obtain ⟨K_R, _, hF_lip⟩ := exists_lipschitz_radialCutoffField hX_lip hR_pos
    have hF_cont : ContinuousOn (uncurry (radialCutoffField X R)) (Icc 0 1 ×ˢ univ) :=
      (continuous_radialCutoffField hX_lip.continuous R).continuousOn
    refine (ODE.continuousOn_nonautFlow t₀.2 hF_cont (fun s _ ↦ hF_lip s) ζ).congr fun r hr ↦ ?_
    rw [show γ r = localLipFlow X t₀ (projIcc 0 1 zero_le_one r) ζ from rfl,
      localLipFlow_eq_nonautFlow hX_lip hX_bound hR_pos t₀ (by linarith)]
    simp [projIcc_of_mem zero_le_one hr]
  have hγ_init : γ (t : ℝ) = localLipFlow X t₀ t ζ := by
    have hp : projIcc 0 1 zero_le_one (t : ℝ) = t := by
      ext; simp [projIcc_of_mem zero_le_one t.2]
    simp only [γ, hp]
  have hγ_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (X (projIcc 0 1 zero_le_one τ, γ τ)) τ :=
    fun τ hτ ↦ localLipFlow_hasDerivAt hX_lip hX_bound t₀ ζ hτ
  have heq := eq_localLipFlow_of_hasDerivAt hX_lip hγ_cont hγ_init hγ_deriv t₂
  have hp2 : projIcc 0 1 zero_le_one (t₂ : ℝ) = t₂ := by
    ext; simp [projIcc_of_mem zero_le_one t₂.2]
  simpa only [γ, hp2] using heq.symm

/-- **Joint local Lipschitzness (Lemma 3.1)**: the flow map
`(t₀, t, ζ) ↦ localLipFlow X t₀ t ζ` is locally Lipschitz on `I × I × ℂ`. -/
theorem locallyLipschitz_localLipFlow {X : I × ℂ → ℂ} {K : ℝ} (hX_lip : LocallyLipschitz X)
    (hX_bound : ∀ t : I, ∀ ζ : ℂ, ‖X (t, ζ)‖ ≤ K * ‖ζ‖) :
    LocallyLipschitz (fun p : I × I × ℂ ↦ localLipFlow X p.1 p.2.1 p.2.2) := by
  have hK : 0 ≤ K := nonneg_of_norm_le_mul hX_bound
  rintro ⟨t₀s, ts, ζs⟩
  let R : ℝ := (‖ζs‖ + 1) * Real.exp K + 1
  have hR_pos : 0 < R := by positivity
  let F := radialCutoffField X R
  obtain ⟨M_R, hM_R_nn, hM_R⟩ := exists_norm_le_radialCutoffField hX_lip hR_pos
  obtain ⟨K_R, hK_R_nn, hF_lip⟩ := exists_lipschitz_radialCutoffField hX_lip hR_pos
  have hF_cont : ContinuousOn (uncurry F) (Icc 0 1 ×ˢ univ) :=
    (continuous_radialCutoffField hX_lip.continuous R).continuousOn
  let U : Set (I × I × ℂ) := (univ : Set I) ×ˢ ((univ : Set I) ×ˢ closedBall ζs 1)
  have hU_mem : U ∈ 𝓝 (t₀s, ts, ζs) :=
    prod_mem_nhds Filter.univ_mem
      (prod_mem_nhds Filter.univ_mem (Metric.closedBall_mem_nhds ζs zero_lt_one))
  let L_val : ℝ := M_R + Real.exp K_R + M_R * Real.exp K_R
  have hL_nn : 0 ≤ L_val := by positivity
  refine ⟨Real.toNNReal L_val, U, hU_mem, LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro ⟨s₁, t₁, z₁⟩ ⟨_, _, hz₁⟩ ⟨s₂, t₂, z₂⟩ ⟨_, _, hz₂⟩
  have hz₁_le : ‖z₁‖ * Real.exp K ≤ R := by
    have hz₁_norm : ‖z₁‖ ≤ ‖ζs‖ + 1 := by
      have h := norm_sub_norm_le z₁ ζs
      have h1 : ‖z₁ - ζs‖ ≤ 1 := by simpa only [dist_eq_norm] using mem_closedBall.mp hz₁
      linarith
    exact (mul_le_mul_of_nonneg_right hz₁_norm (Real.exp_pos K).le).trans (by linarith)
  have hz₂_le : ‖z₂‖ * Real.exp K ≤ R := by
    have hz₂_norm : ‖z₂‖ ≤ ‖ζs‖ + 1 := by
      have h := norm_sub_norm_le z₂ ζs
      have h1 : ‖z₂ - ζs‖ ≤ 1 := by simpa only [dist_eq_norm] using mem_closedBall.mp hz₂
      linarith
    exact (mul_le_mul_of_nonneg_right hz₂_norm (Real.exp_pos K).le).trans (by linarith)
  rw [localLipFlow_eq_nonautFlow hX_lip hX_bound hR_pos s₁ hz₁_le t₁,
    localLipFlow_eq_nonautFlow hX_lip hX_bound hR_pos s₂ hz₂_le t₂]
  have h_time : ∀ (s : I) (z : ℂ) (a b : I),
      dist (ODE.nonautFlow F 0 1 (s : ℝ) z (a : ℝ))
        (ODE.nonautFlow F 0 1 (s : ℝ) z (b : ℝ)) ≤ M_R * dist a b := by
    intro s z a b
    rw [ODE.nonautFlow_eq_integral s.2 hF_cont (fun τ _ ↦ hF_lip τ) z a.2,
      ODE.nonautFlow_eq_integral s.2 hF_cont (fun τ _ ↦ hF_lip τ) z b.2,
      dist_eq_norm, add_sub_add_left_eq_sub]
    let g : ℝ → ℂ := fun τ ↦ F τ (ODE.nonautFlow F 0 1 (s : ℝ) z τ)
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      hF_cont.comp (continuousOn_id.prodMk
        (ODE.continuousOn_nonautFlow s.2 hF_cont (fun τ _ ↦ hF_lip τ) z))
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩
    have hsa : IntervalIntegrable g MeasureTheory.volume (s : ℝ) (a : ℝ) :=
      (hg_cont.mono (uIcc_subset_Icc s.2 a.2)).intervalIntegrable
    have hsb : IntervalIntegrable g MeasureTheory.volume (s : ℝ) (b : ℝ) :=
      (hg_cont.mono (uIcc_subset_Icc s.2 b.2)).intervalIntegrable
    rw [intervalIntegral.integral_interval_sub_left hsa hsb]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_R)
      (a := (b : ℝ)) (b := (a : ℝ)) (f := g) fun τ _ ↦ hM_R τ _
    simpa only [Subtype.dist_eq, Real.dist_eq] using hbd
  have h_space : ∀ (s t : I) (z w : ℂ),
      dist (ODE.nonautFlow F 0 1 (s : ℝ) z (t : ℝ))
        (ODE.nonautFlow F 0 1 (s : ℝ) w (t : ℝ)) ≤ Real.exp K_R * dist z w := by
    intro s t z w
    have hle := ODE.dist_nonautFlow_self_le s.2 t.2 hF_cont (fun τ _ ↦ hF_lip τ) z w
    have habs : |(t : ℝ) - (s : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [t.2.1, t.2.2, s.2.1, s.2.2]
    have hexp : Real.exp (K_R * |(t : ℝ) - (s : ℝ)|) ≤ Real.exp K_R :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hK_R_nn habs)
    exact hle.trans (by
      rw [mul_comm (Real.exp K_R)]
      exact mul_le_mul_of_nonneg_left hexp dist_nonneg)
  have h_initTime : ∀ (s₁ s₂ t : I) (z : ℂ),
      dist (ODE.nonautFlow F 0 1 (s₁ : ℝ) z (t : ℝ))
        (ODE.nonautFlow F 0 1 (s₂ : ℝ) z (t : ℝ)) ≤ (M_R * Real.exp K_R) * dist s₁ s₂ := by
    intro s₁ s₂ t z
    rw [← ODE.nonautFlow_comp s₁.2 s₂.2 t.2 hF_cont (fun τ _ ↦ hF_lip τ) z]
    have h1 := h_space s₂ t (ODE.nonautFlow F 0 1 (s₁ : ℝ) z (s₂ : ℝ)) z
    have h2 : dist (ODE.nonautFlow F 0 1 (s₁ : ℝ) z (s₂ : ℝ)) z ≤ M_R * dist s₁ s₂ := by
      have hinit : ODE.nonautFlow F 0 1 (s₁ : ℝ) z (s₁ : ℝ) = z := ODE.nonautFlow_init F s₁.2 z
      simpa only [hinit, dist_comm s₂ s₁] using h_time s₁ z s₂ s₁
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos K_R).le).trans_eq (by ring))
  have hs_le : dist s₁ s₂ ≤ dist (s₁, t₁, z₁) (s₂, t₂, z₂) := le_max_left _ _
  have ht_le : dist t₁ t₂ ≤ dist (s₁, t₁, z₁) (s₂, t₂, z₂) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hz_le : dist z₁ z₂ ≤ dist (s₁, t₁, z₁) (s₂, t₂, z₂) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hL_coe : (Real.toNNReal L_val : ℝ) = L_val := Real.coe_toNNReal L_val hL_nn
  rw [hL_coe]
  calc dist (ODE.nonautFlow F 0 1 (s₁ : ℝ) z₁ (t₁ : ℝ))
          (ODE.nonautFlow F 0 1 (s₂ : ℝ) z₂ (t₂ : ℝ))
      ≤ dist (ODE.nonautFlow F 0 1 (s₁ : ℝ) z₁ (t₁ : ℝ))
          (ODE.nonautFlow F 0 1 (s₁ : ℝ) z₁ (t₂ : ℝ)) +
        dist (ODE.nonautFlow F 0 1 (s₁ : ℝ) z₁ (t₂ : ℝ))
          (ODE.nonautFlow F 0 1 (s₁ : ℝ) z₂ (t₂ : ℝ)) +
        dist (ODE.nonautFlow F 0 1 (s₁ : ℝ) z₂ (t₂ : ℝ))
          (ODE.nonautFlow F 0 1 (s₂ : ℝ) z₂ (t₂ : ℝ)) := dist_triangle4 _ _ _ _
    _ ≤ M_R * dist t₁ t₂ + Real.exp K_R * dist z₁ z₂ +
          (M_R * Real.exp K_R) * dist s₁ s₂ := by
        gcongr
        · exact h_time s₁ z₁ t₁ t₂
        · exact h_space s₁ t₂ z₁ z₂
        · exact h_initTime s₁ s₂ t₂ z₂
    _ ≤ M_R * dist (s₁, t₁, z₁) (s₂, t₂, z₂) + Real.exp K_R * dist (s₁, t₁, z₁) (s₂, t₂, z₂) +
          (M_R * Real.exp K_R) * dist (s₁, t₁, z₁) (s₂, t₂, z₂) := by
        gcongr
    _ = L_val * dist (s₁, t₁, z₁) (s₂, t₂, z₂) := by dsimp only [L_val]; ring

/-- Joint continuity of `(t₀, t, ζ) ↦ localLipFlow X t₀ t ζ` on `I × I × ℂ`. -/
theorem localLipFlow_continuous {X : I × ℂ → ℂ} {K : ℝ} (hX_lip : LocallyLipschitz X)
    (hX_bound : ∀ t : I, ∀ ζ : ℂ, ‖X (t, ζ)‖ ≤ K * ‖ζ‖) :
    Continuous (fun p : I × I × ℂ ↦ localLipFlow X p.1 p.2.1 p.2.2) :=
  (locallyLipschitz_localLipFlow hX_lip hX_bound).continuous

/-- **Homeomorphism family (Lemma 3.1)**: for `t₀, t ∈ I`,
`localLipFlowHomeomorph X t₀ t` is the homeomorphism `ℂ ≃ₜ ℂ` given by
`ζ ↦ localLipFlow X t₀ t ζ` when `X` is locally Lipschitz with linear growth bound, and
`Homeomorph.refl ℂ` otherwise. -/
noncomputable def localLipFlowHomeomorph (X : I × ℂ → ℂ) (t₀ t : I) : ℂ ≃ₜ ℂ :=
  @dite _ (LocallyLipschitz X ∧ ∃ K : ℝ, ∀ s : I, ∀ ζ : ℂ, ‖X (s, ζ)‖ ≤ K * ‖ζ‖)
    (Classical.propDecidable _)
    (fun h ↦
      { toFun := fun ζ ↦ localLipFlow X t₀ t ζ
        invFun := fun ζ ↦ localLipFlow X t t₀ ζ
        left_inv := fun ζ ↦ by
          dsimp only
          rw [localLipFlow_comp h.1 h.2.choose_spec t₀ t t₀ ζ, localLipFlow_init]
        right_inv := fun ζ ↦ by
          dsimp only
          rw [localLipFlow_comp h.1 h.2.choose_spec t t₀ t ζ, localLipFlow_init]
        continuous_toFun :=
          (localLipFlow_continuous h.1 h.2.choose_spec).comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        continuous_invFun :=
          (localLipFlow_continuous h.1 h.2.choose_spec).comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id)) })
    (fun _ ↦ Homeomorph.refl ℂ)

/-- Evaluation of `localLipFlowHomeomorph X t₀ t` when `X` is locally Lipschitz with linear
growth bound. -/
theorem localLipFlowHomeomorph_apply {X : I × ℂ → ℂ} {K : ℝ} (hX_lip : LocallyLipschitz X)
    (hX_bound : ∀ s : I, ∀ ζ : ℂ, ‖X (s, ζ)‖ ≤ K * ‖ζ‖) (t₀ t : I) (ζ : ℂ) :
    localLipFlowHomeomorph X t₀ t ζ = localLipFlow X t₀ t ζ := by
  unfold localLipFlowHomeomorph
  have h : LocallyLipschitz X ∧ ∃ K' : ℝ, ∀ s : I, ∀ ζ' : ℂ, ‖X (s, ζ')‖ ≤ K' * ‖ζ'‖ :=
    ⟨hX_lip, K, hX_bound⟩
  rw [dite_eq_left h]
  rfl

/-- Inverse of `localLipFlowHomeomorph X t₀ t` is `localLipFlowHomeomorph X t t₀`. -/
@[simp]
theorem localLipFlowHomeomorph_symm_eq (X : I × ℂ → ℂ) (t₀ t : I) :
    (localLipFlowHomeomorph X t₀ t).symm = localLipFlowHomeomorph X t t₀ := by
  unfold localLipFlowHomeomorph
  by_cases h : LocallyLipschitz X ∧ ∃ K : ℝ, ∀ s : I, ∀ ζ : ℂ, ‖X (s, ζ)‖ ≤ K * ‖ζ‖
  · rw [dite_eq_left h, dite_eq_left h]
    ext ζ
    rfl
  · rw [dite_eq_right h, dite_eq_right h]
    rfl

/-- Evaluation of `(localLipFlowHomeomorph X t₀ t).symm`. -/
theorem localLipFlowHomeomorph_symm_apply {X : I × ℂ → ℂ} {K : ℝ} (hX_lip : LocallyLipschitz X)
    (hX_bound : ∀ s : I, ∀ ζ : ℂ, ‖X (s, ζ)‖ ≤ K * ‖ζ‖) (t₀ t : I) (ζ : ℂ) :
    (localLipFlowHomeomorph X t₀ t).symm ζ = localLipFlow X t t₀ ζ := by
  rw [localLipFlowHomeomorph_symm_eq, localLipFlowHomeomorph_apply hX_lip hX_bound]

/-- Identity at equal times: `localLipFlowHomeomorph X t₀ t₀ = Homeomorph.refl ℂ`. -/
@[simp]
theorem localLipFlowHomeomorph_self (X : I × ℂ → ℂ) (t₀ : I) :
    localLipFlowHomeomorph X t₀ t₀ = Homeomorph.refl ℂ := by
  unfold localLipFlowHomeomorph
  by_cases h : LocallyLipschitz X ∧ ∃ K : ℝ, ∀ s : I, ∀ ζ : ℂ, ‖X (s, ζ)‖ ≤ K * ‖ζ‖
  · rw [dite_eq_left h]
    ext ζ
    simp
  · rw [dite_eq_right h]

/-- Cocycle composition of flow homeomorphisms. -/
theorem localLipFlowHomeomorph_trans {X : I × ℂ → ℂ} {K : ℝ} (hX_lip : LocallyLipschitz X)
    (hX_bound : ∀ s : I, ∀ ζ : ℂ, ‖X (s, ζ)‖ ≤ K * ‖ζ‖) (t₀ t t₂ : I) :
    (localLipFlowHomeomorph X t₀ t).trans (localLipFlowHomeomorph X t t₂) =
      localLipFlowHomeomorph X t₀ t₂ := by
  ext ζ
  simp only [Homeomorph.trans_apply, localLipFlowHomeomorph_apply hX_lip hX_bound]
  exact localLipFlow_comp hX_lip hX_bound t₀ t t₂ ζ

/-- Each `localLipFlowHomeomorph X t₀ t` is locally Lipschitz on `ℂ`. -/
theorem locallyLipschitz_localLipFlowHomeomorph {X : I × ℂ → ℂ} {K : ℝ}
    (hX_lip : LocallyLipschitz X) (hX_bound : ∀ s : I, ∀ ζ : ℂ, ‖X (s, ζ)‖ ≤ K * ‖ζ‖)
    (t₀ t : I) :
    LocallyLipschitz (localLipFlowHomeomorph X t₀ t) := by
  have hfun : (localLipFlowHomeomorph X t₀ t : ℂ → ℂ) =
      (fun p : I × I × ℂ ↦ localLipFlow X p.1 p.2.1 p.2.2) ∘ fun ζ ↦ (t₀, t, ζ) := by
    ext ζ
    exact localLipFlowHomeomorph_apply hX_lip hX_bound t₀ t ζ
  rw [hfun]
  exact (locallyLipschitz_localLipFlow hX_lip hX_bound).comp
    ((LocallyLipschitz.prodMk_left t₀).comp (LocallyLipschitz.prodMk_left t))

/-- Each inverse homeomorphism `(localLipFlowHomeomorph X t₀ t).symm` is locally Lipschitz. -/
theorem locallyLipschitz_localLipFlowHomeomorph_symm {X : I × ℂ → ℂ} {K : ℝ}
    (hX_lip : LocallyLipschitz X) (hX_bound : ∀ s : I, ∀ ζ : ℂ, ‖X (s, ζ)‖ ≤ K * ‖ζ‖)
    (t₀ t : I) :
    LocallyLipschitz (localLipFlowHomeomorph X t₀ t).symm := by
  rw [localLipFlowHomeomorph_symm_eq]
  exact locallyLipschitz_localLipFlowHomeomorph hX_lip hX_bound t t₀

end LocalLipFlow

section AdaptedCorollary

/-- **Corollary 3.2**: given a `C^1` path `γ : ℝ → ℂ` with Lipschitz derivative
and a locally Lipschitz coefficient field `c : I × ℂ → ℂ` satisfying linear growth
`‖c (t, ζ)‖ ≤ K * ‖ζ‖`, vanishing on `{0} ∪ (A \ {0})`, and taking value `1 / β` along
`γ t / β` for `β ∈ B \ {0}`, the flow `Ψ t := localLipFlowHomeomorph X 0 t` of
`X (t, z) := c (t, z) * deriv γ t` satisfies all properties of an adapted deformation of the
identity. -/
theorem flow_of_localLip_c_adapted {A B : Set ℂ} {γ : ℝ → ℂ} {L : ℝ≥0} {c : I × ℂ → ℂ} {K : ℝ}
    (hγ_cd : ContDiff ℝ 1 γ) (hγ_lip : LipschitzWith L (deriv γ))
    (hc_lip : LocallyLipschitz c) (hK : 0 < K)
    (hc_bound : ∀ t : I, ∀ ζ : ℂ, ‖c (t, ζ)‖ ≤ K * ‖ζ‖)
    (hc_A : ∀ α ∈ ({(0 : ℂ)} ∪ (A \ {0})), ∀ t : I, c (t, α) = 0)
    (hc_B : ∀ β ∈ B \ {0}, ∀ t : I, c (t, γ t / β) = 1 / β) :
    let X : I × ℂ → ℂ := fun p ↦ c p * deriv γ (p.1 : ℝ)
    let Ψ : I → ℂ ≃ₜ ℂ := fun t ↦ localLipFlowHomeomorph X 0 t
    LocallyLipschitz X ∧
      (∃ K' > 0, ∀ t : I, ∀ ζ : ℂ, ‖X (t, ζ)‖ ≤ K' * ‖ζ‖) ∧
      (∀ t : I, LocallyLipschitz (Ψ t)) ∧
      Continuous (fun p : I × ℂ ↦ Ψ p.1 p.2) ∧
      Ψ 0 = Homeomorph.refl ℂ ∧
      (∀ α ∈ ({(0 : ℂ)} ∪ (A \ {0})), ∀ t : I, Ψ t α = α) ∧
      (∀ β ∈ B \ {0}, ∀ t : I, Ψ t (γ 0 / β) = γ t / β) := by
  intro X Ψ
  have hγ_diff_cont := contDiff_one_iff_deriv.mp hγ_cd
  have hγ_diff : Differentiable ℝ γ := hγ_diff_cont.1
  have hγ'_cont : Continuous (deriv γ) := hγ_diff_cont.2
  have hX_lip : LocallyLipschitz X := by
    have hproj : LocallyLipschitz (fun p : I × ℂ ↦ (p.1 : ℝ)) :=
      (LipschitzWith.subtype_val I).locallyLipschitz.comp
        LipschitzWith.prod_fst.locallyLipschitz
    exact locallyLipschitz_mul hc_lip (hγ_lip.locallyLipschitz.comp hproj)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ'_cont.continuousOn
  let K' : ℝ := K * max M 1
  have hK' : 0 < K' := mul_pos hK (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
  have hX_bound : ∀ t : I, ∀ ζ : ℂ, ‖X (t, ζ)‖ ≤ K' * ‖ζ‖ := by
    intro t ζ
    change ‖c (t, ζ) * deriv γ (t : ℝ)‖ ≤ (K * max M 1) * ‖ζ‖
    rw [norm_mul]
    have hdt : ‖deriv γ (t : ℝ)‖ ≤ max M 1 := (hM (t : ℝ) t.2).trans (le_max_left M 1)
    calc ‖c (t, ζ)‖ * ‖deriv γ (t : ℝ)‖
        ≤ (K * ‖ζ‖) * max M 1 := mul_le_mul (hc_bound t ζ) hdt (norm_nonneg _) (by positivity)
      _ = (K * max M 1) * ‖ζ‖ := by ring
  refine ⟨hX_lip, ⟨K', hK', hX_bound⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ↦ locallyLipschitz_localLipFlowHomeomorph hX_lip hX_bound 0 t
  · have hfun : (fun p : I × ℂ ↦ Ψ p.1 p.2) =
        (fun q : I × I × ℂ ↦ localLipFlow X q.1 q.2.1 q.2.2) ∘ fun p ↦ (0, p.1, p.2) := by
      ext p
      exact localLipFlowHomeomorph_apply hX_lip hX_bound 0 p.1 p.2
    rw [hfun]
    exact (localLipFlow_continuous hX_lip hX_bound).comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  · exact localLipFlowHomeomorph_self X 0
  · intro α hα t
    rw [show Ψ t α = localLipFlow X 0 t α from
      localLipFlowHomeomorph_apply hX_lip hX_bound 0 t α]
    have heq := eq_localLipFlow_of_hasDerivAt hX_lip (t₀ := 0) (ζ := α) (γ := fun _ : ℝ ↦ α)
      continuousOn_const rfl (fun τ _ ↦ by
        have hc0 : X (projIcc 0 1 zero_le_one τ, α) = 0 := by
          simp only [X, hc_A α hα _, zero_mul]
        rw [hc0]
        exact hasDerivAt_const τ α) t
    exact heq.symm
  · intro β hβ t
    rw [show Ψ t (γ 0 / β) = localLipFlow X 0 t (γ 0 / β) from
      localLipFlowHomeomorph_apply hX_lip hX_bound 0 t (γ 0 / β)]
    have hcont : ContinuousOn (fun r : ℝ ↦ γ r / β) (Icc 0 1) :=
      (hγ_diff.continuous.div_const β).continuousOn
    have hinit : (fun r : ℝ ↦ γ r / β) ((0 : I) : ℝ) = γ 0 / β := rfl
    have hderiv : ∀ τ ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ γ r / β)
          (X (projIcc 0 1 zero_le_one τ, (fun r : ℝ ↦ γ r / β) τ)) τ := by
      intro τ hτ
      have hproj : (projIcc 0 1 zero_le_one τ : ℝ) = τ := by
        simp [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hτ)]
      have hX_val : X (projIcc 0 1 zero_le_one τ, γ τ / β) = deriv γ τ / β := by
        dsimp only [X]
        have hc_val : c (projIcc 0 1 zero_le_one τ, γ τ / β) = 1 / β := by
          have h1 := hc_B β hβ (projIcc 0 1 zero_le_one τ)
          rwa [hproj] at h1
        rw [hc_val, hproj, one_div, inv_mul_eq_div]
      rw [hX_val]
      exact (hγ_diff τ).hasDerivAt.div_const β
    exact (eq_localLipFlow_of_hasDerivAt hX_lip hcont hinit hderiv t).symm

end AdaptedCorollary

end Papers.arxiv_2012_14175
