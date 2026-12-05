module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   Himadri Halder, "Bohr radius for certain close-to-convex harmonic mappings", arXiv:2012.06829
   (v1), https://arxiv.org/abs/2012.06829. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.HarmonicMapping.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Close-to-Convex Harmonic Class $\mathcal{P}_{\mathcal{H}}^0(\alpha)$

This module defines the canonical harmonic representation $f = h + \overline{g}$ on the open unit
disk $\mathbb{D} = \mathrm{Metric.ball}\ (0 : \mathbb{C})\ 1$ and the Li–Ponnusamy class
$\mathcal{P}_{\mathcal{H}}^0(\alpha)$ (`0 ≤ α < 1`), and establishes sense-preservation,
harmonicity, univalence, Carathéodory auxiliary functions, derivative distortion, and the
coefficient estimates of Lemma 1.8.

## Main declarations

* `Papers.arxiv_2012_06829.harmonicMap`: canonical harmonic combination $h + \overline{g}$.
* `Papers.arxiv_2012_06829.IsInClassPH0`: membership predicate for
  $\mathcal{P}_{\mathcal{H}}^0(\alpha)$.
* `Papers.arxiv_2012_06829.IsInClassPH0.injOn_ball`: univalence of every
  $f \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$ on $\mathbb{D}$.
* `Papers.arxiv_2012_06829.caratheodoryAux`,
  `Papers.arxiv_2012_06829.IsInClassPH0.isNormalizedCaratheodory_caratheodoryAux`:
  unit-circle Carathéodory auxiliary family.
* `Papers.arxiv_2012_06829.IsInClassPH0.norm_deriv_h_le`,
  `Papers.arxiv_2012_06829.IsInClassPH0.sqrt_abs_complexJacobian_le`: derivative and Jacobian
  distortion bounds.
* `Papers.arxiv_2012_06829.IsInClassPH0.norm_taylorCoeff_add_le`,
  `Papers.arxiv_2012_06829.IsInClassPH0.abs_norm_taylorCoeff_sub_le`,
  `Papers.arxiv_2012_06829.IsInClassPH0.norm_taylorCoeff_h_le`,
  `Papers.arxiv_2012_06829.IsInClassPH0.norm_taylorCoeff_g_le`: coefficient bounds (Lemma 1.8).

## Source correspondence

Compiled source: `Ahamed-Vasu-Himadri-p1_-12-12-2020.tex`
(`arXiv:2012.06829v1`).

* Section 1 (`e-1.11a`, definition of $\mathcal{P}_{\mathcal{H}}^0(\alpha)$):
  `harmonicMap`, `IsInClassPH0`, `IsInClassPH0.hasSum_harmonicMap`,
  `exists_unique_isInClassPH0_of_harmonicOnNhd`.
* Lemma 1.8 (`lem-1.8`): `IsInClassPH0.norm_taylorCoeff_add_le`,
  `IsInClassPH0.abs_norm_taylorCoeff_sub_le`, `IsInClassPH0.norm_taylorCoeff_h_le`.
* Section 6 (derivative bound in proof of `th-2.31`): `IsInClassPH0.norm_deriv_h_le`,
  `IsInClassPH0.sqrt_abs_complexJacobian_le`.

## Formalization Notes

None for the declarations in this module.
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2012_06829

/-! ### Canonical Harmonic Decomposition and Class $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ -/

section ClassDefinition

/-- The planar harmonic combination $f(z) = h(z) + \overline{g(z)}$ of an analytic part `h` and
co-analytic part `g`. -/
def harmonicMap (h g : ℂ → ℂ) (z : ℂ) : ℂ :=
  h z + starRingEnd ℂ (g z)

/-- Definitional expansion of `harmonicMap`. -/
theorem harmonicMap_def (h g : ℂ → ℂ) :
    harmonicMap h g = fun z ↦ h z + starRingEnd ℂ (g z) := by rfl

/-- Evaluation formula for `harmonicMap`. -/
@[simp]
theorem harmonicMap_apply (h g : ℂ → ℂ) (z : ℂ) :
    harmonicMap h g z = h z + starRingEnd ℂ (g z) := by rfl

/-- When the co-analytic part vanishes, `harmonicMap h 0 = h`. -/
@[simp]
theorem harmonicMap_zero_right (h : ℂ → ℂ) : harmonicMap h 0 = h := by
  ext z; simp [harmonicMap_apply]

/-- Membership of the canonical pair `(h, g)` (representing $f = h + \overline{g}$) in the
Li–Ponnusamy class $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ for $0 \le \alpha < 1$: `h` and `g`
are holomorphic on $\mathbb{D} = \mathrm{Metric.ball}\ (0 : \mathbb{C})\ 1$ with
$h(0) = g(0) = g'(0) = 0$, $h'(0) = 1$, and $\mathrm{Re}(h'(z) - \alpha) > |g'(z)|$ for all
$z \in \mathbb{D}$. -/
def IsInClassPH0 (α : ℝ) (h g : ℂ → ℂ) : Prop :=
  0 ≤ α ∧ α < 1 ∧
  DifferentiableOn ℂ h (ball 0 1) ∧
  DifferentiableOn ℂ g (ball 0 1) ∧
  h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
  ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < (deriv h z - (α : ℂ)).re

/-- Definitional expansion of `IsInClassPH0`. -/
theorem isInClassPH0_def (α : ℝ) (h g : ℂ → ℂ) :
    IsInClassPH0 α h g ↔
      0 ≤ α ∧ α < 1 ∧
      DifferentiableOn ℂ h (ball 0 1) ∧
      DifferentiableOn ℂ g (ball 0 1) ∧
      h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < (deriv h z - (α : ℂ)).re := Iff.rfl

/-- Characterization of `IsInClassPH0`. -/
@[simp]
theorem isInClassPH0_iff {α : ℝ} {h g : ℂ → ℂ} :
    IsInClassPH0 α h g ↔
      0 ≤ α ∧ α < 1 ∧
      DifferentiableOn ℂ h (ball 0 1) ∧
      DifferentiableOn ℂ g (ball 0 1) ∧
      h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < (deriv h z - (α : ℂ)).re := Iff.rfl

variable {α : ℝ} {h g : ℂ → ℂ}

/-- Parameter lower bound `0 ≤ α` for `IsInClassPH0 α h g`. -/
theorem IsInClassPH0.alpha_nonneg (hf : IsInClassPH0 α h g) : 0 ≤ α := hf.1

/-- Parameter upper bound `α < 1` for `IsInClassPH0 α h g`. -/
theorem IsInClassPH0.alpha_lt_one (hf : IsInClassPH0 α h g) : α < 1 := hf.2.1

/-- Positivity of `1 - α` for `IsInClassPH0 α h g`. -/
theorem IsInClassPH0.one_sub_alpha_pos (hf : IsInClassPH0 α h g) : 0 < 1 - α :=
  sub_pos.mpr hf.alpha_lt_one

/-- Holomorphicity of the analytic part `h` on `Metric.ball 0 1`. -/
theorem IsInClassPH0.differentiableOn_h (hf : IsInClassPH0 α h g) :
    DifferentiableOn ℂ h (ball 0 1) := hf.2.2.1

/-- Holomorphicity of the co-analytic part `g` on `Metric.ball 0 1`. -/
theorem IsInClassPH0.differentiableOn_g (hf : IsInClassPH0 α h g) :
    DifferentiableOn ℂ g (ball 0 1) := hf.2.2.2.1

/-- Analyticity of `h` on `Metric.ball 0 1`. -/
theorem IsInClassPH0.analyticOnNhd_h (hf : IsInClassPH0 α h g) :
    AnalyticOnNhd ℂ h (ball 0 1) := hf.differentiableOn_h.analyticOnNhd isOpen_ball

/-- Analyticity of `g` on `Metric.ball 0 1`. -/
theorem IsInClassPH0.analyticOnNhd_g (hf : IsInClassPH0 α h g) :
    AnalyticOnNhd ℂ g (ball 0 1) := hf.differentiableOn_g.analyticOnNhd isOpen_ball

/-- Normalization `h 0 = 0`. -/
theorem IsInClassPH0.h_zero (hf : IsInClassPH0 α h g) : h 0 = 0 := hf.2.2.2.2.1

/-- Normalization `deriv h 0 = 1`. -/
theorem IsInClassPH0.deriv_h_zero (hf : IsInClassPH0 α h g) : deriv h 0 = 1 := hf.2.2.2.2.2.1

/-- Normalization `g 0 = 0`. -/
theorem IsInClassPH0.g_zero (hf : IsInClassPH0 α h g) : g 0 = 0 := hf.2.2.2.2.2.2.1

/-- Normalization `deriv g 0 = 0`. -/
theorem IsInClassPH0.deriv_g_zero (hf : IsInClassPH0 α h g) : deriv g 0 = 0 := hf.2.2.2.2.2.2.2.1

/-- Normalization `harmonicMap h g 0 = 0`. -/
theorem IsInClassPH0.harmonicMap_zero (hf : IsInClassPH0 α h g) :
    harmonicMap h g 0 = 0 := by
  simp [harmonicMap_apply, hf.h_zero, hf.g_zero]

/-- Defining derivative inequality `‖deriv g z‖ < (deriv h z - α).re` on `Metric.ball 0 1`. -/
theorem IsInClassPH0.re_deriv_sub_gt_norm_deriv (hf : IsInClassPH0 α h g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ‖deriv g z‖ < (deriv h z - (α : ℂ)).re :=
  hf.2.2.2.2.2.2.2.2 z hz

/-- Every member of $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ satisfies
`α < (deriv h z).re` on `Metric.ball 0 1`. -/
theorem IsInClassPH0.alpha_lt_re_deriv_h (hf : IsInClassPH0 α h g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : α < (deriv h z).re := by
  have h1 := hf.re_deriv_sub_gt_norm_deriv hz
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  linarith [norm_nonneg (deriv g z)]

/-- Every member of $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ has `taylorCoeffAtZero h 0 = 0`. -/
theorem IsInClassPH0.taylorCoeffAtZero_h_zero (hf : IsInClassPH0 α h g) :
    Complex.taylorCoeffAtZero h 0 = 0 := by
  rw [Complex.taylorCoeffAtZero_zero, hf.h_zero]

/-- Every member of $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ has `taylorCoeffAtZero h 1 = 1`. -/
theorem IsInClassPH0.taylorCoeffAtZero_h_one (hf : IsInClassPH0 α h g) :
    Complex.taylorCoeffAtZero h 1 = 1 := by
  rw [Complex.taylorCoeffAtZero_one, hf.deriv_h_zero]

/-- Every member of $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ has `taylorCoeffAtZero g 0 = 0`. -/
theorem IsInClassPH0.taylorCoeffAtZero_g_zero (hf : IsInClassPH0 α h g) :
    Complex.taylorCoeffAtZero g 0 = 0 := by
  rw [Complex.taylorCoeffAtZero_zero, hf.g_zero]

/-- Every member of $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ has `taylorCoeffAtZero g 1 = 0`. -/
theorem IsInClassPH0.taylorCoeffAtZero_g_one (hf : IsInClassPH0 α h g) :
    Complex.taylorCoeffAtZero g 1 = 0 := by
  rw [Complex.taylorCoeffAtZero_one, hf.deriv_g_zero]

/-- Every mapping in $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ is harmonic on `Metric.ball 0 1`. -/
theorem IsInClassPH0.harmonicOnNhd (hf : IsInClassPH0 α h g) :
    InnerProductSpace.HarmonicOnNhd (harmonicMap h g) (ball 0 1) := by
  rw [harmonicMap_def]
  exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hf.analyticOnNhd_h hf.analyticOnNhd_g

/-- Every mapping in $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ is sense-preserving on
`Metric.ball 0 1`. -/
theorem IsInClassPH0.isSensePreservingOn (hf : IsInClassPH0 α h g) :
    Complex.IsSensePreservingOn (harmonicMap h g) (ball 0 1) := by
  rw [harmonicMap_def, Complex.isSensePreservingOn_add_conj_iff
    (fun z hz ↦ hf.differentiableOn_h.differentiableAt (isOpen_ball.mem_nhds hz))
    (fun z hz ↦ hf.differentiableOn_g.differentiableAt (isOpen_ball.mem_nhds hz))]
  intro z hz
  have h1 := hf.re_deriv_sub_gt_norm_deriv hz
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  have h2 : (deriv h z).re ≤ ‖deriv h z‖ := Complex.re_le_norm (deriv h z)
  linarith [hf.alpha_nonneg]

/-- Every mapping in $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ has strictly positive complex Jacobian
on `Metric.ball 0 1`. -/
theorem IsInClassPH0.complexJacobian_pos (hf : IsInClassPH0 α h g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : 0 < Complex.complexJacobian (harmonicMap h g) z :=
  (Complex.isSensePreservingOn_iff_complexJacobian_pos.mp hf.isSensePreservingOn) z hz

/-- Continuity of `harmonicMap h g` on `Metric.ball 0 1`. -/
theorem IsInClassPH0.continuousOn_harmonicMap (hf : IsInClassPH0 α h g) :
    ContinuousOn (harmonicMap h g) (ball 0 1) := by
  rw [harmonicMap_def]
  exact hf.differentiableOn_h.continuousOn.add
    (Complex.continuous_conj.comp_continuousOn hf.differentiableOn_g.continuousOn)

/-- Power-series representation $f(z) = z + \sum_{n=2}^{\infty} (a_n z^n + \overline{b_n z^n})$
on `Metric.ball 0 1` for every $f \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$. -/
theorem IsInClassPH0.hasSum_harmonicMap (hf : IsInClassPH0 α h g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ Complex.taylorCoeffAtZero h (n + 2) * z ^ (n + 2) +
        starRingEnd ℂ (Complex.taylorCoeffAtZero g (n + 2) * z ^ (n + 2)))
      (harmonicMap h g z - z) := by
  have hh := (hasSum_nat_add_iff' 2).mpr (Complex.hasSum_taylorCoeffAtZero_mul_pow
    hf.differentiableOn_h hz)
  have hg := (hasSum_nat_add_iff' 2).mpr (Complex.hasSum_taylorCoeffAtZero_mul_pow
    hf.differentiableOn_g hz)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hf.taylorCoeffAtZero_h_zero, hf.taylorCoeffAtZero_h_one,
    hf.taylorCoeffAtZero_g_zero, hf.taylorCoeffAtZero_g_one,
    zero_mul, one_mul, pow_one, sub_zero] at hh hg
  have hg_conj : HasSum (fun n : ℕ ↦ starRingEnd ℂ (Complex.taylorCoeffAtZero g (n + 2) *
      z ^ (n + 2))) (starRingEnd ℂ (g z)) :=
    hg.map (starRingEnd ℂ) Complex.continuous_conj
  have hadd := hh.add hg_conj
  convert hadd using 1
  simp only [harmonicMap_apply]; ring

/-- Any harmonic function $f$ on `Metric.ball 0 1` satisfying the Wirtinger normalization and
differential inequality of $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ admits a canonical decomposition
$f = h + \overline{g}$ on `Metric.ball 0 1` with `IsInClassPH0 α h g`, unique on
`Metric.ball 0 1`. -/
theorem exists_unique_isInClassPH0_of_harmonicOnNhd {α : ℝ} {f : ℂ → ℂ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hfh : InnerProductSpace.HarmonicOnNhd f (ball 0 1))
    (hf0 : f 0 = 0) (hfz : Complex.planarWirtingerDeriv f 0 = 1)
    (hfzb : Complex.planarWirtingerDerivBar f 0 = 0)
    (hineq : ∀ z ∈ ball (0 : ℂ) 1,
      ‖Complex.planarWirtingerDerivBar f z‖ < (Complex.planarWirtingerDeriv f z - (α : ℂ)).re) :
    (∃ h g : ℂ → ℂ, IsInClassPH0 α h g ∧ EqOn f (harmonicMap h g) (ball 0 1)) ∧
    ∀ h₁ g₁ h₂ g₂ : ℂ → ℂ, IsInClassPH0 α h₁ g₁ → IsInClassPH0 α h₂ g₂ →
      EqOn f (harmonicMap h₁ g₁) (ball 0 1) → EqOn f (harmonicMap h₂ g₂) (ball 0 1) →
      EqOn h₁ h₂ (ball 0 1) ∧ EqOn g₁ g₂ (ball 0 1) := by
  constructor
  · obtain ⟨h, g, hh, hg, hg0, hfg⟩ :=
      Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hfh
    have heq : EqOn f (harmonicMap h g) (ball 0 1) := fun z hz ↦ hfg z hz
    have hw : ∀ z ∈ ball (0 : ℂ) 1,
        Complex.planarWirtingerDeriv f z = deriv h z ∧
        Complex.planarWirtingerDerivBar f z = starRingEnd ℂ (deriv g z) := by
      intro z hz
      have hev : f =ᶠ[𝓝 z] harmonicMap h g := eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq
      have hhd : DifferentiableAt ℂ h z := (hh z hz).differentiableAt
      have hgd : DifferentiableAt ℂ g z := (hg z hz).differentiableAt
      have h1 : Complex.planarWirtingerDeriv f z =
          Complex.planarWirtingerDeriv (harmonicMap h g) z := hev.planarWirtingerDeriv
      have h2 : Complex.planarWirtingerDerivBar f z =
          Complex.planarWirtingerDerivBar (harmonicMap h g) z := hev.planarWirtingerDerivBar
      rw [h1, h2, harmonicMap_def, Complex.planarWirtingerDeriv_add_conj hhd hgd,
        Complex.planarWirtingerDerivBar_add_conj hhd hgd]
      exact ⟨rfl, rfl⟩
    have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hh0 : h 0 = 0 := by
      have := hfg 0 h0mem; rw [hf0, hg0, map_zero, add_zero] at this; exact this.symm
    have hdh0 : deriv h 0 = 1 := by rw [← (hw 0 h0mem).1, hfz]
    have hdg0 : deriv g 0 = 0 := by
      have := (hw 0 h0mem).2; rw [hfzb] at this
      exact (starRingEnd ℂ).injective (by rw [map_zero]; exact this.symm)
    refine ⟨h, g, ⟨hα0, hα1, hh.differentiableOn, hg.differentiableOn, hh0, hdh0, hg0, hdg0,
      fun z hz ↦ ?_⟩, heq⟩
    have hbound := hineq z hz
    rw [(hw z hz).1, (hw z hz).2, Complex.norm_conj] at hbound
    exact hbound
  · intro h₁ g₁ h₂ g₂ hf₁ hf₂ heq₁ heq₂
    refine Complex.eqOn_of_add_conj_eqOn_ball zero_lt_one hf₁.analyticOnNhd_h hf₁.analyticOnNhd_g
      hf₂.analyticOnNhd_h hf₂.analyticOnNhd_g (by rw [hf₁.g_zero, hf₂.g_zero]) fun z hz ↦ ?_
    exact (heq₁ hz).symm.trans (heq₂ hz)

end ClassDefinition

/-! ### Univalence, Carathéodory Family, and Coefficient Bounds (Lemma 1.8) -/

section CaratheodoryAndCoeffs

variable {α : ℝ} {h g : ℂ → ℂ}

/-- Radial-segment integral identity for the difference of a harmonic mapping `harmonicMap h g`
on `Metric.ball 0 1`. -/
theorem IsInClassPH0.harmonicMap_sub_eq_segment_integral (hf : IsInClassPH0 α h g)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    harmonicMap h g z₂ - harmonicMap h g z₁ =
      ∫ t in (0 : ℝ)..1,
        (deriv h (z₁ + (t : ℂ) * (z₂ - z₁)) * (z₂ - z₁) +
          starRingEnd ℂ (deriv g (z₁ + (t : ℂ) * (z₂ - z₁)) * (z₂ - z₁))) := by
  have hseg : ∀ t ∈ uIcc (0 : ℝ) 1, z₁ + (t : ℂ) * (z₂ - z₁) ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hconv := convex_ball (0 : ℂ) 1 hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    convert hconv using 1
    simp only [Complex.real_smul]; push_cast; ring
  let γ : ℝ → ℂ := fun t ↦ z₁ + (t : ℂ) * (z₂ - z₁)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (z₂ - z₁) t := fun t ↦ by
    have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z₂ - z₁)).const_add z₁
    simpa [γ] using this
  have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ harmonicMap h g (γ s))
        (deriv h (γ t) * (z₂ - z₁) + starRingEnd ℂ (deriv g (γ t) * (z₂ - z₁))) t := by
    intro t ht
    have hh_at : HasDerivAt h (deriv h (γ t)) (γ t) :=
      (hf.differentiableOn_h.differentiableAt (isOpen_ball.mem_nhds (hseg t ht))).hasDerivAt
    have hg_at : HasDerivAt g (deriv g (γ t)) (γ t) :=
      (hf.differentiableOn_g.differentiableAt (isOpen_ball.mem_nhds (hseg t ht))).hasDerivAt
    have hcomp_h : HasDerivAt (fun s : ℝ ↦ h (γ s)) (deriv h (γ t) * (z₂ - z₁)) t :=
      ((hh_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγ_deriv t)).congr_deriv
        (by simp [mul_comm])
    have hcomp_g : HasDerivAt (fun s : ℝ ↦ g (γ s)) (deriv g (γ t) * (z₂ - z₁)) t :=
      ((hg_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγ_deriv t)).congr_deriv
        (by simp [mul_comm])
    have hcomp_gc : HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (g (γ s)))
        (starRingEnd ℂ (deriv g (γ t) * (z₂ - z₁))) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hcomp_g
    exact hcomp_h.add hcomp_gc
  have hcont_γ : ContinuousOn γ (uIcc 0 1) := by
    fun_prop
  have hcont_int : ContinuousOn (fun t : ℝ ↦
      deriv h (γ t) * (z₂ - z₁) + starRingEnd ℂ (deriv g (γ t) * (z₂ - z₁))) (uIcc 0 1) := by
    have hch : ContinuousOn (deriv h ∘ γ) (uIcc 0 1) :=
      hf.analyticOnNhd_h.deriv.continuousOn.comp hcont_γ hseg
    have hcg : ContinuousOn (deriv g ∘ γ) (uIcc 0 1) :=
      hf.analyticOnNhd_g.deriv.continuousOn.comp hcont_γ hseg
    exact (hch.mul continuousOn_const).add
      (Complex.continuous_conj.comp_continuousOn (hcg.mul continuousOn_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont_int.intervalIntegrable)
  simpa [γ] using hftc.symm

/-- Every mapping in $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ is univalent (injective) on
`Metric.ball 0 1`. -/
theorem IsInClassPH0.injOn_ball (hf : IsInClassPH0 α h g) :
    InjOn (harmonicMap h g) (ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  by_contra hne
  have hw : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let u : ℂ := starRingEnd ℂ (z₂ - z₁) / (z₂ - z₁)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hw)]
  have hint := hf.harmonicMap_sub_eq_segment_integral hz₁ hz₂
  have hdiv : (harmonicMap h g z₂ - harmonicMap h g z₁) / (z₂ - z₁) =
      ∫ t in (0 : ℝ)..1,
        (deriv h (z₁ + (t : ℂ) * (z₂ - z₁)) +
          u * starRingEnd ℂ (deriv g (z₁ + (t : ℂ) * (z₂ - z₁)))) := by
    rw [hint, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [map_mul, u]
    field_simp [hw]
  have hre : ((harmonicMap h g z₂ - harmonicMap h g z₁) / (z₂ - z₁)).re =
      ∫ t in (0 : ℝ)..1,
        (deriv h (z₁ + (t : ℂ) * (z₂ - z₁)) +
          u * starRingEnd ℂ (deriv g (z₁ + (t : ℂ) * (z₂ - z₁)))).re := by
    rw [hdiv]
    have hseg : ∀ t ∈ uIcc (0 : ℝ) 1, z₁ + (t : ℂ) * (z₂ - z₁) ∈ ball (0 : ℂ) 1 := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      convert convex_ball (0 : ℂ) 1 hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (by ring) using 1
      simp only [Complex.real_smul]; push_cast; ring
    have hcont : ContinuousOn (fun t : ℝ ↦
        deriv h (z₁ + (t : ℂ) * (z₂ - z₁)) +
          u * starRingEnd ℂ (deriv g (z₁ + (t : ℂ) * (z₂ - z₁)))) (uIcc 0 1) := by
      have hγ : ContinuousOn (fun t : ℝ ↦ z₁ + (t : ℂ) * (z₂ - z₁)) (uIcc 0 1) := by fun_prop
      exact (hf.analyticOnNhd_h.deriv.continuousOn.comp hγ hseg).add
        (continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn
          (hf.analyticOnNhd_g.deriv.continuousOn.comp hγ hseg)))
    exact (Complex.reCLM.intervalIntegral_comp_comm hcont.intervalIntegrable).symm
  have hpos : 0 < ∫ t in (0 : ℝ)..1,
      (deriv h (z₁ + (t : ℂ) * (z₂ - z₁)) +
        u * starRingEnd ℂ (deriv g (z₁ + (t : ℂ) * (z₂ - z₁)))).re := by
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z₁ + (t : ℂ) * (z₂ - z₁) ∈ ball (0 : ℂ) 1 := by
      intro t ht
      convert convex_ball (0 : ℂ) 1 hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (by ring) using 1
      simp only [Complex.real_smul]; push_cast; ring
    have hcont_re : ContinuousOn (fun t : ℝ ↦
        (deriv h (z₁ + (t : ℂ) * (z₂ - z₁)) +
          u * starRingEnd ℂ (deriv g (z₁ + (t : ℂ) * (z₂ - z₁)))).re) (Icc 0 1) := by
      have hγ : ContinuousOn (fun t : ℝ ↦ z₁ + (t : ℂ) * (z₂ - z₁)) (Icc 0 1) := by fun_prop
      exact Complex.continuous_re.comp_continuousOn
        ((hf.analyticOnNhd_h.deriv.continuousOn.comp hγ hseg).add
          (continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn
            (hf.analyticOnNhd_g.deriv.continuousOn.comp hγ hseg))))
    refine intervalIntegral.integral_pos zero_lt_one hcont_re (fun t ht ↦ ?_)
      ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    · have h1 := hf.re_deriv_sub_gt_norm_deriv (hseg t ⟨ht.1.le, ht.2⟩)
      rw [Complex.sub_re, Complex.ofReal_re] at h1
      have h2 : -(‖deriv g (z₁ + (t : ℂ) * (z₂ - z₁))‖) ≤
          (u * starRingEnd ℂ (deriv g (z₁ + (t : ℂ) * (z₂ - z₁)))).re := by
        have habs := Complex.abs_re_le_norm
          (u * starRingEnd ℂ (deriv g (z₁ + (t : ℂ) * (z₂ - z₁))))
        rw [norm_mul, hu_norm, one_mul, Complex.norm_conj] at habs
        linarith [(abs_le.mp habs).1]
      rw [Complex.add_re]; linarith [hf.alpha_nonneg]
    · have h1 := hf.re_deriv_sub_gt_norm_deriv (hseg 0 ⟨le_rfl, zero_le_one⟩)
      rw [Complex.sub_re, Complex.ofReal_re] at h1
      have h2 : -(‖deriv g (z₁ + ((0 : ℝ) : ℂ) * (z₂ - z₁))‖) ≤
          (u * starRingEnd ℂ (deriv g (z₁ + ((0 : ℝ) : ℂ) * (z₂ - z₁)))).re := by
        have habs := Complex.abs_re_le_norm
          (u * starRingEnd ℂ (deriv g (z₁ + ((0 : ℝ) : ℂ) * (z₂ - z₁))))
        rw [norm_mul, hu_norm, one_mul, Complex.norm_conj] at habs
        linarith [(abs_le.mp habs).1]
      rw [Complex.add_re]; linarith [hf.alpha_nonneg]
  rw [← hre, heq, sub_self, zero_div, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Auxiliary normalized Carathéodory function
$p_\lambda(z) = (h'(z) + \lambda g'(z) - \alpha) / (1 - \alpha)$ associated with
$f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$ and $|\lambda| \le 1$. -/
noncomputable def caratheodoryAux (α : ℝ) (h g : ℂ → ℂ) (lam : ℂ) (z : ℂ) : ℂ :=
  (deriv h z + lam * deriv g z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)

/-- Definitional expansion of `caratheodoryAux`. -/
theorem caratheodoryAux_def (α : ℝ) (h g : ℂ → ℂ) (lam : ℂ) :
    caratheodoryAux α h g lam =
      fun z ↦ (deriv h z + lam * deriv g z - (α : ℂ)) / ((1 - α : ℝ) : ℂ) := by rfl

/-- Evaluation formula for `caratheodoryAux`. -/
@[simp]
theorem caratheodoryAux_apply (α : ℝ) (h g : ℂ → ℂ) (lam z : ℂ) :
    caratheodoryAux α h g lam z =
      (deriv h z + lam * deriv g z - (α : ℂ)) / ((1 - α : ℝ) : ℂ) := by rfl

/-- For every $f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$ and every
`lam : ℂ` with `‖lam‖ ≤ 1`, `caratheodoryAux α h g lam` belongs to the normalized Carathéodory
class `Complex.IsNormalizedCaratheodory`. -/
theorem IsInClassPH0.isNormalizedCaratheodory_caratheodoryAux (hf : IsInClassPH0 α h g)
    {lam : ℂ} (hlam : ‖lam‖ ≤ 1) :
    Complex.IsNormalizedCaratheodory (caratheodoryAux α h g lam) := by
  have h1a : 0 < 1 - α := hf.one_sub_alpha_pos
  have h1a_c : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1a.ne'
  rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hdh : DifferentiableOn ℂ (deriv h) (ball 0 1) :=
      hf.analyticOnNhd_h.deriv.differentiableOn
    have hdg : DifferentiableOn ℂ (deriv g) (ball 0 1) :=
      hf.analyticOnNhd_g.deriv.differentiableOn
    exact ((hdh.add (hdg.const_mul lam)).sub (differentiableOn_const _)).div_const _
  · intro z hz
    rw [caratheodoryAux_apply, Complex.div_ofReal_re]
    refine div_nonneg ?_ h1a.le
    have h1 := hf.re_deriv_sub_gt_norm_deriv hz
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have h2 : -(‖deriv g z‖) ≤ (lam * deriv g z).re := by
      have habs := Complex.abs_re_le_norm (lam * deriv g z)
      rw [norm_mul] at habs
      have hle : ‖lam‖ * ‖deriv g z‖ ≤ ‖deriv g z‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hlam
      linarith [(abs_le.mp habs).1]
    rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    linarith
  · rw [caratheodoryAux_apply, hf.deriv_h_zero, hf.deriv_g_zero, mul_zero, add_zero,
      show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; rfl, div_self h1a_c]

/-- Derivative upper bound $|h'(z)| \le \alpha + (1 - \alpha)\frac{1 + |z|}{1 - |z|}$ for
$f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$ and $z \in \mathbb{D}$. -/
theorem IsInClassPH0.norm_deriv_h_le (hf : IsInClassPH0 α h g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv h z‖ ≤ α + (1 - α) * ((1 + ‖z‖) / (1 - ‖z‖)) := by
  have hp := hf.isNormalizedCaratheodory_caratheodoryAux (lam := 0) (by simp)
  have hnorm := hp.norm_le_one_add_div_one_sub hz
  have h1a : 0 < 1 - α := hf.one_sub_alpha_pos
  have h1a_c : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1a.ne'
  have hdecomp : deriv h z = (α : ℂ) + ((1 - α : ℝ) : ℂ) * caratheodoryAux α h g 0 z := by
    rw [caratheodoryAux_apply, zero_mul, add_zero, mul_div_cancel₀ _ h1a_c]; ring
  calc ‖deriv h z‖
      = ‖(α : ℂ) + ((1 - α : ℝ) : ℂ) * caratheodoryAux α h g 0 z‖ := by rw [hdecomp]
    _ ≤ ‖(α : ℂ)‖ + ‖((1 - α : ℝ) : ℂ) * caratheodoryAux α h g 0 z‖ := norm_add_le _ _
    _ = α + (1 - α) * ‖caratheodoryAux α h g 0 z‖ := by
        rw [Complex.norm_of_nonneg hf.alpha_nonneg, norm_mul, Complex.norm_of_nonneg h1a.le]
    _ ≤ α + (1 - α) * ((1 + ‖z‖) / (1 - ‖z‖)) := by
        gcongr

/-- Square-root Jacobian upper bound
$\sqrt{|J_f(z)|} \le \alpha + (1 - \alpha)\frac{1 + |z|}{1 - |z|}$
for $f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$ and $z \in \mathbb{D}$. -/
theorem IsInClassPH0.sqrt_abs_complexJacobian_le (hf : IsInClassPH0 α h g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    Real.sqrt |Complex.complexJacobian (harmonicMap h g) z| ≤
      α + (1 - α) * ((1 + ‖z‖) / (1 - ‖z‖)) := by
  have hJpos := hf.complexJacobian_pos hz
  have hJeq : Complex.complexJacobian (harmonicMap h g) z = ‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2 := by
    rw [harmonicMap_def]
    exact Complex.complexJacobian_add_conj
      (hf.differentiableOn_h.differentiableAt (isOpen_ball.mem_nhds hz))
      (hf.differentiableOn_g.differentiableAt (isOpen_ball.mem_nhds hz))
  have hle : |Complex.complexJacobian (harmonicMap h g) z| ≤ ‖deriv h z‖ ^ 2 := by
    rw [abs_of_pos hJpos, hJeq]
    linarith [sq_nonneg ‖deriv g z‖]
  calc Real.sqrt |Complex.complexJacobian (harmonicMap h g) z|
      ≤ Real.sqrt (‖deriv h z‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = ‖deriv h z‖ := Real.sqrt_sq (norm_nonneg _)
    _ ≤ α + (1 - α) * ((1 + ‖z‖) / (1 - ‖z‖)) := hf.norm_deriv_h_le hz

private lemma taylorCoeffAtZero_caratheodoryAux (hf : IsInClassPH0 α h g)
    (lam : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    iteratedDeriv (n - 1) (caratheodoryAux α h g lam) 0 / ((n - 1).factorial : ℂ) =
      (n : ℂ) * (Complex.taylorCoeffAtZero h n + lam * Complex.taylorCoeffAtZero g n) /
        ((1 - α : ℝ) : ℂ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  have hhd : DifferentiableOn ℂ (deriv h) (ball 0 1) := hf.analyticOnNhd_h.deriv.differentiableOn
  have hgd : DifferentiableOn ℂ (deriv g) (ball 0 1) := hf.analyticOnNhd_g.deriv.differentiableOn
  have hcoeff_eq : Complex.taylorCoeffAtZero (caratheodoryAux α h g lam) (k + 1) =
      ((k + 2 : ℂ) * (Complex.taylorCoeffAtZero h (k + 2) +
        lam * Complex.taylorCoeffAtZero g (k + 2))) / ((1 - α : ℝ) : ℂ) := by
    have hsum : ∀ z ∈ ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦
          ((Complex.taylorCoeffAtZero (deriv h) m +
            lam * Complex.taylorCoeffAtZero (deriv g) m -
            (if m = 0 then (α : ℂ) else 0)) / ((1 - α : ℝ) : ℂ)) * z ^ m)
          (caratheodoryAux α h g lam z) := by
      intro z hz
      have sh := Complex.hasSum_taylorCoeffAtZero_mul_pow hhd hz
      have sg := (Complex.hasSum_taylorCoeffAtZero_mul_pow hgd hz).mul_left lam
      have sc : HasSum (fun m : ℕ ↦ (if m = 0 then (α : ℂ) else 0) * z ^ m) (α : ℂ) := by
        refine (hasSum_ite_eq 0 (α : ℂ)).congr_fun fun m ↦ ?_
        by_cases hm : m = 0 <;> simp [hm]
      have scomb := ((sh.add sg).sub sc).div_const ((1 - α : ℝ) : ℂ)
      exact scomb.congr_fun fun m ↦ by ring
    let c : ℕ → ℂ := fun m ↦ (Complex.taylorCoeffAtZero (deriv h) m +
      lam * Complex.taylorCoeffAtZero (deriv g) m -
      (if m = 0 then (α : ℂ) else 0)) / ((1 - α : ℝ) : ℂ)
    have hp : HasFPowerSeriesAt (caratheodoryAux α h g lam)
        (FormalMultilinearSeries.ofScalars ℂ c) 0 :=
      hasFPowerSeriesAt_iff.mpr <| eventually_of_mem (ball_mem_nhds 0 zero_lt_one) fun z hz ↦ by
        rw [zero_add]; exact (hsum z hz).congr_fun fun m ↦ by simp [c, mul_comm]
    have hc_eq := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff (k + 1))
      (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)
    have htc : Complex.taylorCoeffAtZero (caratheodoryAux α h g lam) (k + 1) = c (k + 1) := by
      simpa [Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using hc_eq
    rw [htc]
    simp only [c, Nat.succ_ne_zero, ↓reduceIte, sub_zero,
      Complex.taylorCoeffAtZero_deriv hf.differentiableOn_h,
      Complex.taylorCoeffAtZero_deriv hf.differentiableOn_g]
    push_cast; ring
  rw [Complex.taylorCoeffAtZero_def] at hcoeff_eq
  simpa [div_eq_inv_mul, mul_comm, Nat.add_sub_cancel] using hcoeff_eq

/-- Sum-of-moduli coefficient bound for $f = h + \overline{g} \in
\mathcal{P}_{\mathcal{H}}^0(\alpha)$ and $n \ge 2$:
$|a_n| + |b_n| \le \frac{2(1-\alpha)}{n}$. -/
theorem IsInClassPH0.norm_taylorCoeff_add_le (hf : IsInClassPH0 α h g) {n : ℕ} (hn : 2 ≤ n) :
    ‖Complex.taylorCoeffAtZero h n‖ + ‖Complex.taylorCoeffAtZero g n‖ ≤
      2 * (1 - α) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1a : 0 < 1 - α := hf.one_sub_alpha_pos
  have hbound : ∀ lam : ℂ, ‖lam‖ ≤ 1 →
      ‖Complex.taylorCoeffAtZero h n + lam * Complex.taylorCoeffAtZero g n‖ ≤
        2 * (1 - α) / (n : ℝ) := by
    intro lam hlam
    have hcar :=
      (hf.isNormalizedCaratheodory_caratheodoryAux hlam).norm_iteratedDeriv_zero_div_factorial_le
        (n := n - 1) (by omega)
    rw [taylorCoeffAtZero_caratheodoryAux hf lam hn, norm_div, norm_mul,
      Complex.norm_natCast, Complex.norm_of_nonneg h1a.le] at hcar
    rw [div_le_iff₀ h1a] at hcar
    rw [le_div_iff₀ hn_pos]
    linarith
  set a := Complex.taylorCoeffAtZero h n
  set b := Complex.taylorCoeffAtZero g n
  by_cases ha : a = 0
  · simpa [ha] using hbound 1 (by simp)
  · by_cases hb : b = 0
    · simpa [hb] using hbound 1 (by simp)
    · let lam : ℂ := (a / ‖a‖) * (starRingEnd ℂ b / ‖b‖)
      have hlam_norm : ‖lam‖ = 1 := by
        rw [norm_mul, norm_div, norm_div, Complex.norm_conj,
          Complex.norm_of_nonneg (norm_nonneg a), Complex.norm_of_nonneg (norm_nonneg b),
          div_self (norm_ne_zero_iff.mpr ha), div_self (norm_ne_zero_iff.mpr hb), one_mul]
      have halign : a + lam * b = (a / ‖a‖) * ((‖a‖ + ‖b‖ : ℝ) : ℂ) := by
        have hbn : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
        have han : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
        have hbb : starRingEnd ℂ b * b = ((‖b‖ : ℝ) : ℂ) ^ 2 := by
          rw [Complex.conj_mul', sq]
        calc a + lam * b
            = a + (a / ‖a‖) * ((starRingEnd ℂ b * b) / ‖b‖) := by simp [lam]; ring
          _ = a + (a / ‖a‖) * ((‖b‖ : ℝ) : ℂ) := by
              rw [hbb, sq, mul_div_cancel_right₀ _ hbn]
          _ = (a / ‖a‖) * ((‖a‖ + ‖b‖ : ℝ) : ℂ) := by
              push_cast; field_simp [han]
      have hnorm_eq : ‖a + lam * b‖ = ‖a‖ + ‖b‖ := by
        rw [halign, norm_mul, norm_div, Complex.norm_of_nonneg (norm_nonneg a),
          div_self (norm_ne_zero_iff.mpr ha), one_mul,
          Complex.norm_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
      rw [← hnorm_eq]
      exact hbound lam hlam_norm.le

/-- Difference-of-moduli coefficient bound for $f = h + \overline{g} \in
\mathcal{P}_{\mathcal{H}}^0(\alpha)$ and $n \ge 2$:
$||a_n| - |b_n|| \le \frac{2(1-\alpha)}{n}$. -/
theorem IsInClassPH0.abs_norm_taylorCoeff_sub_le (hf : IsInClassPH0 α h g) {n : ℕ}
    (hn : 2 ≤ n) :
    |‖Complex.taylorCoeffAtZero h n‖ - ‖Complex.taylorCoeffAtZero g n‖| ≤
      2 * (1 - α) / (n : ℝ) := by
  have h1 := hf.norm_taylorCoeff_add_le hn
  rw [abs_le]
  constructor <;> linarith [norm_nonneg (Complex.taylorCoeffAtZero h n),
    norm_nonneg (Complex.taylorCoeffAtZero g n)]

/-- Analytic coefficient bound for $f = h + \overline{g} \in
\mathcal{P}_{\mathcal{H}}^0(\alpha)$ and $n \ge 2$:
$|a_n| \le \frac{2(1-\alpha)}{n}$. -/
theorem IsInClassPH0.norm_taylorCoeff_h_le (hf : IsInClassPH0 α h g) {n : ℕ} (hn : 2 ≤ n) :
    ‖Complex.taylorCoeffAtZero h n‖ ≤ 2 * (1 - α) / (n : ℝ) := by
  linarith [hf.norm_taylorCoeff_add_le hn, norm_nonneg (Complex.taylorCoeffAtZero g n)]

/-- Co-analytic coefficient bound $|b_n| \le \frac{2(1-\alpha)}{n}$ for $n \ge 2$. -/
theorem IsInClassPH0.norm_taylorCoeff_g_le (hf : IsInClassPH0 α h g) {n : ℕ} (hn : 2 ≤ n) :
    ‖Complex.taylorCoeffAtZero g n‖ ≤ 2 * (1 - α) / (n : ℝ) := by
  linarith [hf.norm_taylorCoeff_add_le hn, norm_nonneg (Complex.taylorCoeffAtZero h n)]

end CaratheodoryAndCoeffs

end Papers.arxiv_2012_06829
