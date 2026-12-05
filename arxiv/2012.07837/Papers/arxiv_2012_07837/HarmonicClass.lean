module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   Himadri Halder, "Improved Bohr inequalities for certain class of harmonic univalent
   functions", arXiv:2012.07837, https://arxiv.org/abs/2012.07837v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import PaperLib.Analysis.HarmonicMapping.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Normalized Harmonic Mappings, Canonical Decomposition, and Class $\mathcal{P}_{\mathcal{H}}^0(M)$

This module defines the normalized planar harmonic mapping classes $\mathcal{H}$ and
$\mathcal{H}_0$ on `Metric.ball (0 : ℂ) 1`, extracts the canonical holomorphic/co-analytic
decomposition $f = h + \overline{g}$ ($g(0) = 0$) and Maclaurin coefficients $a_n, b_n$, and
defines the Ghosh–Vasudevarao harmonic class $\mathcal{P}_{\mathcal{H}}^0(M)$ (`0 < M`) together
with its decomposition equivalence, radial summability bounds, and explicit holomorphic and
non-holomorphic inhabitants.

## Main declarations

* `Papers.arxiv_2012_07837.IsNormalizedHarmonic`,
  `Papers.arxiv_2012_07837.IsNormalizedHarmonicZero`,
  `Papers.arxiv_2012_07837.analyticPart`,
  `Papers.arxiv_2012_07837.coanalyticPart`,
  `Papers.arxiv_2012_07837.analyticCoeff`,
  `Papers.arxiv_2012_07837.coanalyticCoeff`: normalized harmonic classes $\mathcal{H}$ and
  $\mathcal{H}_0$, canonical decomposition $f = h + \overline{g}$, and Maclaurin coefficients.
* `Papers.arxiv_2012_07837.IsInHarmonicClassP0`: the Ghosh–Vasudevarao class
  $\mathcal{P}_{\mathcal{H}}^0(M)$, with explicit decomposition equivalence and nontrivial
  holomorphic and non-holomorphic inhabitants.

## Source correspondence

In `Ahamed-Allu-Halder-P2.tex`:
* Abstract &  (lines 270–274, 301–306): `IsNormalizedHarmonic`,
  `IsNormalizedHarmonicZero`, `analyticPart`, `coanalyticPart`, `analyticCoeff`, `coanalyticCoeff`,
  `IsInHarmonicClassP0`.

## Formalization Notes

None in the definitions formalized here; see `Papers/arxiv_2012_07837/HarmonicEstimates.lean` and
`README.md#formalization-notes` for errata in later sections.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2012_07837

/-! ### Section 1: Normalized Harmonic Classes and Canonical Decomposition -/

/-- Class $\mathcal{H}$ of planar harmonic mappings `f : ℂ → ℂ` on the open unit disc
`Metric.ball (0 : ℂ) 1` normalized by `f 0 = 0` and `∂_z f(0) = 1`. -/
def IsNormalizedHarmonic (f : ℂ → ℂ) : Prop :=
  HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ f 0 = 0 ∧ Complex.planarWirtingerDeriv f 0 = 1

/-- Definitional expansion of `IsNormalizedHarmonic`. -/
theorem isNormalizedHarmonic_def (f : ℂ → ℂ) :
    IsNormalizedHarmonic f =
      (HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ f 0 = 0 ∧ Complex.planarWirtingerDeriv f 0 = 1) := rfl

/-- Pointwise characterization of `IsNormalizedHarmonic`. -/
@[simp, grind =]
theorem isNormalizedHarmonic_iff {f : ℂ → ℂ} :
    IsNormalizedHarmonic f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ f 0 = 0 ∧ Complex.planarWirtingerDeriv f 0 = 1 :=
  Iff.rfl

/-- Class $\mathcal{H}_0$ of normalized planar harmonic mappings on `Metric.ball (0 : ℂ) 1`
satisfying the additional normalization `∂_{\bar z} f(0) = 0`. -/
def IsNormalizedHarmonicZero (f : ℂ → ℂ) : Prop :=
  IsNormalizedHarmonic f ∧ Complex.planarWirtingerDerivBar f 0 = 0

/-- Definitional expansion of `IsNormalizedHarmonicZero`. -/
theorem isNormalizedHarmonicZero_def (f : ℂ → ℂ) :
    IsNormalizedHarmonicZero f =
      (IsNormalizedHarmonic f ∧ Complex.planarWirtingerDerivBar f 0 = 0) := rfl

/-- Pointwise characterization of `IsNormalizedHarmonicZero`. -/
@[simp, grind =]
theorem isNormalizedHarmonicZero_iff {f : ℂ → ℂ} :
    IsNormalizedHarmonicZero f ↔
      IsNormalizedHarmonic f ∧ Complex.planarWirtingerDerivBar f 0 = 0 := Iff.rfl

/-- Canonical holomorphic part `h` in the decomposition $f = h + \overline{g}$ (`g 0 = 0`) of a
harmonic mapping on `Metric.ball (0 : ℂ) 1` (and `0` if `f` is not harmonic on `ball 0 1`). -/
noncomputable def analyticPart (f : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if hf : HarmonicOnNhd f (ball (0 : ℂ) 1) then
    (Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf).choose
  else 0

/-- Canonical co-analytic part `g` in the decomposition $f = h + \overline{g}$ (`g 0 = 0`) of a
harmonic mapping on `Metric.ball (0 : ℂ) 1` (and `0` if `f` is not harmonic on `ball 0 1`). -/
noncomputable def coanalyticPart (f : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if hf : HarmonicOnNhd f (ball (0 : ℂ) 1) then
    (Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf).choose_spec.choose
  else 0

/-- Full specification of `(analyticPart f, coanalyticPart f)` when `f` is harmonic on
`Metric.ball (0 : ℂ) 1`. -/
theorem analyticPart_coanalyticPart_spec {f : ℂ → ℂ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (analyticPart f) (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ (coanalyticPart f) (ball (0 : ℂ) 1) ∧
      coanalyticPart f 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = analyticPart f z + conj (coanalyticPart f z) := by
  classical
  rw [analyticPart, coanalyticPart, dite_eq_left hf, dite_eq_left hf]
  exact (Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf).choose_spec.choose_spec

/-- `analyticPart f` is always complex-analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_analyticPart (f : ℂ → ℂ) :
    AnalyticOnNhd ℂ (analyticPart f) (ball (0 : ℂ) 1) := by
  classical
  by_cases hf : HarmonicOnNhd f (ball (0 : ℂ) 1)
  · exact (analyticPart_coanalyticPart_spec hf).1
  · rw [analyticPart, dite_eq_right hf]
    exact analyticOnNhd_const

/-- `coanalyticPart f` is always complex-analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_coanalyticPart (f : ℂ → ℂ) :
    AnalyticOnNhd ℂ (coanalyticPart f) (ball (0 : ℂ) 1) := by
  classical
  by_cases hf : HarmonicOnNhd f (ball (0 : ℂ) 1)
  · exact (analyticPart_coanalyticPart_spec hf).2.1
  · rw [coanalyticPart, dite_eq_right hf]
    exact analyticOnNhd_const

/-- `coanalyticPart f` vanishes at the origin for every `f : ℂ → ℂ`. -/
@[simp, grind =]
theorem coanalyticPart_zero (f : ℂ → ℂ) : coanalyticPart f 0 = 0 := by
  classical
  by_cases hf : HarmonicOnNhd f (ball (0 : ℂ) 1)
  · exact (analyticPart_coanalyticPart_spec hf).2.2.1
  · rw [coanalyticPart, dite_eq_right hf]; rfl

/-- Pointwise decomposition `f z = analyticPart f z + conj (coanalyticPart f z)` on `ball 0 1`. -/
theorem eq_analyticPart_add_conj_coanalyticPart {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z = analyticPart f z + conj (coanalyticPart f z) :=
  (analyticPart_coanalyticPart_spec hf).2.2.2 z hz

/-- Uniqueness of `(analyticPart f, coanalyticPart f)` on `Metric.ball (0 : ℂ) 1`: any analytic
pair `(h, g)` on `ball 0 1` with `g 0 = 0` and `f = h + conj g` on `ball 0 1` agrees with
`(analyticPart f, coanalyticPart f)` on `ball 0 1`. -/
theorem eqOn_analyticPart_and_coanalyticPart_of_add_conj {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hf_eq : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) :
    EqOn (analyticPart f) h (ball (0 : ℂ) 1) ∧ EqOn (coanalyticPart f) g (ball (0 : ℂ) 1) := by
  have hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1) := by
    intro z hz
    have hev : (fun w ↦ h w + conj (g w)) =ᶠ[𝓝 z] f :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hf_eq w hw).symm
    exact (harmonicAt_congr_nhds hev).mp
      (Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hh hg z hz)
  obtain ⟨han, hcoan, hco0, hdecomp⟩ := analyticPart_coanalyticPart_spec hf_harm
  exact Complex.eqOn_of_add_conj_eqOn_ball zero_lt_one han hcoan hh hg (hco0.trans hg0.symm)
    fun z hz ↦ (hdecomp z hz).symm.trans (hf_eq z hz)

/-- For a function `f` analytic on `Metric.ball (0 : ℂ) 1`, `analyticPart f` agrees with `f` and
`coanalyticPart f` agrees with `0` on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_analyticPart_and_coanalyticPart_of_analyticOnNhd {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) :
    EqOn (analyticPart f) f (ball (0 : ℂ) 1) ∧
      EqOn (coanalyticPart f) 0 (ball (0 : ℂ) 1) :=
  eqOn_analyticPart_and_coanalyticPart_of_add_conj hf analyticOnNhd_const rfl
    fun _ _ ↦ by simp

/-- Wirtinger derivatives of a harmonic map on `ball 0 1` in terms of `analyticPart` and
`coanalyticPart`. -/
theorem planarWirtingerDeriv_eq_deriv_analyticPart {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.planarWirtingerDeriv f z = deriv (analyticPart f) z := by
  obtain ⟨han, hcoan, _, hdecomp⟩ := analyticPart_coanalyticPart_spec hf
  have hev : f =ᶠ[𝓝 z] fun w ↦ analyticPart f w + conj (coanalyticPart f w) :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hdecomp
  rw [hev.planarWirtingerDeriv,
    Complex.planarWirtingerDeriv_add_conj (han z hz).differentiableAt (hcoan z hz).differentiableAt]

/-- Antiholomorphic Wirtinger derivative of a harmonic map on `ball 0 1` in terms of
`coanalyticPart`. -/
theorem planarWirtingerDerivBar_eq_conj_deriv_coanalyticPart {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.planarWirtingerDerivBar f z = conj (deriv (coanalyticPart f) z) := by
  obtain ⟨han, hcoan, _, hdecomp⟩ := analyticPart_coanalyticPart_spec hf
  have hev : f =ᶠ[𝓝 z] fun w ↦ analyticPart f w + conj (coanalyticPart f w) :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hdecomp
  rw [hev.planarWirtingerDerivBar, Complex.planarWirtingerDerivBar_add_conj
    (han z hz).differentiableAt (hcoan z hz).differentiableAt]

/-- Complex Jacobian of a harmonic map on `ball 0 1` in terms of `analyticPart` and
`coanalyticPart`. -/
theorem complexJacobian_eq_analyticPart_coanalyticPart {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.complexJacobian f z =
      ‖deriv (analyticPart f) z‖ ^ 2 - ‖deriv (coanalyticPart f) z‖ ^ 2 := by
  rw [Complex.complexJacobian_apply, planarWirtingerDeriv_eq_deriv_analyticPart hf hz,
    planarWirtingerDerivBar_eq_conj_deriv_coanalyticPart hf hz, Complex.norm_conj]

/-- Equivalence between `IsNormalizedHarmonic f` and the canonical decomposition
$f = h + \overline{g}$ on `Metric.ball (0 : ℂ) 1` with $h(0) = 0$, $h'(0) = 1$, $g(0) = 0$. -/
theorem isNormalizedHarmonic_iff_exists_decomposition {f : ℂ → ℂ} :
    IsNormalizedHarmonic f ↔
      ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z) := by
  constructor
  · rintro ⟨hf_harm, hf0, hfz0⟩
    obtain ⟨han, hcoan, hco0, hdecomp⟩ := analyticPart_coanalyticPart_spec hf_harm
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have han0 : analyticPart f 0 = 0 := by
      have h := hdecomp 0 h0_mem
      rw [hf0, hco0, map_zero, add_zero] at h
      exact h.symm
    have hd_an0 : deriv (analyticPart f) 0 = 1 := by
      rw [← planarWirtingerDeriv_eq_deriv_analyticPart hf_harm h0_mem, hfz0]
    exact ⟨analyticPart f, coanalyticPart f, han, hcoan, han0, hd_an0, hco0, hdecomp⟩
  · rintro ⟨h, g, hh, hg, hh0, hdh0, hg0, hdecomp⟩
    have hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1) := by
      intro z hz
      have hev : (fun w ↦ h w + conj (g w)) =ᶠ[𝓝 z] f :=
        eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hdecomp w hw).symm
      exact (harmonicAt_congr_nhds hev).mp
        (Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hh hg z hz)
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    obtain ⟨heq_h, _⟩ := eqOn_analyticPart_and_coanalyticPart_of_add_conj hh hg hg0 hdecomp
    have hderiv_eq : deriv (analyticPart f) 0 = deriv h 0 :=
      (eventuallyEq_of_mem (ball_mem_nhds 0 zero_lt_one) heq_h).deriv_eq
    refine ⟨hf_harm, ?_, ?_⟩
    · rw [hdecomp 0 h0_mem, hh0, hg0, map_zero, add_zero]
    · rw [planarWirtingerDeriv_eq_deriv_analyticPart hf_harm h0_mem, hderiv_eq, hdh0]

/-- Equivalence between `IsNormalizedHarmonicZero f` ($\mathcal{H}_0$) and the canonical
decomposition $f = h + \overline{g}$ on `Metric.ball (0 : ℂ) 1` with $h(0) = 0$, $h'(0) = 1$,
$g(0) = 0$, and $g'(0) = 0$. -/
theorem isNormalizedHarmonicZero_iff_exists_decomposition {f : ℂ → ℂ} :
    IsNormalizedHarmonicZero f ↔
      ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z) := by
  constructor
  · rintro ⟨hf_norm, hfbar0⟩
    obtain ⟨hf_harm, hf0, hfz0⟩ := hf_norm
    obtain ⟨han, hcoan, hco0, hdecomp⟩ := analyticPart_coanalyticPart_spec hf_harm
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have han0 : analyticPart f 0 = 0 := by
      have h := hdecomp 0 h0_mem
      rw [hf0, hco0, map_zero, add_zero] at h
      exact h.symm
    have hd_an0 : deriv (analyticPart f) 0 = 1 := by
      rw [← planarWirtingerDeriv_eq_deriv_analyticPart hf_harm h0_mem, hfz0]
    have hd_co0 : deriv (coanalyticPart f) 0 = 0 := by
      have h := planarWirtingerDerivBar_eq_conj_deriv_coanalyticPart hf_harm h0_mem
      rw [hfbar0] at h
      exact star_eq_zero.mp h.symm
    exact ⟨analyticPart f, coanalyticPart f, han, hcoan, han0, hd_an0, hco0, hd_co0, hdecomp⟩
  · rintro ⟨h, g, hh, hg, hh0, hdh0, hg0, hdg0, hdecomp⟩
    have hf_norm : IsNormalizedHarmonic f :=
      isNormalizedHarmonic_iff_exists_decomposition.mpr ⟨h, g, hh, hg, hh0, hdh0, hg0, hdecomp⟩
    obtain ⟨_, heq_g⟩ := eqOn_analyticPart_and_coanalyticPart_of_add_conj hh hg hg0 hdecomp
    have hderiv_g : deriv (coanalyticPart f) 0 = deriv g 0 :=
      (eventuallyEq_of_mem (ball_mem_nhds 0 zero_lt_one) heq_g).deriv_eq
    refine ⟨hf_norm, ?_⟩
    rw [planarWirtingerDerivBar_eq_conj_deriv_coanalyticPart hf_norm.1 (mem_ball_self zero_lt_one),
      hderiv_g, hdg0, map_zero]

/-! ### Section 2: Maclaurin Coefficients and Power Series Representation -/

/-- The $n$-th holomorphic Maclaurin coefficient $a_n = h^{(n)}(0) / n!$ of `f : ℂ → ℂ`. -/
noncomputable def analyticCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  Complex.taylorCoeffAtZero (analyticPart f) n

/-- Definitional expansion of `analyticCoeff`. -/
theorem analyticCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    analyticCoeff f n = Complex.taylorCoeffAtZero (analyticPart f) n := rfl

/-- The $n$-th co-analytic Maclaurin coefficient $b_n = g^{(n)}(0) / n!$ of `f : ℂ → ℂ`. -/
noncomputable def coanalyticCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  Complex.taylorCoeffAtZero (coanalyticPart f) n

/-- Definitional expansion of `coanalyticCoeff`. -/
theorem coanalyticCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    coanalyticCoeff f n = Complex.taylorCoeffAtZero (coanalyticPart f) n := rfl

/-- Characterization of `analyticCoeff` and `coanalyticCoeff` from any analytic decomposition
`f = h + conj g` on `Metric.ball (0 : ℂ) 1` with `g 0 = 0`. -/
theorem analyticCoeff_and_coanalyticCoeff_of_add_conj {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hf_eq : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) (n : ℕ) :
    analyticCoeff f n = Complex.taylorCoeffAtZero h n ∧
      coanalyticCoeff f n = Complex.taylorCoeffAtZero g n := by
  obtain ⟨heq_h, heq_g⟩ := eqOn_analyticPart_and_coanalyticPart_of_add_conj hh hg hg0 hf_eq
  exact ⟨Complex.taylorCoeffAtZero_congr heq_h n, Complex.taylorCoeffAtZero_congr heq_g n⟩

/-- Normalization of `coanalyticCoeff` at `n = 0`. -/
@[simp, grind =]
theorem coanalyticCoeff_zero (f : ℂ → ℂ) : coanalyticCoeff f 0 = 0 := by
  rw [coanalyticCoeff_def, Complex.taylorCoeffAtZero_zero, coanalyticPart_zero]

/-- Normalization of `analyticPart` and `coanalyticPart` at `0` for `IsNormalizedHarmonicZero`. -/
theorem IsNormalizedHarmonicZero.analyticPart_and_coanalyticPart_at_zero {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero f) :
    analyticPart f 0 = 0 ∧ deriv (analyticPart f) 0 = 1 ∧
      coanalyticPart f 0 = 0 ∧ deriv (coanalyticPart f) 0 = 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have han0 : analyticPart f 0 = 0 := by
    have h := eq_analyticPart_add_conj_coanalyticPart hf.1.1 h0
    rw [hf.1.2.1, coanalyticPart_zero, map_zero, add_zero] at h
    exact h.symm
  have hd_an0 : deriv (analyticPart f) 0 = 1 := by
    rw [← planarWirtingerDeriv_eq_deriv_analyticPart hf.1.1 h0, hf.1.2.2]
  have hd_co0 : deriv (coanalyticPart f) 0 = 0 := by
    have h := planarWirtingerDerivBar_eq_conj_deriv_coanalyticPart hf.1.1 h0
    rw [hf.2] at h
    exact star_eq_zero.mp h.symm
  exact ⟨han0, hd_an0, coanalyticPart_zero f, hd_co0⟩

/-- Normalization `analyticCoeff f 0 = 0` for `f ∈ 𝓗_0`. -/
theorem IsNormalizedHarmonicZero.analyticCoeff_zero {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero f) : analyticCoeff f 0 = 0 := by
  rw [analyticCoeff_def, Complex.taylorCoeffAtZero_zero,
    hf.analyticPart_and_coanalyticPart_at_zero.1]

/-- Normalization `analyticCoeff f 1 = 1` for `f ∈ 𝓗_0`. -/
theorem IsNormalizedHarmonicZero.analyticCoeff_one {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero f) : analyticCoeff f 1 = 1 := by
  rw [analyticCoeff_def, Complex.taylorCoeffAtZero_one,
    hf.analyticPart_and_coanalyticPart_at_zero.2.1]

/-- Normalization `coanalyticCoeff f 1 = 0` for `f ∈ 𝓗_0`. -/
theorem IsNormalizedHarmonicZero.coanalyticCoeff_one {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero f) : coanalyticCoeff f 1 = 0 := by
  rw [coanalyticCoeff_def, Complex.taylorCoeffAtZero_one,
    hf.analyticPart_and_coanalyticPart_at_zero.2.2.2]

/-- Maclaurin expansion of `analyticPart f` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_analyticCoeff_mul_pow (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ analyticCoeff f n * z ^ n) (analyticPart f z) :=
  Complex.hasSum_taylorCoeffAtZero_mul_pow (analyticOnNhd_analyticPart f).differentiableOn hz

/-- Maclaurin expansion of `coanalyticPart f` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_coanalyticCoeff_mul_pow (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ coanalyticCoeff f n * z ^ n) (coanalyticPart f z) :=
  Complex.hasSum_taylorCoeffAtZero_mul_pow (analyticOnNhd_coanalyticPart f).differentiableOn hz

/-- Canonical power series representation $f(z) = z + \sum_{n=2}^\infty a_n z^n +
\overline{\sum_{n=2}^\infty b_n z^n}$ on `Metric.ball (0 : ℂ) 1` for `IsNormalizedHarmonicZero f`.
-/
theorem IsNormalizedHarmonicZero.eq_add_tsum_add_conj_tsum {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z = z + (∑' n : ℕ, analyticCoeff f (n + 2) * z ^ (n + 2)) +
      conj (∑' n : ℕ, coanalyticCoeff f (n + 2) * z ^ (n + 2)) := by
  have h_an : HasSum (fun n : ℕ ↦ analyticCoeff f (n + 2) * z ^ (n + 2))
      (analyticPart f z - z) := by
    have hs := (hasSum_nat_add_iff' 2).mpr (hasSum_analyticCoeff_mul_pow f hz)
    simpa [Finset.sum_range_succ, hf.analyticCoeff_zero, hf.analyticCoeff_one] using hs
  have h_co : HasSum (fun n : ℕ ↦ coanalyticCoeff f (n + 2) * z ^ (n + 2))
      (coanalyticPart f z) := by
    have hs := (hasSum_nat_add_iff' 2).mpr (hasSum_coanalyticCoeff_mul_pow f hz)
    simpa [Finset.sum_range_succ, coanalyticCoeff_zero, hf.coanalyticCoeff_one] using hs
  rw [eq_analyticPart_add_conj_coanalyticPart hf.1.1 hz, h_an.tsum_eq, h_co.tsum_eq]
  ring

/-- Radial summability of `(‖analyticCoeff f n‖ + ‖coanalyticCoeff f n‖) * r ^ n` for `|r| < 1`. -/
theorem summable_norm_analyticCoeff_add_norm_coanalyticCoeff_mul_pow (f : ℂ → ℂ) {r : ℝ}
    (hr : |r| < 1) :
    Summable fun n : ℕ ↦ (‖analyticCoeff f n‖ + ‖coanalyticCoeff f n‖) * r ^ n := by
  have h1 := Complex.summable_norm_taylorCoeffAtZero_mul_pow
    (analyticOnNhd_analyticPart f).differentiableOn hr
  have h2 := Complex.summable_norm_taylorCoeffAtZero_mul_pow
    (analyticOnNhd_coanalyticPart f).differentiableOn hr
  exact (h1.add h2).congr fun n ↦ by simp [analyticCoeff_def, coanalyticCoeff_def, add_mul]

/-- Radial summability of `n * (n - 1) * (‖a_n‖ + ‖b_n‖)^2 * r^n` for `0 ≤ r < 1`. -/
theorem summable_nat_mul_pred_mul_norm_coeff_add_sq_mul_pow (f : ℂ → ℂ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦
      (n : ℝ) * ((n : ℝ) - 1) * (‖analyticCoeff f n‖ + ‖coanalyticCoeff f n‖) ^ 2 * r ^ n := by
  obtain ⟨ρ, hρr, hρ1⟩ := exists_between hr1
  have hρ0 : 0 < ρ := hr0.trans_lt hρr
  have hsqrt_lt : Real.sqrt ρ < 1 := by
    rw [Real.sqrt_lt hρ0.le]
    · linarith
    · norm_num
  have hsum_a := Complex.summable_norm_taylorCoeffAtZero_mul_pow
    (analyticOnNhd_analyticPart f).differentiableOn
    (r := Real.sqrt ρ) (by rw [abs_of_nonneg (Real.sqrt_nonneg ρ)]; exact hsqrt_lt)
  have hsum_b := Complex.summable_norm_taylorCoeffAtZero_mul_pow
    (analyticOnNhd_coanalyticPart f).differentiableOn
    (r := Real.sqrt ρ) (by rw [abs_of_nonneg (Real.sqrt_nonneg ρ)]; exact hsqrt_lt)
  have hsum_ab : Summable fun n : ℕ ↦
      (‖analyticCoeff f n‖ + ‖coanalyticCoeff f n‖) * (Real.sqrt ρ) ^ n :=
    (hsum_a.add hsum_b).congr fun n ↦ by simp [analyticCoeff_def, coanalyticCoeff_def, add_mul]
  set C : ℝ := ∑' n : ℕ, (‖analyticCoeff f n‖ + ‖coanalyticCoeff f n‖) * (Real.sqrt ρ) ^ n
  have hC_bound : ∀ n : ℕ, (‖analyticCoeff f n‖ + ‖coanalyticCoeff f n‖) * (Real.sqrt ρ) ^ n ≤ C :=
    fun n ↦ hsum_ab.le_tsum n fun k _ ↦ by positivity
  have hq_lt : ‖r / ρ‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hr0 hρ0.le)]
    exact (div_lt_one hρ0).mpr hρr
  have hdom : Summable fun n : ℕ ↦ C ^ 2 * ((n : ℝ) ^ 2 * (r / ρ) ^ n) :=
    (summable_pow_mul_geometric_of_norm_lt_one 2 hq_lt).mul_left (C ^ 2)
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rcases n with _ | n
  · simp
  · have hn_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h1)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hn_nonneg (sq_nonneg _)) (pow_nonneg hr0 _))]
    have hn_le : ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq_ρ : ((Real.sqrt ρ) ^ (n + 1)) ^ 2 = ρ ^ (n + 1) := by
      rw [← pow_mul, mul_comm (n + 1) 2, pow_mul, Real.sq_sqrt hρ0.le]
    have hstep : (‖analyticCoeff f (n + 1)‖ + ‖coanalyticCoeff f (n + 1)‖) ^ 2 * r ^ (n + 1) ≤
        C ^ 2 * (r / ρ) ^ (n + 1) := by
      have h1 : (‖analyticCoeff f (n + 1)‖ + ‖coanalyticCoeff f (n + 1)‖) ^ 2 * ρ ^ (n + 1) ≤
          C ^ 2 := by
        rw [← hsq_ρ, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hC_bound (n + 1)) 2
      rw [div_pow, ← mul_div_assoc]
      refine (le_div_iff₀ (pow_pos hρ0 _)).mpr ?_
      calc
        (‖analyticCoeff f (n + 1)‖ + ‖coanalyticCoeff f (n + 1)‖) ^ 2 * r ^ (n + 1) * ρ ^ (n + 1)
          = ((‖analyticCoeff f (n + 1)‖ + ‖coanalyticCoeff f (n + 1)‖) ^ 2 * ρ ^ (n + 1)) *
              r ^ (n + 1) := by ring
        _ ≤ C ^ 2 * r ^ (n + 1) := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 _)
    calc
      ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) *
          (‖analyticCoeff f (n + 1)‖ + ‖coanalyticCoeff f (n + 1)‖) ^ 2 * r ^ (n + 1)
        = (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) *
            ((‖analyticCoeff f (n + 1)‖ + ‖coanalyticCoeff f (n + 1)‖) ^ 2 * r ^ (n + 1)) := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (C ^ 2 * (r / ρ) ^ (n + 1)) :=
          mul_le_mul hn_le hstep (by positivity) (sq_nonneg _)
      _ = C ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 * (r / ρ) ^ (n + 1)) := by ring

/-! ### Section 3: The Ghosh–Vasudevarao Class $\mathcal{P}_{\mathcal{H}}^0(M)$ -/

/-- The Ghosh–Vasudevarao harmonic class $\mathcal{P}_{\mathcal{H}}^0(M)$: functions
$f \in \mathcal{H}_0$ on `Metric.ball (0 : ℂ) 1` with parameter `0 < M` satisfying
$-M + \|z g''(z)\| < \mathrm{Re}(z h''(z))$ for all $z \in \mathbb{D}$. -/
def IsInHarmonicClassP0 (M : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < M ∧ IsNormalizedHarmonicZero f ∧
    ∀ z ∈ ball (0 : ℂ) 1,
      -M + ‖z * iteratedDeriv 2 (coanalyticPart f) z‖ <
        (z * iteratedDeriv 2 (analyticPart f) z).re

/-- Definitional expansion of `IsInHarmonicClassP0`. -/
theorem isInHarmonicClassP0_def (M : ℝ) (f : ℂ → ℂ) :
    IsInHarmonicClassP0 M f =
      (0 < M ∧ IsNormalizedHarmonicZero f ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          -M + ‖z * iteratedDeriv 2 (coanalyticPart f) z‖ <
            (z * iteratedDeriv 2 (analyticPart f) z).re) := rfl

/-- Pointwise characterization of `IsInHarmonicClassP0`. -/
@[simp, grind =]
theorem isInHarmonicClassP0_iff {M : ℝ} {f : ℂ → ℂ} :
    IsInHarmonicClassP0 M f ↔
      0 < M ∧ IsNormalizedHarmonicZero f ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          -M + ‖z * iteratedDeriv 2 (coanalyticPart f) z‖ <
            (z * iteratedDeriv 2 (analyticPart f) z).re := Iff.rfl

/-- Parameter positivity `0 < M` from `IsInHarmonicClassP0 M f`. -/
theorem IsInHarmonicClassP0.pos {M : ℝ} {f : ℂ → ℂ} (hf : IsInHarmonicClassP0 M f) : 0 < M :=
  hf.1

/-- Membership in `IsNormalizedHarmonicZero` from `IsInHarmonicClassP0 M f`. -/
theorem IsInHarmonicClassP0.isNormalizedHarmonicZero {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) : IsNormalizedHarmonicZero f :=
  hf.2.1

/-- Equivalent characterization of `IsInHarmonicClassP0 M f` in terms of an explicit analytic
decomposition $f = h + \overline{g}$ on `Metric.ball (0 : ℂ) 1`. -/
theorem isInHarmonicClassP0_iff_exists_decomposition {M : ℝ} {f : ℂ → ℂ} :
    IsInHarmonicClassP0 M f ↔
      0 < M ∧ ∃ h g : ℂ → ℂ,
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          -M + ‖z * iteratedDeriv 2 g z‖ < (z * iteratedDeriv 2 h z).re := by
  constructor
  · rintro ⟨hM, hf_zero, hineq⟩
    obtain ⟨han0, hdan0, hco0, hdco0⟩ := hf_zero.analyticPart_and_coanalyticPart_at_zero
    exact ⟨hM, analyticPart f, coanalyticPart f, analyticOnNhd_analyticPart f,
      analyticOnNhd_coanalyticPart f, han0, hdan0, hco0, hdco0,
      fun z hz ↦ eq_analyticPart_add_conj_coanalyticPart hf_zero.1.1 hz, hineq⟩
  · rintro ⟨hM, h, g, hh, hg, hh0, hdh0, hg0, hdg0, hdecomp, hineq⟩
    have hf_zero : IsNormalizedHarmonicZero f :=
      isNormalizedHarmonicZero_iff_exists_decomposition.mpr
        ⟨h, g, hh, hg, hh0, hdh0, hg0, hdg0, hdecomp⟩
    obtain ⟨heq_h, heq_g⟩ := eqOn_analyticPart_and_coanalyticPart_of_add_conj hh hg hg0 hdecomp
    refine ⟨hM, hf_zero, fun z hz ↦ ?_⟩
    have hev_h : analyticPart f =ᶠ[𝓝 z] h := eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq_h
    have hev_g : coanalyticPart f =ᶠ[𝓝 z] g := eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq_g
    rw [(hev_h.iteratedDeriv 2).eq_of_nhds, (hev_g.iteratedDeriv 2).eq_of_nhds]
    exact hineq z hz

/-- The identity map belongs to $\mathcal{P}_{\mathcal{H}}^0(M)$ for every `0 < M`. -/
theorem isInHarmonicClassP0_id {M : ℝ} (hM : 0 < M) :
    IsInHarmonicClassP0 M (fun z : ℂ ↦ z) := by
  rw [isInHarmonicClassP0_iff_exists_decomposition]
  refine ⟨hM, id, 0, analyticOnNhd_id, analyticOnNhd_const, rfl, deriv_id 0, rfl, deriv_const 0 0,
    fun z _ ↦ by simp, fun z _ ↦ ?_⟩
  have hid2 : iteratedDeriv 2 (id : ℂ → ℂ) z = 0 := by
    rw [iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ (1 : ℂ) from deriv_id'',
      iteratedDeriv_one, deriv_const]
  have h02 : iteratedDeriv 2 (0 : ℂ → ℂ) z = 0 := iteratedDeriv_const (n := 2) (c := (0 : ℂ))
  simp [hid2, h02, hM]

/-- Explicit non-holomorphic harmonic polynomial witness: for `0 < M` and `|c| ≤ M`,
`z ↦ z + (c / 2) * conj (z ^ 2)` belongs to $\mathcal{P}_{\mathcal{H}}^0(M)$. -/
theorem isInHarmonicClassP0_add_half_mul_conj_sq {M c : ℝ} (hM : 0 < M) (hc : |c| ≤ M) :
    IsInHarmonicClassP0 M (fun z : ℂ ↦ z + ((c : ℂ) / 2) * conj (z ^ 2)) := by
  rw [isInHarmonicClassP0_iff_exists_decomposition]
  let g : ℂ → ℂ := fun z ↦ ((c : ℂ) / 2) * z ^ 2
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)
  have hdg : ∀ z : ℂ, deriv g z = (c : ℂ) * z := fun z ↦ by
    have hd : HasDerivAt g (((c : ℂ) / 2) * (2 * z ^ (2 - 1))) z :=
      ((hasDerivAt_pow 2 z).const_mul ((c : ℂ) / 2))
    rw [hd.deriv]; ring
  have hddg : ∀ z : ℂ, iteratedDeriv 2 g z = (c : ℂ) := fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv g = fun w ↦ (c : ℂ) * w from funext hdg]
    simp
  have hid2 : ∀ z : ℂ, iteratedDeriv 2 (id : ℂ → ℂ) z = 0 := fun z ↦ by
    rw [iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ (1 : ℂ) from deriv_id'',
      iteratedDeriv_one, deriv_const]
  refine ⟨hM, id, g, analyticOnNhd_id, hg_an, rfl, deriv_id 0, by simp [g], by simp [hdg],
    fun z _ ↦ by simp [g, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat], fun z hz ↦ ?_⟩
  rw [hddg z, hid2 z, mul_zero, Complex.zero_re, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  by_cases hc0 : c = 0
  · simp [hc0, hM]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc0
    have hlt : ‖z‖ * |c| < M := (mul_lt_of_lt_one_left hc_pos hz1).trans_le hc
    linarith

end Papers.arxiv_2012_07837
