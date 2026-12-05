/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuri Ashrafyan, Dominik L. Michels, "On Ambarzumyan-type Inverse Problems of Vibrating String
Equations", arXiv:2008.13035v1 (2020-08-29), https://arxiv.org/abs/2008.13035. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.SeparatedPicone
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2008_13035.Operators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Section 3 Lowest-Eigenvalue Bounds and Sign Trichotomy for `arXiv:2008.13035v1`

Formalizes Section 3 (*Exploring the Lowest Eigenvalue*) of *On Ambarzumyan-type Inverse Problems
of Vibrating String Equations* (`arXiv:2008.13035v1`):

1. **Theorem 3.1 & Eq. (3.3) chain for `L(q, γ, δ)` on `(0, π)`**: sharp `EReal` essential bounds
   `essInf q ≤ μ₀(q) - μ₀(0) ≤ essSup q` (`theorem_3_1_ereal`), bounded a.e. real form
   (`theorem_3_1_ae_bounds`), and the full comparison chain
   `-essSup |q| ≤ essInf q ≤ μ₀(q) - μ₀(0) ≤ essSup q ≤ essSup |q|` (`chain_eq3_3`,
   `chain_eq3_3_real`, `eq3_3_abs_le`).
2. **Constant scaling, Theorem 3.2 (repaired `[0, 1]` domain + sign split), counterexample, and
   Example 2**: scaling law `stringEigenvalue (fun _ ↦ c) α β n = stringEigenvalue 1 α β n / c`
   (`stringEigenvalue_const_eq`), repaired lower/upper bounds for `λ₀(1, α, β) ≥ 0`
   (`theorem_3_2_nonneg`), swapped bounds for `λ₀(1, α, β) ≤ 0` (`theorem_3_2_nonpos`), unified
   min/max bounds (`theorem_3_2_repaired`, `theorem_3_2_ae_bounds`), explicit `C^∞` counterexample
   `(p(x) = 1 + x, α = π/6, β = 0)` refuting the printed unsplit bounds even on `[0, 1]`
   (`counterexample_theorem_3_2_neg`), domain check on `[0, π]`
   (`sInf_inv_one_add_Icc_pi_ne_half`), and Example 2 (`example_2_corollary`).
3. **Hyperbolic auxiliary lemma, Theorem 3.3 full trichotomy, and Remark 4**: positivity of
   `x cosh x - sinh x` for `x > 0` (`hyperbolic_auxiliary_pos`, Eq. (3.7)), complete sign
   trichotomy of `λ₀(p, α, β)` over `(0, π] × [0, π)` (`theorem_3_3_zero`, `theorem_3_3_pos`,
   `theorem_3_3_neg`, `theorem_3_3`), and the zero-curve collapse of Theorem 3.2
   (`remark_4_zeroCurve`).

## Main declarations

* `Papers.arxiv_2008_13035.theorem_3_1_ereal`,
  `Papers.arxiv_2008_13035.theorem_3_1_ae_bounds`,
  `Papers.arxiv_2008_13035.chain_eq3_3`, `Papers.arxiv_2008_13035.chain_eq3_3_real`.
* `Papers.arxiv_2008_13035.stringEigenvalue_const_eq`,
  `Papers.arxiv_2008_13035.theorem_3_2_nonneg`, `Papers.arxiv_2008_13035.theorem_3_2_nonpos`,
  `Papers.arxiv_2008_13035.theorem_3_2_repaired`,
  `Papers.arxiv_2008_13035.theorem_3_2_ae_bounds`,
  `Papers.arxiv_2008_13035.counterexample_theorem_3_2_neg`,
  `Papers.arxiv_2008_13035.example_2_corollary`.
* `Papers.arxiv_2008_13035.hyperbolic_auxiliary_pos`,
  `Papers.arxiv_2008_13035.theorem_3_3_zero`, `Papers.arxiv_2008_13035.theorem_3_3_pos`,
  `Papers.arxiv_2008_13035.theorem_3_3_neg`, `Papers.arxiv_2008_13035.theorem_3_3`,
  `Papers.arxiv_2008_13035.remark_4_zeroCurve`.

## Source correspondence

* `On_Ambarzumyan_type_inverse.tex` (Section 3, Eq. (3.3), Theorems 3.1–3.3, Example 2
  Corollary 3, Eq. (3.7), Remark 4, lines 276–544). See `README.md` (`## Formalization Notes`)
  for details on Theorem 3.2 and Example 2.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2008_13035

private lemma unitWeight_integrableOn_le (a b : ℝ) : IntegrableOn (1 : ℝ → ℝ) (Icc a b) :=
  integrableOn_const (hs := measure_Icc_lt_top.ne)

private lemma unitWeight_ae_lb_le (a b : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b), (1 : ℝ) ≤ (1 : ℝ → ℝ) t :=
  Eventually.of_forall fun _ ↦ le_rfl

private lemma zeroPot_integrableOn_le (a b : ℝ) : IntegrableOn (0 : ℝ → ℝ) (Icc a b) :=
  integrableOn_zero

private lemma volume_restrict_Icc_ne_zero {a b : ℝ} (hab : a < b) :
    volume.restrict (Icc a b) ≠ 0 := by
  intro h0
  have hv : volume (Icc a b) = 0 := Measure.restrict_eq_zero.mp h0
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hv
  linarith

/-! ### 1. Theorem 3.1 and `(3.3)` Essential Potential Bounds for `L(q, γ, δ)` -/

section Theorem31

/-- **Theorem 3.1 (`EReal` form)**: for every `q ∈ L¹(0, π)`, `γ ∈ (0, π]`, and `δ ∈ [0, π)`,
`essInf q ≤ μ₀(q, γ, δ) - μ₀(0, γ, δ) ≤ essSup q` on `Icc 0 π`. -/
theorem theorem_3_1_ereal {q : ℝ → ℝ} {γ δ : ℝ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    essInf (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi)) ≤
        ((slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0 : ℝ) : EReal) ∧
      ((slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0 : ℝ) : EReal) ≤
        essSup (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi)) := by
  simp only [slEigenvalue_def]
  exact ⟨ODE.slSeparatedEigenvalue_one_zero_sub_ge_essInf Real.pi_pos hq hγ hδ,
    ODE.slSeparatedEigenvalue_one_zero_sub_le_essSup Real.pi_pos hq hγ hδ⟩

/-- **Theorem 3.1 (a.e. bounded `ℝ`-valued form)**: if `c_lo ≤ᵐ q ≤ᵐ c_hi` on `Icc 0 π`, then
`c_lo ≤ μ₀(q, γ, δ) - μ₀(0, γ, δ) ≤ c_hi`. -/
theorem theorem_3_1_ae_bounds {q : ℝ → ℝ} {γ δ c_lo c_hi : ℝ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hlo : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi), c_lo ≤ q x)
    (hhi : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi), q x ≤ c_hi) :
    c_lo ≤ slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0 ∧
      slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0 ≤ c_hi := by
  simp only [slEigenvalue_def]
  exact ⟨ODE.slSeparatedEigenvalue_one_zero_sub_ge_of_ae_le Real.pi_pos hq hγ hδ hlo,
    ODE.slSeparatedEigenvalue_one_zero_sub_le_of_ae_le Real.pi_pos hq hγ hδ hhi⟩

/-- **Inequality chain `(3.3)` (`EReal` form)**:
`-essSup |q| ≤ essInf q ≤ μ₀(q, γ, δ) - μ₀(0, γ, δ) ≤ essSup q ≤ essSup |q|` on `Icc 0 π`. -/
theorem chain_eq3_3 {q : ℝ → ℝ} {γ δ : ℝ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    -(essSup (fun x ↦ ((|q x| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi))) ≤
        essInf (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi)) ∧
      essInf (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi)) ≤
        ((slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0 : ℝ) : EReal) ∧
      ((slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0 : ℝ) : EReal) ≤
        essSup (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi)) ∧
      essSup (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi)) ≤
        essSup (fun x ↦ ((|q x| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi)) := by
  obtain ⟨hinf, hsup⟩ := theorem_3_1_ereal hq hγ hδ
  have hae_sup : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi),
      ((|q x| : ℝ) : EReal) ≤
        essSup (fun t ↦ ((|q t| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi)) :=
    ae_le_essSup
  have hae_neg : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi),
      -(essSup (fun t ↦ ((|q t| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi))) ≤
        (q x : EReal) := by
    filter_upwards [hae_sup] with x hx
    have h1 : -(essSup (fun t ↦ ((|q t| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi))) ≤
        -(((|q x| : ℝ) : EReal)) := EReal.neg_le_neg_iff.mpr hx
    have h2 : -(((|q x| : ℝ) : EReal)) ≤ (q x : EReal) := by
      rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
      exact neg_abs_le (q x)
    exact h1.trans h2
  have hleft : -(essSup (fun x ↦ ((|q x| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi))) ≤
      essInf (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi)) :=
    le_essInf_of_ae_le _ hae_neg
  have hright : essSup (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi)) ≤
      essSup (fun x ↦ ((|q x| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi)) :=
    essSup_mono_ae (Eventually.of_forall fun x ↦ EReal.coe_le_coe_iff.mpr (le_abs_self (q x)))
  exact ⟨hleft, hinf, hsup, hright⟩

private lemma essSup_abs_ereal_bounds {q : ℝ → ℝ} {M : ℝ}
    (hbd : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi), |q x| ≤ M) :
    (0 : EReal) ≤ essSup (fun x ↦ ((|q x| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi)) ∧
      essSup (fun x ↦ ((|q x| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi)) ≤ (M : EReal) := by
  have : NeZero (volume.restrict (Icc (0 : ℝ) Real.pi)) :=
    ⟨volume_restrict_Icc_ne_zero Real.pi_pos⟩
  have hae_le : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) Real.pi),
      ((|q x| : ℝ) : EReal) ≤
        essSup (fun t ↦ ((|q t| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi)) :=
    ae_le_essSup
  have h0_le : (0 : EReal) ≤ essSup (fun x ↦ ((|q x| : ℝ) : EReal))
      (volume.restrict (Icc (0 : ℝ) Real.pi)) := by
    obtain ⟨x, hx⟩ := hae_le.exists
    exact (EReal.coe_nonneg.mpr (abs_nonneg (q x))).trans hx
  have hle_M : essSup (fun x ↦ ((|q x| : ℝ) : EReal)) (volume.restrict (Icc (0 : ℝ) Real.pi)) ≤
      (M : EReal) :=
    essSup_le_of_ae_le (M : EReal) (hbd.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx)
  exact ⟨h0_le, hle_M⟩

/-- **Inequality chain `(3.3)` (bounded `ℝ`-valued form)**: when `|q x| ≤ M` a.e. on `Icc 0 π`,
all `EReal` extrema are finite and satisfy
`-M ≤ -(essSup |q|).toReal ≤ (essInf q).toReal ≤ μ₀(q) - μ₀(0) ≤ (essSup q).toReal ≤
(essSup |q|).toReal ≤ M`. -/
theorem chain_eq3_3_real {q : ℝ → ℝ} {γ δ M : ℝ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hbd : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi), |q x| ≤ M) :
    -M ≤ -(essSup (fun x ↦ ((|q x| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal ∧
      -(essSup (fun x ↦ ((|q x| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal ≤
        (essInf (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal ∧
      (essInf (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal ≤
        slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0 ∧
      slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0 ≤
        (essSup (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal ∧
      (essSup (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal ≤
        (essSup (fun x ↦ ((|q x| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal ∧
      (essSup (fun x ↦ ((|q x| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal ≤ M := by
  obtain ⟨h1, h2, h3, h4⟩ := chain_eq3_3 hq hγ hδ
  obtain ⟨h0_sup, hsup_M⟩ := essSup_abs_ereal_bounds hbd
  set Sabs := essSup (fun x ↦ ((|q x| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi))
  set I := essInf (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi))
  set S := essSup (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi))
  have hSabs_top : Sabs ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) hsup_M
  have hSabs_bot : Sabs ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) h0_sup
  have hneg_Sabs_bot : -Sabs ≠ ⊥ := by simp [hSabs_top]
  have hI_bot : I ≠ ⊥ := ne_bot_of_le_ne_bot hneg_Sabs_bot h1
  have hI_top : I ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h2
  have hS_bot : S ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h3
  have hS_top : S ≠ ⊤ := ne_top_of_le_ne_top hSabs_top h4
  have hr1 : -Sabs.toReal ≤ I.toReal := by
    have h1' : ((-Sabs.toReal : ℝ) : EReal) ≤ I := by
      simpa only [EReal.coe_neg, EReal.coe_toReal hSabs_top hSabs_bot] using h1
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal h1' (EReal.coe_ne_bot _) hI_top
  have hr2 : I.toReal ≤ slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0 := by
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal h2 hI_bot (EReal.coe_ne_top _)
  have hr3 : slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0 ≤ S.toReal := by
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal h3 (EReal.coe_ne_bot _) hS_top
  have hr4 : S.toReal ≤ Sabs.toReal := EReal.toReal_le_toReal h4 hS_bot hSabs_top
  have hr5 : Sabs.toReal ≤ M := by
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal hsup_M hSabs_bot (EReal.coe_ne_top M)
  exact ⟨by linarith, hr1, hr2, hr3, hr4, hr5⟩

/-- **Harutyunyan / Pöschel–Trubowitz bound `(3.3)`**: when `|q x| ≤ M` a.e. on `Icc 0 π`,
`|μ₀(q, γ, δ) - μ₀(0, γ, δ)| ≤ (essSup |q|).toReal ≤ M`. -/
theorem eq3_3_abs_le {q : ℝ → ℝ} {γ δ M : ℝ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hbd : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi), |q x| ≤ M) :
    |slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0| ≤
        (essSup (fun x ↦ ((|q x| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal ∧
      |slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0| ≤ M := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := chain_eq3_3_real hq hγ hδ hbd
  have habs : |slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0| ≤
      (essSup (fun x ↦ ((|q x| : ℝ) : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨habs, habs.trans h5⟩

/-- **Corollary of `(3.3)` from one-sided a.e. bounds**: if `c_lo ≤ᵐ q ≤ᵐ c_hi` on `Icc 0 π`, then
`c_lo ≤ (essInf q).toReal ≤ μ₀(q) - μ₀(0) ≤ (essSup q).toReal ≤ c_hi`. -/
theorem chain_eq3_3_ae_bounds {q : ℝ → ℝ} {γ δ c_lo c_hi : ℝ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hlo : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi), c_lo ≤ q x)
    (hhi : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi), q x ≤ c_hi) :
    c_lo ≤ (essInf (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal ∧
      (essInf (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal ≤
        slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0 ∧
      slEigenvalue q γ δ 0 - slEigenvalue 0 γ δ 0 ≤
        (essSup (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal ∧
      (essSup (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal ≤ c_hi := by
  have hae_bd : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi), |q x| ≤ max |c_lo| |c_hi| := by
    filter_upwards [hlo, hhi] with x hxl hxh
    exact abs_le.mpr ⟨by linarith [neg_abs_le c_lo, le_max_left |c_lo| |c_hi|],
      by linarith [le_abs_self c_hi, le_max_right |c_lo| |c_hi|]⟩
  obtain ⟨_, _, h2, h3, _, _⟩ := chain_eq3_3_real hq hγ hδ hae_bd
  obtain ⟨_, h2e, h3e, _⟩ := chain_eq3_3 hq hγ hδ
  have hI_inf :
      (c_lo : EReal) ≤ essInf (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi)) :=
    le_essInf_of_ae_le _ (hlo.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx)
  have hS_sup :
      essSup (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi)) ≤ (c_hi : EReal) :=
    essSup_le_of_ae_le _ (hhi.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx)
  have hI_top : essInf (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) h2e
  have hS_bot : essSup (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h3e
  have hclo_le :
      c_lo ≤ (essInf (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal := by
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal hI_inf (EReal.coe_ne_bot c_lo) hI_top
  have hchi_ge :
      (essSup (fun x ↦ (q x : EReal)) (volume.restrict (Icc 0 Real.pi))).toReal ≤ c_hi := by
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal hS_sup hS_bot (EReal.coe_ne_top c_hi)
  exact ⟨hclo_le, h2, h3, hchi_ge⟩

end Theorem31

/-! ### 2. Constant Scaling, Theorem 3.2 (Repaired), Counterexample, and Example 2 -/

section Theorem32

/-- **Constant-weight scaling law** for `S(c, α, β)`: for every constant `c > 0`,
`α ∈ (0, π]`, `β ∈ [0, π)`, and `n : ℕ`,
`stringEigenvalue (fun _ ↦ c) α β n = stringEigenvalue 1 α β n / c`. -/
theorem stringEigenvalue_const_eq {c α β : ℝ} (hc : 0 < c)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) (n : ℕ) :
    stringEigenvalue (fun _ ↦ c) α β n = stringEigenvalue 1 α β n / c := by
  have hwc : IntegrableOn (fun _ : ℝ ↦ c) (Icc 0 1) :=
    continuousOn_const.integrableOn_Icc
  have hw1 : IntegrableOn (1 : ℝ → ℝ) (Icc 0 1) := unitWeight_integrableOn_le 0 1
  have hq0 : IntegrableOn (0 : ℝ → ℝ) (Icc 0 1) := zeroPot_integrableOn_le 0 1
  have hwc_lb : ∀ᵐ _ ∂volume.restrict (Icc (0 : ℝ) 1), c ≤ c :=
    Eventually.of_forall fun _ ↦ le_rfl
  have hw1_lb : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (1 : ℝ) ≤ (1 : ℝ → ℝ) t :=
    unitWeight_ae_lb_le 0 1
  rw [stringEigenvalue_def, stringEigenvalue_def]
  symm
  rw [← ODE.weightedSLPruferPhase_terminal_eq_iff_eq_slSeparatedEigenvalue
    zero_lt_one hwc hq0 hc hwc_lb hα hβ]
  let lam₁ := ODE.slSeparatedEigenvalue 1 0 α β 0 1 n
  have hphase_eq :
      ODE.weightedSLPruferPhase (fun _ ↦ c) 0 (lam₁ / c) (Real.pi - α) 0 1 1 =
        ODE.weightedSLPruferPhase 1 0 lam₁ (Real.pi - α) 0 1 1 := by
    refine ODE.eqOn_weightedSLPruferPhase_of_eq_intervalIntegral zero_le_one hw1 hq0
      (ODE.continuousOn_weightedSLPruferPhase zero_le_one hwc hq0 (lam₁ / c) (Real.pi - α))
      (fun y hy ↦ ?_) (right_mem_Icc.mpr zero_le_one)
    have hint := ODE.weightedSLPruferPhase_eq_intervalIntegral
      (w := fun _ ↦ c) (q := 0) (lam := lam₁ / c) (θ₀ := Real.pi - α) zero_le_one hwc hq0 hy
    have hrew : ∀ t, (lam₁ / c) * c - (0 : ℝ → ℝ) t =
        lam₁ * (1 : ℝ → ℝ) t - (0 : ℝ → ℝ) t := fun t ↦ by
      simp only [Pi.zero_apply, Pi.one_apply, mul_one, div_mul_cancel₀ _ hc.ne']
    simpa only [hrew] using hint
  rw [hphase_eq]
  exact ODE.weightedSLPruferPhase_slSeparatedEigenvalue_terminal
    zero_lt_one hw1 hq0 zero_lt_one hw1_lb hα hβ

private lemma pruferPhase_zero_weight_eqOn {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 1)) (α : ℝ) :
    EqOn (ODE.weightedSLPruferPhase p 0 0 (Real.pi - α) 0 1)
      (ODE.weightedSLPruferPhase 1 0 0 (Real.pi - α) 0 1) (Icc 0 1) := by
  have hw1 : IntegrableOn (1 : ℝ → ℝ) (Icc 0 1) := unitWeight_integrableOn_le 0 1
  have hq0 : IntegrableOn (0 : ℝ → ℝ) (Icc 0 1) := zeroPot_integrableOn_le 0 1
  refine ODE.eqOn_weightedSLPruferPhase_of_eq_intervalIntegral zero_le_one hw1 hq0
    (ODE.continuousOn_weightedSLPruferPhase zero_le_one hp hq0 0 (Real.pi - α)) fun y hy ↦ ?_
  have hint := ODE.weightedSLPruferPhase_eq_intervalIntegral
    (w := p) (q := 0) (lam := 0) (θ₀ := Real.pi - α) zero_le_one hp hq0 hy
  simpa only [zero_mul, Pi.one_apply] using hint

private lemma stringEigenvalue_pos_iff_one_pos {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) :
    0 < stringEigenvalue p α β 0 ↔ 0 < stringEigenvalue 1 α β 0 := by
  have hw1 : IntegrableOn (1 : ℝ → ℝ) (Icc 0 1) := unitWeight_integrableOn_le 0 1
  have hq0 : IntegrableOn (0 : ℝ → ℝ) (Icc 0 1) := zeroPot_integrableOn_le 0 1
  have hw1_lb := unitWeight_ae_lb_le 0 1
  rw [stringEigenvalue_def, stringEigenvalue_def,
    ← ODE.weightedSLPruferPhase_terminal_lt_iff_lt_slSeparatedEigenvalue
      zero_lt_one hp hq0 hc_p hp_lb hα hβ,
    ← ODE.weightedSLPruferPhase_terminal_lt_iff_lt_slSeparatedEigenvalue
      zero_lt_one hw1 hq0 zero_lt_one hw1_lb hα hβ,
    pruferPhase_zero_weight_eqOn hp α (right_mem_Icc.mpr zero_le_one)]

private lemma stringEigenvalue_neg_iff_one_neg {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) :
    stringEigenvalue p α β 0 < 0 ↔ stringEigenvalue 1 α β 0 < 0 := by
  have hw1 : IntegrableOn (1 : ℝ → ℝ) (Icc 0 1) := unitWeight_integrableOn_le 0 1
  have hq0 : IntegrableOn (0 : ℝ → ℝ) (Icc 0 1) := zeroPot_integrableOn_le 0 1
  have hw1_lb := unitWeight_ae_lb_le 0 1
  rw [stringEigenvalue_def, stringEigenvalue_def,
    ← ODE.lt_weightedSLPruferPhase_terminal_iff_slSeparatedEigenvalue_lt
      zero_lt_one hp hq0 hc_p hp_lb hα hβ,
    ← ODE.lt_weightedSLPruferPhase_terminal_iff_slSeparatedEigenvalue_lt
      zero_lt_one hw1 hq0 zero_lt_one hw1_lb hα hβ,
    pruferPhase_zero_weight_eqOn hp α (right_mem_Icc.mpr zero_le_one)]

private lemma stringEigenvalue_nonneg_of_one_nonneg {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi)
    (h1 : 0 ≤ stringEigenvalue 1 α β 0) :
    0 ≤ stringEigenvalue p α β 0 :=
  not_lt.mp
    ((not_congr (stringEigenvalue_neg_iff_one_neg hp hc_p hp_lb hα hβ)).mpr (not_lt.mpr h1))

private lemma stringEigenvalue_nonpos_of_one_nonpos {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi)
    (h1 : stringEigenvalue 1 α β 0 ≤ 0) :
    stringEigenvalue p α β 0 ≤ 0 :=
  not_lt.mp
    ((not_congr (stringEigenvalue_pos_iff_one_pos hp hc_p hp_lb hα hβ)).mpr (not_lt.mpr h1))

private lemma ae_inv_bounds_to_weight_bounds {p : ℝ → ℝ} {c_p c_lo c_hi : ℝ}
    (hc_p : 0 < c_p) (hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x)
    (hc_lo : 0 < c_lo) (hlo : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_lo ≤ (p x)⁻¹)
    (hhi : ∀ᵐ x ∂volume.restrict (Icc 0 1), (p x)⁻¹ ≤ c_hi) :
    0 < c_hi ∧ c_lo ≤ c_hi ∧
      (∀ᵐ x ∂volume.restrict (Icc 0 1), c_hi⁻¹ ≤ p x) ∧
      (∀ᵐ x ∂volume.restrict (Icc 0 1), p x ≤ c_lo⁻¹) := by
  have : NeZero (volume.restrict (Icc (0 : ℝ) 1)) := ⟨volume_restrict_Icc_ne_zero zero_lt_one⟩
  obtain ⟨x₀, hx₀⟩ := (hlo.and hhi).exists
  have hlo_hi : c_lo ≤ c_hi := hx₀.1.trans hx₀.2
  have hc_hi : 0 < c_hi := hc_lo.trans_le hlo_hi
  have hp_ub : ∀ᵐ x ∂volume.restrict (Icc 0 1), p x ≤ c_lo⁻¹ := by
    filter_upwards [hlo] with x hxlo
    exact (inv_inv (p x)).symm.trans_le (inv_anti₀ hc_lo hxlo)
  have hp_lb2 : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_hi⁻¹ ≤ p x := by
    filter_upwards [hp_lb, hhi] with x hxp hxhi
    have hinv_pos : 0 < (p x)⁻¹ := inv_pos.mpr (hc_p.trans_le hxp)
    simpa only [inv_inv] using inv_anti₀ hinv_pos hxhi
  exact ⟨hc_hi, hlo_hi, hp_lb2, hp_ub⟩

private lemma theorem_3_2_ae_nonneg {p : ℝ → ℝ} {α β c_p c_lo c_hi : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x)
    (hc_lo : 0 < c_lo) (hlo : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_lo ≤ (p x)⁻¹)
    (hhi : ∀ᵐ x ∂volume.restrict (Icc 0 1), (p x)⁻¹ ≤ c_hi)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi)
    (h1_nn : 0 ≤ stringEigenvalue 1 α β 0) :
    stringEigenvalue 1 α β 0 * c_lo ≤ stringEigenvalue p α β 0 ∧
      stringEigenvalue p α β 0 ≤ stringEigenvalue 1 α β 0 * c_hi := by
  obtain ⟨hc_hi, _, hp_ge, hp_le⟩ := ae_inv_bounds_to_weight_bounds hc_p hp_lb hc_lo hlo hhi
  have hp_nn : 0 ≤ stringEigenvalue p α β 0 :=
    stringEigenvalue_nonneg_of_one_nonneg hp hc_p hp_lb hα hβ h1_nn
  have hq0 : IntegrableOn (0 : ℝ → ℝ) (Icc 0 1) := zeroPot_integrableOn_le 0 1
  have hc_lo_inv : 0 < c_lo⁻¹ := inv_pos.mpr hc_lo
  have hc_hi_inv : 0 < c_hi⁻¹ := inv_pos.mpr hc_hi
  have hw_lo : IntegrableOn (fun _ : ℝ ↦ c_lo⁻¹) (Icc 0 1) :=
    continuousOn_const.integrableOn_Icc
  have hw_hi : IntegrableOn (fun _ : ℝ ↦ c_hi⁻¹) (Icc 0 1) :=
    continuousOn_const.integrableOn_Icc
  have hlo_const : stringEigenvalue (fun _ ↦ c_lo⁻¹) α β 0 = stringEigenvalue 1 α β 0 * c_lo := by
    rw [stringEigenvalue_const_eq hc_lo_inv hα hβ 0, div_inv_eq_mul]
  have hhi_const : stringEigenvalue (fun _ ↦ c_hi⁻¹) α β 0 = stringEigenvalue 1 α β 0 * c_hi := by
    rw [stringEigenvalue_const_eq hc_hi_inv hα hβ 0, div_inv_eq_mul]
  have hlo_nn : 0 ≤ stringEigenvalue (fun _ ↦ c_lo⁻¹) α β 0 := by
    rw [hlo_const]; exact mul_nonneg h1_nn hc_lo.le
  have hlow : stringEigenvalue 1 α β 0 * c_lo ≤ stringEigenvalue p α β 0 := by
    rw [← hlo_const, stringEigenvalue_def, stringEigenvalue_def]
    refine ODE.slSeparatedEigenvalue_le_of_mul_le zero_lt_one hp hw_lo hq0 hc_p hp_lb hc_lo_inv
      (Eventually.of_forall fun _ ↦ le_rfl) hα hβ ?_
    rw [stringEigenvalue_def] at hlo_nn
    filter_upwards [hp_le] with t ht
    exact mul_le_mul_of_nonneg_left ht hlo_nn
  have hupp : stringEigenvalue p α β 0 ≤ stringEigenvalue 1 α β 0 * c_hi := by
    rw [← hhi_const, stringEigenvalue_def, stringEigenvalue_def]
    refine ODE.slSeparatedEigenvalue_le_of_mul_le zero_lt_one hw_hi hp hq0 hc_hi_inv
      (Eventually.of_forall fun _ ↦ le_rfl) hc_p hp_lb hα hβ ?_
    rw [stringEigenvalue_def] at hp_nn
    filter_upwards [hp_ge] with t ht
    exact mul_le_mul_of_nonneg_left ht hp_nn
  exact ⟨hlow, hupp⟩

private lemma theorem_3_2_ae_nonpos {p : ℝ → ℝ} {α β c_p c_lo c_hi : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x)
    (hc_lo : 0 < c_lo) (hlo : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_lo ≤ (p x)⁻¹)
    (hhi : ∀ᵐ x ∂volume.restrict (Icc 0 1), (p x)⁻¹ ≤ c_hi)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi)
    (h1_np : stringEigenvalue 1 α β 0 ≤ 0) :
    stringEigenvalue 1 α β 0 * c_hi ≤ stringEigenvalue p α β 0 ∧
      stringEigenvalue p α β 0 ≤ stringEigenvalue 1 α β 0 * c_lo := by
  obtain ⟨hc_hi, _, hp_ge, hp_le⟩ := ae_inv_bounds_to_weight_bounds hc_p hp_lb hc_lo hlo hhi
  have hp_np : stringEigenvalue p α β 0 ≤ 0 :=
    stringEigenvalue_nonpos_of_one_nonpos hp hc_p hp_lb hα hβ h1_np
  have hq0 : IntegrableOn (0 : ℝ → ℝ) (Icc 0 1) := zeroPot_integrableOn_le 0 1
  have hc_lo_inv : 0 < c_lo⁻¹ := inv_pos.mpr hc_lo
  have hc_hi_inv : 0 < c_hi⁻¹ := inv_pos.mpr hc_hi
  have hw_lo : IntegrableOn (fun _ : ℝ ↦ c_lo⁻¹) (Icc 0 1) :=
    continuousOn_const.integrableOn_Icc
  have hw_hi : IntegrableOn (fun _ : ℝ ↦ c_hi⁻¹) (Icc 0 1) :=
    continuousOn_const.integrableOn_Icc
  have hlo_const : stringEigenvalue (fun _ ↦ c_lo⁻¹) α β 0 = stringEigenvalue 1 α β 0 * c_lo := by
    rw [stringEigenvalue_const_eq hc_lo_inv hα hβ 0, div_inv_eq_mul]
  have hhi_const : stringEigenvalue (fun _ ↦ c_hi⁻¹) α β 0 = stringEigenvalue 1 α β 0 * c_hi := by
    rw [stringEigenvalue_const_eq hc_hi_inv hα hβ 0, div_inv_eq_mul]
  have hhi_np : stringEigenvalue (fun _ ↦ c_hi⁻¹) α β 0 ≤ 0 := by
    rw [hhi_const]; exact mul_nonpos_of_nonpos_of_nonneg h1_np hc_hi.le
  have hlow : stringEigenvalue 1 α β 0 * c_hi ≤ stringEigenvalue p α β 0 := by
    rw [← hhi_const, stringEigenvalue_def, stringEigenvalue_def]
    refine ODE.slSeparatedEigenvalue_le_of_mul_le zero_lt_one hp hw_hi hq0 hc_p hp_lb hc_hi_inv
      (Eventually.of_forall fun _ ↦ le_rfl) hα hβ ?_
    rw [stringEigenvalue_def] at hhi_np
    filter_upwards [hp_ge] with t ht
    exact mul_le_mul_of_nonpos_left ht hhi_np
  have hupp : stringEigenvalue p α β 0 ≤ stringEigenvalue 1 α β 0 * c_lo := by
    rw [← hlo_const, stringEigenvalue_def, stringEigenvalue_def]
    refine ODE.slSeparatedEigenvalue_le_of_mul_le zero_lt_one hw_lo hp hq0 hc_lo_inv
      (Eventually.of_forall fun _ ↦ le_rfl) hc_p hp_lb hα hβ ?_
    rw [stringEigenvalue_def] at hp_np
    filter_upwards [hp_le] with t ht
    exact mul_le_mul_of_nonpos_left ht hp_np
  exact ⟨hlow, hupp⟩

/-- **Theorem 3.2 (a.e. bounded `L¹` weights on `[0, 1]`)**: whenever `0 < c_lo ≤ᵐ p⁻¹ ≤ᵐ c_hi` on
`Icc 0 1`, `min (λ₀(1) * c_lo) (λ₀(1) * c_hi) ≤ λ₀(p) ≤ max (λ₀(1) * c_lo) (λ₀(1) * c_hi)`. -/
theorem theorem_3_2_ae_bounds {p : ℝ → ℝ} {α β c_p c_lo c_hi : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x)
    (hc_lo : 0 < c_lo) (hlo : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_lo ≤ (p x)⁻¹)
    (hhi : ∀ᵐ x ∂volume.restrict (Icc 0 1), (p x)⁻¹ ≤ c_hi)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) :
    min (stringEigenvalue 1 α β 0 * c_lo) (stringEigenvalue 1 α β 0 * c_hi) ≤
        stringEigenvalue p α β 0 ∧
      stringEigenvalue p α β 0 ≤
        max (stringEigenvalue 1 α β 0 * c_lo) (stringEigenvalue 1 α β 0 * c_hi) := by
  obtain ⟨_, hlo_hi, _, _⟩ := ae_inv_bounds_to_weight_bounds hc_p hp_lb hc_lo hlo hhi
  rcases le_total 0 (stringEigenvalue 1 α β 0) with hnn | hnp
  · obtain ⟨h1, h2⟩ := theorem_3_2_ae_nonneg hp hc_p hp_lb hc_lo hlo hhi hα hβ hnn
    have hmul : stringEigenvalue 1 α β 0 * c_lo ≤ stringEigenvalue 1 α β 0 * c_hi :=
      mul_le_mul_of_nonneg_left hlo_hi hnn
    rw [min_eq_left hmul, max_eq_right hmul]
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := theorem_3_2_ae_nonpos hp hc_p hp_lb hc_lo hlo hhi hα hβ hnp
    have hmul : stringEigenvalue 1 α β 0 * c_hi ≤ stringEigenvalue 1 α β 0 * c_lo :=
      mul_le_mul_of_nonpos_left hlo_hi hnp
    rw [min_eq_right hmul, max_eq_left hmul]
    exact ⟨h1, h2⟩

private lemma continuousOn_inv_image_bounds {p : ℝ → ℝ} {c_p : ℝ}
    (hp_cont : ContinuousOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ x ∈ Icc (0 : ℝ) 1, c_p ≤ p x) :
    IntegrableOn p (Icc 0 1) ∧
      (∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x) ∧
      0 < sInf ((fun x ↦ (p x)⁻¹) '' Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, sInf ((fun x ↦ (p x)⁻¹) '' Icc 0 1) ≤ (p x)⁻¹) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (p x)⁻¹ ≤ sSup ((fun x ↦ (p x)⁻¹) '' Icc 0 1)) := by
  have hp_ne : ∀ x ∈ Icc (0 : ℝ) 1, p x ≠ 0 := fun x hx ↦ (hc_p.trans_le (hp_lb x hx)).ne'
  have hinv_cont : ContinuousOn (fun x ↦ (p x)⁻¹) (Icc 0 1) := hp_cont.inv₀ hp_ne
  let S := (fun x ↦ (p x)⁻¹) '' Icc (0 : ℝ) 1
  have hS_comp : IsCompact S := isCompact_Icc.image_of_continuousOn hinv_cont
  have hS_ne : S.Nonempty := ⟨(p 0)⁻¹, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hS_comp.sInf_mem hS_ne
  have hsInf_pos : 0 < sInf S := by
    rw [← hx₀_eq]
    exact inv_pos.mpr (hc_p.trans_le (hp_lb x₀ hx₀))
  have hlo : ∀ x ∈ Icc (0 : ℝ) 1, sInf S ≤ (p x)⁻¹ := fun x hx ↦
    csInf_le hS_comp.bddBelow ⟨x, hx, rfl⟩
  have hhi : ∀ x ∈ Icc (0 : ℝ) 1, (p x)⁻¹ ≤ sSup S := fun x hx ↦
    le_csSup hS_comp.bddAbove ⟨x, hx, rfl⟩
  have hae_lb : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), c_p ≤ p x :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hp_lb)
  exact ⟨hp_cont.integrableOn_Icc, hae_lb, hsInf_pos, hlo, hhi⟩

/-- **Theorem 3.2 (repaired `[0, 1]` domain, `0 ≤ λ₀(1, α, β)` case)**: when
`0 ≤ stringEigenvalue 1 α β 0`,
`λ₀(1, α, β) * min_{[0,1]} p⁻¹ ≤ λ₀(p, α, β) ≤ λ₀(1, α, β) * max_{[0,1]} p⁻¹`. -/
theorem theorem_3_2_nonneg {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp_cont : ContinuousOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ x ∈ Icc (0 : ℝ) 1, c_p ≤ p x)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi)
    (h1_nn : 0 ≤ stringEigenvalue 1 α β 0) :
    stringEigenvalue 1 α β 0 * sInf ((fun x ↦ (p x)⁻¹) '' Icc 0 1) ≤ stringEigenvalue p α β 0 ∧
      stringEigenvalue p α β 0 ≤
        stringEigenvalue 1 α β 0 * sSup ((fun x ↦ (p x)⁻¹) '' Icc 0 1) := by
  obtain ⟨hp_int, hae_lb, hsInf_pos, hlo, hhi⟩ :=
    continuousOn_inv_image_bounds hp_cont hc_p hp_lb
  exact theorem_3_2_ae_nonneg hp_int hc_p hae_lb hsInf_pos
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hlo))
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hhi)) hα hβ h1_nn

/-- **Theorem 3.2 (repaired `[0, 1]` domain, `λ₀(1, α, β) ≤ 0` case)**: when
`stringEigenvalue 1 α β 0 ≤ 0`, both inequalities reverse:
`λ₀(1, α, β) * max_{[0,1]} p⁻¹ ≤ λ₀(p, α, β) ≤ λ₀(1, α, β) * min_{[0,1]} p⁻¹`. -/
theorem theorem_3_2_nonpos {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp_cont : ContinuousOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ x ∈ Icc (0 : ℝ) 1, c_p ≤ p x)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi)
    (h1_np : stringEigenvalue 1 α β 0 ≤ 0) :
    stringEigenvalue 1 α β 0 * sSup ((fun x ↦ (p x)⁻¹) '' Icc 0 1) ≤ stringEigenvalue p α β 0 ∧
      stringEigenvalue p α β 0 ≤
        stringEigenvalue 1 α β 0 * sInf ((fun x ↦ (p x)⁻¹) '' Icc 0 1) := by
  obtain ⟨hp_int, hae_lb, hsInf_pos, hlo, hhi⟩ :=
    continuousOn_inv_image_bounds hp_cont hc_p hp_lb
  exact theorem_3_2_ae_nonpos hp_int hc_p hae_lb hsInf_pos
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hlo))
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hhi)) hα hβ h1_np

/-- **Theorem 3.2 (repaired unified form on `[0, 1]`)**:
`min (λ₀(1) * min_{[0,1]} p⁻¹) (λ₀(1) * max_{[0,1]} p⁻¹) ≤ λ₀(p) ≤
max (λ₀(1) * min_{[0,1]} p⁻¹) (λ₀(1) * max_{[0,1]} p⁻¹)`. -/
theorem theorem_3_2_repaired {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp_cont : ContinuousOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ x ∈ Icc (0 : ℝ) 1, c_p ≤ p x)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) :
    min (stringEigenvalue 1 α β 0 * sInf ((fun x ↦ (p x)⁻¹) '' Icc 0 1))
        (stringEigenvalue 1 α β 0 * sSup ((fun x ↦ (p x)⁻¹) '' Icc 0 1)) ≤
        stringEigenvalue p α β 0 ∧
      stringEigenvalue p α β 0 ≤
        max (stringEigenvalue 1 α β 0 * sInf ((fun x ↦ (p x)⁻¹) '' Icc 0 1))
          (stringEigenvalue 1 α β 0 * sSup ((fun x ↦ (p x)⁻¹) '' Icc 0 1)) := by
  obtain ⟨hp_int, hae_lb, hsInf_pos, hlo, hhi⟩ :=
    continuousOn_inv_image_bounds hp_cont hc_p hp_lb
  exact theorem_3_2_ae_bounds hp_int hc_p hae_lb hsInf_pos
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hlo))
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hhi)) hα hβ

private lemma stringZeroSolution_isWeightedSLSolOn {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (α : ℝ) :
    ODE.IsWeightedSLSolOn p 0 0 0 1
      (fun x ↦ Real.sin α - x * Real.cos α) (fun _ ↦ -Real.cos α) := by
  refine ⟨zero_le_one, hp, zeroPot_integrableOn_le 0 1,
    (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)),
    continuousOn_const, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · simp only [zero_mul, sub_zero, intervalIntegral.integral_const, smul_eq_mul]; ring
  · simp only [Pi.zero_apply, zero_mul, sub_zero, intervalIntegral.integral_zero, add_zero]

private lemma stringZeroSol_eqOn {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 1)) (α : ℝ) :
    EqOn (ODE.weightedSLBoundarySol p 0 0 α 0 1)
        (fun x ↦ Real.sin α - x * Real.cos α) (Icc 0 1) ∧
      EqOn (ODE.weightedSLBoundarySolDeriv p 0 0 α 0 1) (fun _ ↦ -Real.cos α) (Icc 0 1) := by
  refine ODE.eqOn_of_isWeightedSLSolOn
    (ODE.isWeightedSLSolOn_weightedSLBoundarySol zero_le_one hp (zeroPot_integrableOn_le 0 1) 0 α)
    (stringZeroSolution_isWeightedSLSolOn hp α) (left_mem_Icc.mpr zero_le_one) ?_ ?_
  · simp [ODE.weightedSLBoundarySol_initial]
  · simp [ODE.weightedSLBoundarySolDeriv_initial]

private lemma pruferPhase_zero_gt_pi_of_lt_pi_div_four {p : ℝ → ℝ} {α : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hα : α ∈ Ioc 0 Real.pi) (hα_lt : α < Real.pi / 4) :
    Real.pi < ODE.weightedSLPruferPhase p 0 0 (Real.pi - α) 0 1 1 := by
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα.1], by linarith [Real.pi_pos]⟩
  have hsin_lt : Real.sin α < Real.cos α := by
    have hs := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos, hα.1], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα_lt
    have hc := Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos, hα.1], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα_lt
    linarith [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hx₀_mem : Real.sin α / Real.cos α ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos])) hcos_pos,
      (div_lt_one hcos_pos).mpr hsin_lt⟩
  let x₀ := Real.sin α / Real.cos α
  have hsol_zero : ODE.weightedSLBoundarySol p 0 0 α 0 1 x₀ = 0 := by
    rw [(stringZeroSol_eqOn hp α).1 (Ioo_subset_Icc_self hx₀_mem)]
    dsimp only [x₀]; field_simp [hcos_pos.ne']; ring
  rw [ODE.weightedSLBoundarySol_eq_mul_sin zero_le_one hp (zeroPot_integrableOn_le 0 1)
    (Ioo_subset_Icc_self hx₀_mem), mul_eq_zero_iff_left
      (ODE.weightedSLPruferAmp_ne_zero p 0 0 (Real.pi - α) 0 1 x₀)] at hsol_zero
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsol_zero
  have hθ_pos : 0 < ODE.weightedSLPruferPhase p 0 0 (Real.pi - α) 0 1 x₀ :=
    ODE.weightedSLPruferPhase_pos_of_mem_Ioc hp (zeroPot_integrableOn_le 0 1)
      (by linarith [hα.2]) (Ioo_subset_Ioc_self hx₀_mem)
  have hk_pos : (0 : ℝ) < (k : ℝ) := pos_of_mul_pos_left (hk.symm ▸ hθ_pos) Real.pi_pos.le
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_pos.mp hk_pos)
  have hlt1 := ODE.weightedSLPruferPhase_gt_of_eq_int_mul_pi (k := k)
    hp (zeroPot_integrableOn_le 0 1) (Ioo_subset_Icc_self hx₀_mem) hk.symm ⟨hx₀_mem.2, le_rfl⟩
  have hpi_le : Real.pi ≤ (k : ℝ) * Real.pi := by nlinarith [hk_ge1, Real.pi_pos]
  exact hpi_le.trans_lt hlt1

private lemma stringEigenvalue_neg_of_lt_pi_div_four {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) (hα_lt : α < Real.pi / 4) :
    stringEigenvalue p α β 0 < 0 := by
  rw [stringEigenvalue_def, ← ODE.lt_weightedSLPruferPhase_terminal_iff_slSeparatedEigenvalue_lt
    zero_lt_one hp (zeroPot_integrableOn_le 0 1) hc_p hp_lb hα hβ]
  have hgt := pruferPhase_zero_gt_pi_of_lt_pi_div_four hp hα hα_lt
  simp only [Nat.cast_zero, zero_mul, zero_add]
  linarith [hβ.1]

private lemma inv_one_add_Icc01_sInf_sSup :
    sInf ((fun x : ℝ ↦ (1 + x)⁻¹) '' Icc 0 1) = 1 / 2 ∧
      sSup ((fun x : ℝ ↦ (1 + x)⁻¹) '' Icc 0 1) = 1 := by
  let S := (fun x : ℝ ↦ (1 + x)⁻¹) '' Icc (0 : ℝ) 1
  have hne : S.Nonempty := ⟨1, 0, left_mem_Icc.mpr zero_le_one, by norm_num⟩
  have hbdd_lo : BddBelow S := ⟨1 / 2, fun y ⟨x, hx, hy⟩ ↦ hy ▸ by
    rw [one_div, inv_le_inv₀ (by norm_num) (by linarith [hx.1])]; linarith [hx.2]⟩
  have hbdd_hi : BddAbove S := ⟨1, fun y ⟨x, hx, hy⟩ ↦ hy ▸
    inv_le_one_of_one_le₀ (by linarith [hx.1])⟩
  have hsInf : sInf S = 1 / 2 := le_antisymm
    (csInf_le hbdd_lo ⟨1, right_mem_Icc.mpr zero_le_one, by norm_num⟩)
    (le_csInf hne fun y ⟨x, hx, hy⟩ ↦ hy ▸ by
      rw [one_div, inv_le_inv₀ (by norm_num) (by linarith [hx.1])]; linarith [hx.2])
  have hsSup : sSup S = 1 := le_antisymm
    (csSup_le hne fun y ⟨x, hx, hy⟩ ↦ hy ▸ inv_le_one_of_one_le₀ (by linarith [hx.1]))
    (le_csSup hbdd_hi ⟨0, left_mem_Icc.mpr zero_le_one, by norm_num⟩)
  exact ⟨hsInf, hsSup⟩

private lemma one_add_ne_ae_const (c : ℝ) (hc : c = 1 ∨ c = 2) :
    ¬ ((fun x : ℝ ↦ (1 : ℝ) + x) =ᵐ[volume.restrict (Icc 0 1)] fun _ ↦ c) := by
  intro hae
  have hae_ioo : (fun x : ℝ ↦ (1 : ℝ) + x) =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ c :=
    ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hae
  have hfalse : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), False := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ioo] with x hx heq
    rcases hc with rfl | rfl <;> linarith [hx.1, hx.2, heq]
  have h0 : volume (Ioo (0 : ℝ) 1) = 0 := by
    have h1 : volume.restrict (Ioo (0 : ℝ) 1) {x | ¬ False} = 0 := ae_iff.mp hfalse
    simp at h1
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h0
  norm_num at h0

private lemma stringEigenvalue_one_add_ne_const {c : ℝ} (hc : c = 1 ∨ c = 2)
    (h1_neg : stringEigenvalue 1 (Real.pi / 6) 0 0 < 0)
    (h1_ge : ∀ x ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ 1 + x)
    (hle2 : ∀ x ∈ Icc (0 : ℝ) 1, 1 + x ≤ 2) :
    stringEigenvalue (fun x ↦ 1 + x) (Real.pi / 6) 0 0 ≠
      stringEigenvalue 1 (Real.pi / 6) 0 0 / c := by
  intro heq
  have hc_pos : 0 < c := by rcases hc with rfl | rfl <;> norm_num
  have hα : Real.pi / 6 ∈ Ioc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hβ : (0 : ℝ) ∈ Ico 0 Real.pi := ⟨le_rfl, Real.pi_pos⟩
  have hp_int : IntegrableOn (fun x : ℝ ↦ 1 + x) (Icc 0 1) :=
    (continuousOn_const.add continuousOn_id).integrableOn_Icc
  have hwc_int : IntegrableOn (fun _ : ℝ ↦ c) (Icc 0 1) :=
    continuousOn_const.integrableOn_Icc
  have hq0 : IntegrableOn (0 : ℝ → ℝ) (Icc 0 1) := zeroPot_integrableOn_le 0 1
  have hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), (1 : ℝ) ≤ 1 + x :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall h1_ge)
  have hc_lb : ∀ᵐ _ ∂volume.restrict (Icc (0 : ℝ) 1), c ≤ c := Eventually.of_forall fun _ ↦ le_rfl
  have heq_const : stringEigenvalue (fun x ↦ 1 + x) (Real.pi / 6) 0 0 =
      stringEigenvalue (fun _ ↦ c) (Real.pi / 6) 0 0 := by
    rw [heq, stringEigenvalue_const_eq hc_pos hα hβ 0]
  have hlam_neg : stringEigenvalue (fun x ↦ 1 + x) (Real.pi / 6) 0 0 < 0 := by
    rw [heq]; exact div_neg_of_neg_of_pos h1_neg hc_pos
  have hsign :
      (fun x ↦ (0 : ℝ → ℝ) x -
          ODE.slSeparatedEigenvalue (fun _ ↦ c) 0 (Real.pi / 6) 0 0 1 0 * c)
        ≤ᵐ[volume.restrict (Icc 0 1)]
        (fun x ↦ (0 : ℝ → ℝ) x -
          ODE.slSeparatedEigenvalue (fun x ↦ 1 + x) 0 (Real.pi / 6) 0 0 1 0 * (1 + x)) ∨
      (fun x ↦ (0 : ℝ → ℝ) x -
          ODE.slSeparatedEigenvalue (fun x ↦ 1 + x) 0 (Real.pi / 6) 0 0 1 0 * (1 + x))
        ≤ᵐ[volume.restrict (Icc 0 1)]
        (fun x ↦ (0 : ℝ → ℝ) x -
          ODE.slSeparatedEigenvalue (fun _ ↦ c) 0 (Real.pi / 6) 0 0 1 0 * c) := by
    simp only [← stringEigenvalue_def, Pi.zero_apply, zero_sub, ← heq_const]
    rcases hc with rfl | rfl
    · left
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      nlinarith [h1_ge x hx, hlam_neg]
    · right
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      nlinarith [hle2 x hx, hlam_neg]
  have hae := ODE.ae_eq_of_slSeparatedEigenvalue_zero_const_sign zero_lt_one hp_int hq0 hwc_int
    hq0 zero_lt_one hp_lb hc_pos hc_lb hα hβ hsign
  have hconst_ae : (fun x : ℝ ↦ 1 + x) =ᵐ[volume.restrict (Icc 0 1)] fun _ ↦ c := by
    filter_upwards [hae] with x hx
    simp only [← stringEigenvalue_def, Pi.zero_apply, zero_sub, ← heq_const] at hx
    exact mul_left_cancel₀ hlam_neg.ne (by linarith)
  exact one_add_ne_ae_const c hc hconst_ae

/-- **Counterexample to the unsplit printed bounds in Theorem 3.2**: even after correcting the
domain `[0, π]` to `[0, 1]`, the smooth weight `p(x) = 1 + x` with `(α, β) = (π / 6, 0)` has
`λ₀(1, π/6, 0) < 0` and strictly violates BOTH printed bounds simultaneously:
`λ₀(p, π/6, 0) < λ₀(1, π/6, 0) * min_{[0,1]} p⁻¹` and
`λ₀(1, π/6, 0) * max_{[0,1]} p⁻¹ < λ₀(p, π/6, 0)`. -/
theorem counterexample_theorem_3_2_neg :
    ∃ (p : ℝ → ℝ) (α β : ℝ),
      α ∈ Ioc 0 Real.pi ∧ β ∈ Ico 0 Real.pi ∧
      ContDiff ℝ ⊤ p ∧ (∀ x ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ p x) ∧
      stringEigenvalue 1 α β 0 < 0 ∧
      stringEigenvalue p α β 0 <
        stringEigenvalue 1 α β 0 * sInf ((fun x ↦ (p x)⁻¹) '' Icc 0 1) ∧
      stringEigenvalue 1 α β 0 * sSup ((fun x ↦ (p x)⁻¹) '' Icc 0 1) <
        stringEigenvalue p α β 0 := by
  let p : ℝ → ℝ := fun x ↦ 1 + x
  let α : ℝ := Real.pi / 6
  let β : ℝ := 0
  have hα : α ∈ Ioc 0 Real.pi := ⟨by dsimp [α]; positivity, by dsimp [α]; linarith [Real.pi_pos]⟩
  have hβ : β ∈ Ico 0 Real.pi := ⟨le_rfl, Real.pi_pos⟩
  have hp_smooth : ContDiff ℝ ⊤ p := contDiff_const.add contDiff_id
  have hp_ge1 : ∀ x ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ p x := fun x hx ↦ by dsimp [p]; linarith [hx.1]
  have hp_le2 : ∀ x ∈ Icc (0 : ℝ) 1, p x ≤ 2 := fun x hx ↦ by dsimp [p]; linarith [hx.2]
  have hlam1_neg : stringEigenvalue 1 α β 0 < 0 :=
    stringEigenvalue_neg_of_lt_pi_div_four (unitWeight_integrableOn_le 0 1) zero_lt_one
      (unitWeight_ae_lb_le 0 1) hα hβ (by dsimp [α]; linarith [Real.pi_pos])
  obtain ⟨hsInf, hsSup⟩ := inv_one_add_Icc01_sInf_sSup
  obtain ⟨hle_lo, hle_hi⟩ := theorem_3_2_nonpos hp_smooth.continuous.continuousOn zero_lt_one
    hp_ge1 hα hβ hlam1_neg.le
  have hne1 : stringEigenvalue p α β 0 ≠ stringEigenvalue 1 α β 0 / 1 :=
    stringEigenvalue_one_add_ne_const (Or.inl rfl) hlam1_neg hp_ge1 hp_le2
  have hne2 : stringEigenvalue p α β 0 ≠ stringEigenvalue 1 α β 0 / 2 :=
    stringEigenvalue_one_add_ne_const (Or.inr rfl) hlam1_neg hp_ge1 hp_le2
  refine ⟨p, α, β, hα, hβ, hp_smooth, hp_ge1, hlam1_neg, ?_, ?_⟩
  · have hsInf' : sInf ((fun x ↦ (p x)⁻¹) '' Icc 0 1) = 1 / 2 := hsInf
    rw [hsInf'] at hle_hi ⊢
    refine lt_of_le_of_ne hle_hi ?_
    simpa [div_eq_mul_inv] using hne2
  · have hsSup' : sSup ((fun x ↦ (p x)⁻¹) '' Icc 0 1) = 1 := hsSup
    rw [hsSup', mul_one] at hle_lo ⊢
    refine lt_of_le_of_ne hle_lo ?_
    simpa [div_one] using hne1.symm

/-- **Domain typo check for Theorem 3.2 and Example 2**: on `[0, π]` (as written in the source
text), `min_{x ∈ [0, π]} (1 + x)⁻¹ ≠ 1 / 2` because `(1 + π)⁻¹ < 1 / 2`. -/
theorem sInf_inv_one_add_Icc_pi_ne_half :
    sInf ((fun x : ℝ ↦ (1 + x)⁻¹) '' Icc 0 Real.pi) ≠ 1 / 2 := by
  let S := (fun x : ℝ ↦ (1 + x)⁻¹) '' Icc (0 : ℝ) Real.pi
  have hbdd : BddBelow S := ⟨0, fun y ⟨x, hx, hy⟩ ↦ hy ▸ inv_nonneg.mpr (by linarith [hx.1])⟩
  have hmem : (1 + Real.pi)⁻¹ ∈ S := ⟨Real.pi, right_mem_Icc.mpr Real.pi_pos.le, rfl⟩
  have hle : sInf S ≤ (1 + Real.pi)⁻¹ := csInf_le hbdd hmem
  have hlt : (1 + Real.pi)⁻¹ < 1 / 2 := by
    rw [one_div, inv_lt_inv₀ (by linarith [Real.pi_pos]) (by norm_num)]
    linarith [Real.two_le_pi]
  exact (hle.trans_lt hlt).ne

/-- **Example 2 domain typo check**: for every `r > 0`, `min_{x ∈ [0, π]} (x^r + 1)⁻¹ ≠ 1 / 2`
because `1 < π` implies `1 < π^r`, so `(π^r + 1)⁻¹ < 1 / 2`. -/
theorem sInf_inv_rpow_add_one_Icc_pi_ne_half {r : ℝ} (hr : 0 < r) :
    sInf ((fun x : ℝ ↦ (x ^ r + 1)⁻¹) '' Icc 0 Real.pi) ≠ 1 / 2 := by
  let S := (fun x : ℝ ↦ (x ^ r + 1)⁻¹) '' Icc (0 : ℝ) Real.pi
  have hbdd : BddBelow S := ⟨0, fun y ⟨x, hx, hy⟩ ↦ hy ▸
    inv_nonneg.mpr (add_nonneg (Real.rpow_nonneg hx.1 r) zero_le_one)⟩
  have hmem : (Real.pi ^ r + 1)⁻¹ ∈ S := ⟨Real.pi, right_mem_Icc.mpr Real.pi_pos.le, rfl⟩
  have hle : sInf S ≤ (Real.pi ^ r + 1)⁻¹ := csInf_le hbdd hmem
  have hpi_gt : (1 : ℝ) < Real.pi ^ r := Real.one_lt_rpow (by linarith [Real.two_le_pi]) hr
  have hlt : (Real.pi ^ r + 1)⁻¹ < 1 / 2 := by
    rw [one_div, inv_lt_inv₀ (by linarith) (by norm_num)]; linarith
  exact (hle.trans_lt hlt).ne

/-- **Example 2 Corollary**: for every `r > 0`, the Dirichlet ground eigenvalue of
`S(x^r + 1, π, 0)` on `[0, 1]` satisfies `π^2 / 2 ≤ λ₀(x^r + 1, π, 0) ≤ π^2`. -/
theorem example_2_corollary {r : ℝ} (hr : 0 < r) :
    Real.pi ^ 2 / 2 ≤ stringEigenvalue (fun x ↦ x ^ r + 1) Real.pi 0 0 ∧
      stringEigenvalue (fun x ↦ x ^ r + 1) Real.pi 0 0 ≤ Real.pi ^ 2 := by
  let p : ℝ → ℝ := fun x ↦ x ^ r + 1
  have hp_cont : ContinuousOn p (Icc 0 1) :=
    ((Real.continuous_rpow_const hr.le).add continuous_const).continuousOn
  have hp_lb : ∀ x ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ p x := fun x hx ↦ by
    dsimp only [p]; linarith [Real.rpow_nonneg hx.1 r]
  let S := (fun x ↦ (p x)⁻¹) '' Icc (0 : ℝ) 1
  have hS_ne : S.Nonempty := ⟨(p 0)⁻¹, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  have hS_bdd_lo : BddBelow S := ⟨1 / 2, fun y ⟨x, hx, hy⟩ ↦ hy ▸ by
    dsimp only [p]
    have hx_le : x ^ r ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1 hx.2 hr.le
    rw [one_div, inv_le_inv₀ (by norm_num) (by linarith [Real.rpow_nonneg hx.1 r])]
    linarith⟩
  have hS_bdd_hi : BddAbove S := ⟨1, fun y ⟨x, hx, hy⟩ ↦ hy ▸
    inv_le_one_of_one_le₀ (hp_lb x hx)⟩
  have hsInf : sInf S = 1 / 2 := le_antisymm
    (csInf_le hS_bdd_lo ⟨1, right_mem_Icc.mpr zero_le_one, by simp [p]; norm_num⟩)
    (le_csInf hS_ne fun y ⟨x, hx, hy⟩ ↦ hy ▸ by
      dsimp only [p]
      have hx_le : x ^ r ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1 hx.2 hr.le
      rw [one_div, inv_le_inv₀ (by norm_num) (by linarith [Real.rpow_nonneg hx.1 r])]
      linarith)
  have hsSup : sSup S = 1 := le_antisymm
    (csSup_le hS_ne fun y ⟨x, hx, hy⟩ ↦ hy ▸ inv_le_one_of_one_le₀ (hp_lb x hx))
    (le_csSup hS_bdd_hi ⟨0, left_mem_Icc.mpr zero_le_one, by simp [p, Real.zero_rpow hr.ne']⟩)
  have hlam1 := stringEigenvalue_one_dirichlet_zero
  have hres := theorem_3_2_nonneg hp_cont zero_lt_one hp_lb ⟨Real.pi_pos, le_rfl⟩
    ⟨le_rfl, Real.pi_pos⟩ (hlam1.symm ▸ sq_nonneg Real.pi)
  rw [hlam1, hsInf, hsSup, mul_one, mul_one_div] at hres
  exact hres

end Theorem32

/-! ### 3. Hyperbolic Auxiliary Lemma, Theorem 3.3 Trichotomy, and Remark 4 -/

section Theorem33

/-- **Hyperbolic auxiliary inequality**: `0 < x * cosh x - sinh x` for all `x > 0`. -/
theorem hyperbolic_auxiliary_pos {x : ℝ} (hx : 0 < x) :
    0 < x * Real.cosh x - Real.sinh x := by
  let f : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hcont : ContinuousOn f (Icc 0 x) :=
    ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
  have hderiv : ∀ t ∈ Ioo 0 x, HasDerivAt f (t * Real.sinh t) t := fun t _ ↦ by
    have hd := ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
    exact hd.congr_deriv (by ring)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ t * Real.sinh t) hx hcont hderiv
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, sub_zero, eq_div_iff hx.ne'] at hslope
  have hc_pos : 0 < c * Real.sinh c := mul_pos hc.1 (Real.sinh_pos_iff.mpr hc.1)
  dsimp only [f] at hslope
  nlinarith

private lemma zero_sol_pos_on_Ioo_of_ge_pi_div_four {α x : ℝ}
    (hα_ge : Real.pi / 4 ≤ α) (hα_le : α ≤ Real.pi) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sin α - x * Real.cos α := by
  have hα_pos : 0 < α := lt_of_lt_of_le (by linarith [Real.pi_pos]) hα_ge
  by_cases hcos : 0 ≤ Real.cos α
  · have hsin_ge : Real.cos α ≤ Real.sin α := by
      by_cases hα2 : α ≤ Real.pi / 2
      · have hpi4_sin : Real.pi / 4 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hα_sin : α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos, hα_pos], hα2⟩
        have hpi4_cos : Real.pi / 4 ∈ Icc 0 Real.pi :=
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hα_cos : α ∈ Icc 0 Real.pi := ⟨hα_pos.le, hα_le⟩
        have hsin_ge2 : Real.sin (Real.pi / 4) ≤ Real.sin α :=
          Real.strictMonoOn_sin.monotoneOn hpi4_sin hα_sin hα_ge
        have hcos_le2 : Real.cos α ≤ Real.cos (Real.pi / 4) :=
          Real.strictAntiOn_cos.antitoneOn hpi4_cos hα_cos hα_ge
        linarith [Real.sin_pi_div_four, Real.cos_pi_div_four]
      · have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le hα_le
        have hcos_np : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
          (le_of_not_ge hα2) (by linarith [hα_le, Real.pi_pos])
        linarith
    rcases hcos.eq_or_lt with h0 | hpos
    · have hsin_ne : Real.sin α ≠ 0 := by
        intro hs0; nlinarith [Real.sin_sq_add_cos_sq α, h0, hs0]
      rw [← h0, mul_zero, sub_zero]
      exact lt_of_le_of_ne (by linarith) hsin_ne.symm
    · have hxcos : x * Real.cos α < Real.cos α := (mul_lt_iff_lt_one_left hpos).mpr hx.2
      linarith
  · rcases hα_le.eq_or_lt with hpi | hlt
    · rw [hpi, Real.sin_pi, Real.cos_pi]; linarith [hx.1]
    · have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hlt
      have hxcos_nonpos : x * Real.cos α ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hx.1.le (le_of_not_ge hcos)
      linarith

private lemma pruferPhase_zero_mem_Ioc_of_ge_pi_div_four {p : ℝ → ℝ} {α : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hα : α ∈ Ioc 0 Real.pi) (hα_ge : Real.pi / 4 ≤ α) :
    ODE.weightedSLPruferPhase p 0 0 (Real.pi - α) 0 1 1 ∈ Ioc 0 Real.pi := by
  have hpos : 0 < ODE.weightedSLPruferPhase p 0 0 (Real.pi - α) 0 1 1 :=
    ODE.weightedSLPruferPhase_pos_of_mem_Ioc hp (zeroPot_integrableOn_le 0 1)
      (by linarith [hα.2]) (right_mem_Ioc.mpr zero_lt_one)
  refine ⟨hpos, ?_⟩
  by_contra! hgt
  have hinit_lt : Real.pi - α < ((1 : ℤ) : ℝ) * Real.pi := by push_cast; linarith [hα.1]
  have hgt' : ((1 : ℤ) : ℝ) * Real.pi < ODE.weightedSLPruferPhase p 0 0 (Real.pi - α) 0 1 1 := by
    simpa only [Int.cast_one, one_mul] using hgt
  obtain ⟨x₀, ⟨hx₀, hθx₀⟩, _⟩ :=
    (ODE.existsUnique_mem_Ioo_weightedSLPruferPhase_eq_int_mul_pi_iff
      zero_lt_one hp (zeroPot_integrableOn_le 0 1) hinit_lt).mpr hgt'
  have hsol_zero : ODE.weightedSLBoundarySol p 0 0 α 0 1 x₀ = 0 := by
    rw [ODE.weightedSLBoundarySol_eq_mul_sin zero_le_one hp (zeroPot_integrableOn_le 0 1)
      (Ioo_subset_Icc_self hx₀), hθx₀]
    simp
  rw [(stringZeroSol_eqOn hp α).1 (Ioo_subset_Icc_self hx₀)] at hsol_zero
  exact (zero_sol_pos_on_Ioo_of_ge_pi_div_four hα_ge hα.2 hx₀).ne' hsol_zero

private lemma pruferPhase_zero_sin_sub {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 1)) (α β : ℝ) :
    ODE.weightedSLPruferAmp p 0 0 (Real.pi - α) 0 1 1 *
        Real.sin (ODE.weightedSLPruferPhase p 0 0 (Real.pi - α) 0 1 1 - (Real.pi - β)) =
      Real.cos α * Real.cos β - Real.sin (α - β) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hsin_eq := ODE.weightedSLBoundarySol_eq_mul_sin (lam := 0) (γ := α)
    zero_le_one hp (zeroPot_integrableOn_le 0 1) h1
  have hcos_eq := ODE.weightedSLBoundarySolDeriv_eq_mul_cos (lam := 0) (γ := α)
    zero_le_one hp (zeroPot_integrableOn_le 0 1) h1
  rw [(stringZeroSol_eqOn hp α).1 h1] at hsin_eq
  dsimp only at hsin_eq
  rw [one_mul] at hsin_eq
  rw [(stringZeroSol_eqOn hp α).2 h1] at hcos_eq
  rw [Real.sin_sub, Real.cos_pi_sub, Real.sin_pi_sub]
  have hmul : ODE.weightedSLPruferAmp p 0 0 (Real.pi - α) 0 1 1 *
      (Real.sin (ODE.weightedSLPruferPhase p 0 0 (Real.pi - α) 0 1 1) * (-Real.cos β) -
        Real.cos (ODE.weightedSLPruferPhase p 0 0 (Real.pi - α) 0 1 1) * Real.sin β) =
      (Real.sin α - Real.cos α) * (-Real.cos β) - (-Real.cos α) * Real.sin β := by
    linear_combination (-Real.cos β) * hsin_eq.symm - Real.sin β * hcos_eq.symm
  rw [hmul, Real.sin_sub]
  ring

private lemma trig_expr_pos_of_three_pi_div_four_lt {α β : ℝ}
    (hα_ge : Real.pi / 4 ≤ α) (hα_le : α ≤ Real.pi)
    (hβ_gt : 3 * Real.pi / 4 < β) (hβ_lt : β < Real.pi) :
    0 < Real.cos α * Real.cos β - Real.sin (α - β) := by
  have hα_pos : 0 < α := lt_of_lt_of_le (by linarith [Real.pi_pos]) hα_ge
  have hcos_neg : Real.cos β < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos, hβ_lt])
  have hsinβ_pos : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hβ_gt]) hβ_lt
  have hcb_neg : Real.cos β + Real.sin β < 0 := by
    have h1 : Real.cos β = -Real.cos (Real.pi - β) := by rw [Real.cos_pi_sub]; ring
    have h2 : Real.sin β = Real.sin (Real.pi - β) := (Real.sin_pi_sub β).symm
    have hsub_mem : Real.pi - β ∈ Ioo 0 (Real.pi / 4) := ⟨sub_pos.mpr hβ_lt, by linarith⟩
    have hsin_lt : Real.sin (Real.pi - β) < Real.cos (Real.pi - β) := by
      have hs := Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos, hsub_mem.1], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hsub_mem.2
      have hc := Real.strictAntiOn_cos
        ⟨by linarith [Real.pi_pos, hsub_mem.1], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hsub_mem.2
      linarith [Real.sin_pi_div_four, Real.cos_pi_div_four]
    linarith
  by_cases hα2 : α ≤ Real.pi / 2
  · have hexpr1 : Real.cos α * Real.cos β - Real.sin (α - β) =
        (Real.cos α - Real.sin α) * Real.cos β + Real.cos α * Real.sin β := by
      rw [Real.sin_sub]; ring
    rw [hexpr1]
    have hcos_nn : 0 ≤ Real.cos α :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hα_pos], hα2⟩
    rcases hα_ge.eq_or_lt with rfl | hα_gt
    · rw [Real.sin_pi_div_four, Real.cos_pi_div_four, sub_self, zero_mul, zero_add]
      exact mul_pos (by positivity) hsinβ_pos
    · have hsc_lt : Real.cos α < Real.sin α := by
        have hs := Real.strictMonoOn_sin
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos, hα_pos], hα2⟩ hα_gt
        have hc := Real.strictAntiOn_cos
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨hα_pos.le, hα_le⟩ hα_gt
        linarith [Real.sin_pi_div_four, Real.cos_pi_div_four]
      have h1 : 0 < (Real.cos α - Real.sin α) * Real.cos β :=
        mul_pos_of_neg_of_neg (sub_neg.mpr hsc_lt) hcos_neg
      have h2 : 0 ≤ Real.cos α * Real.sin β := mul_nonneg hcos_nn hsinβ_pos.le
      linarith
  · have hexpr2 : Real.cos α * Real.cos β - Real.sin (α - β) =
        Real.cos α * (Real.cos β + Real.sin β) - Real.sin α * Real.cos β := by
      rw [Real.sin_sub]; ring
    rw [hexpr2]
    have hcosα_neg : Real.cos α < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (lt_of_not_ge hα2)
        (lt_of_le_of_lt hα_le (by linarith [Real.pi_pos]))
    have hsinα_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le hα_le
    have h1 : 0 < Real.cos α * (Real.cos β + Real.sin β) :=
      mul_pos_of_neg_of_neg hcosα_neg hcb_neg
    have h2 : 0 ≤ -(Real.sin α * Real.cos β) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hsinα_nn hcos_neg.le)
    linarith

private lemma trig_expr_at_three_pi_div_four (α : ℝ) :
    Real.cos α * Real.cos (3 * Real.pi / 4) - Real.sin (α - 3 * Real.pi / 4) =
      Real.sqrt 2 / 2 * Real.sin α := by
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  rw [Real.sin_sub, hcos, hsin]
  ring

private lemma trig_expr_at_pi_div_four (β : ℝ) :
    Real.cos (Real.pi / 4) * Real.cos β - Real.sin (Real.pi / 4 - β) =
      Real.sqrt 2 / 2 * Real.sin β := by
  rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

/-- **Theorem 3.3 (zero-eigenvalue case)**: on `zeroCurveCond α β`, `λ₀(p, α, β) = 0` for every
positive `L¹` density `p`. -/
theorem theorem_3_3_zero {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x) (hcurve : zeroCurveCond α β) :
    stringEigenvalue p α β 0 = 0 :=
  stringEigenvalue_zero_of_zeroCurveCond hp hc_p hp_lb hcurve

/-- **Theorem 3.3 (positive-eigenvalue case)**: for `α ∈ (π/4, π]`, `β ∈ [0, 3π/4)`, and
`cos α cos β - sin (α - β) < 0`, `0 < λ₀(p, α, β)` for every positive `L¹` density `p`. -/
theorem theorem_3_3_pos {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x)
    (hpos : α ∈ Ioc (Real.pi / 4) Real.pi ∧ β ∈ Ico 0 (3 * Real.pi / 4) ∧
      Real.cos α * Real.cos β - Real.sin (α - β) < 0) :
    0 < stringEigenvalue p α β 0 := by
  have hα : α ∈ Ioc 0 Real.pi := ⟨by linarith [Real.pi_pos, hpos.1.1], hpos.1.2⟩
  have hβ : β ∈ Ico 0 Real.pi := ⟨hpos.2.1.1, by linarith [Real.pi_pos, hpos.2.1.2]⟩
  have hθ1 := pruferPhase_zero_mem_Ioc_of_ge_pi_div_four hp hα hpos.1.1.le
  let Δ := ODE.weightedSLPruferPhase p 0 0 (Real.pi - α) 0 1 1 - (Real.pi - β)
  have hΔ_lo : -Real.pi < Δ := by dsimp [Δ]; linarith [hθ1.1, hβ.1]
  have hΔ_hi : Δ < Real.pi := by dsimp [Δ]; linarith [hθ1.2, hβ.2]
  have hsin_neg : Real.sin Δ < 0 := by
    have hr := ODE.weightedSLPruferAmp_pos p 0 0 (Real.pi - α) 0 1 1
    have hid := pruferPhase_zero_sin_sub hp α β
    change ODE.weightedSLPruferAmp p 0 0 (Real.pi - α) 0 1 1 * Real.sin Δ = _ at hid
    by_contra! hnn
    nlinarith [mul_nonneg hr.le hnn, hpos.2.2]
  have hΔ_neg : Δ < 0 := by
    by_contra! hnn
    have hsin_nn : 0 ≤ Real.sin Δ := Real.sin_nonneg_of_nonneg_of_le_pi hnn hΔ_hi.le
    linarith
  rw [stringEigenvalue_def, ← ODE.weightedSLPruferPhase_terminal_lt_iff_lt_slSeparatedEigenvalue
    zero_lt_one hp (zeroPot_integrableOn_le 0 1) hc_p hp_lb hα hβ]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  dsimp [Δ] at hΔ_neg
  linarith

/-- **Theorem 3.3 (negative-eigenvalue case)**: outside `zeroCurveCond α β` and the positive
region `(π/4, π] × [0, 3π/4) ∩ {cos α cos β - sin (α - β) < 0}`, `λ₀(p, α, β) < 0` for every
`(α, β) ∈ (0, π] × [0, π)` and every positive `L¹` density `p`. -/
theorem theorem_3_3_neg {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi)
    (hnot_zero : ¬ zeroCurveCond α β)
    (hnot_pos : ¬ (α ∈ Ioc (Real.pi / 4) Real.pi ∧ β ∈ Ico 0 (3 * Real.pi / 4) ∧
      Real.cos α * Real.cos β - Real.sin (α - β) < 0)) :
    stringEigenvalue p α β 0 < 0 := by
  rcases lt_or_ge α (Real.pi / 4) with hα_lt | hα_ge
  · exact stringEigenvalue_neg_of_lt_pi_div_four hp hc_p hp_lb hα hβ hα_lt
  · have hθ1 := pruferPhase_zero_mem_Ioc_of_ge_pi_div_four hp hα hα_ge
    let Δ := ODE.weightedSLPruferPhase p 0 0 (Real.pi - α) 0 1 1 - (Real.pi - β)
    have hΔ_lo : -Real.pi < Δ := by dsimp [Δ]; linarith [hθ1.1, hβ.1]
    have hΔ_hi : Δ < Real.pi := by dsimp [Δ]; linarith [hθ1.2, hβ.2]
    have htrig_pos : 0 < Real.cos α * Real.cos β - Real.sin (α - β) := by
      rcases lt_trichotomy β (3 * Real.pi / 4) with hβ_lt | rfl | hβ_gt
      · rcases hα_ge.eq_or_lt with rfl | hα_gt
        · rw [trig_expr_at_pi_div_four]
          have hβ_pos : 0 < β := by
            by_contra! hle
            have hβ0 : β = 0 := le_antisymm hle hβ.1
            exact hnot_zero ((zeroCurveCond_iff _ _).mpr ⟨⟨le_rfl, hα.2⟩,
              ⟨hβ.1, by linarith [Real.pi_pos]⟩,
              by rw [hβ0, trig_expr_at_pi_div_four, Real.sin_zero, mul_zero]⟩)
          exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ.2)
        · have hge : 0 ≤ Real.cos α * Real.cos β - Real.sin (α - β) := by
            by_contra! hlt
            exact hnot_pos ⟨⟨hα_gt, hα.2⟩, ⟨hβ.1, hβ_lt⟩, hlt⟩
          have hne : Real.cos α * Real.cos β - Real.sin (α - β) ≠ 0 := fun h0 ↦
            hnot_zero ((zeroCurveCond_iff α β).mpr ⟨⟨hα_ge, hα.2⟩, ⟨hβ.1, hβ_lt.le⟩, h0⟩)
          exact lt_of_le_of_ne hge hne.symm
      · rw [trig_expr_at_three_pi_div_four]
        have hα_lt_pi : α < Real.pi := by
          by_contra! hge
          have hα_pi : α = Real.pi := le_antisymm hα.2 hge
          exact hnot_zero ((zeroCurveCond_iff _ _).mpr ⟨⟨hα_ge, hα.2⟩, ⟨hβ.1, le_rfl⟩,
            by rw [hα_pi, trig_expr_at_three_pi_div_four, Real.sin_pi, mul_zero]⟩)
        exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi hα.1 hα_lt_pi)
      · exact trig_expr_pos_of_three_pi_div_four_lt hα_ge hα.2 hβ_gt hβ.2
    have hsin_pos : 0 < Real.sin Δ := by
      have hr := ODE.weightedSLPruferAmp_pos p 0 0 (Real.pi - α) 0 1 1
      have hid := pruferPhase_zero_sin_sub hp α β
      change ODE.weightedSLPruferAmp p 0 0 (Real.pi - α) 0 1 1 * Real.sin Δ = _ at hid
      by_contra! hnp
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le hnp, htrig_pos]
    have hΔ_pos : 0 < Δ := by
      by_contra! hnp
      have hneg_sin_nn : 0 ≤ Real.sin (-Δ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hnp) (by linarith [hΔ_lo])
      rw [Real.sin_neg] at hneg_sin_nn
      linarith
    rw [stringEigenvalue_def, ← ODE.lt_weightedSLPruferPhase_terminal_iff_slSeparatedEigenvalue_lt
      zero_lt_one hp (zeroPot_integrableOn_le 0 1) hc_p hp_lb hα hβ]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    dsimp [Δ] at hΔ_pos
    linarith

/-- **Theorem 3.3 (unified sign trichotomy)**: for every positive `L¹` density `p` and separated
boundary parameters `(α, β) ∈ (0, π] × [0, π)`:
* `λ₀(p, α, β) = 0` on `zeroCurveCond α β`,
* `0 < λ₀(p, α, β)` on `(π/4, π] × [0, 3π/4)` where `cos α cos β - sin (α - β) < 0`,
* `λ₀(p, α, β) < 0` everywhere else. -/
theorem theorem_3_3 {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) :
    (zeroCurveCond α β → stringEigenvalue p α β 0 = 0) ∧
      ((α ∈ Ioc (Real.pi / 4) Real.pi ∧ β ∈ Ico 0 (3 * Real.pi / 4) ∧
          Real.cos α * Real.cos β - Real.sin (α - β) < 0) →
        0 < stringEigenvalue p α β 0) ∧
      (¬ zeroCurveCond α β →
        ¬ (α ∈ Ioc (Real.pi / 4) Real.pi ∧ β ∈ Ico 0 (3 * Real.pi / 4) ∧
          Real.cos α * Real.cos β - Real.sin (α - β) < 0) →
        stringEigenvalue p α β 0 < 0) :=
  ⟨fun hcurve ↦ theorem_3_3_zero hp hc_p hp_lb hcurve,
    fun hpos ↦ theorem_3_3_pos hp hc_p hp_lb hpos,
    fun hnz hnp ↦ theorem_3_3_neg hp hc_p hp_lb hα hβ hnz hnp⟩

/-- **Remark 4**: on the zero curve `zeroCurveCond α β`, both `λ₀(1, α, β) = 0` and
`λ₀(p, α, β) = 0`, so all bounds in Theorem 3.2 hold trivially as `0 = 0`. -/
theorem remark_4_zeroCurve {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ x ∂volume.restrict (Icc 0 1), c_p ≤ p x) (hcurve : zeroCurveCond α β) :
    stringEigenvalue 1 α β 0 = 0 ∧
      stringEigenvalue p α β 0 = 0 ∧
      stringEigenvalue 1 α β 0 * sInf ((fun x ↦ (p x)⁻¹) '' Icc 0 1) =
        stringEigenvalue p α β 0 ∧
      stringEigenvalue p α β 0 =
        stringEigenvalue 1 α β 0 * sSup ((fun x ↦ (p x)⁻¹) '' Icc 0 1) := by
  have h1 : stringEigenvalue 1 α β 0 = 0 :=
    theorem_3_3_zero (unitWeight_integrableOn_le 0 1) zero_lt_one (unitWeight_ae_lb_le 0 1) hcurve
  have hp0 : stringEigenvalue p α β 0 = 0 := theorem_3_3_zero hp hc_p hp_lb hcurve
  refine ⟨h1, hp0, ?_, ?_⟩ <;> simp [h1, hp0]

end Theorem33

end Papers.arxiv_2008_13035
