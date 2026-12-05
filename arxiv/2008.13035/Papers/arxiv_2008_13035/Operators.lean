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

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.SeparatedSpectrum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sturm–Liouville and Vibrating String Operators for `arXiv:2008.13035v1`

Core spectral definitions and zero-curve predicates for *On Ambarzumyan-type Inverse Problems of
Vibrating String Equations* (`arXiv:2008.13035v1`):

1. **Sturm–Liouville operator `L(q, γ, δ)` on `(0, π)`**: eigenvalues `slEigenvalue q γ δ n`,
   normalized eigenfunctions `slEigenfun q γ δ n`, strict index ordering, and ground-mode
   positivity.
2. **Vibrating string operator `S(p, α, β)` on `(0, 1)`**: eigenvalues `stringEigenvalue p α β n`,
   normalized eigenfunctions `stringEigenfun p α β n`, left shooting solution
   `stringBoundarySol p lam α`, zero curve `zeroCurveCond α β`, off-curve condition
   `offZeroCurveCond α β`, Dirichlet closed forms at `p ≡ 1`, and `λ = 0` phase characterization
   on vs. off the zero curve.

## Main declarations

* `Papers.arxiv_2008_13035.slEigenvalue`, `Papers.arxiv_2008_13035.slEigenfun`,
  `Papers.arxiv_2008_13035.slEigenfunDeriv`.
* `Papers.arxiv_2008_13035.stringEigenvalue`, `Papers.arxiv_2008_13035.stringEigenfun`,
  `Papers.arxiv_2008_13035.stringBoundarySol`,
  `Papers.arxiv_2008_13035.zeroCurveCond`, `Papers.arxiv_2008_13035.offZeroCurveCond`,
  `Papers.arxiv_2008_13035.stringEigenvalue_zero_of_zeroCurveCond`,
  `Papers.arxiv_2008_13035.stringEigenvalue_ne_zero_of_offZeroCurveCond`.

## Source correspondence

* `On_Ambarzumyan_type_inverse.tex` (Section 1, Eqs. (1.1)–(1.6), lines 64–73 and 102–113).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2008_13035

/-! ### 1. Sturm–Liouville Operator `L(q, γ, δ)` on `(0, π)` -/

section SturmLiouvilleOperator

/-- The `n`-th eigenvalue `μ_n(q, γ, δ)` of `L(q, γ, δ)` on `(0, π)`. -/
noncomputable def slEigenvalue (q : ℝ → ℝ) (γ δ : ℝ) (n : ℕ) : ℝ :=
  ODE.slSeparatedEigenvalue 1 q γ δ 0 Real.pi n

/-- Definitional unfolding of `slEigenvalue`. -/
theorem slEigenvalue_def (q : ℝ → ℝ) (γ δ : ℝ) (n : ℕ) :
    slEigenvalue q γ δ n = ODE.slSeparatedEigenvalue 1 q γ δ 0 Real.pi n := by rfl

/-- The `L^2(0, π)`-normalized `n`-th eigenfunction of `L(q, γ, δ)`. -/
noncomputable def slEigenfun (q : ℝ → ℝ) (γ δ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ODE.slSeparatedEigenfun 1 q γ δ 0 Real.pi n x

/-- Definitional unfolding of `slEigenfun`. -/
theorem slEigenfun_def (q : ℝ → ℝ) (γ δ : ℝ) (n : ℕ) (x : ℝ) :
    slEigenfun q γ δ n x = ODE.slSeparatedEigenfun 1 q γ δ 0 Real.pi n x := by rfl

/-- Derivative component of `slEigenfun`. -/
noncomputable def slEigenfunDeriv (q : ℝ → ℝ) (γ δ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ODE.slSeparatedEigenfunDeriv 1 q γ δ 0 Real.pi n x

/-- Definitional unfolding of `slEigenfunDeriv`. -/
theorem slEigenfunDeriv_def (q : ℝ → ℝ) (γ δ : ℝ) (n : ℕ) (x : ℝ) :
    slEigenfunDeriv q γ δ n x = ODE.slSeparatedEigenfunDeriv 1 q γ δ 0 Real.pi n x := by rfl

private lemma unitWeight_integrableOn (a b : ℝ) : IntegrableOn (1 : ℝ → ℝ) (Icc a b) :=
  integrableOn_const (hs := measure_Icc_lt_top.ne)

private lemma unitWeight_ae_lb (a b : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b), (1 : ℝ) ≤ (1 : ℝ → ℝ) t :=
  Eventually.of_forall fun _ ↦ le_rfl

/-- Strict index ordering `μ₀ < μ₁ < ...` for `L(q, γ, δ)`. -/
theorem strictMono_slEigenvalue {q : ℝ → ℝ} {γ δ : ℝ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    StrictMono (slEigenvalue q γ δ) := by
  have he : slEigenvalue q γ δ = fun n ↦ ODE.slSeparatedEigenvalue 1 q γ δ 0 Real.pi n :=
    funext fun n ↦ slEigenvalue_def q γ δ n
  rw [he]
  exact ODE.strictMono_slSeparatedEigenvalue Real.pi_pos (unitWeight_integrableOn 0 Real.pi) hq
    zero_lt_one (unitWeight_ae_lb 0 Real.pi) hγ hδ

/-- `L(q, γ, δ)` eigenvalue strict monotonicity for `n₁ < n₂`. -/
theorem slEigenvalue_lt_slEigenvalue {q : ℝ → ℝ} {γ δ : ℝ} {n₁ n₂ : ℕ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hlt : n₁ < n₂) : slEigenvalue q γ δ n₁ < slEigenvalue q γ δ n₂ :=
  strictMono_slEigenvalue hq hγ hδ hlt

/-- `(slEigenfun, slEigenfunDeriv)` solves the Sturm–Liouville ODE on `[0, π]`. -/
theorem isWeightedSLSolOn_slEigenfun {q : ℝ → ℝ} {γ δ : ℝ} {n : ℕ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) :
    ODE.IsWeightedSLSolOn 1 q (slEigenvalue q γ δ n) 0 Real.pi
      (slEigenfun q γ δ n) (slEigenfunDeriv q γ δ n) := by
  have hf : slEigenfun q γ δ n = fun x ↦ ODE.slSeparatedEigenfun 1 q γ δ 0 Real.pi n x :=
    funext fun x ↦ slEigenfun_def q γ δ n x
  have hfd : slEigenfunDeriv q γ δ n =
      fun x ↦ ODE.slSeparatedEigenfunDeriv 1 q γ δ 0 Real.pi n x :=
    funext fun x ↦ slEigenfunDeriv_def q γ δ n x
  rw [slEigenvalue_def, hf, hfd]
  exact ODE.isWeightedSLSolOn_slSeparatedEigenfun Real.pi_pos
    (unitWeight_integrableOn 0 Real.pi) hq

/-- `slEigenfun` satisfies separated boundary conditions `(γ, δ)` on `[0, π]`. -/
theorem hasSeparatedBC_slEigenfun {q : ℝ → ℝ} {γ δ : ℝ} {n : ℕ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    ODE.HasSeparatedBC (slEigenfun q γ δ n) (slEigenfunDeriv q γ δ n) 0 Real.pi γ δ := by
  have hf : slEigenfun q γ δ n = fun x ↦ ODE.slSeparatedEigenfun 1 q γ δ 0 Real.pi n x :=
    funext fun x ↦ slEigenfun_def q γ δ n x
  have hfd : slEigenfunDeriv q γ δ n =
      fun x ↦ ODE.slSeparatedEigenfunDeriv 1 q γ δ 0 Real.pi n x :=
    funext fun x ↦ slEigenfunDeriv_def q γ δ n x
  rw [hf, hfd]
  exact ODE.hasSeparatedBC_slSeparatedEigenfun Real.pi_pos (unitWeight_integrableOn 0 Real.pi) hq
    zero_lt_one (unitWeight_ae_lb 0 Real.pi) hγ hδ

/-- Unit `L^2(0, π)` normalization of `slEigenfun`. -/
theorem setIntegral_slEigenfun_sq {q : ℝ → ℝ} {γ δ : ℝ} {n : ℕ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) :
    ∫ x in Icc 0 Real.pi, slEigenfun q γ δ n x ^ 2 = 1 := by
  simp only [slEigenfun_def]
  simpa only [Pi.one_apply, one_mul] using
    ODE.setIntegral_weight_mul_slSeparatedEigenfun_sq (γ := γ) (δ := δ) (n := n)
      Real.pi_pos (unitWeight_integrableOn 0 Real.pi) hq zero_lt_one
      (unitWeight_ae_lb 0 Real.pi)

/-- Strict positivity of the ground eigenfunction `slEigenfun q γ δ 0` on `(0, π)`. -/
theorem slEigenfun_pos_of_mem_Ioo {q : ℝ → ℝ} {γ δ x : ℝ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hx : x ∈ Ioo 0 Real.pi) : 0 < slEigenfun q γ δ 0 x := by
  rw [slEigenfun_def]
  exact ODE.slSeparatedEigenfun_pos_of_mem_Ioo Real.pi_pos (unitWeight_integrableOn 0 Real.pi) hq
    zero_lt_one (unitWeight_ae_lb 0 Real.pi) hγ hδ hx

end SturmLiouvilleOperator

/-! ### 2. Vibrating String Operator `S(p, α, β)` on `(0, 1)` and Zero Curve -/

section StringOperator

/-- The `n`-th eigenvalue `λ_n(p, α, β)` of `S(p, α, β)` on `(0, 1)`. -/
noncomputable def stringEigenvalue (p : ℝ → ℝ) (α β : ℝ) (n : ℕ) : ℝ :=
  ODE.slSeparatedEigenvalue p 0 α β 0 1 n

/-- Definitional unfolding of `stringEigenvalue`. -/
theorem stringEigenvalue_def (p : ℝ → ℝ) (α β : ℝ) (n : ℕ) :
    stringEigenvalue p α β n = ODE.slSeparatedEigenvalue p 0 α β 0 1 n := by rfl

/-- The `L^2_p(0, 1)`-normalized `n`-th eigenfunction of `S(p, α, β)`. -/
noncomputable def stringEigenfun (p : ℝ → ℝ) (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ODE.slSeparatedEigenfun p 0 α β 0 1 n x

/-- Definitional unfolding of `stringEigenfun`. -/
theorem stringEigenfun_def (p : ℝ → ℝ) (α β : ℝ) (n : ℕ) (x : ℝ) :
    stringEigenfun p α β n x = ODE.slSeparatedEigenfun p 0 α β 0 1 n x := by rfl

/-- Derivative component of `stringEigenfun`. -/
noncomputable def stringEigenfunDeriv (p : ℝ → ℝ) (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ODE.slSeparatedEigenfunDeriv p 0 α β 0 1 n x

/-- Definitional unfolding of `stringEigenfunDeriv`. -/
theorem stringEigenfunDeriv_def (p : ℝ → ℝ) (α β : ℝ) (n : ℕ) (x : ℝ) :
    stringEigenfunDeriv p α β n x = ODE.slSeparatedEigenfunDeriv p 0 α β 0 1 n x := by rfl

/-- Left-shooting solution `φ(x, λ, α, p)` solving `-u'' = λ p(x) u` with
`φ(0) = sin α` and `φ'(0) = -cos α`. -/
noncomputable def stringBoundarySol (p : ℝ → ℝ) (lam α : ℝ) (x : ℝ) : ℝ :=
  ODE.weightedSLBoundarySol p 0 lam α 0 1 x

/-- Definitional unfolding of `stringBoundarySol`. -/
theorem stringBoundarySol_def (p : ℝ → ℝ) (lam α : ℝ) (x : ℝ) :
    stringBoundarySol p lam α x = ODE.weightedSLBoundarySol p 0 lam α 0 1 x := by rfl

/-- Derivative component of `stringBoundarySol`. -/
noncomputable def stringBoundarySolDeriv (p : ℝ → ℝ) (lam α : ℝ) (x : ℝ) : ℝ :=
  ODE.weightedSLBoundarySolDeriv p 0 lam α 0 1 x

/-- Definitional unfolding of `stringBoundarySolDeriv`. -/
theorem stringBoundarySolDeriv_def (p : ℝ → ℝ) (lam α : ℝ) (x : ℝ) :
    stringBoundarySolDeriv p lam α x = ODE.weightedSLBoundarySolDeriv p 0 lam α 0 1 x := by rfl

/-- Initial value `φ(0, λ, α, p) = sin α`. -/
@[simp]
theorem stringBoundarySol_zero (p : ℝ → ℝ) (lam α : ℝ) :
    stringBoundarySol p lam α 0 = Real.sin α := by
  rw [stringBoundarySol_def]
  exact ODE.weightedSLBoundarySol_initial p 0 lam α 0 1

/-- Initial derivative `φ'(0, λ, α, p) = -cos α`. -/
@[simp]
theorem stringBoundarySolDeriv_zero (p : ℝ → ℝ) (lam α : ℝ) :
    stringBoundarySolDeriv p lam α 0 = -Real.cos α := by
  rw [stringBoundarySolDeriv_def]
  exact ODE.weightedSLBoundarySolDeriv_initial p 0 lam α 0 1

private lemma zeroPot_integrableOn (a b : ℝ) : IntegrableOn (0 : ℝ → ℝ) (Icc a b) :=
  integrableOn_zero

/-- Right-boundary shooting characterization of `stringEigenvalue`:
`φ(1, λ, α, p) cos β + φ'(1, λ, α, p) sin β = 0` iff `∃ n, λ = stringEigenvalue p α β n`. -/
theorem stringEigenvalue_right_bc_iff {p : ℝ → ℝ} {α β c_p lam : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) :
    stringBoundarySol p lam α 1 * Real.cos β +
        stringBoundarySolDeriv p lam α 1 * Real.sin β = 0 ↔
      ∃ n : ℕ, lam = stringEigenvalue p α β n := by
  simp_rw [stringBoundarySol_def, stringBoundarySolDeriv_def, stringEigenvalue_def]
  exact ODE.weightedSLBoundarySol_right_bc_iff_exists_slSeparatedEigenvalue zero_lt_one hp
    (zeroPot_integrableOn 0 1) hc_p hp_lb hα hβ

/-- Strict index ordering `λ₀ < λ₁ < ...` for `S(p, α, β)`. -/
theorem strictMono_stringEigenvalue {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) :
    StrictMono (stringEigenvalue p α β) := by
  have he : stringEigenvalue p α β = fun n ↦ ODE.slSeparatedEigenvalue p 0 α β 0 1 n :=
    funext fun n ↦ stringEigenvalue_def p α β n
  rw [he]
  exact ODE.strictMono_slSeparatedEigenvalue zero_lt_one hp (zeroPot_integrableOn 0 1)
    hc_p hp_lb hα hβ

/-- Strict ordering `λ_{n₁} < λ_{n₂}` for `n₁ < n₂`. -/
theorem stringEigenvalue_lt_stringEigenvalue {p : ℝ → ℝ} {α β c_p : ℝ} {n₁ n₂ : ℕ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) (hlt : n₁ < n₂) :
    stringEigenvalue p α β n₁ < stringEigenvalue p α β n₂ :=
  strictMono_stringEigenvalue hp hc_p hp_lb hα hβ hlt

/-- `(stringEigenfun, stringEigenfunDeriv)` solves the string ODE on `[0, 1]`. -/
theorem isWeightedSLSolOn_stringEigenfun {p : ℝ → ℝ} {α β : ℝ} {n : ℕ}
    (hp : IntegrableOn p (Icc 0 1)) :
    ODE.IsWeightedSLSolOn p 0 (stringEigenvalue p α β n) 0 1
      (stringEigenfun p α β n) (stringEigenfunDeriv p α β n) := by
  have hf : stringEigenfun p α β n = fun x ↦ ODE.slSeparatedEigenfun p 0 α β 0 1 n x :=
    funext fun x ↦ stringEigenfun_def p α β n x
  have hfd : stringEigenfunDeriv p α β n =
      fun x ↦ ODE.slSeparatedEigenfunDeriv p 0 α β 0 1 n x :=
    funext fun x ↦ stringEigenfunDeriv_def p α β n x
  rw [stringEigenvalue_def, hf, hfd]
  exact ODE.isWeightedSLSolOn_slSeparatedEigenfun zero_lt_one hp (zeroPot_integrableOn 0 1)

/-- `stringEigenfun` satisfies separated boundary conditions `(α, β)` on `[0, 1]`. -/
theorem hasSeparatedBC_stringEigenfun {p : ℝ → ℝ} {α β c_p : ℝ} {n : ℕ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) :
    ODE.HasSeparatedBC (stringEigenfun p α β n) (stringEigenfunDeriv p α β n) 0 1 α β := by
  have hf : stringEigenfun p α β n = fun x ↦ ODE.slSeparatedEigenfun p 0 α β 0 1 n x :=
    funext fun x ↦ stringEigenfun_def p α β n x
  have hfd : stringEigenfunDeriv p α β n =
      fun x ↦ ODE.slSeparatedEigenfunDeriv p 0 α β 0 1 n x :=
    funext fun x ↦ stringEigenfunDeriv_def p α β n x
  rw [hf, hfd]
  exact ODE.hasSeparatedBC_slSeparatedEigenfun zero_lt_one hp (zeroPot_integrableOn 0 1)
    hc_p hp_lb hα hβ

/-- Unit `L^2_p(0, 1)` normalization of `stringEigenfun`. -/
theorem setIntegral_weight_mul_stringEigenfun_sq {p : ℝ → ℝ} {α β c_p : ℝ} {n : ℕ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t) :
    ∫ x in Icc 0 1, p x * stringEigenfun p α β n x ^ 2 = 1 := by
  simp_rw [stringEigenfun_def]
  exact ODE.setIntegral_weight_mul_slSeparatedEigenfun_sq zero_lt_one hp
    (zeroPot_integrableOn 0 1) hc_p hp_lb

/-- Strict positivity of the ground string eigenfunction `stringEigenfun p α β 0` on `(0, 1)`. -/
theorem stringEigenfun_pos_of_mem_Ioo {p : ℝ → ℝ} {α β c_p x : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) (hx : x ∈ Ioo 0 1) :
    0 < stringEigenfun p α β 0 x := by
  rw [stringEigenfun_def]
  exact ODE.slSeparatedEigenfun_pos_of_mem_Ioo zero_lt_one hp (zeroPot_integrableOn 0 1)
    hc_p hp_lb hα hβ hx

/-- Measure zero of the zero set of `stringEigenfun p α β n` on `[0, 1]`. -/
theorem measure_setOf_stringEigenfun_eq_zero {p : ℝ → ℝ} {α β c_p : ℝ} {n : ℕ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t)
    (hα : α ∈ Ioc 0 Real.pi) :
    volume {x ∈ Icc 0 1 | stringEigenfun p α β n x = 0} = 0 := by
  simp_rw [stringEigenfun_def]
  exact ODE.measure_setOf_slSeparatedEigenfun_eq_zero zero_lt_one hp (zeroPot_integrableOn 0 1)
    hc_p hp_lb hα

/-- Constant-density Dirichlet eigenvalue closed form `λ_n(c, π, 0) = ((n + 1) * π)^2 / c`. -/
theorem stringEigenvalue_const_dirichlet {c : ℝ} (hc : 0 < c) (n : ℕ) :
    stringEigenvalue (fun _ ↦ c) Real.pi 0 n = ((n + 1 : ℝ) * Real.pi) ^ 2 / c := by
  rw [stringEigenvalue_def, ODE.slSeparatedEigenvalue_const_weight_eq_dirichlet zero_lt_one
    (zeroPot_integrableOn 0 1) hc, ODE.slDirichletEigenvalue_zero zero_lt_one (Nat.succ_pos n)]
  simp only [Nat.cast_succ, sub_zero, div_one]

/-- Unit-density lowest Dirichlet eigenvalue `λ₀(1, π, 0) = π^2`. -/
theorem stringEigenvalue_one_dirichlet_zero :
    stringEigenvalue 1 Real.pi 0 0 = Real.pi ^ 2 := by
  have h := stringEigenvalue_const_dirichlet zero_lt_one 0
  simpa only [Pi.one_def, Nat.cast_zero, zero_add, one_mul, div_one] using h

/-- Exact normalized ground Dirichlet eigenfunction `√2 * sin (π * x)` for `S(1, π, 0)`. -/
theorem stringEigenfun_one_dirichlet_zero_eq {x : ℝ} (hx : x ∈ Icc 0 1) :
    stringEigenfun 1 Real.pi 0 0 x = Real.sqrt 2 * Real.sin (Real.pi * x) := by
  let y : ℝ → ℝ := fun t ↦ Real.sqrt 2 * Real.sin (Real.pi * t)
  let y' : ℝ → ℝ := fun t ↦ Real.sqrt 2 * Real.pi * Real.cos (Real.pi * t)
  have hsol : ODE.IsWeightedSLSolOn (1 : ℝ → ℝ) 0 (stringEigenvalue 1 Real.pi 0 0) 0 1 y y' := by
    rw [stringEigenvalue_one_dirichlet_zero, ODE.isWeightedSLSolOn_one_iff]
    have hcont_y : Continuous y :=
      continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have hcont_y' : Continuous y' :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    refine ⟨zero_le_one, integrableOn_zero, hcont_y.continuousOn, hcont_y'.continuousOn,
      fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hd : ∀ s : ℝ, HasDerivAt y (y' s) s := fun s ↦ by
        have h1 : HasDerivAt (fun r ↦ Real.pi * r) Real.pi s := by
          simpa only [mul_one] using (hasDerivAt_id' s).const_mul Real.pi
        exact (((Real.hasDerivAt_sin (Real.pi * s)).comp s h1).const_mul
          (Real.sqrt 2)).congr_deriv (by dsimp only [y']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (hcont_y'.continuousOn.intervalIntegrable)]
      ring
    · have hd : ∀ s : ℝ, HasDerivAt y' ((0 - Real.pi ^ 2) * y s) s := fun s ↦ by
        have h1 : HasDerivAt (fun r ↦ Real.pi * r) Real.pi s := by
          simpa only [mul_one] using (hasDerivAt_id' s).const_mul Real.pi
        exact (((Real.hasDerivAt_cos (Real.pi * s)).comp s h1).const_mul
          (Real.sqrt 2 * Real.pi)).congr_deriv (by dsimp only [y]; ring)
      have hint : IntervalIntegrable (fun s ↦ (0 - Real.pi ^ 2) * y s) volume 0 t :=
        (continuousOn_const.mul hcont_y.continuousOn).intervalIntegrable
      have hint_zero : (∫ s in (0 : ℝ)..t, ((0 : ℝ → ℝ) s - Real.pi ^ 2) * y s) =
          ∫ s in (0 : ℝ)..t, (0 - Real.pi ^ 2) * y s :=
        intervalIntegral.integral_congr fun _ _ ↦ by simp only [Pi.zero_apply]
      rw [hint_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hint]
      dsimp only [y']
      rw [mul_zero, Real.cos_zero]
      ring
  have hleft : y 0 * Real.cos Real.pi + y' 0 * Real.sin Real.pi = 0 := by
    simp only [y, y', mul_zero, Real.sin_zero, Real.sin_pi, mul_zero, zero_mul, add_zero]
  rw [stringEigenvalue_def] at hsol
  obtain ⟨c, hy_eq, _⟩ := ODE.eqOn_const_mul_slSeparatedEigenfun (n := 0) (γ := Real.pi)
    (δ := 0) zero_lt_one zero_lt_one (unitWeight_ae_lb 0 1) hsol hleft
  have hint_y : ∫ t in Icc (0 : ℝ) 1, y t ^ 2 = 1 := by
    let F : ℝ → ℝ := fun t ↦ t - Real.sin (2 * Real.pi * t) / (2 * Real.pi)
    have hdF : ∀ t : ℝ, HasDerivAt F (y t ^ 2) t := fun t ↦ by
      have h1 : HasDerivAt (fun r ↦ 2 * Real.pi * r) (2 * Real.pi) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * Real.pi)
      have hsin := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h1
      have hF' : HasDerivAt F (1 - Real.cos (2 * Real.pi * t)) t := by
        refine ((hasDerivAt_id' t).sub (hsin.div_const (2 * Real.pi))).congr_deriv ?_
        field_simp [Real.pi_pos.ne']
      refine hF'.congr_deriv ?_
      dsimp only [y]
      rw [mul_pow, Real.sq_sqrt zero_le_two, show 2 * Real.pi * t = 2 * (Real.pi * t) by ring,
        Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    have hint_iv : ∫ t in (0 : ℝ)..1, y t ^ 2 = 1 := by
      have hci : IntervalIntegrable (fun t ↦ y t ^ 2) volume 0 1 :=
        ((continuous_const.mul
          (Real.continuous_sin.comp
            (continuous_const.mul continuous_id))).pow 2).continuousOn.intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdF t) hci]
      have h2pi : Real.sin (2 * Real.pi) = 0 := by simp
      simp [F, h2pi]
    rwa [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hint_φ : ∫ t in Icc (0 : ℝ) 1, stringEigenfun 1 Real.pi 0 0 t ^ 2 = 1 := by
    simp only [stringEigenfun_def]
    simpa only [Pi.one_apply, one_mul] using
      ODE.setIntegral_weight_mul_slSeparatedEigenfun_sq (γ := Real.pi) (δ := 0) (n := 0)
        zero_lt_one (unitWeight_integrableOn 0 1) (zeroPot_integrableOn 0 1) zero_lt_one
        (unitWeight_ae_lb 0 1)
  have hc_sq : c ^ 2 = 1 := by
    have hrew : ∫ t in Icc (0 : ℝ) 1, y t ^ 2 = c ^ 2 *
        ∫ t in Icc (0 : ℝ) 1, stringEigenfun 1 Real.pi 0 0 t ^ 2 := by
      have hint_congr : ∫ t in Icc (0 : ℝ) 1, y t ^ 2 =
          ∫ t in Icc (0 : ℝ) 1, c ^ 2 * stringEigenfun 1 Real.pi 0 0 t ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        rw [hy_eq ht, stringEigenfun_def]; ring
      rw [hint_congr, integral_const_mul]
    rw [hint_y, hint_φ, mul_one] at hrew
    exact hrew.symm
  have hmid : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hφ_pos : 0 < stringEigenfun 1 Real.pi 0 0 (1 / 2) :=
    stringEigenfun_pos_of_mem_Ioo (unitWeight_integrableOn 0 1) zero_lt_one
      (unitWeight_ae_lb 0 1) ⟨Real.pi_pos, le_rfl⟩ ⟨le_rfl, Real.pi_pos⟩ hmid
  have hy_pos : 0 < y (1 / 2) := by
    dsimp only [y]
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    exact Real.sqrt_pos.mpr zero_lt_two
  have hc_pos : 0 < c := by
    have heq := hy_eq (Ioo_subset_Icc_self hmid)
    dsimp only at heq
    rw [← stringEigenfun_def] at heq
    nlinarith [mul_pos_iff.mp (heq ▸ hy_pos)]
  have hc1 : c = 1 := (sq_eq_one_iff.mp hc_sq).resolve_right (by linarith)
  simpa only [stringEigenfun_def, hc1, one_mul, y] using (hy_eq hx).symm

/-- Zero-eigenvalue curve `α ∈ [π/4, π], β ∈ [0, 3π/4], cos α cos β - sin(α - β) = 0`. -/
def zeroCurveCond (α β : ℝ) : Prop :=
  α ∈ Icc (Real.pi / 4) Real.pi ∧ β ∈ Icc 0 (3 * Real.pi / 4) ∧
    Real.cos α * Real.cos β - Real.sin (α - β) = 0

/-- Characterization of `zeroCurveCond`. -/
@[simp]
theorem zeroCurveCond_iff (α β : ℝ) :
    zeroCurveCond α β ↔ α ∈ Icc (Real.pi / 4) Real.pi ∧ β ∈ Icc 0 (3 * Real.pi / 4) ∧
      Real.cos α * Real.cos β - Real.sin (α - β) = 0 := Iff.rfl

/-- Off-curve boundary condition predicate for Section 2 (`(α, β) ∈ (0, π] × [0, π)` with
`cos α cos β - sin(α - β) ≠ 0` on `[π/4, π] × [0, 3π/4]`). -/
def offZeroCurveCond (α β : ℝ) : Prop :=
  α ∈ Ioc 0 Real.pi ∧ β ∈ Ico 0 Real.pi ∧ ¬ zeroCurveCond α β

/-- Characterization of `offZeroCurveCond`. -/
@[simp]
theorem offZeroCurveCond_iff (α β : ℝ) :
    offZeroCurveCond α β ↔ α ∈ Ioc 0 Real.pi ∧ β ∈ Ico 0 Real.pi ∧
      (α ∈ Icc (Real.pi / 4) Real.pi → β ∈ Icc 0 (3 * Real.pi / 4) →
        Real.cos α * Real.cos β - Real.sin (α - β) ≠ 0) := by
  simp only [offZeroCurveCond, zeroCurveCond, not_and]

private lemma stringZeroSolution_isWeightedSLSolOn {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (α : ℝ) :
    ODE.IsWeightedSLSolOn p 0 0 0 1
      (fun x ↦ Real.sin α - x * Real.cos α) (fun _ ↦ -Real.cos α) := by
  refine ⟨zero_le_one, hp, zeroPot_integrableOn 0 1,
    (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)),
    continuousOn_const, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · simp only [zero_mul, sub_zero, intervalIntegral.integral_const, smul_eq_mul]; ring
  · simp only [Pi.zero_apply, zero_mul, sub_zero, intervalIntegral.integral_zero, add_zero]

private lemma zeroCurveExpr_eq_neg_bc (α β : ℝ) :
    (Real.sin α - Real.cos α) * Real.cos β + (-Real.cos α) * Real.sin β =
      -(Real.cos α * Real.cos β - Real.sin (α - β)) := by
  rw [Real.sin_sub]; ring

/-- On the zero curve `zeroCurveCond α β`, `λ₀(p, α, β) = 0` for every positive density `p`. -/
theorem stringEigenvalue_zero_of_zeroCurveCond {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t) (hcurve : zeroCurveCond α β) :
    stringEigenvalue p α β 0 = 0 := by
  rw [zeroCurveCond_iff] at hcurve
  have hα : α ∈ Ioc 0 Real.pi :=
    ⟨lt_of_lt_of_le (by linarith [Real.pi_pos]) hcurve.1.1, hcurve.1.2⟩
  have hβ : β ∈ Ico 0 Real.pi :=
    ⟨hcurve.2.1.1, lt_of_le_of_lt hcurve.2.1.2 (by linarith [Real.pi_pos])⟩
  let y : ℝ → ℝ := fun x ↦ Real.sin α - x * Real.cos α
  let y' : ℝ → ℝ := fun _ ↦ -Real.cos α
  have hsol : ODE.IsWeightedSLSolOn p 0 0 0 1 y y' := stringZeroSolution_isWeightedSLSolOn hp α
  have hbc : ODE.HasSeparatedBC y y' 0 1 α β := by
    refine ⟨?_, ?_⟩
    · dsimp only [y, y']; simp only [zero_mul, sub_zero]; ring
    · dsimp only [y, y']; rw [one_mul, zeroCurveExpr_eq_neg_bc, hcurve.2.2, neg_zero]
  have hpos_ioo : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < y x := fun x hx ↦ by
    dsimp only [y]
    by_cases hcos : 0 ≤ Real.cos α
    · have hsin_ge : Real.cos α ≤ Real.sin α := by
        by_cases hα2 : α ≤ Real.pi / 2
        · have hpi4_sin : Real.pi / 4 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          have hα_sin : α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by linarith [Real.pi_pos, hα.1], hα2⟩
          have hpi4_cos : Real.pi / 4 ∈ Icc 0 Real.pi :=
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          have hα_cos : α ∈ Icc 0 Real.pi := ⟨hα.1.le, hcurve.1.2⟩
          have hsin_ge2 : Real.sin (Real.pi / 4) ≤ Real.sin α :=
            Real.strictMonoOn_sin.monotoneOn hpi4_sin hα_sin hcurve.1.1
          have hcos_le2 : Real.cos α ≤ Real.cos (Real.pi / 4) :=
            Real.strictAntiOn_cos.antitoneOn hpi4_cos hα_cos hcurve.1.1
          linarith [Real.sin_pi_div_four, Real.cos_pi_div_four]
        · have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα.1.le hcurve.1.2
          have hcos_np : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
            (le_of_not_ge hα2) (by linarith [hcurve.1.2, Real.pi_pos])
          linarith
      rcases hcos.eq_or_lt with h0 | hpos
      · have hsin_ne : Real.sin α ≠ 0 := by
          intro hs0
          nlinarith [Real.sin_sq_add_cos_sq α, h0, hs0]
        have hsin_pos : 0 < Real.sin α := lt_of_le_of_ne (by linarith) hsin_ne.symm
        rw [← h0, mul_zero, sub_zero]
        exact hsin_pos
      · have hxcos : x * Real.cos α < Real.cos α := (mul_lt_iff_lt_one_left hpos).mpr hx.2
        linarith
    · rcases hcurve.1.2.eq_or_lt with hpi | hlt
      · rw [hpi, Real.sin_pi, Real.cos_pi]; linarith [hx.1]
      · have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hlt
        have hxcos_nonpos : x * Real.cos α ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hx.1.le (le_of_not_ge hcos)
        linarith
  have hne : ∃ x ∈ Icc (0 : ℝ) 1, y x ≠ 0 :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, (hpos_ioo (1 / 2) ⟨by norm_num, by norm_num⟩).ne'⟩
  have hcard : {x ∈ Ioo (0 : ℝ) 1 | y x = 0}.ncard = 0 := by
    have hemp : {x ∈ Ioo (0 : ℝ) 1 | y x = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨hx, hzx⟩ ↦ (hpos_ioo x hx).ne' hzx
    rw [hemp, Set.ncard_empty]
  rw [stringEigenvalue_def]
  exact ((ODE.eq_slSeparatedEigenvalue_iff_exists_separated_ncard zero_lt_one hp
    (zeroPot_integrableOn 0 1) hc_p hp_lb hα hβ).mpr ⟨y, y', hsol, hbc, hne, hcard⟩).symm

/-- Off `zeroCurveCond α β`, `λ₀(p, α, β) ≠ 0` for every positive density `p`. -/
theorem stringEigenvalue_ne_zero_of_offZeroCurveCond {p : ℝ → ℝ} {α β c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t) (hoff : offZeroCurveCond α β) :
    stringEigenvalue p α β 0 ≠ 0 := by
  rw [offZeroCurveCond_iff] at hoff
  rw [stringEigenvalue_def]
  intro h0
  have hsin_left : (Real.sin α - (0 : ℝ) * Real.cos α) * Real.cos α +
      (-Real.cos α) * Real.sin α = 0 := by simp; ring
  have hzero_sol_at0 : ODE.IsWeightedSLSolOn p 0
      (ODE.slSeparatedEigenvalue p 0 α β 0 1 0) 0 1
      (fun x ↦ Real.sin α - x * Real.cos α) (fun _ ↦ -Real.cos α) := by
    rw [h0]
    exact stringZeroSolution_isWeightedSLSolOn hp α
  obtain ⟨c₁, hsin_eq, hsin'_eq⟩ :=
    ODE.eqOn_const_mul_slSeparatedEigenfun (n := 0) (γ := α) (δ := β)
      zero_lt_one hc_p hp_lb hzero_sol_at0 hsin_left
  have hc₁_ne : c₁ ≠ 0 := by
    intro hc₁0
    have h0' : Real.sin α - 0 * Real.cos α = 0 := by
      simpa only [hc₁0, zero_mul] using hsin_eq (left_mem_Icc.mpr zero_le_one)
    have h0'' : -Real.cos α = 0 := by
      simpa only [hc₁0, zero_mul] using hsin'_eq (left_mem_Icc.mpr zero_le_one)
    nlinarith [Real.sin_sq_add_cos_sq α, show Real.sin α = 0 by linarith,
      show Real.cos α = 0 by linarith]
  have hbc_sin : ODE.HasSeparatedBC
      (fun x ↦ Real.sin α - x * Real.cos α) (fun _ ↦ -Real.cos α) 0 1 α β := by
    have hφ_bc := ODE.hasSeparatedBC_slSeparatedEigenfun (n := 0) (w := p) (q := 0)
      (γ := α) (δ := β) zero_lt_one hp (zeroPot_integrableOn 0 1) hc_p hp_lb hoff.1 hoff.2.1
    refine ⟨hsin_left, ?_⟩
    have hb1 := hsin_eq (right_mem_Icc.mpr zero_le_one)
    have hb2 := hsin'_eq (right_mem_Icc.mpr zero_le_one)
    rw [hb1, hb2]
    linear_combination c₁ * hφ_bc.2
  have hcurve_eq : Real.cos α * Real.cos β - Real.sin (α - β) = 0 := by
    have h2 := hbc_sin.2
    dsimp only at h2
    rw [one_mul, zeroCurveExpr_eq_neg_bc] at h2
    linarith
  have hα_ge : Real.pi / 4 ≤ α := by
    by_contra! hlt
    have hcos_pos : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hoff.1.1],
        by linarith [Real.pi_pos]⟩
    have hsin_lt : Real.sin α < Real.cos α := by
      have hs := Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos, hoff.1.1], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
      have hc := Real.strictAntiOn_cos
        ⟨by linarith [Real.pi_pos, hoff.1.1], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
      linarith [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have htan_pos : 0 < Real.sin α / Real.cos α :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi hoff.1.1 (by linarith [Real.pi_pos])) hcos_pos
    have htan_lt : Real.sin α / Real.cos α < 1 := (div_lt_one hcos_pos).mpr hsin_lt
    have hmem : Real.sin α / Real.cos α ∈ Ioo (0 : ℝ) 1 := ⟨htan_pos, htan_lt⟩
    have hroot : Real.sin α - (Real.sin α / Real.cos α) * Real.cos α = 0 := by
      field_simp [hcos_pos.ne']; ring
    have hφ0 : ODE.slSeparatedEigenfun p 0 α β 0 1 0 (Real.sin α / Real.cos α) = 0 := by
      have heq := hsin_eq (Ioo_subset_Icc_self hmem)
      dsimp only at heq
      rw [hroot] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_left hc₁_ne
    exact (ODE.slSeparatedEigenfun_zero_neg_of_mem_Ioo zero_lt_one hp (zeroPot_integrableOn 0 1)
      hc_p hp_lb hoff.1 hoff.2.1 hmem) hφ0
  have hβ_le : β ≤ 3 * Real.pi / 4 := by
    by_contra! hgt
    have hcos_neg : Real.cos β < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos, hoff.2.1.2])
    have hsinβ_pos : 0 < Real.sin β :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hgt]) hoff.2.1.2
    have hcb_neg : Real.cos β + Real.sin β < 0 := by
      have h1 : Real.cos β = -Real.cos (Real.pi - β) := by rw [Real.cos_pi_sub]; ring
      have h2 : Real.sin β = Real.sin (Real.pi - β) := (Real.sin_pi_sub β).symm
      have hsub_mem : Real.pi - β ∈ Ioo 0 (Real.pi / 4) :=
        ⟨sub_pos.mpr hoff.2.1.2, by linarith⟩
      have hsin_lt : Real.sin (Real.pi - β) < Real.cos (Real.pi - β) := by
        have hs := Real.strictMonoOn_sin
          ⟨by linarith [Real.pi_pos, hsub_mem.1], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hsub_mem.2
        have hc := Real.strictAntiOn_cos
          ⟨by linarith [Real.pi_pos, hsub_mem.1], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hsub_mem.2
        linarith [Real.sin_pi_div_four, Real.cos_pi_div_four]
      linarith
    have hpos_val : 0 < Real.cos α * Real.cos β - Real.sin (α - β) := by
      by_cases hα2 : α ≤ Real.pi / 2
      · have hexpr1 : Real.cos α * Real.cos β - Real.sin (α - β) =
            (Real.cos α - Real.sin α) * Real.cos β + Real.cos α * Real.sin β := by
          rw [Real.sin_sub]; ring
        rw [hexpr1]
        have hcos_nn : 0 ≤ Real.cos α :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hoff.1.1], hα2⟩
        rcases hα_ge.eq_or_lt with rfl | hα_gt
        · rw [Real.sin_pi_div_four, Real.cos_pi_div_four, sub_self, zero_mul, zero_add]
          exact mul_pos (by positivity) hsinβ_pos
        · have hpi4_sin : Real.pi / 4 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          have hα_sin : α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by linarith [Real.pi_pos, hoff.1.1], hα2⟩
          have hpi4_cos : Real.pi / 4 ∈ Icc 0 Real.pi :=
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          have hα_cos : α ∈ Icc 0 Real.pi :=
            ⟨hoff.1.1.le, hoff.1.2⟩
          have hsc_lt : Real.cos α < Real.sin α := by
            have hs := Real.strictMonoOn_sin hpi4_sin hα_sin hα_gt
            have hc := Real.strictAntiOn_cos hpi4_cos hα_cos hα_gt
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
            (lt_of_le_of_lt hoff.1.2 (by linarith [Real.pi_pos]))
        have hsinα_nn : 0 ≤ Real.sin α :=
          Real.sin_nonneg_of_nonneg_of_le_pi hoff.1.1.le hoff.1.2
        have h1 : 0 < Real.cos α * (Real.cos β + Real.sin β) :=
          mul_pos_of_neg_of_neg hcosα_neg hcb_neg
        have h2 : 0 ≤ -(Real.sin α * Real.cos β) :=
          neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hsinα_nn hcos_neg.le)
        linarith
    linarith
  exact hoff.2.2 ⟨hα_ge, hoff.1.2⟩ ⟨hoff.2.1.1, hβ_le⟩ hcurve_eq

end StringOperator

end Papers.arxiv_2008_13035
