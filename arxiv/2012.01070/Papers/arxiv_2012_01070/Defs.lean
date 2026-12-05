module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Zelenko, "Criterion of holomorphy
   with respect to a coupling constant of continuous functions of a perturbed self-adjoint
   operator", arXiv:2012.01070v1, https://arxiv.org/abs/2012.01070v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.MeasureCauchyTransform.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.MeasureTheory.Function.Lp.One

/-!
# Core Definitions for `arXiv:2012.01070`

Core mathematical definitions and canonical-carrier setup for Leonid Zelenko's paper
*Criterion of holomorphy with respect to a coupling constant of continuous functions of a
perturbed self-adjoint operator* (`arXiv:2012.01070v1`).

## Contents

- Complex-valued continuous functional calculus `cfcC` for bounded self-adjoint operators.
- Section 3 operator-pair properties: `HasHUEProperty`, `HasFHProperty`, `HasCLIProperty`.
- Section 4 rank-one perturbation setup on `L²(ℝ, ρ)`: `multIdOp`, `unitConstLp`,
  `rankOneUnitPerturb`, `borelTransform`, and `HasBTBProperty`.
-/

public section

noncomputable section

open scoped ComplexInnerProductSpace ContinuousFunctionalCalculus ENNReal Topology
open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set

namespace Papers.arxiv_2012_01070

/-! ### Complex-valued continuous functional calculus for self-adjoint operators -/

section ComplexCFC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complex-valued continuous functional calculus `φ(T)` for a bounded self-adjoint operator
`T : H →L[ℂ] H` and a scalar function `φ : ℝ → ℂ`, defined via Mathlib's `ℂ`-valued `cfc` on
`z ↦ φ z.re`. -/
def cfcC (φ : ℝ → ℂ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  cfc (fun z : ℂ ↦ φ z.re) T

lemma cfcC_def (φ : ℝ → ℂ) (T : H →L[ℂ] H) :
    cfcC φ T = cfc (fun z : ℂ ↦ φ z.re) T := by
  rw [cfcC]

lemma continuousOn_re_comp_of_continuous {φ : ℝ → ℂ} (hφ : Continuous φ) (s : Set ℂ) :
    ContinuousOn (fun z : ℂ ↦ φ z.re) s :=
  (hφ.comp Complex.continuous_re).continuousOn

lemma norm_cfcC_le {φ : ℝ → ℂ} {T : H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z ∈ spectrum ℂ T, ‖φ z.re‖ ≤ C) :
    ‖cfcC φ T‖ ≤ C := by
  rw [cfcC_def]
  exact norm_cfc_le hC hbound

lemma cfcC_sub {φ ψ : ℝ → ℂ} {T : H →L[ℂ] H}
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    cfcC (fun t ↦ φ t - ψ t) T = cfcC φ T - cfcC ψ T := by
  rw [cfcC_def, cfcC_def, cfcC_def]
  exact cfc_sub (fun z : ℂ ↦ φ z.re) (fun z : ℂ ↦ ψ z.re) T
    (continuousOn_re_comp_of_continuous hφ _) (continuousOn_re_comp_of_continuous hψ _)

lemma cfcC_smul {φ : ℝ → ℂ} {T : H →L[ℂ] H} (c : ℂ)
    (hφ : Continuous φ) :
    cfcC (fun t ↦ c * φ t) T = c • cfcC φ T := by
  rw [cfcC_def, cfcC_def]
  exact cfc_const_mul c (fun z : ℂ ↦ φ z.re) T
    (continuousOn_re_comp_of_continuous hφ _)

lemma cfcC_add {φ ψ : ℝ → ℂ} {T : H →L[ℂ] H}
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    cfcC (fun t ↦ φ t + ψ t) T = cfcC φ T + cfcC ψ T := by
  rw [cfcC_def, cfcC_def, cfcC_def]
  exact cfc_add (a := T) (fun z : ℂ ↦ φ z.re) (fun z : ℂ ↦ ψ z.re)
    (continuousOn_re_comp_of_continuous hφ _) (continuousOn_re_comp_of_continuous hψ _)

lemma cfcC_congr_of_eqOn {φ ψ : ℝ → ℂ} {T : H →L[ℂ] H}
    (heq : ∀ z ∈ spectrum ℂ T, φ z.re = ψ z.re) :
    cfcC φ T = cfcC ψ T := by
  rw [cfcC_def, cfcC_def]
  exact cfc_congr heq

/-- Conjugation by a unitary operator intertwines the complex continuous functional calculus. -/
theorem unitary_conj_cfcC (u : unitary (H →L[ℂ] H)) (φ : ℝ → ℂ) (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (hφ : Continuous φ) :
    ((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * cfcC φ T * (u : H →L[ℂ] H) =
      cfcC φ (((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * T * (u : H →L[ℂ] H)) := by
  have hu : (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) = 1 := u.prop.2
  have hu' : star (u : H →L[ℂ] H) * (u : H →L[ℂ] H) = 1 := u.prop.1
  have huinv : ((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = star (u : H →L[ℂ] H) := rfl
  let e : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun S ↦ star (u : H →L[ℂ] H) * S * (u : H →L[ℂ] H)
      invFun := fun S ↦ (u : H →L[ℂ] H) * S * star (u : H →L[ℂ] H)
      left_inv := fun S ↦ by
        calc (u : H →L[ℂ] H) * (star (u : H →L[ℂ] H) * S * (u : H →L[ℂ] H)) *
            star (u : H →L[ℂ] H)
            = ((u : H →L[ℂ] H) * star (u : H →L[ℂ] H)) * S *
                ((u : H →L[ℂ] H) * star (u : H →L[ℂ] H)) := by simp only [mul_assoc]
          _ = S := by rw [hu, one_mul, mul_one]
      right_inv := fun S ↦ by
        calc star (u : H →L[ℂ] H) * ((u : H →L[ℂ] H) * S * star (u : H →L[ℂ] H)) *
            (u : H →L[ℂ] H)
            = (star (u : H →L[ℂ] H) * (u : H →L[ℂ] H)) * S *
                (star (u : H →L[ℂ] H) * (u : H →L[ℂ] H)) := by simp only [mul_assoc]
          _ = S := by rw [hu', one_mul, mul_one]
      map_mul' := fun S₁ S₂ ↦ by
        calc star (u : H →L[ℂ] H) * (S₁ * S₂) * (u : H →L[ℂ] H)
            = star (u : H →L[ℂ] H) * S₁ * ((u : H →L[ℂ] H) * star (u : H →L[ℂ] H)) *
                S₂ * (u : H →L[ℂ] H) := by simp only [hu, mul_one, mul_assoc]
          _ = (star (u : H →L[ℂ] H) * S₁ * (u : H →L[ℂ] H)) *
                (star (u : H →L[ℂ] H) * S₂ * (u : H →L[ℂ] H)) := by simp only [mul_assoc]
      map_add' := fun S₁ S₂ ↦ by simp only [mul_add, add_mul]
      map_smul' := fun c S ↦ by simp only [mul_smul_comm, smul_mul_assoc]
      map_star' := fun S ↦ by simp only [star_mul, star_star, mul_assoc] }
  have he_cont : Continuous e :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hTe : IsSelfAdjoint (e T) := hT.map e
  rw [huinv, cfcC_def, cfcC_def]
  change e.toStarAlgHom (cfc (fun z : ℂ ↦ φ z.re) T) = cfc (fun z : ℂ ↦ φ z.re) (e.toStarAlgHom T)
  exact e.toStarAlgHom.map_cfc (fun z : ℂ ↦ φ z.re) T
    (continuousOn_re_comp_of_continuous hφ _) he_cont hT.isStarNormal hTe.isStarNormal

/-- On a self-adjoint operator, `cfcC` agrees with `cfc` for real-valued continuous functions. -/
lemma cfcC_ofReal (φ : ℝ → ℝ) (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    cfcC (fun t ↦ (φ t : ℂ)) T = cfc φ T := by
  rw [cfcC_def]
  exact (cfc_real_eq_complex (a := T) φ hT).symm

end ComplexCFC

/-! ### Section 3 Definitions: HUE, FH, CLI -/

section Section3Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Holomorphic Unitary Equivalence (`dfhlunt` in `arXiv:2012.01070v1`)**: The pair `(A, B)`
has the HUE property if there exist `δ > 0`, a unitary family
`U : ℝ → unitary (H →L[ℂ] H)`, and a holomorphic extension `V : ℂ → (H →L[ℂ] H)` on `ball 0 δ`
such that `V γ = U γ` and `A + γ • B = (U γ)⁻¹ A (U γ)` for all `γ ∈ (-δ, δ)`. -/
def HasHUEProperty (A B : H →L[ℂ] H) : Prop :=
  ∃ δ > 0, ∃ (U : ℝ → unitary (H →L[ℂ] H)) (V : ℂ → (H →L[ℂ] H)),
    DifferentiableOn ℂ V (Metric.ball (0 : ℂ) δ) ∧
      (∀ γ : ℝ, |γ| < δ → V (γ : ℂ) = (U γ : H →L[ℂ] H)) ∧
      (∀ γ : ℝ, |γ| < δ →
        A + (γ : ℂ) • B =
          (((U γ)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * A * (U γ : H →L[ℂ] H))

theorem hasHUEProperty_iff (A B : H →L[ℂ] H) :
    HasHUEProperty A B ↔
      ∃ δ > 0, ∃ (U : ℝ → unitary (H →L[ℂ] H)) (V : ℂ → (H →L[ℂ] H)),
        DifferentiableOn ℂ V (Metric.ball (0 : ℂ) δ) ∧
          (∀ γ : ℝ, |γ| < δ → V (γ : ℂ) = (U γ : H →L[ℂ] H)) ∧
          (∀ γ : ℝ, |γ| < δ →
            A + (γ : ℂ) • B =
              (((U γ)⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * A * (U γ : H →L[ℂ] H)) := by
  rw [HasHUEProperty]

/-- **Functional Holomorphy (`dfFH` in `arXiv:2012.01070v1`)**: The pair `(A, B)` has the
FH property if there exists `δ > 0` such that for every continuous
function `φ : ℝ → ℂ`, the operator-valued function `γ ↦ φ(A + γ B)` on `(-δ, δ)` admits a
holomorphic continuation `Φ` to the open disk `ball 0 δ`. -/
def HasFHProperty (A B : H →L[ℂ] H) : Prop :=
  ∃ δ > 0, ∀ φ : ℝ → ℂ, Continuous φ →
    ∃ Φ : ℂ → (H →L[ℂ] H),
      DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) δ) ∧
        ∀ γ : ℝ, |γ| < δ → Φ (γ : ℂ) = cfcC φ (A + (γ : ℂ) • B)

theorem hasFHProperty_iff (A B : H →L[ℂ] H) :
    HasFHProperty A B ↔
      ∃ δ > 0, ∀ φ : ℝ → ℂ, Continuous φ →
        ∃ Φ : ℂ → (H →L[ℂ] H),
          DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) δ) ∧
            ∀ γ : ℝ, |γ| < δ → Φ (γ : ℂ) = cfcC φ (A + (γ : ℂ) • B) := by
  rw [HasFHProperty]

omit [CompleteSpace H] in
/-- **Complex Local Isospectrality (`dfLSS` in `arXiv:2012.01070v1`)**: The pair `(A, B)` has the
CLI property if there exists `δ > 0` such that
`spectrum ℂ (A + γ • B) = spectrum ℂ A` for all `γ ∈ ball 0 δ`. -/
def HasCLIProperty (A B : H →L[ℂ] H) : Prop :=
  ∃ δ > 0, ∀ γ ∈ Metric.ball (0 : ℂ) δ, spectrum ℂ (A + γ • B) = spectrum ℂ A

omit [CompleteSpace H] in
theorem hasCLIProperty_iff (A B : H →L[ℂ] H) :
    HasCLIProperty A B ↔
      ∃ δ > 0, ∀ γ ∈ Metric.ball (0 : ℂ) δ, spectrum ℂ (A + γ • B) = spectrum ℂ A := by
  rw [HasCLIProperty]

end Section3Defs

/-! ### Section 4 Setup: Multiplication Operator, Rank-One Perturbation, and Borel Transform -/

section Section4Setup

/-- If a Borel measure `ρ` on `ℝ` has compact support, then `t ↦ (t : ℂ)` lies in `L∞(ρ)`. -/
theorem memLp_ofReal_infty_of_isCompact_support (ρ : Measure ℝ)
    (hcomp : IsCompact ρ.support) :
    MemLp (fun t : ℝ ↦ (t : ℂ)) ∞ ρ := by
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
  refine memLp_top_of_bound (Continuous.aestronglyMeasurable Complex.continuous_ofReal) R ?_
  filter_upwards [ae_iff.mpr ρ.measure_compl_support] with t ht
  have htR : dist t 0 ≤ R := hR (by simpa using ht)
  rw [Complex.norm_real]
  simpa only [dist_zero_right] using htR

/-- The essentially bounded coordinate symbol `t ↦ (t : ℂ)` in `L∞(ρ)` for a compactly
supported Borel measure `ρ` on `ℝ`. -/
def specVarLp (ρ : Measure ℝ) (hcomp : IsCompact ρ.support) : Lp ℂ ∞ ρ :=
  (memLp_ofReal_infty_of_isCompact_support ρ hcomp).toLp _

lemma coeFn_specVarLp (ρ : Measure ℝ) (hcomp : IsCompact ρ.support) :
    ⇑(specVarLp ρ hcomp) =ᵐ[ρ] fun t : ℝ ↦ (t : ℂ) := by
  rw [specVarLp]
  exact (memLp_ofReal_infty_of_isCompact_support ρ hcomp).coeFn_toLp

/-- Multiplication operator `(A f)(t) = t * f(t)` on `L²(ℝ, ρ)` for a compactly supported
Borel measure `ρ`. -/
def multIdOp (ρ : Measure ℝ) (hcomp : IsCompact ρ.support) :
    Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ :=
  Lp.multiplicationOperator (specVarLp ρ hcomp)

lemma multIdOp_def (ρ : Measure ℝ) (hcomp : IsCompact ρ.support) :
    multIdOp ρ hcomp = Lp.multiplicationOperator (specVarLp ρ hcomp) := by
  rw [multIdOp]

lemma multIdOp_ae (ρ : Measure ℝ) (hcomp : IsCompact ρ.support) (f : Lp ℂ 2 ρ) :
    multIdOp ρ hcomp f =ᵐ[ρ] fun t : ℝ ↦ (t : ℂ) * f t := by
  rw [multIdOp_def]
  filter_upwards [Lp.multiplicationOperator_ae (specVarLp ρ hcomp) f,
    coeFn_specVarLp ρ hcomp] with t ht₁ ht₂
  simpa only [ht₂, smul_eq_mul] using ht₁

/-- `multIdOp ρ hcomp` is self-adjoint on `L²(ℝ, ρ)`. -/
theorem isSelfAdjoint_multIdOp (ρ : Measure ℝ) (hcomp : IsCompact ρ.support) :
    IsSelfAdjoint (multIdOp ρ hcomp) := by
  rw [isSelfAdjoint_iff]
  change ContinuousLinearMap.adjoint (multIdOp ρ hcomp) = multIdOp ρ hcomp
  rw [multIdOp_def, Lp.adjoint_multiplicationOperator]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (specVarLp ρ hcomp), coeFn_specVarLp ρ hcomp] with t hstar ht
  rw [hstar, Pi.star_apply, ht, Complex.star_def, Complex.conj_ofReal]

/-- The operator norm of `multIdOp ρ hcomp` is bounded by any radius `R ≥ 0` containing
`ρ.support` in `closedBall 0 R`. -/
theorem norm_multIdOp_le_of_support_subset {ρ : Measure ℝ} (hcomp : IsCompact ρ.support)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ρ.support ⊆ Metric.closedBall (0 : ℝ) R) :
    ‖multIdOp ρ hcomp‖ ≤ R := by
  rw [multIdOp_def]
  refine (Lp.norm_multiplicationOperator_le _).trans ?_
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal hR0 (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [coeFn_specVarLp ρ hcomp, ae_iff.mpr ρ.measure_compl_support] with t ht hsupp
  have hmem : t ∈ ρ.support := by simpa using hsupp
  have hdist : dist t 0 ≤ R := hR hmem
  rw [ht, Complex.norm_real]
  simpa only [dist_zero_right] using hdist

/-- The unit constant vector `g ≡ 1` in `L²(ℝ, ρ)` for a finite Borel measure `ρ`. -/
def unitConstLp (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Lp ℂ 2 ρ :=
  Lp.const 2 ρ (1 : ℂ)

lemma unitConstLp_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    unitConstLp ρ = Lp.const 2 ρ (1 : ℂ) := by
  rw [unitConstLp]

lemma coeFn_unitConstLp (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    ⇑(unitConstLp ρ) =ᵐ[ρ] fun _ : ℝ ↦ (1 : ℂ) := by
  rw [unitConstLp_def]
  exact Lp.coeFn_const 2 ρ (1 : ℂ)

/-- The rank-one perturbation operator `B = (·, g) g` on `L²(ℝ, ρ)`, where `g ≡ 1`. -/
def rankOneUnitPerturb (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ :=
  rankOne ℂ (unitConstLp ρ) (unitConstLp ρ)

lemma rankOneUnitPerturb_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    rankOneUnitPerturb ρ = rankOne ℂ (unitConstLp ρ) (unitConstLp ρ) := by
  rw [rankOneUnitPerturb]

lemma rankOneUnitPerturb_apply (ρ : Measure ℝ) [IsFiniteMeasure ρ] (f : Lp ℂ 2 ρ) :
    rankOneUnitPerturb ρ f = ⟪unitConstLp ρ, f⟫_ℂ • unitConstLp ρ := by
  rw [rankOneUnitPerturb_def, rankOne_apply]

/-- Any rank-one operator `rankOne ℂ x x` is self-adjoint. -/
theorem isSelfAdjoint_rankOne_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (x : E) : IsSelfAdjoint (rankOne ℂ x x) := by
  rw [isSelfAdjoint_iff]
  change ContinuousLinearMap.adjoint (rankOne ℂ x x) = rankOne ℂ x x
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, rankOne_apply, rankOne_apply,
    inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]

theorem isSelfAdjoint_rankOneUnitPerturb (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    IsSelfAdjoint (rankOneUnitPerturb ρ) := by
  rw [rankOneUnitPerturb_def]
  exact isSelfAdjoint_rankOne_self (unitConstLp ρ)

/-- Any rank-one operator `rankOne ℂ x y` on normed spaces is a compact operator. -/
theorem isCompactOperator_rankOne {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (x : F) (y : E) :
    IsCompactOperator (rankOne ℂ x y : E →L[ℂ] F) := by
  have hfin : LinearMap.HasFiniteRange (rankOne ℂ x y : E →L[ℂ] F).toLinearMap := by
    rw [LinearMap.HasFiniteRange]
    have : FiniteDimensional ℂ (Submodule.span ℂ ({x} : Set F)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton x)
    have hsub : LinearMap.range (rankOne ℂ x y : E →L[ℂ] F).toLinearMap ≤
        Submodule.span ℂ ({x} : Set F) := by
      rintro _ ⟨z, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))
    exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hsub)
  exact hfin.isCompactOperator

theorem isCompactOperator_rankOneUnitPerturb (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    IsCompactOperator (rankOneUnitPerturb ρ) := by
  rw [rankOneUnitPerturb_def]
  exact isCompactOperator_rankOne (unitConstLp ρ) (unitConstLp ρ)

/-- **Spectrum of `multIdOp ρ hcomp`**: for a finite compactly supported Borel measure `ρ`,
`spectrum ℂ (multIdOp ρ hcomp)` equals `((↑) : ℝ → ℂ) '' ρ.support`. -/
theorem spectrum_multIdOp (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support) :
    spectrum ℂ (multIdOp ρ hcomp) = ((↑) : ℝ → ℂ) '' ρ.support := by
  set A := multIdOp ρ hcomp
  ext z
  constructor
  · intro hz
    have him : z.im = 0 := by
      have hsub := (isSelfAdjoint_multIdOp ρ hcomp).spectrumRestricts.algebraMap_image
      have hz_mem : z ∈ algebraMap ℝ ℂ '' spectrum ℝ A := hsub ▸ hz
      obtain ⟨r, -, rfl⟩ := hz_mem
      simp
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = z := ⟨z.re, Complex.ext rfl (by simp [him])⟩
    refine ⟨r, ?_, rfl⟩
    by_contra hr_supp
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      Measure.isClosed_support.isOpen_compl r hr_supp
    have hmem : MemLp (fun t : ℝ ↦ ((r : ℂ) - (t : ℂ))⁻¹) ∞ ρ := by
      refine memLp_top_of_bound
        ((continuous_const.sub Complex.continuous_ofReal).measurable.inv.aestronglyMeasurable)
        δ⁻¹ ?_
      filter_upwards [ae_iff.mpr ρ.measure_compl_support] with t ht
      have hdist : δ ≤ ‖(r : ℂ) - (t : ℂ)‖ := by
        by_contra hlt
        rw [not_le, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm, dist_comm] at hlt
        exact hball hlt (by simpa using ht)
      simpa only [norm_inv] using inv_anti₀ hδ hdist
    let S : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ := Lp.multiplicationOperator (hmem.toLp _)
    have hne_ae : ∀ᵐ t : ℝ ∂ρ, (r : ℂ) - (t : ℂ) ≠ 0 := by
      filter_upwards [ae_iff.mpr ρ.measure_compl_support] with t ht h0
      have hrt : r = t := Complex.ofReal_injective (sub_eq_zero.mp h0)
      subst hrt
      exact hball (Metric.mem_ball_self hδ) (by simpa using ht)
    have hmul_left : (algebraMap ℂ (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) (r : ℂ) - A) * S = 1 := by
      ext f
      filter_upwards [Lp.coeFn_sub ((r : ℂ) • S f) (A (S f)),
        Lp.coeFn_smul (r : ℂ) (S f),
        Lp.multiplicationOperator_ae (hmem.toLp _) f,
        multIdOp_ae ρ hcomp (S f), hmem.coeFn_toLp, hne_ae] with
          t hsub hsmul hSf hASf hinv hne
      have hlhs : (((algebraMap ℂ (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) (r : ℂ) - A) * S) f : ℝ → ℂ) =
          ⇑((r : ℂ) • S f - A (S f)) := by
        congr 1
      have hrhs : ((1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) f : ℝ → ℂ) = ⇑f := rfl
      rw [hlhs, hrhs, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hASf, hSf, hinv]
      change (r : ℂ) * (((r : ℂ) - (t : ℂ))⁻¹ * f t) - (t : ℂ) * (((r : ℂ) - (t : ℂ))⁻¹ * f t) =
        f t
      calc (r : ℂ) * (((r : ℂ) - (t : ℂ))⁻¹ * f t) - (t : ℂ) * (((r : ℂ) - (t : ℂ))⁻¹ * f t)
          = ((r : ℂ) - (t : ℂ)) * ((r : ℂ) - (t : ℂ))⁻¹ * f t := by ring
        _ = f t := by rw [mul_inv_cancel₀ hne, one_mul]
    have hmul_right : S * (algebraMap ℂ (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) (r : ℂ) - A) = 1 := by
      ext f
      filter_upwards [Lp.multiplicationOperator_ae (hmem.toLp _) ((r : ℂ) • f - A f),
        Lp.coeFn_sub ((r : ℂ) • f) (A f), Lp.coeFn_smul (r : ℂ) f,
        multIdOp_ae ρ hcomp f, hmem.coeFn_toLp, hne_ae] with
          t hS hsub hsmul fA hinv hne
      have hlhs : ((S * (algebraMap ℂ (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) (r : ℂ) - A)) f : ℝ → ℂ) =
          ⇑(S ((r : ℂ) • f - A f)) := by
        congr 1
      have hrhs : ((1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) f : ℝ → ℂ) = ⇑f := rfl
      rw [hlhs, hrhs, hS, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, fA, hinv]
      change (((r : ℂ) - (t : ℂ))⁻¹ * ((r : ℂ) * f t - (t : ℂ) * f t)) = f t
      calc (((r : ℂ) - (t : ℂ))⁻¹ * ((r : ℂ) * f t - (t : ℂ) * f t))
          = (((r : ℂ) - (t : ℂ))⁻¹ * ((r : ℂ) - (t : ℂ))) * f t := by ring
        _ = f t := by rw [inv_mul_cancel₀ hne, one_mul]
    exact (spectrum.mem_iff.mp hz) ⟨⟨_, S, hmul_left, hmul_right⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    intro hunit
    obtain ⟨S, hSL⟩ := hunit.exists_left_inv
    have hball_pos : ∀ n : ℕ, 0 < ρ (Metric.ball r (1 / ((n : ℝ) + 1))) := fun n ↦
      (Measure.mem_support_iff_forall r).mp hr _
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
    have hbound : ∀ n : ℕ, 1 ≤ ‖S‖ * (1 / ((n : ℝ) + 1)) := fun n ↦ by
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let f : Lp ℂ 2 ρ :=
        indicatorConstLp 2 (s := Metric.ball r ε) measurableSet_ball (measure_ne_top ρ _) (1 : ℂ)
      have hf_pos : 0 < ‖f‖ := by
        rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
        exact Real.rpow_pos_of_pos
          (ENNReal.toReal_pos (hball_pos n).ne' (measure_ne_top ρ _)) _
      have hAe : ∀ᵐ t ∂ρ, ‖((algebraMap ℂ (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) (r : ℂ) - A) f) t‖ ≤
          ‖((ε : ℂ) • f) t‖ := by
        filter_upwards [Lp.coeFn_sub ((r : ℂ) • f) (A f), Lp.coeFn_smul (r : ℂ) f,
          Lp.coeFn_smul (ε : ℂ) f,
          multIdOp_ae ρ hcomp f, indicatorConstLp_coeFn (p := 2) (c := (1 : ℂ))
            (s := Metric.ball r ε) (hs := measurableSet_ball) (hμs := measure_ne_top ρ _)] with
            t hsub hsmul hsmul_eps hAf hf_ind
        have harg : (algebraMap ℂ (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) (r : ℂ) - A) f =
            (r : ℂ) • f - A f := by
          ext1; simp [sub_apply, ContinuousLinearMap.algebraMap_apply]
        have hdiff : ((algebraMap ℂ (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) (r : ℂ) - A) f) t =
            (r : ℂ) * f t - (t : ℂ) * f t := by
          rw [harg, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hAf]
        rw [hdiff, hsmul_eps, Pi.smul_apply, hf_ind]
        by_cases ht : t ∈ Metric.ball r ε
        · have hdist : ‖(r : ℂ) - (t : ℂ)‖ ≤ ε := by
            rw [← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm, dist_comm]
            exact (Metric.mem_ball.mp ht).le
          rw [Set.indicator_of_mem ht, ← sub_mul, mul_one, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg hε.le, norm_one, mul_one]
          exact hdist
        · simp [Set.indicator_of_notMem ht]
      have hnorm_le : ‖(algebraMap ℂ (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) (r : ℂ) - A) f‖ ≤ ε * ‖f‖ := by
        have hle := Lp.norm_le_norm_of_ae_le hAe
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le] at hle
        exact hle
      have hleft : S ((algebraMap ℂ (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) (r : ℂ) - A) f) = f := by
        change (S * (algebraMap ℂ (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) (r : ℂ) - A)) f = f
        rw [hSL, one_apply_eq_self]
      have hchain : ‖f‖ ≤ ‖S‖ * (ε * ‖f‖) := by
        calc ‖f‖ = ‖S ((algebraMap ℂ (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) (r : ℂ) - A) f)‖ := by
              rw [hleft]
          _ ≤ ‖S‖ * ‖(algebraMap ℂ (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) (r : ℂ) - A) f‖ :=
              S.le_opNorm _
          _ ≤ ‖S‖ * (ε * ‖f‖) := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)
      exact le_of_mul_le_mul_right (by linarith) hf_pos
    have htend : Tendsto (fun n : ℕ ↦ ‖S‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hbound)
    linarith

/-- **Borel transform** of a Borel measure `ρ` on `ℝ`:
`B ρ λ = ∫ t, (t - λ)⁻¹ ∂ρ` (equation `dfBortr` in `arXiv:2012.01070v1`). -/
def borelTransform (ρ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂ρ

theorem borelTransform_def (ρ : Measure ℝ) (z : ℂ) :
    borelTransform ρ z = ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂ρ := by
  rw [borelTransform]

/-- Link between `borelTransform ρ z` and `MeasureTheory.complexCauchyTransform` on the pushforward
measure `ρ.map Complex.ofReal`. -/
theorem borelTransform_eq_neg_complexCauchyTransform (ρ : Measure ℝ)
    (z : ℂ) :
    borelTransform ρ z = -MeasureTheory.complexCauchyTransform (ρ.map Complex.ofReal) z := by
  have hmap : ∫ y : ℂ, (z - y)⁻¹ ∂(ρ.map Complex.ofReal) =
      ∫ t : ℝ, (z - (t : ℂ))⁻¹ ∂ρ :=
    integral_map Complex.continuous_ofReal.measurable.aemeasurable
      ((measurable_const.sub measurable_id).inv.aestronglyMeasurable)
  rw [borelTransform_def, MeasureTheory.complexCauchyTransform_eq_integral, hmap, ← integral_neg]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← inv_neg, neg_sub]

/-- Conjugate symmetry of the Borel transform: `B ρ (star z) = star (B ρ z)`. -/
theorem borelTransform_conj (ρ : Measure ℝ) (z : ℂ) :
    borelTransform ρ (starRingEnd ℂ z) = starRingEnd ℂ (borelTransform ρ z) := by
  rw [borelTransform_def, borelTransform_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [map_sub, map_inv₀, Complex.conj_ofReal]

/-- **Borel Transform Boundedness (`dfBBT` in `arXiv:2012.01070v1`)**: The measure `ρ` has the
BTB property if `borelTransform ρ` is bounded on the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
def HasBTBProperty (ρ : Measure ℝ) : Prop :=
  ∃ C : ℝ, ∀ z : ℂ, 0 < z.im → ‖borelTransform ρ z‖ ≤ C

theorem hasBTBProperty_iff (ρ : Measure ℝ) :
    HasBTBProperty ρ ↔ ∃ C : ℝ, ∀ z : ℂ, 0 < z.im → ‖borelTransform ρ z‖ ≤ C := by
  rw [HasBTBProperty]

/-- BTB on the upper half-plane is equivalent to boundedness on the lower half-plane
(and hence on `ℂ \ ℝ`), by conjugate symmetry `borelTransform_conj`. -/
theorem hasBTBProperty_iff_im_neg (ρ : Measure ℝ) :
    HasBTBProperty ρ ↔ ∃ C : ℝ, ∀ z : ℂ, z.im < 0 → ‖borelTransform ρ z‖ ≤ C := by
  constructor <;> rintro ⟨C, hC⟩ <;> refine ⟨C, fun z hz ↦ ?_⟩
  · have hconj : 0 < (starRingEnd ℂ z).im := by simp [hz]
    have := hC (starRingEnd ℂ z) hconj
    rwa [borelTransform_conj, Complex.norm_conj] at this
  · have hconj : (starRingEnd ℂ z).im < 0 := by simp [hz]
    have := hC (starRingEnd ℂ z) hconj
    rwa [borelTransform_conj, Complex.norm_conj] at this

theorem hasBTBProperty_iff_im_ne_zero (ρ : Measure ℝ) :
    HasBTBProperty ρ ↔ ∃ C : ℝ, ∀ z : ℂ, z.im ≠ 0 → ‖borelTransform ρ z‖ ≤ C := by
  constructor
  · intro h
    obtain ⟨C₁, hC₁⟩ := h
    obtain ⟨C₂, hC₂⟩ := (hasBTBProperty_iff_im_neg ρ).mp ⟨C₁, hC₁⟩
    refine ⟨max C₁ C₂, fun z hz ↦ ?_⟩
    rcases lt_or_gt_of_ne hz with hzneg | hzpos
    · exact (hC₂ z hzneg).trans (le_max_right _ _)
    · exact (hC₁ z hzpos).trans (le_max_left _ _)
  · rintro ⟨C, hC⟩
    exact ⟨C, fun z hz ↦ hC z hz.ne'⟩

end Section4Setup

end Papers.arxiv_2012_01070
