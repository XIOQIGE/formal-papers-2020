module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Fazio, "A Non-Iterative
   Transformation Method for an Extended Blasius Problem", arXiv:2003.06264v1,
   https://arxiv.org/abs/2003.06264, DOI: https://doi.org/10.1002/mma.6902. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_06264.Defs
public import Papers.arxiv_2003_06264.ExistenceUniqueness

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Scaling Group Invariance and Non-Iterative Transformation Reduction

Complete, unconditional formalization under standard Lean axioms of the similarity scaling-group
analysis and non-iterative transformation method (Non-ITM) in Sections 1 and 2.1 of R. Fazio,
*A Non-Iterative Transformation Method for an Extended Blasius Problem*, `arXiv:2003.06264v1`
(`ExBlasius2020.tex`):

1. **Classical Blasius scaling group (Equation (2), lines 80–86)**:
   - Differential residual covariance `blasiusResidual_blasiusScaleFun`,
   - ODE and origin boundary-condition invariance (`isBlasiusODESolution_blasiusScaleFun_iff`,
     `isBlasiusOriginBC_blasiusScaleFun_iff`),
   - Shooting IVP rescaling law `isBlasiusIVP_blasiusScaleFun_iff`,
   - Asymptotic free-stream transformation `isBlasiusAsymptoticBC_blasiusScaleFun_iff` and
     non-invariance when `α ≠ 0` and `lam ≠ 1`.
2. **Formal disproof of the Equation (2) literal coordinate typo (line 81)**:
   - Non-injectivity (`blasiusLiteralTypoCoord_not_injective`), non-vanishing at the origin
     (`blasiusLiteralTypoCoord_zero_ne_zero`), and failure of the literal printed coordinate rule
     `η* = λ^(-α)` to preserve the classical Blasius IVP on any genuine unit Blasius IVP
     solution (`blasiusLiteralTypoCoord_pullback_not_isBlasiusIVP`).
3. **Extended Blasius scaling group and necessity (Equations (4)–(5), lines 128–134)**:
   - Residual covariance `extendedBlasiusResidual_extendedScaleFun`,
   - ODE and origin BC invariance (`isExtendedBlasiusODESolution_extendedScaleFun_iff`,
     `isExtendedBlasiusOriginBC_extendedScaleFun_iff`),
   - Necessity and sufficiency of the invariance exponent `δ = (2 - P) / (1 - 2 P)` on any
     non-degenerate extended Blasius solution (`extendedScaleFun_invariance_exponent_iff`).
4. **Non-ITM BVP-to-IVP reduction (Equations (6)–(8) and line 170)**:
   - Positivity of `nonItmLambda` (`nonItmLambda_pos`),
   - Semi-infinite BVP recovery, missing initial condition formula, and domain expansion
     `η*_∞ < η_∞` (`isExtendedBlasiusBVP_nonItmRecoverFun`),
   - Finite-interval truncated BVP recovery (`isTruncatedExtendedBlasiusBVP_nonItmRecoverFun`),
   - Instantiation at `P = 1` on the unit Blasius IVP solution
     (`nonItmRecoverFun_one_recovers_blasiusBVP`).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2003_06264

/-! ## 1. Internal Real-Power and Right-Derivative Helpers -/

private theorem pos_mul_rpow {a : ℝ} (ha : 0 < a) (b y : ℝ) :
    (a * b) ^ y = a ^ y * b ^ y := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg ha hb), Real.rpow_def_of_pos ha,
      Real.rpow_def_of_neg hb, Real.log_mul ha.ne' hb.ne, add_mul, Real.exp_add]
    ring
  · by_cases hy : y = 0
    · subst hy; simp
    · simp [Real.zero_rpow hy]
  · exact Real.mul_rpow ha.le hb.le

private theorem rpow_one_mul_neg_pow_nat {lam δ : ℝ} (hlam : 0 < lam) (k : ℕ) :
    lam * (lam ^ (-δ)) ^ k = lam ^ (1 - δ * (k : ℝ)) := by
  rw [← Real.rpow_natCast (lam ^ (-δ)) k, ← Real.rpow_mul hlam.le]
  nth_rw 1 [← Real.rpow_one lam]
  rw [← Real.rpow_add hlam]
  congr 1; ring

private theorem rpow_one_sub_two_mul {lam δ : ℝ} (hlam : 0 < lam) :
    lam * (lam ^ (-δ)) ^ 2 = lam ^ (1 - 2 * δ) := by
  rw [rpow_one_mul_neg_pow_nat hlam 2]; congr 1; push_cast; ring

private theorem rpow_one_sub_three_mul {lam δ : ℝ} (hlam : 0 < lam) :
    lam * (lam ^ (-δ)) ^ 3 = lam ^ (1 - 3 * δ) := by
  rw [rpow_one_mul_neg_pow_nat hlam 3]; congr 1; push_cast; ring

private theorem rpow_extended_leading {P δ lam : ℝ} (hlam : 0 < lam) :
    (lam * (lam ^ (-δ)) ^ 3) * (lam * (lam ^ (-δ)) ^ 2) ^ (P - 1) =
      lam ^ ((1 - 3 * δ) + (1 - 2 * δ) * (P - 1)) := by
  rw [rpow_one_sub_three_mul hlam, rpow_one_sub_two_mul hlam,
    ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]

private theorem rpow_extended_quadratic {δ lam : ℝ} (hlam : 0 < lam) :
    lam * (lam * (lam ^ (-δ)) ^ 2) = lam ^ (2 - 2 * δ) := by
  rw [rpow_one_sub_two_mul hlam]
  nth_rw 1 [← Real.rpow_one lam]
  rw [← Real.rpow_add hlam]
  congr 1; ring

private theorem blasiusScaleFun_neg_blasiusScaleFun {α lam : ℝ} (hlam : 0 < lam) (f : ℝ → ℝ) :
    blasiusScaleFun (-α) lam (blasiusScaleFun α lam f) = f := by
  ext η
  have hexp1 : lam ^ (-α) * lam ^ α = 1 := by
    rw [← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero]
  have hexp2 : lam ^ α * lam ^ (-α) = 1 := by
    rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero]
  rw [blasiusScaleFun_apply, blasiusScaleFun_apply, ← mul_assoc (lam ^ α), hexp2, one_mul,
    ← mul_assoc, hexp1, one_mul]

private theorem derivWithin_const_mul_comp_const_mul_Ici_zero {a b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) :
    derivWithin (fun x ↦ a * f (b * x)) (Set.Ici 0) 0 =
      a * b * derivWithin f (Set.Ici 0) 0 := by
  by_cases ha : a = 0
  · subst ha
    have hzero : (fun x : ℝ ↦ (0 : ℝ) * f (b * x)) = Function.const ℝ (0 : ℝ) := by
      ext x; exact zero_mul _
    rw [hzero, derivWithin_const, zero_mul, zero_mul]
    rfl
  by_cases hdiff : DifferentiableWithinAt ℝ f (Set.Ici 0) 0
  · have hmaps : Set.MapsTo (fun x : ℝ ↦ b * x) (Set.Ici 0) (Set.Ici 0) :=
      fun x hx ↦ mul_nonneg hb.le hx
    have hg1 : HasDerivWithinAt (fun x : ℝ ↦ b * x) b (Set.Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).hasDerivWithinAt
    have hf0 : HasDerivWithinAt f (derivWithin f (Set.Ici 0) 0) (Set.Ici 0) (b * 0) := by
      simpa only [mul_zero] using hdiff.hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun x ↦ f (b * x))
        (derivWithin f (Set.Ici 0) 0 * b) (Set.Ici 0) 0 :=
      hf0.comp 0 hg1 hmaps
    have hmul : HasDerivWithinAt (fun x ↦ a * f (b * x))
        (a * (derivWithin f (Set.Ici 0) 0 * b)) (Set.Ici 0) 0 :=
      hcomp.const_mul a
    rw [hmul.derivWithin (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)]
    ring
  · have hndiff2 : ¬ DifferentiableWithinAt ℝ (fun x ↦ a * f (b * x)) (Set.Ici 0) 0 := by
      intro hdiff2
      apply hdiff
      have hbinv : 0 < b⁻¹ := inv_pos.mpr hb
      have hmaps_inv : Set.MapsTo (fun y : ℝ ↦ b⁻¹ * y) (Set.Ici 0) (Set.Ici 0) :=
        fun y hy ↦ mul_nonneg hbinv.le hy
      have hd_inv : DifferentiableWithinAt ℝ (fun y : ℝ ↦ b⁻¹ * y) (Set.Ici 0) 0 :=
        ((differentiableAt_id (x := (0 : ℝ))).const_mul b⁻¹).differentiableWithinAt
      have hdiff2' : DifferentiableWithinAt ℝ (fun x ↦ a * f (b * x)) (Set.Ici 0) (b⁻¹ * 0) := by
        simpa only [mul_zero] using hdiff2
      have hcomp := hdiff2'.comp 0 hd_inv hmaps_inv
      have hsmul := hcomp.const_smul a⁻¹
      refine hsmul.congr (fun y _ ↦ ?_) ?_
      · rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul, ← mul_assoc b,
          mul_inv_cancel₀ hb.ne', one_mul, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      · rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul, mul_zero, mul_zero,
          ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    rw [derivWithin_zero_of_not_differentiableWithinAt hndiff2,
      derivWithin_zero_of_not_differentiableWithinAt hdiff, mul_zero]

/-! ## 2. Classical Blasius Scaling Group Invariance (Equation (2)) -/

/-- Differential residual covariance of the classical Blasius equation under the one-parameter
scaling group `(f*)(η*) = λ^α f(λ^α η*)` for `0 < λ`. -/
theorem blasiusResidual_blasiusScaleFun {α lam : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ici 0)) (hlam : 0 < lam) {ηStar : ℝ}
    (hηStar : ηStar ∈ Set.Ici (0 : ℝ)) :
    blasiusResidual (blasiusScaleFun α lam f) ηStar =
      lam ^ (4 * α) * blasiusResidual f (lam ^ α * ηStar) := by
  have hpow4 : lam ^ α * (lam ^ α) ^ 3 = lam ^ (4 * α) := by
    calc lam ^ α * (lam ^ α) ^ 3
      _ = (lam ^ α) ^ (4 : ℝ) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
      _ = lam ^ (4 * α) := by
            rw [← Real.rpow_mul hlam.le]
            ring_nf
  rw [blasiusResidual_apply,
    iteratedDerivWithin_blasiusScaleFun_Ici hf hlam.le hηStar,
    iteratedDerivWithin_blasiusScaleFun_Ici (hf.of_le (by norm_num)) hlam.le hηStar,
    blasiusScaleFun_apply, blasiusResidual_apply]
  calc lam ^ α * (lam ^ α) ^ 3 * iteratedDerivWithin 3 f (Set.Ici 0) (lam ^ α * ηStar) +
        (1 / 2 : ℝ) * (lam ^ α * f (lam ^ α * ηStar)) *
          (lam ^ α * (lam ^ α) ^ 2 * iteratedDerivWithin 2 f (Set.Ici 0) (lam ^ α * ηStar))
    _ = (lam ^ α * (lam ^ α) ^ 3) *
          (iteratedDerivWithin 3 f (Set.Ici 0) (lam ^ α * ηStar) +
            (1 / 2 : ℝ) * f (lam ^ α * ηStar) *
              iteratedDerivWithin 2 f (Set.Ici 0) (lam ^ α * ηStar)) := by ring
    _ = lam ^ (4 * α) *
          (iteratedDerivWithin 3 f (Set.Ici 0) (lam ^ α * ηStar) +
            (1 / 2 : ℝ) * f (lam ^ α * ηStar) *
              iteratedDerivWithin 2 f (Set.Ici 0) (lam ^ α * ηStar)) := by rw [hpow4]

/-- Invariance of the classical Blasius differential equation on `[0, ∞)` under
`blasiusScaleFun α lam` for every `α : ℝ` and `0 < lam`. -/
theorem isBlasiusODESolution_blasiusScaleFun_iff (α : ℝ) {lam : ℝ} {f : ℝ → ℝ} (hlam : 0 < lam) :
    IsBlasiusODESolution (blasiusScaleFun α lam f) ↔ IsBlasiusODESolution f := by
  have hbwd : ∀ (β : ℝ) {g : ℝ → ℝ}, IsBlasiusODESolution g →
      IsBlasiusODESolution (blasiusScaleFun β lam g) := by
    intro β g hg
    have hlamβ : 0 ≤ lam ^ β := Real.rpow_nonneg hlam.le β
    have hmaps : Set.MapsTo (fun ηStar : ℝ ↦ lam ^ β * ηStar) (Set.Ici 0) (Set.Ici 0) :=
      fun ηStar hηStar ↦ mul_nonneg hlamβ hηStar
    have hc3 : ContDiffOn ℝ 3 (blasiusScaleFun β lam g) (Set.Ici 0) := by
      have hcomp : ContDiffOn ℝ 3 (fun ηStar ↦ g (lam ^ β * ηStar)) (Set.Ici 0) :=
        hg.contDiffOn.comp (contDiff_const.mul contDiff_id).contDiffOn hmaps
      have hsmul := hcomp.const_smul (lam ^ β)
      simpa only [blasiusScaleFun_def, smul_eq_mul] using hsmul
    refine ⟨hc3, fun ηStar hηStar ↦ ?_⟩
    rw [blasiusResidual_blasiusScaleFun hg.contDiffOn hlam hηStar,
      hg.residual_eq_zero (hmaps hηStar), mul_zero]
  refine ⟨fun h ↦ ?_, hbwd α⟩
  rw [← blasiusScaleFun_neg_blasiusScaleFun hlam f]
  exact hbwd (-α) h

/-- Invariance of the classical Blasius origin boundary conditions `f(0) = f'(0) = 0` under
`blasiusScaleFun α lam` for every `α : ℝ` and `0 < lam`. -/
theorem isBlasiusOriginBC_blasiusScaleFun_iff (α : ℝ) {lam : ℝ} {f : ℝ → ℝ} (hlam : 0 < lam) :
    IsBlasiusOriginBC (blasiusScaleFun α lam f) ↔ IsBlasiusOriginBC f := by
  have hpos : 0 < lam ^ α := Real.rpow_pos_of_pos hlam α
  have hderiv : derivWithin (blasiusScaleFun α lam f) (Set.Ici 0) 0 =
      lam ^ α * lam ^ α * derivWithin f (Set.Ici 0) 0 :=
    derivWithin_const_mul_comp_const_mul_Ici_zero hpos f
  rw [isBlasiusOriginBC_iff, isBlasiusOriginBC_iff, blasiusScaleFun_apply, mul_zero, hderiv]
  exact and_congr (mul_eq_zero_iff_left hpos.ne')
    (mul_eq_zero_iff_left (mul_ne_zero hpos.ne' hpos.ne'))

/-- Classical Blasius IVP rescaling law: `blasiusScaleFun α lam f` solves the shooting IVP with
initial curvature `lam ^ (3 * α) * c` if and only if `f` solves the shooting IVP with initial
curvature `c`. -/
theorem isBlasiusIVP_blasiusScaleFun_iff (α : ℝ) {lam c : ℝ} {f : ℝ → ℝ} (hlam : 0 < lam) :
    IsBlasiusIVP (lam ^ (3 * α) * c) (blasiusScaleFun α lam f) ↔ IsBlasiusIVP c f := by
  rw [isBlasiusIVP_iff, isBlasiusIVP_iff,
    isBlasiusODESolution_blasiusScaleFun_iff α hlam,
    isBlasiusOriginBC_blasiusScaleFun_iff α hlam]
  refine and_congr_right fun hode ↦ and_congr_right fun _ ↦ ?_
  have hpow3 : lam ^ α * (lam ^ α) ^ 2 = lam ^ (3 * α) := by
    calc lam ^ α * (lam ^ α) ^ 2
      _ = (lam ^ α) ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
      _ = lam ^ (3 * α) := by
            rw [← Real.rpow_mul hlam.le]
            ring_nf
  rw [iteratedDerivWithin_blasiusScaleFun_Ici (hode.contDiffOn.of_le (by norm_num))
    hlam.le Set.self_mem_Ici, mul_zero, hpow3]
  exact mul_right_inj' (Real.rpow_pos_of_pos hlam (3 * α)).ne'

/-- Asymptotic slope transformation under `blasiusScaleFun α lam`: `(f*)'(η*) → 1` as `η* → ∞`
holds if and only if `f'(η) → lam ^ (-2 * α)` as `η → ∞`. -/
theorem isBlasiusAsymptoticBC_blasiusScaleFun_iff (α : ℝ) {lam : ℝ} {f : ℝ → ℝ}
    (hlam : 0 < lam) (hf : ContDiffOn ℝ 1 f (Set.Ici 0)) :
    IsBlasiusAsymptoticBC (blasiusScaleFun α lam f) ↔
      Filter.Tendsto (derivWithin f (Set.Ici 0)) Filter.atTop (nhds (lam ^ (-2 * α))) := by
  have hpos1 : 0 < lam ^ α := Real.rpow_pos_of_pos hlam α
  have hpos2 : 0 < lam ^ (-α) := Real.rpow_pos_of_pos hlam (-α)
  have hpow2 : lam ^ α * lam ^ α = lam ^ (2 * α) := by
    rw [← Real.rpow_add hlam, two_mul]
  have hinv2 : lam ^ (-2 * α) * lam ^ (2 * α) = 1 := by
    rw [← Real.rpow_add hlam, neg_mul, neg_add_cancel, Real.rpow_zero]
  have hinv2' : lam ^ (2 * α) * lam ^ (-2 * α) = 1 := by
    rw [mul_comm, hinv2]
  rw [isBlasiusAsymptoticBC_iff]
  constructor
  · intro h
    have htend : Filter.Tendsto (fun η : ℝ ↦ lam ^ (-α) * η) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hpos2 Filter.tendsto_id
    have hcomp := (h.comp htend).const_mul (lam ^ (-2 * α))
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with η hη
    have hη_scaled : lam ^ (-α) * η ∈ Set.Ici (0 : ℝ) := mul_nonneg hpos2.le hη
    have harg : lam ^ α * (lam ^ (-α) * η) = η := by
      rw [← mul_assoc, ← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, one_mul]
    dsimp only [Function.comp_apply]
    rw [derivWithin_blasiusScaleFun_Ici hf hlam.le hη_scaled, hpow2, harg,
      ← mul_assoc, hinv2, one_mul]
  · intro h
    have htend : Filter.Tendsto (fun ηStar : ℝ ↦ lam ^ α * ηStar) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hpos1 Filter.tendsto_id
    have hcomp := (h.comp htend).const_mul (lam ^ (2 * α))
    rw [hinv2'] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with ηStar hηStar
    dsimp only [Function.comp_apply]
    rw [derivWithin_blasiusScaleFun_Ici hf hlam.le hηStar, hpow2]

/-- Non-invariance of the asymptotic boundary condition `f'(η) → 1`: whenever `α ≠ 0`, `0 < lam`,
and `lam ≠ 1`, any `C^1([0, ∞))` function satisfying `IsBlasiusAsymptoticBC f` loses the
asymptotic boundary condition after scaling by `blasiusScaleFun α lam`. -/
theorem not_isBlasiusAsymptoticBC_blasiusScaleFun {α lam : ℝ} {f : ℝ → ℝ}
    (hα : α ≠ 0) (hlam : 0 < lam) (hlam1 : lam ≠ 1)
    (hf : ContDiffOn ℝ 1 f (Set.Ici 0)) (hbc : IsBlasiusAsymptoticBC f) :
    ¬ IsBlasiusAsymptoticBC (blasiusScaleFun α lam f) := by
  rw [isBlasiusAsymptoticBC_blasiusScaleFun_iff α hlam hf]
  intro hscaled
  have heq : (1 : ℝ) = lam ^ (-2 * α) := tendsto_nhds_unique hbc.tendsto hscaled
  have hexp_ne : -2 * α ≠ 0 := mul_ne_zero (by norm_num) hα
  have h1 : (lam ^ (-2 * α)) ^ (-2 * α)⁻¹ = (1 : ℝ) ^ (-2 * α)⁻¹ :=
    congrArg (· ^ (-2 * α)⁻¹) heq.symm
  rw [← Real.rpow_mul hlam.le, mul_inv_cancel₀ hexp_ne, Real.rpow_one, Real.one_rpow] at h1
  exact hlam1 h1

/-! ## 3. Formal Disproof of the Equation (2) Literal Coordinate Typo (Line 81) -/

/-- The literal printed coordinate rule `η* = λ^(-α)` in Equation (2) (line 81 of
`ExBlasius2020.tex`), which omits the independent variable `η`, is not injective. -/
theorem blasiusLiteralTypoCoord_not_injective (α lam : ℝ) :
    ¬ Function.Injective (blasiusLiteralTypoCoord α lam) := by
  intro hinj
  have heq : blasiusLiteralTypoCoord α lam 0 = blasiusLiteralTypoCoord α lam 1 := by
    rw [blasiusLiteralTypoCoord_apply, blasiusLiteralTypoCoord_apply]
  exact zero_ne_one (hinj heq)

/-- For every `0 < lam`, the literal printed coordinate rule `blasiusLiteralTypoCoord α lam` maps
`0` to `lam ^ (-α) ≠ 0` rather than fixing the plate origin `η = 0`. -/
theorem blasiusLiteralTypoCoord_zero_ne_zero (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    blasiusLiteralTypoCoord α lam 0 ≠ 0 := by
  rw [blasiusLiteralTypoCoord_apply]
  exact (Real.rpow_pos_of_pos hlam (-α)).ne'

/-- Formal disproof of the literal printed coordinate rule in Equation (2) (line 81):
for any genuine unit Blasius IVP solution `u` (`IsBlasiusIVP 1 u`), `0 < lam`, and `c : ℝ`, the
pullback `η ↦ u (blasiusLiteralTypoCoord α lam η)` fails `IsBlasiusIVP c` because `u(λ^(-α)) > 0`
violates the homogeneous wall condition at `η = 0`. -/
theorem blasiusLiteralTypoCoord_pullback_not_isBlasiusIVP {α lam c : ℝ} {u : ℝ → ℝ}
    (hu : IsBlasiusIVP 1 u) (hlam : 0 < lam) :
    ¬ IsBlasiusIVP c (fun η ↦ u (blasiusLiteralTypoCoord α lam η)) := by
  intro hp
  have h0 : u (blasiusLiteralTypoCoord α lam 0) = 0 := hp.originBC.eval_zero
  rw [blasiusLiteralTypoCoord_apply] at h0
  have hpos : 0 < u (lam ^ (-α)) :=
    hu.pos_of_pos zero_lt_one (Real.rpow_pos_of_pos hlam (-α))
  linarith

/-! ## 4. Extended Blasius Scaling Group Invariance (Equations (4)–(5)) -/

private theorem extendedBlasiusResidual_extendedScaleFun_general {P δ lam : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ici 0)) (hlam : 0 < lam) {ηStar : ℝ}
    (hηStar : ηStar ∈ Set.Ici (0 : ℝ)) :
    extendedBlasiusResidual P (extendedScaleFun δ lam f) ηStar =
      lam ^ ((1 - 3 * δ) + (1 - 2 * δ) * (P - 1)) *
        (iteratedDerivWithin 3 f (Set.Ici 0) (lam ^ (-δ) * ηStar) *
          (iteratedDerivWithin 2 f (Set.Ici 0) (lam ^ (-δ) * ηStar)) ^ (P - 1)) +
      lam ^ (2 - 2 * δ) *
        ((1 / 2 : ℝ) * f (lam ^ (-δ) * ηStar) *
          iteratedDerivWithin 2 f (Set.Ici 0) (lam ^ (-δ) * ηStar)) := by
  have hpos_coeff : 0 < lam * (lam ^ (-δ)) ^ 2 :=
    mul_pos hlam (pow_pos (Real.rpow_pos_of_pos hlam (-δ)) 2)
  rw [extendedBlasiusResidual_apply,
    iteratedDerivWithin_extendedScaleFun_Ici hf hlam.le hηStar,
    iteratedDerivWithin_extendedScaleFun_Ici (hf.of_le (by norm_num)) hlam.le hηStar,
    extendedScaleFun_apply, pos_mul_rpow hpos_coeff]
  calc (lam * (lam ^ (-δ)) ^ 3 * iteratedDerivWithin 3 f (Set.Ici 0) (lam ^ (-δ) * ηStar)) *
        ((lam * (lam ^ (-δ)) ^ 2) ^ (P - 1) *
          (iteratedDerivWithin 2 f (Set.Ici 0) (lam ^ (-δ) * ηStar)) ^ (P - 1)) +
        (1 / 2 : ℝ) * (lam * f (lam ^ (-δ) * ηStar)) *
          (lam * (lam ^ (-δ)) ^ 2 * iteratedDerivWithin 2 f (Set.Ici 0) (lam ^ (-δ) * ηStar))
    _ = ((lam * (lam ^ (-δ)) ^ 3) * (lam * (lam ^ (-δ)) ^ 2) ^ (P - 1)) *
          (iteratedDerivWithin 3 f (Set.Ici 0) (lam ^ (-δ) * ηStar) *
            (iteratedDerivWithin 2 f (Set.Ici 0) (lam ^ (-δ) * ηStar)) ^ (P - 1)) +
        (lam * (lam * (lam ^ (-δ)) ^ 2)) *
          ((1 / 2 : ℝ) * f (lam ^ (-δ) * ηStar) *
            iteratedDerivWithin 2 f (Set.Ici 0) (lam ^ (-δ) * ηStar)) := by ring
    _ = lam ^ ((1 - 3 * δ) + (1 - 2 * δ) * (P - 1)) *
          (iteratedDerivWithin 3 f (Set.Ici 0) (lam ^ (-δ) * ηStar) *
            (iteratedDerivWithin 2 f (Set.Ici 0) (lam ^ (-δ) * ηStar)) ^ (P - 1)) +
        lam ^ (2 - 2 * δ) *
          ((1 / 2 : ℝ) * f (lam ^ (-δ) * ηStar) *
            iteratedDerivWithin 2 f (Set.Ici 0) (lam ^ (-δ) * ηStar)) := by
          rw [rpow_extended_leading hlam, rpow_extended_quadratic hlam]

/-- Differential residual covariance of the extended Blasius equation under
`extendedScaleFun δ lam` when `1 - 2 P ≠ 0` and `δ = scalingExponent P`. -/
theorem extendedBlasiusResidual_extendedScaleFun {P δ lam : ℝ} {f : ℝ → ℝ}
    (hP : 1 - 2 * P ≠ 0) (hf : ContDiffOn ℝ 3 f (Set.Ici 0)) (hlam : 0 < lam)
    {ηStar : ℝ} (hηStar : ηStar ∈ Set.Ici (0 : ℝ)) (hδ : δ = scalingExponent P) :
    extendedBlasiusResidual P (extendedScaleFun δ lam f) ηStar =
      lam ^ (2 - 2 * δ) * extendedBlasiusResidual P f (lam ^ (-δ) * ηStar) := by
  have hexp : (1 - 3 * δ) + (1 - 2 * δ) * (P - 1) = 2 - 2 * δ :=
    (scalingExponent_algebraic_iff hP).mpr hδ
  rw [extendedBlasiusResidual_extendedScaleFun_general hf hlam hηStar, hexp,
    extendedBlasiusResidual_apply]
  ring

/-- Invariance of the extended Blasius differential equation on `[0, ∞)` under
`extendedScaleFun δ lam` when `1 - 2 P ≠ 0`, `0 < lam`, and `δ = scalingExponent P`. -/
theorem isExtendedBlasiusODESolution_extendedScaleFun_iff {P δ lam : ℝ} {f : ℝ → ℝ}
    (hP : 1 - 2 * P ≠ 0) (hlam : 0 < lam) (hδ : δ = scalingExponent P) :
    IsExtendedBlasiusODESolution P (extendedScaleFun δ lam f) ↔
      IsExtendedBlasiusODESolution P f := by
  have hbwd : ∀ {μ : ℝ} {g : ℝ → ℝ}, 0 < μ → IsExtendedBlasiusODESolution P g →
      IsExtendedBlasiusODESolution P (extendedScaleFun δ μ g) := by
    intro μ g hμ hg
    have hμδ : 0 ≤ μ ^ (-δ) := Real.rpow_nonneg hμ.le (-δ)
    have hmaps : Set.MapsTo (fun ηStar : ℝ ↦ μ ^ (-δ) * ηStar) (Set.Ici 0) (Set.Ici 0) :=
      fun ηStar hηStar ↦ mul_nonneg hμδ hηStar
    have hc3 : ContDiffOn ℝ 3 (extendedScaleFun δ μ g) (Set.Ici 0) := by
      have hcomp : ContDiffOn ℝ 3 (fun ηStar ↦ g (μ ^ (-δ) * ηStar)) (Set.Ici 0) :=
        hg.contDiffOn.comp (contDiff_const.mul contDiff_id).contDiffOn hmaps
      have hsmul := hcomp.const_smul μ
      simpa only [extendedScaleFun_def, smul_eq_mul] using hsmul
    refine ⟨hc3, fun hnotnat ηStar hηStar ↦ ?_, fun ηStar hηStar ↦ ?_⟩
    · rw [iteratedDerivWithin_extendedScaleFun_Ici (hg.contDiffOn.of_le (by norm_num))
        hμ.le hηStar]
      exact mul_nonneg (mul_nonneg hμ.le (sq_nonneg _))
        (hg.iteratedDerivWithin_two_nonneg hnotnat (hmaps hηStar))
    · rw [extendedBlasiusResidual_extendedScaleFun hP hg.contDiffOn hμ hηStar hδ,
        hg.residual_eq_zero (hmaps hηStar), mul_zero]
  refine ⟨fun h ↦ ?_, hbwd hlam⟩
  have hrec : extendedScaleFun δ lam⁻¹ (extendedScaleFun δ lam f) = f := by
    rw [← nonItmRecoverFun_eq_extendedScaleFun_inv, nonItmRecoverFun_extendedScaleFun hlam]
  rw [← hrec]
  exact hbwd (inv_pos.mpr hlam) h

/-- Invariance of the homogeneous origin boundary conditions `f(0) = f'(0) = 0` under
`extendedScaleFun δ lam` for every `δ : ℝ` and `0 < lam`. -/
theorem isExtendedBlasiusOriginBC_extendedScaleFun_iff (δ : ℝ) {lam : ℝ} {f : ℝ → ℝ}
    (hlam : 0 < lam) :
    IsBlasiusOriginBC (extendedScaleFun δ lam f) ↔ IsBlasiusOriginBC f := by
  have hpos : 0 < lam ^ (-δ) := Real.rpow_pos_of_pos hlam (-δ)
  have hderiv : derivWithin (extendedScaleFun δ lam f) (Set.Ici 0) 0 =
      lam * lam ^ (-δ) * derivWithin f (Set.Ici 0) 0 :=
    derivWithin_const_mul_comp_const_mul_Ici_zero hpos f
  rw [isBlasiusOriginBC_iff, isBlasiusOriginBC_iff, extendedScaleFun_apply, mul_zero, hderiv]
  exact and_congr (mul_eq_zero_iff_left hlam.ne')
    (mul_eq_zero_iff_left (mul_ne_zero hlam.ne' hpos.ne'))

/-- Necessity and sufficiency of the scaling exponent condition in Equation (5)
(line 131): for `1 ≤ P < 2`, `0 < lam` with `lam ≠ 1`, and any extended Blasius ODE solution `f`
with a point `η₀ ∈ [0, ∞)` where `0 < f(η₀)` and `0 < f''(η₀)`, the rescaled function
`extendedScaleFun δ lam f` solves the extended Blasius equation if and only if
`δ = scalingExponent P`. -/
theorem extendedScaleFun_invariance_exponent_iff {P δ lam : ℝ} {f : ℝ → ℝ}
    (hP₁ : 1 ≤ P) (_hP₂ : P < 2) (hlam : 0 < lam) (hlam1 : lam ≠ 1)
    (hf : IsExtendedBlasiusODESolution P f)
    (hex : ∃ η₀ ∈ Set.Ici (0 : ℝ), 0 < f η₀ ∧ 0 < iteratedDerivWithin 2 f (Set.Ici 0) η₀) :
    IsExtendedBlasiusODESolution P (extendedScaleFun δ lam f) ↔ δ = scalingExponent P := by
  have hP_ne : 1 - 2 * P ≠ 0 := one_sub_two_mul_ne_zero hP₁
  refine ⟨fun hscaled ↦ ?_, fun hδ ↦
    (isExtendedBlasiusODESolution_extendedScaleFun_iff hP_ne hlam hδ).mpr hf⟩
  obtain ⟨η₀, hη₀, hf₀, hf''₀⟩ := hex
  set ηStar : ℝ := lam ^ δ * η₀
  have hηStar : ηStar ∈ Set.Ici (0 : ℝ) := mul_nonneg (Real.rpow_nonneg hlam.le δ) hη₀
  have harg : lam ^ (-δ) * ηStar = η₀ := by
    dsimp only [ηStar]
    rw [← mul_assoc, ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, one_mul]
  have hres₀ : iteratedDerivWithin 3 f (Set.Ici 0) η₀ *
      (iteratedDerivWithin 2 f (Set.Ici 0) η₀) ^ (P - 1) =
      -((1 / 2 : ℝ) * f η₀ * iteratedDerivWithin 2 f (Set.Ici 0) η₀) := by
    have h0 := hf.residual_eq_zero hη₀
    rw [extendedBlasiusResidual_apply] at h0
    linarith
  have hres_star := hscaled.residual_eq_zero hηStar
  rw [extendedBlasiusResidual_extendedScaleFun_general hf.contDiffOn hlam hηStar,
    harg, hres₀] at hres_star
  set q : ℝ := (1 / 2 : ℝ) * f η₀ * iteratedDerivWithin 2 f (Set.Ici 0) η₀
  have hq_pos : 0 < q := by positivity
  have hdiff : (lam ^ (2 - 2 * δ) - lam ^ ((1 - 3 * δ) + (1 - 2 * δ) * (P - 1))) * q = 0 := by
    linarith
  have hpow_eq : lam ^ ((1 - 3 * δ) + (1 - 2 * δ) * (P - 1)) = lam ^ (2 - 2 * δ) := by
    have hsub := (mul_eq_zero.mp hdiff).resolve_right hq_pos.ne'
    linarith
  have hexp_eq : (1 - 3 * δ) + (1 - 2 * δ) * (P - 1) = 2 - 2 * δ :=
    (Real.rpow_right_inj hlam hlam1).mp hpow_eq
  exact (scalingExponent_algebraic_iff hP_ne).mp hexp_eq

/-! ## 5. Non-Iterative Transformation Method (Non-ITM) BVP-to-IVP Reduction -/

/-- Positivity of the Töpfer–Fazio transformation parameter `λ = (s*)^(1 / (1 - δ))` for `1 ≤ P < 2`
and positive asymptotic or truncated slope `0 < s*`. -/
theorem nonItmLambda_pos {P sStar : ℝ} (_hP₁ : 1 ≤ P) (_hP₂ : P < 2) (hsStar : 0 < sStar) :
    0 < nonItmLambda (scalingExponent P) sStar := by
  rw [nonItmLambda_apply]
  exact Real.rpow_pos_of_pos hsStar _

private theorem nonItm_slope_identity {δ sStar : ℝ} (hδ : 1 - δ ≠ 0) (hsStar : 0 < sStar) :
    ((nonItmLambda δ sStar)⁻¹ * (nonItmLambda δ sStar) ^ δ) * sStar = 1 := by
  set lam : ℝ := nonItmLambda δ sStar
  have hlam : 0 < lam := Real.rpow_pos_of_pos hsStar _
  have hlam_pow : lam⁻¹ * lam ^ δ = lam ^ (δ - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hlam]
    congr 1
    ring
  have hexp_prod : (1 / (1 - δ)) * (δ - 1) = -1 := by
    have hneg : δ - 1 = -(1 - δ) := by ring
    rw [hneg, one_div_mul_eq_div, neg_div, div_self hδ]
  rw [hlam_pow]
  dsimp only [lam]
  rw [nonItmLambda_apply, ← Real.rpow_mul hsStar.le, hexp_prod, Real.rpow_neg_one,
    inv_mul_cancel₀ hsStar.ne']

private theorem nonItm_curv_identity {δ sStar : ℝ} (hsStar : 0 < sStar) :
    (nonItmLambda δ sStar)⁻¹ * ((nonItmLambda δ sStar) ^ δ) ^ 2 * 1 =
      nonItmMissingInitialCondition δ (nonItmLambda δ sStar) 1 := by
  set lam : ℝ := nonItmLambda δ sStar
  have hlam : 0 < lam := Real.rpow_pos_of_pos hsStar _
  rw [nonItmMissingInitialCondition_apply]
  congr 1
  calc lam⁻¹ * (lam ^ δ) ^ 2
    _ = lam ^ (-1 : ℝ) * (lam ^ δ) ^ (2 : ℝ) := by
          rw [Real.rpow_neg_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    _ = lam ^ (-1 : ℝ) * lam ^ (δ * 2) := by
          rw [← Real.rpow_mul hlam.le]
    _ = lam ^ (2 * δ - 1) := by
          rw [← Real.rpow_add hlam]
          ring_nf

/-- Semi-infinite Non-ITM BVP-to-IVP reduction (Equations (6)–(8) and line 170): for `1 ≤ P < 2`,
if `f*` solves the auxiliary unit extended Blasius IVP (`IsExtendedBlasiusIVP P 1 f*`) with
asymptotic slope `f*'(η*) → s* > 0`, then setting `δ = scalingExponent P` and
`λ = nonItmLambda δ s*`:
1. `f = nonItmRecoverFun δ λ f*` solves the extended Blasius BVP (`IsExtendedBlasiusBVP P f`),
2. its missing initial curvature satisfies `f''(0) = nonItmMissingInitialCondition δ λ 1`, and
3. whenever `1 < s*` and `0 < η*_∞`, rescaling expands the boundary:
   `η*_∞ < nonItmRescaledBoundary δ λ η*_∞`. -/
theorem isExtendedBlasiusBVP_nonItmRecoverFun {P sStar ηStarInf : ℝ} {fStar : ℝ → ℝ}
    (hP₁ : 1 ≤ P) (hP₂ : P < 2) (hfStar : IsExtendedBlasiusIVP P 1 fStar)
    (hsStar_tendsto : Filter.Tendsto (derivWithin fStar (Set.Ici 0)) Filter.atTop (nhds sStar))
    (hsStar : 0 < sStar) :
    let δ := scalingExponent P
    let lam := nonItmLambda δ sStar
    let f := nonItmRecoverFun δ lam fStar
    IsExtendedBlasiusBVP P f ∧
      iteratedDerivWithin 2 f (Set.Ici 0) 0 = nonItmMissingInitialCondition δ lam 1 ∧
      (1 < sStar → 0 < ηStarInf → ηStarInf < nonItmRescaledBoundary δ lam ηStarInf) := by
  dsimp only
  set δ : ℝ := scalingExponent P
  set lam : ℝ := nonItmLambda δ sStar
  set f : ℝ → ℝ := nonItmRecoverFun δ lam fStar
  have hP_ne : 1 - 2 * P ≠ 0 := one_sub_two_mul_ne_zero hP₁
  have hδ_neg : δ < 0 := scalingExponent_lt_zero hP₁ hP₂
  have h1subδ_gt : 1 < 1 - δ := one_lt_one_sub_scalingExponent hP₁ hP₂
  have h1subδ_pos : 0 < 1 - δ := by linarith
  have hlam : 0 < lam := nonItmLambda_pos hP₁ hP₂ hsStar
  have hinv_eq : f = extendedScaleFun δ lam⁻¹ fStar :=
    nonItmRecoverFun_eq_extendedScaleFun_inv δ lam fStar
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hinv_eq]
    exact (isExtendedBlasiusODESolution_extendedScaleFun_iff hP_ne (inv_pos.mpr hlam) rfl).mpr
      hfStar.odeSolution
  · rw [hinv_eq]
    exact (isExtendedBlasiusOriginBC_extendedScaleFun_iff δ (inv_pos.mpr hlam)).mpr hfStar.originBC
  · rw [isBlasiusAsymptoticBC_iff]
    have hlamδ : 0 < lam ^ δ := Real.rpow_pos_of_pos hlam δ
    have htend_arg : Filter.Tendsto (fun η : ℝ ↦ lam ^ δ * η) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hlamδ Filter.tendsto_id
    have hcomp := (hsStar_tendsto.comp htend_arg).const_mul (lam⁻¹ * lam ^ δ)
    rw [nonItm_slope_identity h1subδ_pos.ne' hsStar] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with η hη
    dsimp only [f, Function.comp_apply]
    rw [derivWithin_nonItmRecoverFun_Ici (hfStar.odeSolution.contDiffOn.of_le (by norm_num))
      hlam.le hη]
  · dsimp only [f]
    rw [iteratedDerivWithin_nonItmRecoverFun_Ici (hfStar.odeSolution.contDiffOn.of_le (by norm_num))
      hlam.le Set.self_mem_Ici, mul_zero, hfStar.iteratedDerivWithin_two_zero]
    exact nonItm_curv_identity hsStar
  · intro hsStar_gt1 hηStarInf
    have hlam_gt1 : 1 < lam := Real.one_lt_rpow hsStar_gt1 (one_div_pos.mpr h1subδ_pos)
    exact lt_nonItmRescaledBoundary_of_one_lt hδ_neg hlam_gt1 hηStarInf

private theorem iteratedDerivWithin_comp_const_mul_mapsTo {n k : ℕ} (hk : k ≤ n) {c : ℝ}
    {s t : Set ℝ} (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f t) (hmaps : Set.MapsTo (c * ·) s t) {x : ℝ} (hx : x ∈ s) :
    iteratedDerivWithin k (fun y ↦ f (c * y)) s x =
      c ^ k * iteratedDerivWithin k f t (c * x) := by
  induction k generalizing x with
  | zero =>
    simp only [iteratedDerivWithin_zero, pow_zero, one_mul]
  | succ k ih =>
    have hlt : (k : WithTop ℕ∞) < n := by exact_mod_cast (Nat.lt_of_succ_le hk)
    have hdiff_k : DifferentiableOn ℝ (iteratedDerivWithin k f t) t :=
      hf.differentiableOn_iteratedDerivWithin hlt ht
    have hd_f : HasDerivWithinAt (iteratedDerivWithin k f t)
        (derivWithin (iteratedDerivWithin k f t) t (c * x)) t (c * x) :=
      (hdiff_k (c * x) (hmaps hx)).hasDerivWithinAt
    have hd_lin : HasDerivWithinAt (fun y : ℝ ↦ c * y) c s x := by
      simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt
    have hd_comp : HasDerivWithinAt (fun y ↦ c ^ k * iteratedDerivWithin k f t (c * y))
        (c ^ k * (derivWithin (iteratedDerivWithin k f t) t (c * x) * c)) s x :=
      (hd_f.comp x hd_lin hmaps).const_mul (c ^ k)
    have hcongr : Set.EqOn (iteratedDerivWithin k (fun y ↦ f (c * y)) s)
        (fun y ↦ c ^ k * iteratedDerivWithin k f t (c * y)) s :=
      fun y hy ↦ ih (Nat.le_of_succ_le hk) hy
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr hcongr (hcongr hx), hd_comp.derivWithin (hs x hx), pow_succ]
    ring

private theorem iteratedDerivWithin_nonItmRecoverFun_Icc {k : ℕ} {δ lam ηStarInf : ℝ}
    {fStar : ℝ → ℝ} (hf : ContDiffOn ℝ k fStar (Set.Icc 0 ηStarInf))
    (hlam : 0 < lam) (hηStarInf : 0 < ηStarInf) {η : ℝ}
    (hη : η ∈ Set.Icc 0 (nonItmRescaledBoundary δ lam ηStarInf)) :
    iteratedDerivWithin k (nonItmRecoverFun δ lam fStar)
        (Set.Icc 0 (nonItmRescaledBoundary δ lam ηStarInf)) η =
      lam⁻¹ * (lam ^ δ) ^ k * iteratedDerivWithin k fStar (Set.Icc 0 ηStarInf) (lam ^ δ * η) := by
  have hηInf : 0 < nonItmRescaledBoundary δ lam ηStarInf :=
    mul_pos (Real.rpow_pos_of_pos hlam (-δ)) hηStarInf
  have hmaps : Set.MapsTo (lam ^ δ * ·)
      (Set.Icc 0 (nonItmRescaledBoundary δ lam ηStarInf)) (Set.Icc 0 ηStarInf) := by
    intro x hx
    refine ⟨mul_nonneg (Real.rpow_nonneg hlam.le δ) hx.1, ?_⟩
    calc lam ^ δ * x
      _ ≤ lam ^ δ * (lam ^ (-δ) * ηStarInf) :=
            mul_le_mul_of_nonneg_left hx.2 (Real.rpow_nonneg hlam.le δ)
      _ = (lam ^ δ * lam ^ (-δ)) * ηStarInf := by ring
      _ = ηStarInf := by
            rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [nonItmRecoverFun_def, iteratedDerivWithin_const_mul_field,
    iteratedDerivWithin_comp_const_mul_mapsTo le_rfl (uniqueDiffOn_Icc hηInf)
      (uniqueDiffOn_Icc hηStarInf) hf hmaps hη, mul_assoc]

/-- Finite-interval truncated Non-ITM BVP-to-IVP reduction (Equation (7), lines 135–147):
given a truncated auxiliary IVP solution `f*` on `[0, η*_∞]` (`0 < η*_∞`) with `f*(0) = f*'(0) = 0`,
`f*''(0) = 1`, and positive endpoint slope `s* = f*'(η*_∞) > 0`, rescaling via
`λ = nonItmLambda δ s*` produces a solution `f = nonItmRecoverFun δ λ f*` of the truncated
extended Blasius BVP on `[0, nonItmRescaledBoundary δ λ η*_∞]` with missing initial condition
`f''(0) = nonItmMissingInitialCondition δ λ 1`. -/
theorem isTruncatedExtendedBlasiusBVP_nonItmRecoverFun {P ηStarInf : ℝ} {fStar : ℝ → ℝ}
    (hP₁ : 1 ≤ P) (hP₂ : P < 2) (hηStarInf : 0 < ηStarInf)
    (hfStar_c3 : ContDiffOn ℝ 3 fStar (Set.Icc 0 ηStarInf))
    (hfStar_nonneg : (∀ n : ℕ, P - 1 ≠ (n : ℝ)) →
      ∀ η ∈ Set.Icc 0 ηStarInf, 0 ≤ iteratedDerivWithin 2 fStar (Set.Icc 0 ηStarInf) η)
    (hfStar_ode : ∀ η ∈ Set.Icc 0 ηStarInf,
      iteratedDerivWithin 3 fStar (Set.Icc 0 ηStarInf) η *
          (iteratedDerivWithin 2 fStar (Set.Icc 0 ηStarInf) η) ^ (P - 1) +
        (1 / 2 : ℝ) * fStar η * iteratedDerivWithin 2 fStar (Set.Icc 0 ηStarInf) η = 0)
    (hfStar_0 : fStar 0 = 0)
    (hfStar_d1_0 : derivWithin fStar (Set.Icc 0 ηStarInf) 0 = 0)
    (hfStar_d2_0 : iteratedDerivWithin 2 fStar (Set.Icc 0 ηStarInf) 0 = 1)
    (hsStar : 0 < derivWithin fStar (Set.Icc 0 ηStarInf) ηStarInf) :
    let δ := scalingExponent P
    let sStar := derivWithin fStar (Set.Icc 0 ηStarInf) ηStarInf
    let lam := nonItmLambda δ sStar
    let f := nonItmRecoverFun δ lam fStar
    IsTruncatedExtendedBlasiusBVP P (nonItmRescaledBoundary δ lam ηStarInf) f ∧
      iteratedDerivWithin 2 f (Set.Icc 0 (nonItmRescaledBoundary δ lam ηStarInf)) 0 =
        nonItmMissingInitialCondition δ lam 1 := by
  dsimp only
  set δ : ℝ := scalingExponent P
  set sStar : ℝ := derivWithin fStar (Set.Icc 0 ηStarInf) ηStarInf
  set lam : ℝ := nonItmLambda δ sStar
  set ηInf : ℝ := nonItmRescaledBoundary δ lam ηStarInf
  set f : ℝ → ℝ := nonItmRecoverFun δ lam fStar
  have hP_ne : 1 - 2 * P ≠ 0 := one_sub_two_mul_ne_zero hP₁
  have h1subδ_pos : 0 < 1 - δ := by linarith [one_lt_one_sub_scalingExponent hP₁ hP₂]
  have hlam : 0 < lam := nonItmLambda_pos hP₁ hP₂ hsStar
  have hηInf : 0 < ηInf := mul_pos (Real.rpow_pos_of_pos hlam (-δ)) hηStarInf
  have hmaps : Set.MapsTo (lam ^ δ * ·) (Set.Icc 0 ηInf) (Set.Icc 0 ηStarInf) := by
    intro η hη
    refine ⟨mul_nonneg (Real.rpow_nonneg hlam.le δ) hη.1, ?_⟩
    calc lam ^ δ * η
      _ ≤ lam ^ δ * (lam ^ (-δ) * ηStarInf) :=
            mul_le_mul_of_nonneg_left hη.2 (Real.rpow_nonneg hlam.le δ)
      _ = (lam ^ δ * lam ^ (-δ)) * ηStarInf := by ring
      _ = ηStarInf := by
            rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, one_mul]
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 ηInf := ⟨le_rfl, hηInf.le⟩
  have hηInf_mem : ηInf ∈ Set.Icc 0 ηInf := ⟨hηInf.le, le_rfl⟩
  have hexp_ode : (1 - 3 * δ) + (1 - 2 * δ) * (P - 1) = 2 - 2 * δ :=
    (scalingExponent_algebraic_iff hP_ne).mpr rfl
  refine ⟨⟨hηInf, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hcomp : ContDiffOn ℝ 3 (fun η ↦ fStar (lam ^ δ * η)) (Set.Icc 0 ηInf) :=
      hfStar_c3.comp (contDiff_const.mul contDiff_id).contDiffOn hmaps
    have hsmul := hcomp.const_smul lam⁻¹
    simpa only [f, nonItmRecoverFun_def, smul_eq_mul] using hsmul
  · intro hnotnat η hη
    dsimp only [f]
    rw [iteratedDerivWithin_nonItmRecoverFun_Icc (hfStar_c3.of_le (by norm_num))
      hlam hηStarInf hη]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hlam.le) (sq_nonneg _))
      (hfStar_nonneg hnotnat _ (hmaps hη))
  · intro η hη
    have hpow_d2 : lam⁻¹ * (lam ^ δ) ^ 2 = lam ^ (2 * δ - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
      congr 1; push_cast; ring
    have hpow_d3 : lam⁻¹ * (lam ^ δ) ^ 3 = lam ^ (3 * δ - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
      congr 1; push_cast; ring
    have hpos_d2 : 0 < lam ^ (2 * δ - 1) := Real.rpow_pos_of_pos hlam (2 * δ - 1)
    have hlead : lam ^ (3 * δ - 1) * (lam ^ (2 * δ - 1)) ^ (P - 1) = lam ^ (2 * δ - 2) := by
      rw [← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]; congr 1; linarith
    have hquad : lam⁻¹ * lam ^ (2 * δ - 1) = lam ^ (2 * δ - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hlam]; congr 1; ring
    dsimp only [f]
    rw [iteratedDerivWithin_nonItmRecoverFun_Icc hfStar_c3 hlam hηStarInf hη,
      iteratedDerivWithin_nonItmRecoverFun_Icc (hfStar_c3.of_le (by norm_num))
        hlam hηStarInf hη,
      nonItmRecoverFun_apply, hpow_d3, hpow_d2, pos_mul_rpow hpos_d2]
    have hode := hfStar_ode (lam ^ δ * η) (hmaps hη)
    linear_combination
      (iteratedDerivWithin 3 fStar (Set.Icc 0 ηStarInf) (lam ^ δ * η) *
        (iteratedDerivWithin 2 fStar (Set.Icc 0 ηStarInf) (lam ^ δ * η)) ^ (P - 1)) * hlead +
      ((1 / 2 : ℝ) * fStar (lam ^ δ * η) *
        iteratedDerivWithin 2 fStar (Set.Icc 0 ηStarInf) (lam ^ δ * η)) * hquad +
      lam ^ (2 * δ - 2) * hode
  · dsimp only [f]
    rw [nonItmRecoverFun_apply, mul_zero, hfStar_0, mul_zero]
  · dsimp only [f]
    rw [← iteratedDerivWithin_one,
      iteratedDerivWithin_nonItmRecoverFun_Icc (hfStar_c3.of_le (by norm_num))
        hlam hηStarInf h0_mem,
      pow_one, mul_zero, iteratedDerivWithin_one, hfStar_d1_0, mul_zero]
  · have harg_end : lam ^ δ * ηInf = ηStarInf := by
      dsimp only [ηInf]
      rw [nonItmRescaledBoundary_apply, ← mul_assoc, ← Real.rpow_add hlam, add_neg_cancel,
        Real.rpow_zero, one_mul]
    dsimp only [f]
    rw [← iteratedDerivWithin_one,
      iteratedDerivWithin_nonItmRecoverFun_Icc (hfStar_c3.of_le (by norm_num))
        hlam hηStarInf hηInf_mem,
      pow_one, iteratedDerivWithin_one, harg_end]
    exact nonItm_slope_identity h1subδ_pos.ne' hsStar
  · dsimp only [f]
    rw [iteratedDerivWithin_nonItmRecoverFun_Icc (hfStar_c3.of_le (by norm_num))
      hlam hηStarInf h0_mem, mul_zero, hfStar_d2_0]
    exact nonItm_curv_identity hsStar

/-- Specialization of `isExtendedBlasiusBVP_nonItmRecoverFun` at `P = 1` on the genuine unit
Blasius IVP solution `u` (`exists_isBlasiusIVP_one`), establishing joint satisfiability on a
non-degenerate classical Blasius solution. -/
theorem nonItmRecoverFun_one_recovers_blasiusBVP :
    ∃ u : ℝ → ℝ, ∃ sStar : ℝ,
      IsBlasiusIVP 1 u ∧
        0 < sStar ∧
        Filter.Tendsto (derivWithin u (Set.Ici 0)) Filter.atTop (nhds sStar) ∧
        IsBlasiusBVP
          (nonItmRecoverFun (scalingExponent 1)
            (nonItmLambda (scalingExponent 1) sStar) u) ∧
        iteratedDerivWithin 2
          (nonItmRecoverFun (scalingExponent 1)
            (nonItmLambda (scalingExponent 1) sStar) u) (Set.Ici 0) 0 =
          nonItmMissingInitialCondition (scalingExponent 1)
            (nonItmLambda (scalingExponent 1) sStar) 1 := by
  obtain ⟨u, hu⟩ := exists_isBlasiusIVP_one
  obtain ⟨sStar, hsStar, hsStar_tendsto⟩ := hu.exists_tendsto_derivWithin zero_lt_one
  have hu_ext : IsExtendedBlasiusIVP 1 1 u := isExtendedBlasiusIVP_one_iff.mpr hu
  have hrec := isExtendedBlasiusBVP_nonItmRecoverFun (ηStarInf := 1)
    le_rfl (by norm_num : (1 : ℝ) < 2) hu_ext hsStar_tendsto hsStar
  dsimp only at hrec
  exact ⟨u, sStar, hu, hsStar, hsStar_tendsto,
    isExtendedBlasiusBVP_one_iff.mp hrec.1, hrec.2.1⟩

end Papers.arxiv_2003_06264
