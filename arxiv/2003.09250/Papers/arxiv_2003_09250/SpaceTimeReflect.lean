/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Non-uniqueness for the ab
   family of equations in periodic case", arXiv:2003.09250v1, https://arxiv.org/abs/2003.09250v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_09250.Defs
public import Papers.arxiv_2003_09250.PeakonSystem
public import Papers.arxiv_2003_09250.SobolevLimit

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Space-Time Reflection Invariance Across `(T, q*)` for the Periodic `ab`-Family

Establishes invariance under space-time reflection `(t, x) ↦ (2 * T - t, 2 * q* - x)` for
non-colliding periodic two-peakon ODE solutions (`isTwoPeakonODESol_reflect`), the continuous
linear spatial reflection operator `circleReflectAt s c₀` on `TauCeti.CircleSobolev s ℂ`
with its action on `circlePeakonSobolev`, and space-time reflection invariance of distributional
weak solutions `IsABWeakSolution` (`isABWeakSolution_reflect`) for Rajan Puri,
*Non-uniqueness for the ab-family of equations in Periodic case* (`arXiv:2003.09250v1`).

## Main declarations

* `Papers.arxiv_2003_09250.isTwoPeakonODESol_reflect`: space-time reflection invariance of the
  `4 × 4` two-peakon ODE system on `(0, T)` into `(T, 2 * T)`.
* `Papers.arxiv_2003_09250.circleReflectAt`,
  `Papers.arxiv_2003_09250.coeff_circleReflectAt`,
  `Papers.arxiv_2003_09250.circleReflectAt_circlePeakonSobolev`: spatial reflection across `c₀`
  on `TauCeti.CircleSobolev s ℂ` and its evaluation on periodic single-peakon profiles.
* `Papers.arxiv_2003_09250.memLp_comp_sub_left`,
  `Papers.arxiv_2003_09250.fourierCoeff_comp_sub_left`,
  `Papers.arxiv_2003_09250.hasPeriodicWeakDeriv_reflect`,
  `Papers.arxiv_2003_09250.isABWeakSolution_reflect`: spatial reflection of `MemLp`, Fourier
  coefficients, periodic weak derivatives, and `IsABWeakSolution` from `(0, T)` to `(T, 2 * T)`.

## Source correspondence

* `periodic_case.tex` (`arXiv:2003.09250v1`):
  * Theorem 1.1 (lines 139–144) and Section 2.1 (lines 427–453):
    time-reversed reflection of the colliding periodic two-peakon solution beyond the collision
    time `T`.

## Formalization notes

None in this module; see `## Formalization Notes` in `README.md`.
-/

public noncomputable section

namespace Papers.arxiv_2003_09250

open Filter MeasureTheory Set
open scoped ENNReal Real

local instance instFactTwoPiPosReflect : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩

/-- Space-time reflection `(t, x) ↦ (2 * T - t, 2 * q_star - x)` maps any non-colliding solution of
`IsTwoPeakonODESol` on `(0, T)` to a solution of `IsTwoPeakonODESol` on `(T, 2 * T)`. -/
theorem isTwoPeakonODESol_reflect {a b T q_star : ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (hode : IsTwoPeakonODESol a b (Set.Ioo 0 T) q₁ q₂ p₁ p₂)
    (hne : ∀ t ∈ Set.Ioo 0 T, ∀ k : ℤ, q₂ t - q₁ t ≠ 2 * Real.pi * k) :
    IsTwoPeakonODESol a b (Set.Ioo T (2 * T))
      (fun t ↦ 2 * q_star - q₁ (2 * T - t)) (fun t ↦ 2 * q_star - q₂ (2 * T - t))
      (fun t ↦ p₁ (2 * T - t)) (fun t ↦ p₂ (2 * T - t)) := by
  rw [isTwoPeakonODESol_iff] at hode ⊢; intro t ht; set s := 2 * T - t
  have hs : s ∈ Set.Ioo 0 T := ⟨by dsimp [s]; linarith [ht.2], by dsimp [s]; linarith [ht.1]⟩
  obtain ⟨hdq₁, hdq₂, hdp₁, hdp₂⟩ := hode s hs; have hds := (hasDerivAt_id' t).const_sub (2 * T)
  have hne12 : ∀ k : ℤ, q₁ s - q₂ s ≠ 2 * Real.pi * k := fun k hk ↦
    hne s hs (-k) (by push_cast; linarith)
  refine ⟨((hdq₁.comp t hds).const_sub (2 * q_star)).congr_deriv ?_,
    ((hdq₂.comp t hds).const_sub (2 * q_star)).congr_deriv ?_,
    (hdp₁.comp t hds).congr_deriv ?_, (hdp₂.comp t hds).congr_deriv ?_⟩
  · rw [twoPeakonQ1RHS_def, twoPeakonQ1RHS_def, show 2 * q_star - q₁ s - (2 * q_star - q₂ s) =
      -(q₁ s - q₂ s) by ring, peakonKernel_neg, peakonDerivKernel_neg hne12, neg_sq]; ring
  · rw [twoPeakonQ2RHS_def, twoPeakonQ2RHS_def, show 2 * q_star - q₂ s - (2 * q_star - q₁ s) =
      -(q₂ s - q₁ s) by ring, peakonKernel_neg, peakonDerivKernel_neg (hne s hs), neg_sq]; ring
  · rw [twoPeakonP1RHS_def, twoPeakonP1RHS_def, show 2 * q_star - q₁ s - (2 * q_star - q₂ s) =
      -(q₁ s - q₂ s) by ring, peakonKernel_neg, peakonDerivKernel_neg hne12]; ring
  · rw [twoPeakonP2RHS_def, twoPeakonP2RHS_def, show 2 * q_star - q₂ s - (2 * q_star - q₁ s) =
      -(q₂ s - q₁ s) by ring, peakonKernel_neg, peakonDerivKernel_neg (hne s hs)]; ring

private lemma circleReflectAt_weight_bound (s : ℝ) (c₀ : AddCircle (2 * Real.pi))
    (a : TauCeti.CircleSobolev s ℂ) (n : ℤ) :
    TauCeti.CircleSobolev.weight s n *
        ‖(fourier (-n) c₀ : ℂ) * (TauCeti.CircleSobolev.reflect a).coeff n‖ ≤
      1 * (TauCeti.CircleSobolev.weight s n * ‖(TauCeti.CircleSobolev.reflect a).coeff n‖) := by
  rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, one_mul]

/-- Spatial reflection `x ↦ c₀ - x` on `TauCeti.CircleSobolev s ℂ`, acting on the `n`-th Fourier
coefficient as `a.coeff (-n)` multiplied by `fourier (-n) c₀`. -/
def circleReflectAt (s : ℝ) (c₀ : AddCircle (2 * Real.pi)) :
    TauCeti.CircleSobolev s ℂ →L[ℂ] TauCeti.CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun a := ⟨fun n ↦ (fourier (-n) c₀ : ℂ) * a.coeff (-n), by
        simpa only [TauCeti.CircleSobolev.coeff_reflect] using
          TauCeti.CircleSobolev.memℓp_of_forall_le (circleReflectAt_weight_bound s c₀ a)⟩
      map_add' _ _ := TauCeti.CircleSobolev.ext (funext fun _ ↦ by simp [mul_add])
      map_smul' _ _ := TauCeti.CircleSobolev.ext (funext fun _ ↦ by simp [mul_left_comm]) }
    1 fun a ↦ (TauCeti.CircleSobolev.norm_le_of_forall_le (a := TauCeti.CircleSobolev.reflect a)
        (C := 1) fun n ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [TauCeti.CircleSobolev.coeff_reflect] using
        circleReflectAt_weight_bound s c₀ a n).trans_eq
      (congrArg (1 * ·) (TauCeti.CircleSobolev.reflect.norm_map a))

@[simp]
theorem coeff_circleReflectAt (s : ℝ) (c₀ : AddCircle (2 * Real.pi))
    (a : TauCeti.CircleSobolev s ℂ) (n : ℤ) :
    (circleReflectAt s c₀ a).coeff n = (fourier (-n) c₀ : ℂ) * a.coeff (-n) :=
  (rfl)

/-- Action of `circleReflectAt` on `circlePeakonSobolev`: reflecting across `r₀` maps a periodic
peakon at `q` to the periodic peakon at `r₀ - q` with the same amplitude `c`. -/
@[simp]
theorem circleReflectAt_circlePeakonSobolev (s : ℝ) (hs : s < 3 / 2) (r₀ c q : ℝ) :
    circleReflectAt s (r₀ : AddCircle (2 * Real.pi)) (circlePeakonSobolev s hs c q) =
      circlePeakonSobolev s hs c (r₀ - q) := by
  ext n; rw [coeff_circleReflectAt, coeff_circlePeakonSobolev, coeff_circlePeakonSobolev,
    peakonFourierCoeff_def, peakonFourierCoeff_def, fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (-n : ℤ) * (r₀ : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
      -Complex.I * (n : ℂ) * (r₀ : ℂ) by push_cast; field_simp [hpi],
    show ((-n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 by push_cast; ring]
  push_cast
  rw [show Complex.exp (-Complex.I * (n : ℂ) * (r₀ : ℂ)) *
        ((c : ℂ) * Complex.sinh Real.pi / Real.pi * (1 + (n : ℂ) ^ 2)⁻¹ *
          Complex.exp (-Complex.I * -(n : ℂ) * (q : ℂ))) =
      (c : ℂ) * Complex.sinh Real.pi / Real.pi * (1 + (n : ℂ) ^ 2)⁻¹ *
        (Complex.exp (-Complex.I * (n : ℂ) * (r₀ : ℂ)) *
          Complex.exp (-Complex.I * -(n : ℂ) * (q : ℂ))) by ring, ← Complex.exp_add]
  congr 3; ring

private lemma reflectCircleEquiv (c₀ : AddCircle (2 * Real.pi)) :
    ∃ ρ : AddCircle (2 * Real.pi) ≃ᵐ AddCircle (2 * Real.pi), (∀ x, ρ x = c₀ - x) ∧
        MeasurePreserving ρ AddCircle.haarAddCircle AddCircle.haarAddCircle :=
  ⟨((Homeomorph.neg (AddCircle (2 * Real.pi))).trans (Homeomorph.addLeft c₀)).toMeasurableEquiv,
    fun x ↦ (sub_eq_add_neg c₀ x).symm,
    (measurePreserving_add_left AddCircle.haarAddCircle c₀).comp
      (Measure.measurePreserving_neg AddCircle.haarAddCircle)⟩

/-- Spatial reflection `x ↦ c₀ - x` preserves `L^p(AddCircle (2 * π))` regularity (`MemLp`). -/
theorem memLp_comp_sub_left {p : ℝ≥0∞} (c₀ : AddCircle (2 * Real.pi))
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : MemLp f p AddCircle.haarAddCircle) :
    MemLp (fun x ↦ f (c₀ - x)) p AddCircle.haarAddCircle := by
  obtain ⟨ρ, hρ_apply, hmp⟩ := reflectCircleEquiv c₀
  exact (show (fun x ↦ f (c₀ - x)) = f ∘ ρ from
    funext fun x ↦ congrArg f (hρ_apply x).symm) ▸ hf.comp_measurePreserving hmp

/-- Action of spatial reflection `x ↦ c₀ - x` on Haar Fourier coefficients on
`AddCircle (2 * π)`. -/
theorem fourierCoeff_comp_sub_left (c₀ : AddCircle (2 * Real.pi))
    (f : AddCircle (2 * Real.pi) → ℝ) (n : ℤ) :
    fourierCoeff (fun x ↦ (f (c₀ - x) : ℂ)) n =
      (fourier (-n) c₀ : ℂ) * fourierCoeff (fun y ↦ (f y : ℂ)) (-n) := by
  obtain ⟨ρ, hρ_apply, hmp⟩ := reflectCircleEquiv c₀
  have hf_neg : ∀ y : AddCircle (2 * Real.pi),
      (fourier (-n) (c₀ - y) : ℂ) = (fourier (-n) c₀ : ℂ) * (fourier n y : ℂ) := fun y ↦ by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective c₀
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [← QuotientAddGroup.mk_sub, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
      ← Complex.exp_add]
    congr 1; have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]; ring
  rw [fourierCoeff, fourierCoeff, ← MeasureTheory.integral_const_mul,
    show (fun x : AddCircle (2 * Real.pi) ↦ fourier (-n) x • (f (c₀ - x) : ℂ)) =
        fun x ↦ (fun y ↦ fourier (-n) (c₀ - y) • (f y : ℂ)) (ρ x) from
      funext fun x ↦ by dsimp only; rw [hρ_apply, sub_sub_cancel]]
  exact (hmp.integral_comp ρ.measurableEmbedding
    (fun y ↦ fourier (-n) (c₀ - y) • (f y : ℂ))).trans (integral_congr_ae (.of_forall fun y ↦ by
      simp only [smul_eq_mul, neg_neg, hf_neg]; ring))

/-- Spatial reflection `x ↦ c₀ - x` preserves `HasPeriodicWeakDeriv` with negated derivative. -/
theorem hasPeriodicWeakDeriv_reflect (c₀ : AddCircle (2 * Real.pi))
    {v vx : AddCircle (2 * Real.pi) → ℝ} (h : HasPeriodicWeakDeriv v vx) :
    HasPeriodicWeakDeriv (fun x ↦ v (c₀ - x)) (fun x ↦ -vx (c₀ - x)) := by
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective c₀
  set c := (r₀ : AddCircle (2 * Real.pi)); obtain ⟨ρ, hρ_apply, hmp⟩ := reflectCircleEquiv c
  rw [hasPeriodicWeakDeriv_def] at h ⊢
  refine ⟨((hmp.integrable_comp_emb ρ.measurableEmbedding).mpr h.1).congr (.of_forall fun x ↦ by
      change v (ρ x) = v (c - x); rw [hρ_apply]),
    ((hmp.integrable_comp_emb ρ.measurableEmbedding).mpr h.2.1.neg).congr
      (.of_forall fun x ↦ by change -vx (ρ x) = -vx (c - x); rw [hρ_apply]),
    fun ψ hper hψ ↦ ?_⟩
  let ψr : ℝ → ℝ := fun y ↦ ψ (r₀ - y)
  have hper_r : Function.Periodic ψr (2 * Real.pi) := fun y ↦ by
    dsimp [ψr]; rw [show r₀ - (y + 2 * Real.pi) = (r₀ - y - 2 * Real.pi) by ring,
      ← hper (r₀ - y - 2 * Real.pi)]; congr 1; ring
  have hdψr : ∀ y : ℝ, deriv ψr y = -deriv ψ (r₀ - y) := fun y ↦
    (((hψ.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp y
      ((hasDerivAt_id' y).const_sub r₀)).deriv.trans (by ring)
  rw [show (fun x : AddCircle (2 * Real.pi) ↦
        hper.deriv.lift x * v (c - x) + hper.lift x * -vx (c - x)) =
      fun x ↦ (fun y ↦ -(hper_r.deriv.lift y * v y + hper_r.lift y * vx y)) (ρ x) from
      funext fun x ↦ by
        obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (ρ x)
        have hl1 : hper_r.lift (ρ x) = hper.lift (c - ρ x) := by
          rw [← hs]; dsimp only [c]; rw [← QuotientAddGroup.mk_sub, hper_r.lift_coe, hper.lift_coe]
        have hl2 : hper_r.deriv.lift (ρ x) = -hper.deriv.lift (c - ρ x) := by
          rw [← hs]; dsimp only [c]
          rw [← QuotientAddGroup.mk_sub, hper_r.deriv.lift_coe, hper.deriv.lift_coe, hdψr]
        dsimp only; rw [hl1, hl2, hρ_apply, sub_sub_cancel]; ring,
    hmp.integral_comp ρ.measurableEmbedding
      (fun y ↦ -(hper_r.deriv.lift y * v y + hper_r.lift y * vx y)),
    MeasureTheory.integral_neg, h.2.2 ψr hper_r (hψ.comp (contDiff_const.sub contDiff_id)),
    neg_zero]

private lemma circlePairing_circleReflectAt (c₀ : AddCircle (2 * Real.pi))
    (w : TauCeti.CircleSobolev (-1) ℂ) (φ : TauCeti.CircleSobolev 1 ℂ) :
    circlePairing (circleReflectAt (-1) c₀ w) φ = circlePairing w (circleReflectAt 1 c₀ φ) := by
  rw [circlePairing_apply, circlePairing_apply, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun n ↦ by simp only [Equiv.neg_apply, coeff_circleReflectAt, neg_neg]; ring

private lemma abSpatialOp_reflect (a b : ℝ) (c₀ : AddCircle (2 * Real.pi))
    {v vx : AddCircle (2 * Real.pi) → ℝ}
    (hv : MemLp v 3 AddCircle.haarAddCircle) (hvx : MemLp vx 3 AddCircle.haarAddCircle)
    (hvr : MemLp (fun x ↦ v (c₀ - x)) 3 AddCircle.haarAddCircle)
    (hvxr : MemLp (fun x ↦ -vx (c₀ - x)) 3 AddCircle.haarAddCircle) :
    abSpatialOp a b hvr hvxr = -circleReflectAt (-1) c₀ (abSpatialOp a b hv hvx) := by
  ext n
  have hfn : ∀ (g : AddCircle (2 * Real.pi) → ℝ) (k : ℂ),
      fourierCoeff (fun x ↦ k * (g (c₀ - x) : ℂ)) n =
        k * (fourier (-n) c₀ : ℂ) * fourierCoeff (fun y ↦ (g y : ℂ)) (-n) := fun g k ↦ by
    rw [fourierCoeff.const_mul, fourierCoeff_comp_sub_left]; ring
  rw [abSpatialOp_def, abSpatialOp_def]
  simp only [TauCeti.CircleSobolev.coeff_neg, coeff_circleReflectAt,
    TauCeti.CircleSobolev.coeff_add, TauCeti.CircleSobolev.coeff_sub,
    TauCeti.CircleSobolev.coeff_smul, TauCeti.CircleSobolev.coeff_inclusion,
    coeff_circleHelmholtzInv, TauCeti.CircleSobolev.coeff_derivative, coeff_circleL1ToSobolev,
    Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [(congrArg (fun f ↦ fourierCoeff f n) (funext fun _ ↦ by push_cast; ring :
      (fun x ↦ ((v (c₀ - x) ^ 2 * -vx (c₀ - x) : ℝ) : ℂ)) = _)).trans
      (hfn (fun y ↦ v y ^ 2 * vx y) (-1)),
    (congrArg (fun f ↦ fourierCoeff f n) (funext fun _ ↦ by push_cast; ring :
      (fun x ↦ (((-vx (c₀ - x)) ^ 3 : ℝ) : ℂ)) = _)).trans (hfn (fun y ↦ vx y ^ 3) (-1)),
    fourierCoeff_comp_sub_left c₀ (fun y ↦ v y ^ 3) n,
    (congrArg (fun f ↦ fourierCoeff f n) (funext fun _ ↦ by rw [neg_sq] :
      (fun x ↦ ((v (c₀ - x) * (-vx (c₀ - x)) ^ 2 : ℝ) : ℂ)) = _)).trans
      (fourierCoeff_comp_sub_left c₀ (fun y ↦ v y * vx y ^ 2) n),
    show ((-n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 by push_cast; ring]
  push_cast; ring

/-- Space-time reflection invariance of `IsABWeakSolution`: if `u` is a weak solution on `(0, T)`,
then `(t, x) ↦ u (2 * T - t) ((2 * q_star : ℝ) - x)` is a weak solution on `(T, 2 * T)`. -/
theorem isABWeakSolution_reflect {a b T q_star : ℝ}
    {u : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hu : IsABWeakSolution a b (Set.Ioo 0 T) u) :
    IsABWeakSolution a b (Set.Ioo T (2 * T))
      (fun t x ↦ u (2 * T - t) ((2 * q_star : ℝ) - x)) := by
  classical
  rw [isABWeakSolution_iff] at hu ⊢; obtain ⟨ux, hw, hum, huxm, hpair⟩ := hu
  set c₀ : AddCircle (2 * Real.pi) := ((2 * q_star : ℝ) : AddCircle (2 * Real.pi))
  obtain ⟨ρ, hρ_apply, hmp_x⟩ := reflectCircleEquiv c₀
  have hs_mem : ∀ t ∈ Set.Ioo T (2 * T), 2 * T - t ∈ Set.Ioo 0 T :=
    fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcomp_m : ∀ {f : ℝ → AddCircle (2 * Real.pi) → ℝ} {t},
      MemLp (f (2 * T - t)) 3 AddCircle.haarAddCircle →
      MemLp (fun x ↦ f (2 * T - t) (c₀ - x)) 3 AddCircle.haarAddCircle := fun {f t} hf ↦
    (show (fun x ↦ f (2 * T - t) (c₀ - x)) = f (2 * T - t) ∘ ρ from
      funext fun x ↦ congrArg (f (2 * T - t)) (hρ_apply x).symm) ▸ hf.comp_measurePreserving hmp_x
  let hu_r := fun t ht ↦ hcomp_m (hum (2 * T - t) (hs_mem t ht))
  let hux_r := fun t ht ↦ (hcomp_m (huxm (2 * T - t) (hs_mem t ht))).neg
  refine ⟨fun t x ↦ -ux (2 * T - t) (c₀ - x),
    fun t ht ↦ hasPeriodicWeakDeriv_reflect c₀ (hw (2 * T - t) (hs_mem t ht)),
    hu_r, hux_r, fun φ η hηs hηc hηI ↦ ?_⟩
  let φr := circleReflectAt 1 c₀ φ; let ηr : ℝ → ℝ := fun s ↦ η (2 * T - s)
  obtain ⟨hi1, hi2, hint⟩ := hpair φr ηr (hηs.comp (contDiff_const.sub contDiff_id))
    (hηc.comp_homeomorph ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft (2 * T)))) fun s hs ↦ by
      have hm := hηI (tsupport_comp_subset_preimage η (continuous_const.sub continuous_id) hs)
      rw [Set.mem_Ioo] at hm; change T < 2 * T - s ∧ 2 * T - s < 2 * T at hm
      exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hdηr : ∀ t : ℝ, deriv η t = -deriv ηr (2 * T - t) := fun t ↦ by
    have hd1 : HasDerivAt η (deriv η t) (2 * T - (2 * T - t)) := by
      rw [sub_sub_cancel]; exact (hηs.differentiable (by simp)).differentiableAt.hasDerivAt
    have hc := (hd1.comp (2 * T - t) ((hasDerivAt_id' (2 * T - t)).const_sub (2 * T))).deriv
    change deriv ηr (2 * T - t) = deriv η t * (-1) at hc; linarith
  let τ : ℝ ≃ᵐ ℝ := ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft (2 * T))).toMeasurableEquiv
  have hmp_t : MeasurePreserving τ volume volume :=
    (measurePreserving_add_left volume (2 * T)).comp (Measure.measurePreserving_neg volume)
  let f₁ : ℝ → ℂ := fun s ↦ -(@dite ℂ (s ∈ Set.Ioo 0 T) (Classical.propDecidable _)
    (fun hs ↦ circlePairing (circleL1ToSobolev ((hum s hs).integrable (by norm_num))) φr)
    (fun _ ↦ 0)) * ((deriv ηr s : ℝ) : ℂ)
  let f₂ : ℝ → ℂ := fun s ↦ (@dite ℂ (s ∈ Set.Ioo 0 T) (Classical.propDecidable _)
    (fun hs ↦ circlePairing (abSpatialOp a b (hum s hs) (huxm s hs)) φr) (fun _ ↦ 0)) * (ηr s : ℂ)
  have hf1_eq : ∀ t : ℝ, -(@dite ℂ (t ∈ Set.Ioo T (2 * T)) (Classical.propDecidable _)
      (fun ht ↦ circlePairing (circleL1ToSobolev ((hu_r t ht).integrable (by norm_num))) φ)
      (fun _ ↦ 0)) * ((deriv η t : ℝ) : ℂ) = -(f₁ (τ t)) := fun t ↦ by
    dsimp only [f₁]; rw [show τ t = 2 * T - t from (sub_eq_add_neg _ _).symm, hdηr t]
    by_cases ht : t ∈ Set.Ioo T (2 * T)
    · have hs := hs_mem t ht
      have hL1 : circleL1ToSobolev ((hu_r t ht).integrable (by norm_num)) = circleReflectAt (-1) c₀
          (circleL1ToSobolev ((hum (2 * T - t) hs).integrable (by norm_num))) := by
        ext n; rw [coeff_circleL1ToSobolev, coeff_circleReflectAt, coeff_circleL1ToSobolev,
          fourierCoeff_comp_sub_left]
      rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true hs),
        hL1, circlePairing_circleReflectAt]; push_cast; ring
    · have hns : 2 * T - t ∉ Set.Ioo 0 T := fun hs ↦ ht ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [dite_eq_right_of_eq_false (eq_false ht), dite_eq_right_of_eq_false (eq_false hns)]; ring
  have hf2_eq : ∀ t : ℝ, (@dite ℂ (t ∈ Set.Ioo T (2 * T)) (Classical.propDecidable _)
      (fun ht ↦ circlePairing (abSpatialOp a b (hu_r t ht) (hux_r t ht)) φ)
      (fun _ ↦ 0)) * (η t : ℂ) = -(f₂ (τ t)) := fun t ↦ by
    dsimp only [f₂, ηr]; rw [show τ t = 2 * T - t from (sub_eq_add_neg _ _).symm, sub_sub_cancel]
    by_cases ht : t ∈ Set.Ioo T (2 * T)
    · have hs := hs_mem t ht
      rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true hs),
        abSpatialOp_reflect a b c₀ (hum (2 * T - t) hs) (huxm (2 * T - t) hs)
          (hu_r t ht) (hux_r t ht), map_neg, neg_apply, circlePairing_circleReflectAt]; ring
    · have hns : 2 * T - t ∉ Set.Ioo 0 T := fun hs ↦ ht ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [dite_eq_right_of_eq_false (eq_false ht), dite_eq_right_of_eq_false (eq_false hns)]; ring
  refine ⟨(((hmp_t.integrable_comp_emb τ.measurableEmbedding).mpr hi1).neg).congr
      (.of_forall fun t ↦ (hf1_eq t).symm),
    (((hmp_t.integrable_comp_emb τ.measurableEmbedding).mpr hi2).neg).congr
      (.of_forall fun t ↦ (hf2_eq t).symm),
    (MeasureTheory.integral_congr_ae (.of_forall fun t ↦ by rw [hf1_eq t, hf2_eq t, neg_add])).trans
      ((hmp_t.integral_comp τ.measurableEmbedding (fun s ↦ -(f₁ s + f₂ s))).trans
        (by rw [MeasureTheory.integral_neg, hint, neg_zero]))⟩

end Papers.arxiv_2003_09250

end
