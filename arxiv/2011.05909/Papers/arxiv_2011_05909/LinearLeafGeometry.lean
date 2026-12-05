module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, "Directed harmonic currents
   near non-hyperbolic linearized singularities", arXiv:2011.05909v1,
   https://arxiv.org/abs/2011.05909, DOI: https://doi.org/10.1017/etds.2022.46. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05909.FoliationDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Linear Leaf Geometry, Slit Biholomorphisms, and Torus Slices

Leaf parametrizations, universal covering map, monodromy, linear foliated atlas, local leaf bounds,
complementary slit-bidisc biholomorphisms covering `𝔻² \ ({z = 0} ∪ {w = 0})`, Levi-flat norm
identities, and rational-compactness versus irrational-density of leaf slices on `𝕋²_r`,
formalized under standard Lean axioms (`lelong.tex`, Sections 2, 3, 4, and 6).
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2011_05909

/-! ### 1. Leaf Parametrization, Covering Map, and Monodromy -/

/-- Universal leaf parametrization `ψ_α(ζ) = (e^{i ζ}, α e^{i λ ζ})` of the linear foliation. -/
@[expose] noncomputable def leafParam (lam α ζ : ℂ) : AmbientSpace :=
  mkVec2 (Complex.exp (Complex.I * ζ)) (α * Complex.exp (Complex.I * lam * ζ))
lemma leafParam_def (lam α : ℂ) : leafParam lam α = fun ζ ↦
    mkVec2 (Complex.exp (Complex.I * ζ)) (α * Complex.exp (Complex.I * lam * ζ)) := by rfl
lemma leafParam_apply (lam α ζ : ℂ) : leafParam lam α ζ =
    mkVec2 (Complex.exp (Complex.I * ζ)) (α * Complex.exp (Complex.I * lam * ζ)) := by rfl
@[simp, grind =] lemma zCoord_leafParam (lam α ζ : ℂ) :
    zCoord (leafParam lam α ζ) = Complex.exp (Complex.I * ζ) := by rfl
@[simp, grind =] lemma wCoord_leafParam (lam α ζ : ℂ) :
    wCoord (leafParam lam α ζ) = α * Complex.exp (Complex.I * lam * ζ) := by rfl

/-- Joint covering map `Ψ(ζ, α) = (e^{i ζ}, α e^{i λ ζ})` from `ℂ × ℂ` to `ℂ²`. -/
@[expose] noncomputable def coveringMap (lam : ℂ) (p : ℂ × ℂ) : AmbientSpace :=
  leafParam lam p.2 p.1
lemma coveringMap_def (lam : ℂ) : coveringMap lam = fun p : ℂ × ℂ ↦ leafParam lam p.2 p.1 := by rfl
@[simp, grind =] lemma coveringMap_apply (lam ζ α : ℂ) :
    coveringMap lam (ζ, α) = leafParam lam α ζ := by rfl
@[simp, grind =] lemma zCoord_coveringMap (lam : ℂ) (q : ℂ × ℂ) :
    zCoord (coveringMap lam q) = Complex.exp (Complex.I * q.1) := by rfl
@[simp, grind =] lemma wCoord_coveringMap (lam : ℂ) (q : ℂ × ℂ) :
    wCoord (coveringMap lam q) = q.2 * Complex.exp (Complex.I * lam * q.1) := by rfl

theorem differentiable_leafParam (lam α : ℂ) : Differentiable ℂ (leafParam lam α) :=
  Differentiable.mkVec2 (Complex.differentiable_exp.comp (differentiable_id.const_mul Complex.I))
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul (Complex.I * lam))).const_mul α)
theorem hasDerivAt_leafParam (lam α ζ : ℂ) :
    HasDerivAt (leafParam lam α) (mkVec2 (Complex.I * Complex.exp (Complex.I * ζ))
      (α * (Complex.I * lam) * Complex.exp (Complex.I * lam * ζ))) ζ :=
  HasDerivAt.mkVec2 (by simpa [mul_comm] using ((hasDerivAt_id ζ).const_mul Complex.I).cexp)
    (by simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((((hasDerivAt_id ζ).const_mul (Complex.I * lam)).cexp).const_mul α))
theorem differentiable_coveringMap (lam : ℂ) : Differentiable ℂ (coveringMap lam) :=
  Differentiable.mkVec2 (Complex.differentiable_exp.comp (differentiable_fst.const_mul Complex.I))
    (differentiable_snd.mul (Complex.differentiable_exp.comp
      (differentiable_fst.const_mul (Complex.I * lam))))
theorem hasFDerivAt_coveringMap (lam ζ α : ℂ) :
    HasFDerivAt (coveringMap lam) (prodCLE.toContinuousLinearMap.comp
      (((Complex.I * Complex.exp (Complex.I * ζ)) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        ((α * (Complex.I * lam) * Complex.exp (Complex.I * lam * ζ)) •
            ContinuousLinearMap.fst ℂ ℂ ℂ +
          Complex.exp (Complex.I * lam * ζ) • ContinuousLinearMap.snd ℂ ℂ ℂ))) (ζ, α) := by
  refine HasFDerivAt.mkVec2 (by simpa [smul_smul, mul_comm] using
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := (ζ, α))).const_mul Complex.I).cexp) ?_
  convert ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := (ζ, α))).mul
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := (ζ, α))).const_mul (Complex.I * lam)).cexp
    using 1 <;> [rfl; (apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp; ring)]

theorem det_fderiv_coveringMap (lam ζ α : ℂ) :
    LinearMap.det ((fderiv ℂ (coveringMap lam) (ζ, α)).comp
        prodCLE.symm.toContinuousLinearMap).toLinearMap =
      Complex.I * Complex.exp (Complex.I * (1 + lam) * ζ) ∧
    Complex.I * Complex.exp (Complex.I * (1 + lam) * ζ) ≠ 0 := by
  rw [(hasFDerivAt_coveringMap lam ζ α).fderiv, ← HolomorphicVecField2.det_toMatrix2]
  have hm : HolomorphicVecField2.toMatrix2 ((prodCLE.toContinuousLinearMap.comp
      (((Complex.I * Complex.exp (Complex.I * ζ)) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        ((α * (Complex.I * lam) * Complex.exp (Complex.I * lam * ζ)) •
            ContinuousLinearMap.fst ℂ ℂ ℂ +
          Complex.exp (Complex.I * lam * ζ) • ContinuousLinearMap.snd ℂ ℂ ℂ))).comp
      prodCLE.symm.toContinuousLinearMap).toLinearMap =
      Matrix.of ![![Complex.I * Complex.exp (Complex.I * ζ), 0],
        ![α * (Complex.I * lam) * Complex.exp (Complex.I * lam * ζ),
          Complex.exp (Complex.I * lam * ζ)]] := by ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hm, Matrix.det_fin_two]; refine ⟨?_, mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)⟩
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [zero_mul, sub_zero, mul_assoc, ← Complex.exp_add]; congr 2; ring

theorem exists_isBiholomorphicOn_coveringMap_nhds (lam : ℂ) {ζ₀ α₀ : ℂ} (hα₀ : α₀ ≠ 0) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ (ζ₀, α₀) ∈ U ∧
      (∀ q ∈ U, q.2 ≠ 0) ∧ Complex.IsBiholomorphicOn (coveringMap lam) U V := by
  set U := Metric.ball ζ₀ 1 ×ˢ Metric.ball α₀ (‖α₀‖ / 2)
  have hU_ne0 : ∀ q ∈ U, q.2 ≠ 0 := fun q hq h0 ↦ by
    have hlt := mem_ball_iff_norm.mp hq.2; rw [h0, zero_sub, norm_neg] at hlt
    linarith [norm_nonneg α₀]
  set z₀ := Complex.exp (Complex.I * ζ₀); have hz₀ : z₀ ≠ 0 := Complex.exp_ne_zero _
  let g : AmbientSpace → ℂ × ℂ := fun p ↦
    let ζ := ζ₀ - Complex.I * Complex.log (zCoord p * z₀⁻¹)
    (ζ, wCoord p * Complex.exp (-(Complex.I * lam * ζ)))
  set V := {p | zCoord p * z₀⁻¹ ∈ Complex.slitPlane ∧ g p ∈ U}
  have hg_diff : DifferentiableOn ℂ g {p | zCoord p * z₀⁻¹ ∈ Complex.slitPlane} := fun p hp ↦ by
    have hζ : DifferentiableAt ℂ (fun q ↦ ζ₀ - Complex.I * Complex.log (zCoord q * z₀⁻¹)) p :=
      (differentiableAt_const _).sub
        (((differentiable_zCoord.differentiableAt.mul_const z₀⁻¹).clog hp).const_mul Complex.I)
    exact (hζ.prodMk (differentiable_wCoord.differentiableAt.mul
      ((hζ.const_mul (Complex.I * lam)).neg.cexp))).differentiableWithinAt
  have him_lt : ∀ ζ ∈ Metric.ball ζ₀ 1, |(Complex.I * (ζ - ζ₀)).im| < Real.pi := fun ζ hζ ↦
    (Complex.abs_im_le_norm _).trans_lt (lt_trans
      (by simpa [norm_mul] using mem_ball_iff_norm.mp hζ) (by linarith [Real.pi_gt_three]))
  have hr : ∀ ζ : ℂ, Complex.exp (Complex.I * ζ) * z₀⁻¹ = Complex.exp (Complex.I * (ζ - ζ₀)) :=
    fun ζ ↦ by dsimp [z₀]; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have hleft : Set.LeftInvOn g (coveringMap lam) U := fun ⟨ζ, α⟩ ⟨hζ, _⟩ ↦ by
    have him := him_lt ζ hζ; have hlog := Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le
    have hζb : ζ₀ - Complex.I * (Complex.I * (ζ - ζ₀)) = ζ := by
      rw [← mul_assoc, Complex.I_mul_I]; ring
    ext <;> simp [g, coveringMap, hr, hlog, hζb, mul_assoc, ← Complex.exp_add]
  have hmaps_f : Set.MapsTo (coveringMap lam) U V := fun ⟨ζ, α⟩ hq ↦ by
    have him := him_lt ζ hq.1; refine ⟨?_, by rw [hleft hq]; exact hq⟩
    rw [coveringMap_apply, zCoord_leafParam, hr, Complex.mem_slitPlane_iff_arg, ← Complex.log_im,
      Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le]
    exact ⟨(abs_lt.mp him).2.ne, Complex.exp_ne_zero _⟩
  have hright : Set.RightInvOn g (coveringMap lam) V := fun p hp ↦ by
    set ζ := ζ₀ - Complex.I * Complex.log (zCoord p * z₀⁻¹)
    have hIζ : Complex.I * ζ = Complex.I * ζ₀ + Complex.log (zCoord p * z₀⁻¹) := by
      dsimp [ζ]; rw [mul_sub, ← mul_assoc, Complex.I_mul_I]; ring
    ext
    · change Complex.exp (Complex.I * ζ) = zCoord p
      rw [hIζ, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hp.1),
        mul_comm (Complex.exp _), mul_assoc, inv_mul_cancel₀ hz₀, mul_one]
    · change wCoord p * Complex.exp (-(Complex.I * lam * ζ)) *
          Complex.exp (Complex.I * lam * ζ) = wCoord p
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  exact ⟨U, V, isOpen_ball.prod isOpen_ball, hg_diff.continuousOn.isOpen_inter_preimage
    (Complex.isOpen_slitPlane.preimage (continuous_zCoord.mul continuous_const))
    (isOpen_ball.prod isOpen_ball), ⟨mem_ball_self zero_lt_one,
      mem_ball_self (half_pos (norm_pos_iff.mpr hα₀))⟩, hU_ne0,
    Complex.IsBiholomorphicOn.of_inv (differentiable_coveringMap lam).differentiableOn
      (hg_diff.mono fun _ hp ↦ hp.1) hmaps_f (fun _ hp ↦ hp.2) hleft hright⟩

theorem coveringMap_add_two_pi (lam ζ α : ℂ) :
    coveringMap lam (ζ + 2 * Real.pi, α) =
      coveringMap lam (ζ, α * Complex.exp (2 * Real.pi * Complex.I * lam)) := by
  ext <;> [simp only [coveringMap_apply, zCoord_leafParam];
           simp only [coveringMap_apply, wCoord_leafParam]]
  · rw [show Complex.I * (ζ + 2 * (Real.pi : ℂ)) = Complex.I * ζ + 2 * Real.pi * Complex.I
      by ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · rw [show Complex.I * lam * (ζ + 2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I * lam +
      Complex.I * lam * ζ by ring, Complex.exp_add, ← mul_assoc]
theorem leafParam_add_int_mul_two_pi (lam α ζ : ℂ) (k : ℤ) :
    leafParam lam α (ζ + 2 * (k : ℂ) * Real.pi) =
      leafParam lam (α * Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * lam)) ζ := by
  ext <;> [simp only [zCoord_leafParam]; simp only [wCoord_leafParam]]
  · rw [show Complex.I * (ζ + 2 * (k : ℂ) * (Real.pi : ℂ)) = Complex.I * ζ +
      (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [show Complex.I * lam * (ζ + 2 * (k : ℂ) * (Real.pi : ℂ)) = 2 * (k : ℂ) * (Real.pi : ℂ) *
      Complex.I * lam + Complex.I * lam * ζ by ring, Complex.exp_add, ← mul_assoc]
theorem injective_leafParam_of_irrational {lam : ℝ} (hlam : Irrational lam) {α : ℂ}
    (hα : α ≠ 0) : Function.Injective (leafParam lam α) := by
  intro ζ₁ ζ₂ h; obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg zCoord h)
  have hζ_diff : ζ₁ - ζ₂ = (k : ℂ) * (2 * Real.pi) := sub_eq_zero.mp ((mul_eq_zero.mp
    (calc Complex.I * (ζ₁ - ζ₂ - (k : ℂ) * (2 * Real.pi))
        = Complex.I * ζ₁ - (Complex.I * ζ₂ + (k : ℂ) * (2 * Real.pi * Complex.I)) := by ring
      _ = 0 := sub_eq_zero.mpr hk)).resolve_left Complex.I_ne_zero)
  have hw_exp : Complex.exp (Complex.I * (lam : ℂ) * (ζ₁ - ζ₂)) = 1 := by
    rw [mul_sub, Complex.exp_sub]
    exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr (mul_left_cancel₀ hα (congrArg wCoord h))
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hw_exp; rw [hζ_diff] at hm
  by_cases hk0 : k = 0
  · subst hk0; exact sub_eq_zero.mp (by simpa using hζ_diff)
  · exfalso
    have hC : ((k : ℂ) * (lam : ℂ) - (m : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
      linear_combination hm
    have hsum0 : (k : ℝ) * lam - (m : ℝ) = 0 := by
      exact_mod_cast (mul_eq_zero.mp hC).resolve_right (mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    exact hlam ⟨(m : ℚ) / (k : ℚ), by push_cast; field_simp [hkR]; linarith⟩
theorem leafParam_add_two_pi_mul_int (a : ℤ) {b : ℤ} (hb : b ≠ 0) (α ζ : ℂ) :
    leafParam ((a : ℂ) / (b : ℂ)) α (ζ + 2 * Real.pi * (b : ℂ)) =
      leafParam ((a : ℂ) / (b : ℂ)) α ζ := by
  have hbC : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hmul : 2 * (b : ℂ) * Real.pi * Complex.I * ((a : ℂ) / (b : ℂ)) =
      (a : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hbC]
  rw [show ζ + 2 * (Real.pi : ℂ) * (b : ℂ) = ζ + 2 * (b : ℂ) * Real.pi by ring,
    leafParam_add_int_mul_two_pi, hmul, Complex.exp_int_mul_two_pi_mul_I, mul_one]
theorem wCoord_pow_eq_zCoord_pow_on_genericLeaf (a : ℕ) {b : ℕ} (hb : b ≠ 0) (α ζ : ℂ) :
    wCoord (leafParam ((a : ℂ) / (b : ℂ)) α ζ) ^ b =
      α ^ b * zCoord (leafParam ((a : ℂ) / (b : ℂ)) α ζ) ^ a := by
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  simp only [wCoord_leafParam, zCoord_leafParam, mul_pow, ← Complex.exp_nat_mul]
  congr 1; congr 1; field_simp [hbC]

/-- Monodromy equivalence relation `β = e^{2π i k λ} α` on transverse leaf parameters. -/
def LeafEquiv (lam α β : ℂ) : Prop :=
  ∃ k : ℤ, β = Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * lam) * α
lemma leafEquiv_def (lam α β : ℂ) : LeafEquiv lam α β =
    ∃ k : ℤ, β = Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * lam) * α := by rfl
@[simp, grind =] lemma leafEquiv_iff {lam α β : ℂ} : LeafEquiv lam α β ↔
    ∃ k : ℤ, β = Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * lam) * α := Iff.rfl
theorem equivalence_leafEquiv (lam : ℂ) : Equivalence (LeafEquiv lam) where
  refl α := ⟨0, by simp⟩
  symm := by
    rintro α β ⟨k, rfl⟩; refine ⟨-k, ?_⟩
    rw [Int.cast_neg, ← mul_assoc, ← Complex.exp_add, show 2 * -(k : ℂ) * Real.pi * Complex.I *
      lam + 2 * (k : ℂ) * Real.pi * Complex.I * lam = 0 by ring, Complex.exp_zero, one_mul]
  trans := by
    rintro α β γ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩; exact ⟨k₂ + k₁, by
      rw [Int.cast_add, ← mul_assoc, ← Complex.exp_add]; congr 2; ring⟩

/-- Setoid on `ℂ` induced by the monodromy orbit relation `LeafEquiv lam`. -/
noncomputable def leafEquivSetoid (lam : ℂ) : Setoid ℂ := ⟨LeafEquiv lam, equivalence_leafEquiv lam⟩
lemma leafEquivSetoid_def (lam : ℂ) :
    leafEquivSetoid lam = ⟨LeafEquiv lam, equivalence_leafEquiv lam⟩ := by rfl
lemma leafEquivSetoid_r (lam : ℂ) {α β : ℂ} :
    (leafEquivSetoid lam).r α β ↔ LeafEquiv lam α β := Iff.rfl

/-- Global immersed leaf `L_α = ψ_α(ℂ)` in `ℂ²` associated with parameter `α`. -/
noncomputable def genericLeaf (lam α : ℂ) : Set AmbientSpace := Set.range (leafParam lam α)
lemma genericLeaf_def (lam α : ℂ) : genericLeaf lam α = Set.range (leafParam lam α) := by rfl
@[simp, grind =] lemma mem_genericLeaf_iff {lam α : ℂ} {p : AmbientSpace} :
    p ∈ genericLeaf lam α ↔ ∃ ζ : ℂ, leafParam lam α ζ = p := Iff.rfl
theorem leafEquiv_iff_exists_shift {lam α β : ℂ} :
    LeafEquiv lam α β ↔
      ∃ k : ℤ, ∀ ζ : ℂ, leafParam lam α ζ = leafParam lam β (ζ + 2 * (k : ℂ) * Real.pi) := by
  constructor
  · rintro ⟨k, rfl⟩; refine ⟨-k, fun ζ ↦ ?_⟩
    rw [leafParam_add_int_mul_two_pi]; congr 1
    rw [Int.cast_neg, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, show 2 * (k : ℂ) *
      Real.pi * Complex.I * lam + 2 * -(k : ℂ) * Real.pi * Complex.I * lam = 0 by ring,
      Complex.exp_zero, mul_one]
  · rintro ⟨k, hk⟩; have h0 := congrArg wCoord (hk 0)
    simp only [wCoord_leafParam, mul_zero, Complex.exp_zero, mul_one, zero_add] at h0
    exact ⟨-k, by rw [h0, Int.cast_neg, mul_comm β (Complex.exp _), ← mul_assoc, ← Complex.exp_add,
      show 2 * -(k : ℂ) * Real.pi * Complex.I * lam + Complex.I * lam * (2 * (k : ℂ) * Real.pi) = 0
        by ring, Complex.exp_zero, one_mul]⟩
theorem genericLeaf_eq_iff_exists_shift {lam α β : ℂ} :
    genericLeaf lam α = genericLeaf lam β ↔
      ∃ k : ℤ, ∀ ζ : ℂ, leafParam lam α ζ = leafParam lam β (ζ + 2 * (k : ℂ) * Real.pi) := by
  constructor
  · intro heq; obtain ⟨ζ₀, hζ₀⟩ : leafParam lam α 0 ∈ genericLeaf lam β := heq ▸ ⟨0, rfl⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (by simpa using congrArg zCoord hζ₀)
    have hζ₀_eq : ζ₀ = 2 * (k : ℂ) * Real.pi := sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination hk : Complex.I * (ζ₀ - 2 * (k : ℂ) * Real.pi) = 0)).resolve_left
        Complex.I_ne_zero)
    have hα_eq : α = β * Complex.exp (Complex.I * lam * (2 * (k : ℂ) * Real.pi)) := by
      have hw := congrArg wCoord hζ₀; rw [hζ₀_eq] at hw; simpa using hw.symm
    refine ⟨k, fun ζ ↦ ?_⟩; rw [leafParam_add_int_mul_two_pi, hα_eq]; congr 2; congr 1; ring
  · rintro ⟨k, hk⟩; ext p
    refine ⟨fun ⟨ζ, hζ⟩ ↦ ⟨ζ + 2 * (k : ℂ) * Real.pi, (hk ζ).symm.trans hζ⟩,
      fun ⟨ζ, hζ⟩ ↦ ⟨ζ - 2 * (k : ℂ) * Real.pi, ?_⟩⟩
    rw [← hζ, hk (ζ - 2 * (k : ℂ) * Real.pi), sub_add_cancel]
theorem leafEquiv_iff_genericLeaf_eq {lam α β : ℂ} :
    LeafEquiv lam α β ↔ genericLeaf lam α = genericLeaf lam β :=
  leafEquiv_iff_exists_shift.trans genericLeaf_eq_iff_exists_shift.symm
theorem leafEquiv_tfae (lam α β : ℂ) :
    List.TFAE [LeafEquiv lam α β, genericLeaf lam α = genericLeaf lam β,
      ∃ k : ℤ, ∀ ζ : ℂ, leafParam lam α ζ = leafParam lam β (ζ + 2 * (k : ℂ) * Real.pi)] := by
  tfae_have 1 ↔ 3 := leafEquiv_iff_exists_shift
  tfae_have 2 ↔ 3 := genericLeaf_eq_iff_exists_shift; tfae_finish

/-- Linear monodromy automorphism `(z, w) ↦ (z, e^{2π i k λ} w)` of `AmbientSpace`. -/
noncomputable def monodromyMap (lam : ℂ) (k : ℤ) : AmbientSpace ≃L[ℂ] AmbientSpace :=
  let mk (m : ℤ) : AmbientSpace →L[ℂ] AmbientSpace := prodCLE.toContinuousLinearMap.comp
    (zCoordCLM.prod (Complex.exp (2 * (m : ℂ) * Real.pi * Complex.I * lam) • wCoordCLM))
  have hinv : ∀ a b : ℤ, a + b = 0 → ∀ p, mk a (mk b p) = p := fun a b hab p ↦ by
    ext
    · simp [mk]
    · simp only [mk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zCoordCLM_apply, smul_apply, wCoordCLM_apply, smul_eq_mul,
        ContinuousLinearEquiv.coe_coe, prodCLE_apply, wCoord_mkVec2]
      rw [← mul_assoc, ← Complex.exp_add, show 2 * (a : ℂ) * Real.pi * Complex.I * lam +
        2 * (b : ℂ) * Real.pi * Complex.I * lam =
        2 * ((a + b : ℤ) : ℂ) * Real.pi * Complex.I * lam by push_cast; ring,
        hab, Int.cast_zero, mul_zero, zero_mul, zero_mul, zero_mul, Complex.exp_zero, one_mul]
  ContinuousLinearEquiv.equivOfInverse (mk k) (mk (-k))
    (hinv (-k) k (neg_add_cancel k)) (hinv k (-k) (add_neg_cancel k))
lemma monodromyMap_apply (lam : ℂ) (k : ℤ) (p : AmbientSpace) : monodromyMap lam k p =
    mkVec2 (zCoord p) (Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * lam) * wCoord p) := by
  ext <;> simp [monodromyMap]
@[simp, grind =] lemma monodromyMap_symm (lam : ℂ) (k : ℤ) :
    (monodromyMap lam k).symm = monodromyMap lam (-k) := by ext p <;> simp [monodromyMap]
@[simp, grind =] lemma zCoord_monodromyMap (lam : ℂ) (k : ℤ) (p : AmbientSpace) :
    zCoord (monodromyMap lam k p) = zCoord p := by simp [monodromyMap_apply]
@[simp, grind =] lemma wCoord_monodromyMap (lam : ℂ) (k : ℤ) (p : AmbientSpace) :
    wCoord (monodromyMap lam k p) =
      Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * lam) * wCoord p := by
  simp [monodromyMap_apply]
@[simp, grind =] theorem monodromyMap_zero (lam : ℂ) :
    monodromyMap lam 0 = ContinuousLinearEquiv.refl ℂ AmbientSpace := by ext p <;> simp
theorem monodromyMap_add (lam : ℂ) (k₁ k₂ : ℤ) :
    monodromyMap lam (k₁ + k₂) = (monodromyMap lam k₂).trans (monodromyMap lam k₁) := by
  ext p <;> [simp; (simp only [wCoord_monodromyMap, ContinuousLinearEquiv.trans_apply,
    Int.cast_add, ← mul_assoc, ← Complex.exp_add]; congr 2; ring)]
private lemma norm_exp_monodromy_real (lam : ℝ) (k : ℤ) :
    ‖Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ))‖ = 1 := by
  rw [show 2 * (k : ℂ) * (Real.pi : ℂ) * Complex.I * (lam : ℂ) =
      ((2 * (k : ℝ) * Real.pi * lam : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
theorem monodromyMap_mem_bidisc_iff (lam : ℝ) (k : ℤ) {r : ℝ}
    {p : AmbientSpace} : monodromyMap (lam : ℂ) k p ∈ bidisc r ↔ p ∈ bidisc r := by
  simp [norm_exp_monodromy_real]
theorem monodromyMap_mem_zSeparatrix_iff (lam : ℝ) (k : ℤ) {p : AmbientSpace} :
    monodromyMap (lam : ℂ) k p ∈ zSeparatrix ↔ p ∈ zSeparatrix := by
  simp [mem_zSeparatrix_iff, mem_puncturedBidisc_iff, mem_unitBidisc_iff, norm_exp_monodromy_real]
theorem monodromyMap_mem_wSeparatrix_iff (lam : ℝ) (k : ℤ) {p : AmbientSpace} :
    monodromyMap (lam : ℂ) k p ∈ wSeparatrix ↔ p ∈ wSeparatrix := by
  simp [mem_wSeparatrix_iff, mem_puncturedBidisc_iff, mem_unitBidisc_iff, norm_exp_monodromy_real,
    Complex.exp_ne_zero]
theorem monodromyMap_mem_slitBidisc_iff (lam : ℝ) (k : ℤ) {R : ℝ}
    {p : AmbientSpace} : monodromyMap (lam : ℂ) k p ∈ slitBidisc R ↔ p ∈ slitBidisc R := by
  simp [norm_exp_monodromy_real, Complex.exp_ne_zero]
theorem finite_range_monodromyMap_iff (lam : ℝ) :
    (Set.range (monodromyMap (lam : ℂ))).Finite ↔ ¬ Irrational lam := by
  constructor
  · intro hfin hirr; refine Set.infinite_range_of_injective (fun k₁ k₂ hk ↦ ?_) hfin
    have hw := congrArg (fun e : AmbientSpace ≃L[ℂ] AmbientSpace ↦ wCoord (e (mkVec2 0 1))) hk
    simp only [wCoord_monodromyMap, wCoord_mkVec2, mul_one] at hw
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hw; by_contra hdiff
    have hC : (((k₁ - k₂ : ℤ) : ℂ) * (lam : ℂ) - (m : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I) = 0 := by push_cast; linear_combination hm
    have hsum0 : ((k₁ : ℝ) - (k₂ : ℝ)) * lam - (m : ℝ) = 0 := by exact_mod_cast (by
      simpa using (mul_eq_zero.mp hC).resolve_right (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) :
        (((k₁ : ℂ) - (k₂ : ℂ)) * (lam : ℂ) - (m : ℂ)) = 0)
    have hkR : (k₁ : ℝ) - (k₂ : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hdiff
    exact hirr ⟨(m : ℚ) / ((k₁ - k₂ : ℤ) : ℚ), by push_cast; field_simp [hkR]; linarith [hsum0]⟩
  · intro hnot_irr; rw [Irrational, not_not] at hnot_irr; obtain ⟨q, rfl⟩ := hnot_irr
    have hden_pos : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr q.pos
    refine ((Set.finite_Ico 0 (q.den : ℤ)).image (monodromyMap ((q : ℝ) : ℂ))).subset ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨k % (q.den : ℤ), ⟨Int.emod_nonneg k hden_pos.ne', Int.emod_lt_of_pos k hden_pos⟩, ?_⟩
    ext p
    · simp
    · simp only [wCoord_monodromyMap]; congr 1
      conv_rhs => rw [← Int.mul_ediv_add_emod k (q.den : ℤ)]
      have hdenC : ((q.den : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hden_pos.ne'
      rw [show 2 * (((q.den : ℤ) * (k / (q.den : ℤ)) + k % (q.den : ℤ) : ℤ) : ℂ) *
          (Real.pi : ℂ) * Complex.I * ((q : ℝ) : ℂ) = ((q.num * (k / (q.den : ℤ)) : ℤ) : ℂ) *
          (2 * Real.pi * Complex.I) + 2 * ((k % (q.den : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) *
          Complex.I * ((q : ℝ) : ℂ) from by rw [Rat.cast_def, Complex.ofReal_div,
            Complex.ofReal_intCast, Complex.ofReal_natCast]; push_cast; field_simp [hdenC],
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-! ### 2. Linear Foliated Atlas on `(R 𝔻²) \ {0}` -/

/-- Parameter package for a holomorphic flow box of the linear foliation in `{z ≠ 0} ∩ R 𝔻²`. -/
structure LinearChartParam (lam : ℂ) (R : ℝ) where
  /-- Nonzero basepoint `z₀` of the first coordinate. -/
  z₀ : ℂ
  /-- Transverse center parameter `t₀`. -/
  t₀ : ℂ
  /-- Radius `δ` of the logarithmic base disc `B(0, δ)`. -/
  δ : ℝ
  /-- Radius `η` of the transverse disc `B(t₀, η)`. -/
  η : ℝ
  /-- Nonvanishing of `z₀`. -/
  hz₀ : z₀ ≠ 0
  /-- Positivity of the base radius `δ`. -/
  hδ_pos : 0 < δ
  /-- Smallness bound on `δ` ensuring single-valued branches of `Complex.log` on overlaps. -/
  hδ_small : δ ≤ min (1 / 2) (1 / (4 * ‖lam‖ + 4))
  /-- Positivity of the transverse radius `η`. -/
  hη_pos : 0 < η
  /-- Bound ensuring `|z| < R` throughout the flow box. -/
  hz_lt : ‖z₀‖ * Real.exp δ < R
  /-- Bound ensuring `|w| < R` throughout the flow box. -/
  ht_lt : (‖t₀‖ + η) * Real.exp (‖lam‖ * δ) < R

/-- Forward linear flow-box coordinate `(z, w) ↦ (log(z / z₀), w e^{-λ log(z / z₀)})`. -/
@[expose] noncomputable def zLinearChart (lam : ℂ) (z₀ : ℂ) (p : AmbientSpace) : ℂ × ℂ :=
  let b := Complex.log (zCoord p * z₀⁻¹); (b, wCoord p * Complex.exp (-(lam * b)))
lemma zLinearChart_def (lam z₀ : ℂ) : zLinearChart lam z₀ = fun p : AmbientSpace ↦
    let b := Complex.log (zCoord p * z₀⁻¹); (b, wCoord p * Complex.exp (-(lam * b))) := by rfl
@[simp, grind =] lemma zLinearChart_fst (lam z₀ : ℂ) (p : AmbientSpace) :
    (zLinearChart lam z₀ p).1 = Complex.log (zCoord p * z₀⁻¹) := by rfl
@[simp, grind =] lemma zLinearChart_snd (lam z₀ : ℂ) (p : AmbientSpace) :
    (zLinearChart lam z₀ p).2 =
      wCoord p * Complex.exp (-(lam * Complex.log (zCoord p * z₀⁻¹))) := by rfl

/-- Inverse linear flow-box coordinate `(b, t) ↦ (z₀ e^b, t e^{λ b})`. -/
@[expose] noncomputable def zLinearInvChart (lam : ℂ) (z₀ : ℂ) (q : ℂ × ℂ) : AmbientSpace :=
  mkVec2 (z₀ * Complex.exp q.1) (q.2 * Complex.exp (lam * q.1))
lemma zLinearInvChart_def (lam z₀ : ℂ) : zLinearInvChart lam z₀ = fun q : ℂ × ℂ ↦
    mkVec2 (z₀ * Complex.exp q.1) (q.2 * Complex.exp (lam * q.1)) := by rfl
@[simp, grind =] lemma zCoord_zLinearInvChart (lam z₀ : ℂ) (q : ℂ × ℂ) :
    zCoord (zLinearInvChart lam z₀ q) = z₀ * Complex.exp q.1 := by rfl
@[simp, grind =] lemma wCoord_zLinearInvChart (lam z₀ : ℂ) (q : ℂ × ℂ) :
    wCoord (zLinearInvChart lam z₀ q) = q.2 * Complex.exp (lam * q.1) := by rfl

/-- Holomorphic flow-box chart on `{z ≠ 0}` associated to `P : LinearChartParam lam R`. -/
@[expose] noncomputable def zLinearFlowBox (lam : ℂ) {R : ℝ}
    (P : LinearChartParam lam R) : FlowBoxChart where
  dom := {p | zCoord p * P.z₀⁻¹ ∈ Complex.slitPlane ∧
    zLinearChart lam P.z₀ p ∈ Metric.ball 0 P.δ ×ˢ Metric.ball P.t₀ P.η}
  base := Metric.ball (0 : ℂ) P.δ
  trans := Metric.ball P.t₀ P.η
  chart := zLinearChart lam P.z₀
  invChart := zLinearInvChart lam P.z₀
  isOpen_dom := by
    have hdiff : DifferentiableOn ℂ (zLinearChart lam P.z₀)
        {p | zCoord p * P.z₀⁻¹ ∈ Complex.slitPlane} := fun p hp ↦ by
      have hb := (differentiable_zCoord.differentiableAt.mul_const P.z₀⁻¹).clog hp
      exact (hb.prodMk (differentiable_wCoord.differentiableAt.mul
        ((hb.const_mul lam).neg.cexp))).differentiableWithinAt
    exact hdiff.continuousOn.isOpen_inter_preimage
      (Complex.isOpen_slitPlane.preimage (continuous_zCoord.mul continuous_const))
      (isOpen_ball.prod isOpen_ball)
  isOpen_base := by exact isOpen_ball
  isConnected_base := by exact (convex_ball 0 P.δ).isConnected (nonempty_ball.mpr P.hδ_pos)
  isOpen_trans := by exact isOpen_ball
  isConnected_trans := by exact (convex_ball P.t₀ P.η).isConnected (nonempty_ball.mpr P.hη_pos)
  mapsTo_chart := by exact fun _ hp ↦ hp.2
  mapsTo_invChart := by
    rintro ⟨b, t⟩ ⟨hb, ht⟩
    have him : |b.im| < Real.pi := (Complex.abs_im_le_norm b).trans_lt (lt_trans (lt_of_lt_of_le
      (by simpa using mem_ball_iff_norm.mp hb) (P.hδ_small.trans (min_le_left _ _)))
      (by linarith [Real.pi_gt_three]))
    have hlog := Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le
    have hmul : P.z₀ * Complex.exp b * P.z₀⁻¹ = Complex.exp b := by
      rw [mul_comm P.z₀, mul_assoc, mul_inv_cancel₀ P.hz₀, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · simp only [zCoord_zLinearInvChart, hmul]
      exact Complex.mem_slitPlane_iff_arg.mpr
        ⟨by rw [← Complex.log_im, hlog]; exact (abs_lt.mp him).2.ne, Complex.exp_ne_zero b⟩
    · simpa [zLinearChart, zLinearInvChart, hmul, hlog] using hb
    · simpa [zLinearChart, zLinearInvChart, hmul, hlog, mul_assoc, ← Complex.exp_add] using ht
  leftInvOn := by
    intro p hp; ext
    · simp only [zCoord_zLinearInvChart, zLinearChart_fst,
        Complex.exp_log (Complex.slitPlane_ne_zero hp.1)]
      rw [mul_comm P.z₀, mul_assoc, inv_mul_cancel₀ P.hz₀, mul_one]
    · simp only [wCoord_zLinearInvChart, zLinearChart_fst, zLinearChart_snd, mul_assoc,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rightInvOn := by
    rintro ⟨b, t⟩ ⟨hb, _⟩
    have him : |b.im| < Real.pi := (Complex.abs_im_le_norm b).trans_lt (lt_trans (lt_of_lt_of_le
      (by simpa using mem_ball_iff_norm.mp hb) (P.hδ_small.trans (min_le_left _ _)))
      (by linarith [Real.pi_gt_three]))
    have hlog := Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le
    have hmul : P.z₀ * Complex.exp b * P.z₀⁻¹ = Complex.exp b := by
      rw [mul_comm P.z₀, mul_assoc, mul_inv_cancel₀ P.hz₀, mul_one]
    ext <;> simp [zLinearChart, zLinearInvChart, hmul, hlog, mul_assoc, ← Complex.exp_add]
  differentiableOn_chart := by
    intro p hp; have hb := (differentiable_zCoord.differentiableAt.mul_const P.z₀⁻¹).clog hp.1
    exact (hb.prodMk (differentiable_wCoord.differentiableAt.mul
      ((hb.const_mul lam).neg.cexp))).differentiableWithinAt
  differentiableOn_invChart := by
    exact (Differentiable.mkVec2
      ((Complex.differentiable_exp.comp differentiable_fst).const_mul P.z₀)
      (differentiable_snd.mul (Complex.differentiable_exp.comp
        (differentiable_fst.const_mul lam)))).differentiableOn
@[simp, grind =] lemma zLinearFlowBox_dom {lam : ℂ} {R : ℝ} (P : LinearChartParam lam R) :
    (zLinearFlowBox lam P).dom = {p | zCoord p * P.z₀⁻¹ ∈ Complex.slitPlane ∧
      zLinearChart lam P.z₀ p ∈ Metric.ball 0 P.δ ×ˢ Metric.ball P.t₀ P.η} := by rfl
@[simp, grind =] lemma zLinearFlowBox_base {lam : ℂ} {R : ℝ} (P : LinearChartParam lam R) :
    (zLinearFlowBox lam P).base = Metric.ball 0 P.δ := by rfl
@[simp, grind =] lemma zLinearFlowBox_trans {lam : ℂ} {R : ℝ} (P : LinearChartParam lam R) :
    (zLinearFlowBox lam P).trans = Metric.ball P.t₀ P.η := by rfl
@[simp, grind =] lemma zLinearFlowBox_chart {lam : ℂ} {R : ℝ} (P : LinearChartParam lam R) :
    (zLinearFlowBox lam P).chart = zLinearChart lam P.z₀ := by rfl
@[simp, grind =] lemma zLinearFlowBox_invChart {lam : ℂ} {R : ℝ} (P : LinearChartParam lam R) :
    (zLinearFlowBox lam P).invChart = zLinearInvChart lam P.z₀ := by rfl

/-- Sum index type covering `{z ≠ 0}` and `{w ≠ 0}` flow-box charts on `(R 𝔻²) \ {0}`. -/
abbrev LinearAtlasIdx (lam : ℂ) (R : ℝ) : Type :=
  LinearChartParam lam R ⊕ LinearChartParam lam⁻¹ R

/-- Flow-box chart of the linear foliation indexed by `LinearAtlasIdx lam R`. -/
@[expose] noncomputable def linearAtlasChart (lam : ℂ) {R : ℝ} :
    LinearAtlasIdx lam R → FlowBoxChart
  | Sum.inl P => zLinearFlowBox lam P
  | Sum.inr Q => (zLinearFlowBox lam⁻¹ Q).compCLE coordSwapCLE
@[simp, grind =] lemma linearAtlasChart_inl (lam : ℂ) {R : ℝ} (P : LinearChartParam lam R) :
    linearAtlasChart lam (Sum.inl P) = zLinearFlowBox lam P := by rfl
@[simp, grind =] lemma linearAtlasChart_inr (lam : ℂ) {R : ℝ} (Q : LinearChartParam lam⁻¹ R) :
    linearAtlasChart lam (Sum.inr Q) = (zLinearFlowBox lam⁻¹ Q).compCLE coordSwapCLE := by rfl

private lemma zLinearFlowBox_dom_subset_punctured {lam : ℂ} {R : ℝ} (P : LinearChartParam lam R) :
    (zLinearFlowBox lam P).dom ⊆ bidisc R \ {0} := fun p hp ↦ by
  obtain ⟨hb, ht⟩ := (zLinearFlowBox lam P).mapsTo_chart hp
  set b := ((zLinearFlowBox lam P).chart p).1; set t := ((zLinearFlowBox lam P).chart p).2
  have hb_norm : ‖b‖ < P.δ := mem_ball_zero_iff.mp hb
  have ht_norm : ‖t‖ < ‖P.t₀‖ + P.η := by
    have hsub := mem_ball_iff_norm.mp ht
    exact (norm_sub_rev t P.t₀ ▸ norm_le_norm_sub_add t P.t₀).trans_lt (by
      rw [norm_sub_rev]; linarith)
  have hp_eq : p = zLinearInvChart lam P.z₀ (b, t) := ((zLinearFlowBox lam P).leftInvOn hp).symm
  refine ⟨⟨?_, ?_⟩, fun h0 ↦ mul_ne_zero P.hz₀ (Complex.exp_ne_zero b)
    (by simpa [zCoord_zLinearInvChart, zCoord_zero] using congrArg zCoord (hp_eq.symm.trans h0))⟩
  · rw [hp_eq]; simp only [zCoord_zLinearInvChart, norm_mul, Complex.norm_exp]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (le_trans (Complex.re_le_norm b) hb_norm.le)) (norm_nonneg _)) P.hz_lt
  · rw [hp_eq]; simp only [wCoord_zLinearInvChart, norm_mul, Complex.norm_exp]
    exact lt_of_le_of_lt (mul_le_mul ht_norm.le (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hb_norm.le (norm_nonneg _))))
      (Real.exp_nonneg _) (by positivity [norm_nonneg P.t₀, P.hη_pos])) P.ht_lt

private lemma exists_zLinearFlowBox_of_zCoord_ne {lam : ℂ} {R : ℝ} {p : AmbientSpace}
    (hp : p ∈ bidisc R) (hz : zCoord p ≠ 0) :
    ∃ P : LinearChartParam lam R, p ∈ (zLinearFlowBox lam P).dom := by
  set η := (R - ‖wCoord p‖) / 2; have hη_pos : 0 < η := half_pos (sub_pos.mpr hp.2)
  have hw_lt : ‖wCoord p‖ + η < R := by dsimp [η]; linarith [hp.2]
  have hc₁ : ContinuousAt (fun x : ℝ ↦ ‖zCoord p‖ * Real.exp x) 0 :=
    (continuous_const.mul Real.continuous_exp).continuousAt
  have hc₂ : ContinuousAt (fun x : ℝ ↦ (‖wCoord p‖ + η) * Real.exp (‖lam‖ * x)) 0 :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    ((hc₁.eventually (gt_mem_nhds (by simpa using hp.1))).and
      (hc₂.eventually (gt_mem_nhds (by simpa using hw_lt))))
  set δ := min (r / 2) (min (1 / 2) (1 / (4 * ‖lam‖ + 4)))
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (lt_min (by norm_num) (by positivity))
  obtain ⟨hz_lt, ht_lt⟩ := hr_sub (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
                                      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
  let P : LinearChartParam lam R :=
    { z₀ := zCoord p, t₀ := wCoord p, δ := δ, η := η, hz₀ := hz, hδ_pos := hδ_pos,
      hδ_small := min_le_right _ _, hη_pos := hη_pos, hz_lt := hz_lt, ht_lt := ht_lt }
  have hinv : (zLinearFlowBox lam P).invChart (0, wCoord p) = p := ambientSpace_ext
    (by simp [zLinearFlowBox_invChart, zLinearInvChart, P])
    (by simp [zLinearFlowBox_invChart, zLinearInvChart, P])
  exact ⟨P, hinv ▸ (zLinearFlowBox lam P).mapsTo_invChart
    ⟨mem_ball_self hδ_pos, mem_ball_self hη_pos⟩⟩

private lemma transition_zz {μ : ℂ} {R : ℝ} (P₁ P₂ : LinearChartParam μ R)
    (hne : ((zLinearFlowBox μ P₁).dom ∩ (zLinearFlowBox μ P₂).dom).Nonempty) :
    ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (Prod.snd '' ((zLinearFlowBox μ P₂).chart ''
        ((zLinearFlowBox μ P₁).dom ∩ (zLinearFlowBox μ P₂).dom))) ∧
      ∀ q ∈ (zLinearFlowBox μ P₂).chart '' ((zLinearFlowBox μ P₁).dom ∩ (zLinearFlowBox μ P₂).dom),
        ((zLinearFlowBox μ P₁).chart ((zLinearFlowBox μ P₂).invChart q)).2 = Λ q.2 := by
  obtain ⟨p₀, hp₀₁, hp₀₂⟩ := hne
  set b₁₀ := ((zLinearFlowBox μ P₁).chart p₀).1; set b₂₀ := ((zLinearFlowBox μ P₂).chart p₀).1
  have hbn : ∀ {P : LinearChartParam μ R} {p} (hp : p ∈ (zLinearFlowBox μ P).dom),
      ‖((zLinearFlowBox μ P).chart p).1‖ < 1 / 2 := fun {P _} hp ↦ lt_of_lt_of_le
    (mem_ball_zero_iff.mp ((zLinearFlowBox μ P).mapsTo_chart hp).1)
    (le_trans P.hδ_small (min_le_left _ _))
  refine ⟨fun t ↦ Complex.exp (μ * (b₂₀ - b₁₀)) * t,
    (differentiable_id.const_mul _).differentiableOn, ?_⟩
  rintro _ ⟨p, ⟨hp₁, hp₂⟩, rfl⟩; rw [(zLinearFlowBox μ P₂).leftInvOn hp₂]
  set b₁ := ((zLinearFlowBox μ P₁).chart p).1; set b₂ := ((zLinearFlowBox μ P₂).chart p).1
  have hz_eq : ∀ {q} (hq₁ : q ∈ (zLinearFlowBox μ P₁).dom) (hq₂ : q ∈ (zLinearFlowBox μ P₂).dom),
      P₁.z₀ * Complex.exp ((zLinearFlowBox μ P₁).chart q).1 =
        P₂.z₀ * Complex.exp ((zLinearFlowBox μ P₂).chart q).1 := fun hq₁ hq₂ ↦
    (congrArg zCoord ((zLinearFlowBox μ P₁).leftInvOn hq₁)).trans
      (congrArg zCoord ((zLinearFlowBox μ P₂).leftInvOn hq₂)).symm
  have hexp_eq : Complex.exp (b₂ - b₁) = Complex.exp (b₂₀ - b₁₀) := mul_left_cancel₀ P₂.hz₀
    ((by rw [Complex.exp_sub, ← mul_div_assoc, ← hz_eq hp₁ hp₂,
        mul_div_cancel_right₀ _ (Complex.exp_ne_zero b₁)] : P₂.z₀ * Complex.exp (b₂ - b₁) =
      P₁.z₀).trans (by rw [Complex.exp_sub, ← mul_div_assoc, ← hz_eq hp₀₁ hp₀₂,
        mul_div_cancel_right₀ _ (Complex.exp_ne_zero b₁₀)] : P₂.z₀ * Complex.exp (b₂₀ - b₁₀) =
      P₁.z₀).symm)
  have him : ∀ {x y : ℂ}, ‖x‖ < 1 / 2 → ‖y‖ < 1 / 2 → |(x - y).im| < Real.pi := fun hx hy ↦
    (Complex.abs_im_le_norm _).trans_lt
      ((norm_sub_le _ _).trans_lt (by linarith [Real.pi_gt_three]))
  have h1 := him (hbn hp₂) (hbn hp₁); have h2 := him (hbn hp₀₂) (hbn hp₀₁)
  have hdiff_eq : b₂ - b₁ = b₂₀ - b₁₀ := by
    rw [← Complex.log_exp (abs_lt.mp h1).1 (abs_lt.mp h1).2.le, hexp_eq,
      Complex.log_exp (abs_lt.mp h2).1 (abs_lt.mp h2).2.le]
  change wCoord p * Complex.exp (-(μ * b₁)) =
    Complex.exp (μ * (b₂₀ - b₁₀)) * (wCoord p * Complex.exp (-(μ * b₂)))
  rw [← hdiff_eq, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]; congr 2; ring

private lemma zw_log_aux {μ : ℂ} {R : ℝ} (P : LinearChartParam μ R) (Q : LinearChartParam μ⁻¹ R)
    {p : AmbientSpace} (hp₁ : p ∈ (zLinearFlowBox μ P).dom)
    (hp₂ : p ∈ ((zLinearFlowBox μ⁻¹ Q).compCLE coordSwapCLE).dom) :
    let b₁ := ((zLinearFlowBox μ P).chart p).1
    let b₂ := (((zLinearFlowBox μ⁻¹ Q).compCLE coordSwapCLE).chart p).1
    let t₂ := (((zLinearFlowBox μ⁻¹ Q).compCLE coordSwapCLE).chart p).2
    t₂ ≠ 0 ∧ P.z₀ * t₂⁻¹ ∈ Complex.slitPlane ∧
      Complex.log (P.z₀ * t₂⁻¹) = μ⁻¹ * b₂ - b₁ ∧ wCoord p = Q.z₀ * Complex.exp b₂ := by
  have hp₂' : coordSwapCLE p ∈ (zLinearFlowBox μ⁻¹ Q).dom := hp₂
  set b₁ := ((zLinearFlowBox μ P).chart p).1
  set b₂ := ((zLinearFlowBox μ⁻¹ Q).chart (coordSwapCLE p)).1
  set t₂ := ((zLinearFlowBox μ⁻¹ Q).chart (coordSwapCLE p)).2
  have hb₁_lt : ‖b₁‖ < 1 / (4 * ‖μ‖ + 4) := lt_of_lt_of_le
    (mem_ball_zero_iff.mp ((zLinearFlowBox μ P).mapsTo_chart hp₁).1)
    (le_trans P.hδ_small (min_le_right _ _))
  have hb₂_lt : ‖b₂‖ < 1 / (4 * ‖μ⁻¹‖ + 4) := lt_of_lt_of_le
    (mem_ball_zero_iff.mp ((zLinearFlowBox μ⁻¹ Q).mapsTo_chart hp₂').1)
    (le_trans Q.hδ_small (min_le_right _ _))
  have hz_eq : P.z₀ * Complex.exp b₁ = t₂ * Complex.exp (μ⁻¹ * b₂) :=
    (congrArg zCoord ((zLinearFlowBox μ P).leftInvOn hp₁)).trans
      (congrArg wCoord ((zLinearFlowBox μ⁻¹ Q).leftInvOn hp₂')).symm
  have hw_eq : wCoord p = Q.z₀ * Complex.exp b₂ :=
    (congrArg zCoord ((zLinearFlowBox μ⁻¹ Q).leftInvOn hp₂')).symm
  have ht₂_ne : t₂ ≠ 0 := fun ht0 ↦
    mul_ne_zero P.hz₀ (Complex.exp_ne_zero b₁) (by simpa [ht0] using hz_eq)
  have hratio : P.z₀ * t₂⁻¹ = Complex.exp (μ⁻¹ * b₂ - b₁) := by
    rw [Complex.exp_sub, eq_div_iff (Complex.exp_ne_zero b₁), mul_right_comm, hz_eq,
      mul_assoc, mul_comm (Complex.exp _), ← mul_assoc, mul_inv_cancel₀ ht₂_ne, one_mul]
  have h1 : ‖μ⁻¹ * b₂‖ < 1 / 4 := by
    rw [norm_mul]; refine (mul_le_mul_of_nonneg_left hb₂_lt.le (norm_nonneg _)).trans_lt ?_
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [norm_nonneg μ⁻¹]
  have h2 : ‖b₁‖ < 1 / 4 := lt_of_lt_of_le hb₁_lt (by
    rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith [norm_nonneg μ])
  have him_u : |(μ⁻¹ * b₂ - b₁).im| < Real.pi := (Complex.abs_im_le_norm _).trans_lt
    (lt_trans ((norm_sub_le _ _).trans_lt (add_lt_add h1 h2)) (by linarith [Real.pi_gt_three]))
  have hlog : Complex.log (P.z₀ * t₂⁻¹) = μ⁻¹ * b₂ - b₁ := by
    rw [hratio, Complex.log_exp (abs_lt.mp him_u).1 (abs_lt.mp him_u).2.le]
  have hslit : P.z₀ * t₂⁻¹ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg, ← Complex.log_im, hlog]
    exact ⟨(abs_lt.mp him_u).2.ne, mul_ne_zero P.hz₀ (inv_ne_zero ht₂_ne)⟩
  exact ⟨ht₂_ne, hslit, hlog, hw_eq⟩

private lemma transition_zw {μ : ℂ} (hμ : μ ≠ 0) {R : ℝ}
    (P : LinearChartParam μ R) (Q : LinearChartParam μ⁻¹ R) :
    ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (Prod.snd '' (((zLinearFlowBox μ⁻¹ Q).compCLE
        coordSwapCLE).chart '' ((zLinearFlowBox μ P).dom ∩
          ((zLinearFlowBox μ⁻¹ Q).compCLE coordSwapCLE).dom))) ∧
      ∀ q ∈ ((zLinearFlowBox μ⁻¹ Q).compCLE coordSwapCLE).chart ''
          ((zLinearFlowBox μ P).dom ∩ ((zLinearFlowBox μ⁻¹ Q).compCLE coordSwapCLE).dom),
        ((zLinearFlowBox μ P).chart
          (((zLinearFlowBox μ⁻¹ Q).compCLE coordSwapCLE).invChart q)).2 = Λ q.2 := by
  refine ⟨fun t ↦ Q.z₀ * Complex.exp (μ * Complex.log (P.z₀ * t⁻¹)), ?_, ?_⟩
  · rintro _ ⟨_, ⟨⟨p, ⟨hp₁, hp₂⟩, rfl⟩, rfl⟩⟩
    obtain ⟨ht₂_ne, hslit, _, _⟩ := zw_log_aux P Q hp₁ hp₂
    exact (((((differentiableAt_inv ht₂_ne).const_mul P.z₀).clog hslit).const_mul μ).cexp.const_mul
      Q.z₀).differentiableWithinAt
  · rintro _ ⟨p, ⟨hp₁, hp₂⟩, rfl⟩; obtain ⟨_, _, hlog, hw_eq⟩ := zw_log_aux P Q hp₁ hp₂
    rw [((zLinearFlowBox μ⁻¹ Q).compCLE coordSwapCLE).leftInvOn hp₂]
    have hlhs : ((zLinearFlowBox μ P).chart p).2 =
        wCoord p * Complex.exp (-(μ * ((zLinearFlowBox μ P).chart p).1)) := rfl
    dsimp only; rw [hlhs, hw_eq, hlog, mul_assoc, ← Complex.exp_add]
    congr 2; rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]; ring

private lemma zLinearFlowBox_eq_of_inv_inv {lam : ℂ} {R : ℝ} (P : LinearChartParam lam R)
    (P' : LinearChartParam (lam⁻¹)⁻¹ R) (hz : P'.z₀ = P.z₀) (ht : P'.t₀ = P.t₀)
    (hδ : P'.δ = P.δ) (hη : P'.η = P.η) : zLinearFlowBox (lam⁻¹)⁻¹ P' = zLinearFlowBox lam P := by
  revert P'; rw [inv_inv]; intro P' hz ht hδ hη; cases P; cases P'
  simp only at hz ht hδ hη; subst hz ht hδ hη; rfl

/-- Singular holomorphic foliation on `R 𝔻²` with singular set `{0}` generated by `(z, λ w)`. -/
@[expose] noncomputable def linearFoliation (lam : ℂ) (hlam : lam ≠ 0) (R : ℝ) (hR : 0 < R) :
    SingularHolomorphicFoliation (bidisc R) {0} where
  isOpen_ambient := by exact isOpen_bidisc R
  sing_subset := by exact singleton_subset_iff.mpr (zero_mem_bidisc_iff.mpr hR)
  isOpen_reg := by exact isOpen_puncturedScaledBidisc R
  dense_reg := by
    intro p hp; by_cases hp0 : p = 0
    · subst hp0; rw [Metric.mem_closure_iff]; intro ε hε
      set δ := min (R / 2) (ε / 2); have hδ : 0 < δ := lt_min (half_pos hR) (half_pos hε)
      refine ⟨mkVec2 (δ : ℂ) 0, ⟨⟨?_, by simp [hR]⟩,
        by simp [Complex.ofReal_ne_zero.mpr hδ.ne']⟩, ?_⟩
      · simp only [zCoord_mkVec2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
      · rw [dist_zero_left]; refine (norm_le_norm_zCoord_add_norm_wCoord _).trans_lt ?_
        simp only [zCoord_mkVec2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ,
          wCoord_mkVec2, norm_zero, add_zero]
        exact (min_le_right _ _).trans_lt (half_lt_self hε)
    · exact subset_closure ⟨hp, hp0⟩
  Idx := LinearAtlasIdx lam R
  charts := linearAtlasChart lam
  iUnion_dom := by
    ext p; simp only [mem_iUnion, Sum.exists, linearAtlasChart_inl, linearAtlasChart_inr]
    constructor
    · rintro (⟨P, hp⟩ | ⟨Q, hp⟩)
      · exact zLinearFlowBox_dom_subset_punctured P hp
      · have hswap := zLinearFlowBox_dom_subset_punctured Q hp
        exact ⟨coordSwapCLE_mem_bidisc_iff.mp hswap.1, fun h0 ↦
          hswap.2 (by rw [mem_singleton_iff.mp h0, map_zero]; exact mem_singleton 0)⟩
    · rintro ⟨hpR, hp0⟩; by_cases hz : zCoord p ≠ 0
      · exact Or.inl (exists_zLinearFlowBox_of_zCoord_ne hpR hz)
      · push Not at hz; have hw : wCoord p ≠ 0 := fun hw ↦ hp0 (ambientSpace_ext hz hw)
        exact Or.inr (exists_zLinearFlowBox_of_zCoord_ne (lam := lam⁻¹)
          (coordSwapCLE_mem_bidisc_iff.mpr hpR) (by simpa using hw))
  transition_indep := by
    rintro (P₁ | Q₁) (P₂ | Q₂) hne
    · exact transition_zz P₁ P₂ hne
    · exact transition_zw hlam P₁ Q₂
    · let P₂' : LinearChartParam (lam⁻¹)⁻¹ R :=
        { z₀ := P₂.z₀, t₀ := P₂.t₀, δ := P₂.δ, η := P₂.η, hz₀ := P₂.hz₀, hδ_pos := P₂.hδ_pos,
          hδ_small := by simpa [inv_inv] using P₂.hδ_small, hη_pos := P₂.hη_pos,
          hz_lt := P₂.hz_lt, ht_lt := by simpa [inv_inv] using P₂.ht_lt }
      obtain ⟨Λ, hΛd, hΛ⟩ := transition_zw (inv_ne_zero hlam) Q₁ P₂'
      have hchart_eq : zLinearFlowBox (lam⁻¹)⁻¹ P₂' = zLinearFlowBox lam P₂ :=
        zLinearFlowBox_eq_of_inv_inv P₂ P₂' rfl rfl rfl rfl
      have heq_img : (linearAtlasChart lam (Sum.inl P₂)).chart ''
          ((linearAtlasChart lam (Sum.inr Q₁)).dom ∩ (linearAtlasChart lam (Sum.inl P₂)).dom) =
          ((zLinearFlowBox (lam⁻¹)⁻¹ P₂').compCLE coordSwapCLE).chart ''
            ((zLinearFlowBox lam⁻¹ Q₁).dom ∩
              ((zLinearFlowBox (lam⁻¹)⁻¹ P₂').compCLE coordSwapCLE).dom) := by
        rw [hchart_eq]; ext q
        simp only [mem_image, mem_inter_iff, linearAtlasChart_inl, linearAtlasChart_inr,
          FlowBoxChart.compCLE_dom, FlowBoxChart.compCLE_chart_apply, mem_preimage]
        exact ⟨fun ⟨p, ⟨hp₁, hp₂⟩, hq⟩ ↦ ⟨coordSwapCLE p, ⟨hp₁, by simpa using hp₂⟩,
            by simpa using hq⟩,
          fun ⟨p, ⟨hp₁, hp₂⟩, hq⟩ ↦ ⟨coordSwapCLE p, ⟨by simpa using hp₁, hp₂⟩, hq⟩⟩
      refine ⟨Λ, heq_img ▸ hΛd, fun q hq ↦ ?_⟩; have hval := hΛ q (heq_img ▸ hq)
      simp only [FlowBoxChart.compCLE_invChart_apply, coordSwapCLE_symm, hchart_eq] at hval
      simpa [linearAtlasChart_inl, linearAtlasChart_inr] using hval
    · obtain ⟨p₀, hp₀₁, hp₀₂⟩ := hne
      obtain ⟨Λ, hΛd, hΛ⟩ := transition_zz Q₁ Q₂ ⟨coordSwapCLE p₀, hp₀₁, hp₀₂⟩
      have heq_img : (linearAtlasChart lam (Sum.inr Q₂)).chart ''
          ((linearAtlasChart lam (Sum.inr Q₁)).dom ∩ (linearAtlasChart lam (Sum.inr Q₂)).dom) =
          (zLinearFlowBox lam⁻¹ Q₂).chart ''
            ((zLinearFlowBox lam⁻¹ Q₁).dom ∩ (zLinearFlowBox lam⁻¹ Q₂).dom) := by
        ext q; simp only [mem_image, mem_inter_iff, linearAtlasChart_inr, FlowBoxChart.compCLE_dom,
          FlowBoxChart.compCLE_chart_apply, mem_preimage]
        exact ⟨fun ⟨p, ⟨hp₁, hp₂⟩, hq⟩ ↦ ⟨coordSwapCLE p, ⟨hp₁, hp₂⟩, hq⟩,
          fun ⟨p, ⟨hp₁, hp₂⟩, hq⟩ ↦ ⟨coordSwapCLE p, ⟨by simpa using hp₁, by simpa using hp₂⟩,
            by simpa using hq⟩⟩
      exact ⟨Λ, heq_img ▸ hΛd, fun q hq ↦ by
        simpa [linearAtlasChart_inr] using hΛ q (heq_img ▸ hq)⟩
@[simp, grind =] lemma linearFoliation_Idx (lam : ℂ) (hlam : lam ≠ 0) (R : ℝ) (hR : 0 < R) :
    (linearFoliation lam hlam R hR).Idx = LinearAtlasIdx lam R := by rfl
@[simp, grind =] lemma linearFoliation_charts (lam : ℂ) (hlam : lam ≠ 0) (R : ℝ) (hR : 0 < R) :
    (linearFoliation lam hlam R hR).charts = linearAtlasChart lam := by rfl

/-! ### 3. Local Leaf Domains and Slit-Bidisc Biholomorphisms -/

/-- Positive part `log⁺ x = max(0, log x)` of the real logarithm. -/
noncomputable def posLog (x : ℝ) : ℝ := max 0 (Real.log x)
lemma posLog_def (x : ℝ) : posLog x = max 0 (Real.log x) := by rfl
lemma posLog_nonneg (x : ℝ) : 0 ≤ posLog x := le_max_left 0 _
lemma log_le_posLog (x : ℝ) : Real.log x ≤ posLog x := le_max_right 0 _
lemma posLog_of_le_one {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 1) : posLog x = 0 := by
  rw [posLog, max_eq_left]
  rcases hx₀.eq_or_lt with rfl | hp <;> [simp; exact Real.log_nonpos hp.le hx]
lemma posLog_of_one_le {x : ℝ} (hx : 1 ≤ x) : posLog x = Real.log x :=
  max_eq_right (Real.log_nonneg hx)

/-- Local leaf `L_α ∩ R 𝔻²` inside the scaled bidisc of radius `R`. -/
@[expose] noncomputable def localLeaf (lam α : ℂ) (R : ℝ) : Set AmbientSpace :=
  genericLeaf lam α ∩ bidisc R
lemma localLeaf_def (lam α : ℂ) (R : ℝ) : localLeaf lam α R = genericLeaf lam α ∩ bidisc R := by rfl
@[simp, grind =] lemma mem_localLeaf_iff {lam α : ℂ} {R : ℝ} {p : AmbientSpace} :
    p ∈ localLeaf lam α R ↔ p ∈ genericLeaf lam α ∧ p ∈ bidisc R := Iff.rfl
theorem norm_zCoord_leafParam (lam : ℝ) (α : ℂ) (u v : ℝ) :
    ‖zCoord (leafParam (lam : ℂ) α ((u : ℂ) + (v : ℂ) * Complex.I))‖ = Real.exp (-v) := by
  simp [Complex.norm_exp]
theorem norm_wCoord_leafParam (lam : ℝ) (α : ℂ) (u v : ℝ) :
    ‖wCoord (leafParam (lam : ℂ) α ((u : ℂ) + (v : ℂ) * Complex.I))‖ =
      ‖α‖ * Real.exp (-lam * v) := by
  simp only [wCoord_leafParam, norm_mul, Complex.norm_exp]
  rw [show (Complex.I * (lam : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)).re = -lam * v by
    simp [Complex.mul_re]]
theorem leafParam_mem_bidisc_iff_max_of_pos {lam : ℝ} (hlam : 0 < lam) {α : ℂ} (hα : α ≠ 0)
    {r : ℝ} (hr : 0 < r) (u v : ℝ) :
    leafParam (lam : ℂ) α ((u : ℂ) + (v : ℂ) * Complex.I) ∈ bidisc r ↔
      max (-Real.log r) ((Real.log ‖α‖ - Real.log r) / lam) < v := by
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  rw [mem_bidisc_iff, norm_zCoord_leafParam, norm_wCoord_leafParam, max_lt_iff]; constructor
  · rintro ⟨hz, hw⟩; have h1 := Real.log_lt_log (Real.exp_pos _) hz; rw [Real.log_exp, neg_lt] at h1
    have h2 := Real.log_lt_log (by positivity) hw
    rw [Real.log_mul hα_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    exact ⟨h1, (div_lt_iff₀ hlam).mpr (by linarith)⟩
  · rintro ⟨hv1, hv2⟩; rw [div_lt_iff₀ hlam] at hv2
    refine ⟨by rw [← Real.exp_log hr]; exact Real.exp_lt_exp.mpr (neg_lt.mpr hv1), ?_⟩
    rw [← Real.log_lt_log_iff (by positivity) hr, Real.log_mul hα_pos.ne' (Real.exp_pos _).ne',
      Real.log_exp]; linarith
theorem leafParam_mem_unitBidisc_iff_of_pos {lam : ℝ} (hlam : 0 < lam) {α : ℂ} (hα : α ≠ 0)
    (u v : ℝ) : leafParam (lam : ℂ) α ((u : ℂ) + (v : ℂ) * Complex.I) ∈ unitBidisc ↔
      posLog ‖α‖ / lam < v := by
  rw [unitBidisc_def, leafParam_mem_bidisc_iff_max_of_pos hlam hα zero_lt_one, Real.log_one,
    neg_zero, sub_zero, posLog]
  rcases le_total 0 (Real.log ‖α‖) with hle | hge
  · rw [max_eq_right (div_nonneg hle hlam.le), max_eq_right hle]
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hge hlam.le), max_eq_left hge, zero_div]
theorem leafParam_mem_bidisc_iff_of_pos {lam : ℝ} (hlam : 0 < lam) {α : ℂ} (hα : α ≠ 0)
    {r : ℝ} (hr : 0 < r) (u v : ℝ) :
    leafParam (lam : ℂ) α ((u : ℂ) + (v : ℂ) * Complex.I) ∈ bidisc r ↔
      (if r ^ (1 - lam) ≤ ‖α‖ then (Real.log ‖α‖ - Real.log r) / lam < v else -Real.log r < v) := by
  rw [leafParam_mem_bidisc_iff_max_of_pos hlam hα hr]; split_ifs with hcond
  · have hlog := Real.log_le_log (Real.rpow_pos_of_pos hr _) hcond; rw [Real.log_rpow hr] at hlog
    rw [max_eq_right ((le_div_iff₀ hlam).mpr (by linarith))]
  · push Not at hcond
    have hlog := Real.log_lt_log (norm_pos_iff.mpr hα) hcond; rw [Real.log_rpow hr] at hlog
    rw [max_eq_left ((div_le_iff₀ hlam).mpr (by linarith))]
theorem leafParam_mem_bidisc_iff_of_neg {lam : ℝ} (hlam : lam < 0) {α : ℂ} (hα : α ≠ 0)
    {r : ℝ} (hr : 0 < r) (u v : ℝ) :
    leafParam (lam : ℂ) α ((u : ℂ) + (v : ℂ) * Complex.I) ∈ bidisc r ↔
      -Real.log r < v ∧ v < (Real.log ‖α‖ - Real.log r) / lam := by
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  rw [mem_bidisc_iff, norm_zCoord_leafParam, norm_wCoord_leafParam]; constructor
  · rintro ⟨hz, hw⟩; have h1 := Real.log_lt_log (Real.exp_pos _) hz; rw [Real.log_exp, neg_lt] at h1
    have h2 := Real.log_lt_log (by positivity) hw
    rw [Real.log_mul hα_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    exact ⟨h1, (lt_div_iff_of_neg hlam).mpr (by linarith)⟩
  · rintro ⟨hv1, hv2⟩; rw [lt_div_iff_of_neg hlam] at hv2
    refine ⟨by rw [← Real.exp_log hr]; exact Real.exp_lt_exp.mpr (neg_lt.mpr hv1), ?_⟩
    rw [← Real.log_lt_log_iff (by positivity) hr, Real.log_mul hα_pos.ne' (Real.exp_pos _).ne',
      Real.log_exp]; linarith
theorem leafParam_mem_unitBidisc_iff_of_neg {lam : ℝ} (hlam : lam < 0) {α : ℂ} (hα : α ≠ 0)
    (u v : ℝ) : leafParam (lam : ℂ) α ((u : ℂ) + (v : ℂ) * Complex.I) ∈ unitBidisc ↔
      0 < v ∧ v < Real.log ‖α‖ / lam := by
  simpa [unitBidisc_def] using leafParam_mem_bidisc_iff_of_neg hlam hα zero_lt_one u v
theorem localLeaf_eq_empty_of_neg {lam : ℝ} (hlam : lam < 0) {α : ℂ} {r : ℝ} (hr : 0 < r)
    (hα : r ^ (1 - lam) ≤ ‖α‖) : localLeaf (lam : ℂ) α r = ∅ := by
  have hrpow_pos : 0 < r ^ (1 - lam) := Real.rpow_pos_of_pos hr _
  have hα_ne : α ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hrpow_pos hα)
  ext p; simp only [mem_localLeaf_iff, mem_genericLeaf_iff, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨ζ, rfl⟩ hp_mem
  rw [← Complex.re_add_im ζ, leafParam_mem_bidisc_iff_of_neg hlam hα_ne hr] at hp_mem
  have hlog := Real.log_le_log hrpow_pos hα; rw [Real.log_rpow hr] at hlog
  linarith [hp_mem.1, hp_mem.2, (div_le_iff_of_neg hlam).mpr (by linarith :
    -Real.log r * lam ≤ Real.log ‖α‖ - Real.log r)]
theorem localLeaf_unit_eq_empty_of_neg {lam : ℝ} (hlam : lam < 0) {α : ℂ} (hα : 1 ≤ ‖α‖) :
    localLeaf (lam : ℂ) α 1 = ∅ := localLeaf_eq_empty_of_neg hlam zero_lt_one (by simpa using hα)

/-- Parameter domain `{(ζ, α) : Re ζ ∈ (2 k₀ π, 2 k₀ π + 2π), α ≠ 0, ψ_α(ζ) ∈ R 𝔻²}` for the
slit-bidisc trivialization away from `ℝ_{≥ 0}`. -/
@[expose] def slitParamDom (lam : ℂ) (k₀ : ℤ) (R : ℝ) : Set (ℂ × ℂ) :=
  {q | q.1.re ∈ Set.Ioo (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi) ∧
    q.2 ≠ 0 ∧ leafParam lam q.2 q.1 ∈ bidisc R}
lemma slitParamDom_def (lam : ℂ) (k₀ : ℤ) (R : ℝ) : slitParamDom lam k₀ R =
    {q | q.1.re ∈ Set.Ioo (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi) ∧
      q.2 ≠ 0 ∧ leafParam lam q.2 q.1 ∈ bidisc R} := by rfl
@[simp, grind =] lemma mem_slitParamDom_iff {lam : ℂ} {k₀ : ℤ} {R : ℝ} {q : ℂ × ℂ} :
    q ∈ slitParamDom lam k₀ R ↔
      q.1.re ∈ Set.Ioo (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi) ∧
        q.2 ≠ 0 ∧ leafParam lam q.2 q.1 ∈ bidisc R := Iff.rfl
theorem isOpen_slitParamDom (lam : ℂ) (k₀ : ℤ) (R : ℝ) : IsOpen (slitParamDom lam k₀ R) :=
  (isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)).inter
    ((isOpen_compl_singleton.preimage continuous_snd).inter
      ((isOpen_bidisc R).preimage (differentiable_coveringMap lam).continuous))

/-- Branch of `-i log z` on `ℂ \ ℝ_{≥ 0}` with real part in `(2 k₀ π, 2 k₀ π + 2π)`. -/
noncomputable def slitInvZeta (k₀ : ℤ) (z : ℂ) : ℂ :=
  ((2 * (k₀ : ℝ) + 1) * Real.pi : ℝ) - Complex.I * Complex.log (-z)
lemma slitInvZeta_def (k₀ : ℤ) (z : ℂ) :
    slitInvZeta k₀ z = ((2 * (k₀ : ℝ) + 1) * Real.pi : ℝ) - Complex.I * Complex.log (-z) := by rfl

/-- Holomorphic inverse of `coveringMap lam` on `slitBidisc R` with sheet index `k₀`. -/
noncomputable def slitInvMap (lam : ℂ) (k₀ : ℤ) (p : AmbientSpace) : ℂ × ℂ :=
  let ζ := slitInvZeta k₀ (zCoord p); (ζ, wCoord p * Complex.exp (-(Complex.I * lam * ζ)))
lemma slitInvMap_def (lam : ℂ) (k₀ : ℤ) : slitInvMap lam k₀ = fun p : AmbientSpace ↦
    let ζ := slitInvZeta k₀ (zCoord p)
    (ζ, wCoord p * Complex.exp (-(Complex.I * lam * ζ))) := by rfl
@[simp, grind =] lemma slitInvMap_fst (lam : ℂ) (k₀ : ℤ) (p : AmbientSpace) :
    (slitInvMap lam k₀ p).1 = slitInvZeta k₀ (zCoord p) := by rfl
@[simp, grind =] lemma slitInvMap_snd (lam : ℂ) (k₀ : ℤ) (p : AmbientSpace) :
    (slitInvMap lam k₀ p).2 =
      wCoord p * Complex.exp (-(Complex.I * lam * slitInvZeta k₀ (zCoord p))) := by rfl
theorem differentiableOn_slitInvMap (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    DifferentiableOn ℂ (slitInvMap lam k₀) (slitBidisc R) := fun p hp ↦ by
  have hζ : DifferentiableAt ℂ (fun q ↦ slitInvZeta k₀ (zCoord q)) p :=
    (differentiableAt_const (((2 * (k₀ : ℝ) + 1) * Real.pi : ℝ) : ℂ)).sub
      ((differentiable_zCoord.differentiableAt.neg.clog
        (notMem_nonnegRealRay_iff.mp hp.2.1)).const_mul Complex.I)
  exact (hζ.prodMk (differentiable_wCoord.differentiableAt.mul
    ((hζ.const_mul (Complex.I * lam)).neg.cexp))).differentiableWithinAt
lemma slitInvMap_leftInvOn (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    Set.LeftInvOn (slitInvMap lam k₀) (coveringMap lam) (slitParamDom lam k₀ R) := by
  rintro ⟨ζ, α⟩ ⟨hζ, _, _⟩
  have hζb : slitInvZeta k₀ (Complex.exp (Complex.I * ζ)) = ζ := by
    rw [slitInvZeta, log_neg_exp_mul_I hζ]; apply Complex.ext <;> simp
  ext <;> simp [slitInvMap, coveringMap, hζb, mul_assoc, ← Complex.exp_add]
lemma slitInvMap_rightInvOn (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    Set.RightInvOn (slitInvMap lam k₀) (coveringMap lam) (slitBidisc R) := fun p hp ↦ by
  set ζ := slitInvZeta k₀ (zCoord p)
  have hIζ : Complex.I * ζ =
      (k₀ : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I + Complex.log (-zCoord p) := by
    dsimp [ζ, slitInvZeta]; rw [mul_sub, ← mul_assoc, Complex.I_mul_I]; push_cast; ring
  have hexp_z : Complex.exp (Complex.I * ζ) = zCoord p := by
    rw [hIζ, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_pi_mul_I,
      Complex.exp_log (neg_ne_zero.mpr (ne_zero_of_notMem_nonnegRealRay hp.2.1))]; ring
  ext
  · simpa [coveringMap, slitInvMap, ζ] using hexp_z
  · simp [coveringMap, slitInvMap, mul_assoc, ← Complex.exp_add]
lemma coveringMap_mapsTo_slitBidisc (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    Set.MapsTo (coveringMap lam) (slitParamDom lam k₀ R) (slitBidisc R) :=
  fun ⟨_, _⟩ ⟨hζ, hα, hbid⟩ ↦
    ⟨hbid, (exp_notMem_nonnegRealRay_and_posAngle hζ).1, mul_ne_zero hα (Complex.exp_ne_zero _)⟩
lemma slitInvMap_mapsTo_slitParamDom (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    Set.MapsTo (slitInvMap lam k₀) (slitBidisc R) (slitParamDom lam k₀ R) := fun p hp ↦ by
  have hang := posAngle_mem_Ioo hp.2.1
  have hre : (slitInvZeta k₀ (zCoord p)).re = 2 * (k₀ : ℝ) * Real.pi + posAngle (zCoord p) := by
    simp [slitInvZeta, posAngle_def, Complex.log_im]; ring
  refine ⟨by rw [slitInvMap_fst, hre]; exact ⟨by linarith [hang.1], by linarith [hang.2]⟩,
    mul_ne_zero hp.2.2 (Complex.exp_ne_zero _), ?_⟩
  change coveringMap lam (slitInvMap lam k₀ p) ∈ bidisc R
  rw [slitInvMap_rightInvOn lam k₀ R hp]; exact hp.1

/-- Partial biholomorphism given by `coveringMap lam` from `slitParamDom lam k₀ R` onto
`slitBidisc R`. -/
noncomputable def slitPartialBiholomorphism (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace :=
  Complex.PartialBiholomorphism.mkOfOpen (coveringMap lam) (slitInvMap lam k₀)
    (slitParamDom lam k₀ R) (slitBidisc R) (isOpen_slitParamDom lam k₀ R) (isOpen_slitBidisc R)
    (coveringMap_mapsTo_slitBidisc lam k₀ R) (slitInvMap_mapsTo_slitParamDom lam k₀ R)
    (slitInvMap_leftInvOn lam k₀ R) (slitInvMap_rightInvOn lam k₀ R)
    (differentiable_coveringMap lam).differentiableOn (differentiableOn_slitInvMap lam k₀ R)
@[simp, grind =] lemma slitPartialBiholomorphism_source (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    (slitPartialBiholomorphism lam k₀ R).source = slitParamDom lam k₀ R := by
  simp [slitPartialBiholomorphism]
@[simp, grind =] lemma slitPartialBiholomorphism_target (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    (slitPartialBiholomorphism lam k₀ R).target = slitBidisc R := by
  simp [slitPartialBiholomorphism]
@[simp, grind =] lemma slitPartialBiholomorphism_apply (lam : ℂ) (k₀ : ℤ) (R : ℝ) (q : ℂ × ℂ) :
    slitPartialBiholomorphism lam k₀ R q = coveringMap lam q := by
  simp [slitPartialBiholomorphism]
@[simp, grind =] lemma slitPartialBiholomorphism_symm_apply (lam : ℂ) (k₀ : ℤ) (R : ℝ)
    (p : AmbientSpace) : (slitPartialBiholomorphism lam k₀ R).symm p = slitInvMap lam k₀ p := by
  simp [slitPartialBiholomorphism]
theorem isBiholomorphicOn_coveringMap_slitParamDom (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    Complex.IsBiholomorphicOn (coveringMap lam) (slitParamDom lam k₀ R) (slitBidisc R) :=
  Complex.IsBiholomorphicOn.of_inv (differentiable_coveringMap lam).differentiableOn
    (differentiableOn_slitInvMap lam k₀ R) (coveringMap_mapsTo_slitBidisc lam k₀ R)
    (slitInvMap_mapsTo_slitParamDom lam k₀ R) (slitInvMap_leftInvOn lam k₀ R)
    (slitInvMap_rightInvOn lam k₀ R)

/-- Plaque component of `L_α ∩ U_ε` indexed by monodromy sheet `k : ℤ` relative to `k₀ : ℤ`. -/
@[expose] noncomputable def slitPlaque (lam : ℝ) (α : ℂ) (ε : ℝ) (k₀ k : ℤ) : Set AmbientSpace :=
  {p | ∃ u v : ℝ, u ∈ Set.Ioo (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi - ε) ∧
    leafParam (lam : ℂ) (α * Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)))
      ((u : ℂ) + (v : ℂ) * Complex.I) ∈ unitBidisc ∧
    p = leafParam (lam : ℂ) (α * Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)))
      ((u : ℂ) + (v : ℂ) * Complex.I)}
lemma slitPlaque_def (lam : ℝ) (α : ℂ) (ε : ℝ) (k₀ k : ℤ) : slitPlaque lam α ε k₀ k =
    {p | ∃ u v : ℝ,
      u ∈ Set.Ioo (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi - ε) ∧
      leafParam (lam : ℂ) (α * Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)))
        ((u : ℂ) + (v : ℂ) * Complex.I) ∈ unitBidisc ∧
      p = leafParam (lam : ℂ) (α * Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)))
        ((u : ℂ) + (v : ℂ) * Complex.I)} := by rfl
@[simp, grind =] lemma mem_slitPlaque_iff {lam : ℝ} {α : ℂ} {ε : ℝ} {k₀ k : ℤ} {p : AmbientSpace} :
    p ∈ slitPlaque lam α ε k₀ k ↔ ∃ u v : ℝ,
      u ∈ Set.Ioo (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi - ε) ∧
      leafParam (lam : ℂ) (α * Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)))
        ((u : ℂ) + (v : ℂ) * Complex.I) ∈ unitBidisc ∧
      p = leafParam (lam : ℂ) (α * Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)))
        ((u : ℂ) + (v : ℂ) * Complex.I) := Iff.rfl

theorem genericLeaf_inter_slitBidiscEps_eq_iUnion (lam : ℝ) {α : ℂ} (hα : α ≠ 0) {ε : ℝ}
    (_ : 0 ≤ ε) (k₀ : ℤ) :
    genericLeaf (lam : ℂ) α ∩ slitBidiscEps ε = ⋃ k : ℤ, slitPlaque lam α ε k₀ k := by
  ext p; simp only [mem_inter_iff, mem_genericLeaf_iff, mem_iUnion, mem_slitPlaque_iff]; constructor
  · rintro ⟨⟨ζ, rfl⟩, hp_slit⟩; rw [mem_slitBidiscEps_iff] at hp_slit
    obtain ⟨hp_bid, hz_nray, hang_lt, _⟩ := hp_slit; set z := Complex.exp (Complex.I * ζ)
    rw [zCoord_leafParam] at hang_lt hz_nray
    have hmem_slit : leafParam (lam : ℂ) α ζ ∈ slitBidisc 1 :=
      ⟨hp_bid, hz_nray, mul_ne_zero hα (Complex.exp_ne_zero _)⟩
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (congrArg zCoord (slitInvMap_rightInvOn (lam : ℂ) k₀ 1 hmem_slit))
    set u := (slitInvZeta k₀ z).re; set v := ζ.im
    have him_inv : (slitInvZeta k₀ z).im = v := by
      have hre := congrArg Complex.re hm; simp [Complex.mul_re, Complex.add_re] at hre; linarith
    have hre_im : slitInvZeta k₀ z = (u : ℂ) + (v : ℂ) * Complex.I := by
      rw [← him_inv]; exact (Complex.re_add_im (slitInvZeta k₀ z)).symm
    have hζ_rel : ζ = ((u : ℂ) + (v : ℂ) * Complex.I) + 2 * ((-m : ℤ) : ℂ) * Real.pi := by
      simp only [slitInvMap_fst, zCoord_leafParam] at hm
      have heq := sub_eq_zero.mp ((mul_eq_zero.mp (by dsimp [z]; linear_combination hm :
        Complex.I * (slitInvZeta k₀ z - (ζ + 2 * (m : ℂ) * Real.pi)) = 0)).resolve_left
          Complex.I_ne_zero)
      rw [hre_im] at heq; push_cast; linear_combination -heq
    have hu_val : u = 2 * (k₀ : ℝ) * Real.pi + posAngle z := by
      simp [u, slitInvZeta, posAngle_def, Complex.log_im]; ring
    have hshift := leafParam_add_int_mul_two_pi (lam : ℂ) α ((u : ℂ) + (v : ℂ) * Complex.I) (-m)
    rw [← hζ_rel] at hshift
    exact ⟨-m, u, v, ⟨by linarith [(posAngle_mem_Ioo hz_nray).1], by linarith⟩,
      hshift ▸ hp_bid, hshift⟩
  · rintro ⟨k, u, v, hu_mem, hbid, rfl⟩
    refine ⟨⟨_, leafParam_add_int_mul_two_pi (lam : ℂ) α ((u : ℂ) + (v : ℂ) * Complex.I) k⟩, ?_⟩
    have hre : ((u : ℂ) + (v : ℂ) * Complex.I).re = u := by simp
    obtain ⟨hnray, hpos⟩ := exp_notMem_nonnegRealRay_and_posAngle
      ⟨by rw [hre]; exact hu_mem.1, by rw [hre]; linarith [hu_mem.2]⟩
    rw [mem_slitBidiscEps_iff]; refine ⟨hbid, hnray, ?_,
      mul_ne_zero (mul_ne_zero hα (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)⟩
    rw [zCoord_leafParam, hpos, hre]; linarith [hu_mem.2]

theorem genericLeaf_inter_slitBidiscEps_eq_iUnion_of_pos {lam : ℝ} (hlam : 0 < lam) {α : ℂ}
    (hα : α ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) (k₀ : ℤ) :
    genericLeaf (lam : ℂ) α ∩ slitBidiscEps ε = ⋃ k : ℤ, {p | ∃ u v : ℝ,
      u ∈ Set.Ioo (2 * (k₀ : ℝ) * Real.pi) (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi - ε) ∧
      posLog ‖α‖ / lam < v ∧ p = leafParam (lam : ℂ)
        (α * Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ)))
        ((u : ℂ) + (v : ℂ) * Complex.I)} := by
  rw [genericLeaf_inter_slitBidiscEps_eq_iUnion lam hα hε k₀]
  ext p; simp only [mem_iUnion, mem_slitPlaque_iff, Set.mem_ofPred_eq]
  refine exists_congr fun k ↦ exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hnorm_eq : ‖α * Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I * (lam : ℂ))‖ = ‖α‖ := by
    rw [norm_mul, norm_exp_monodromy_real, mul_one]
  rw [leafParam_mem_unitBidisc_iff_of_pos hlam (mul_ne_zero hα (Complex.exp_ne_zero _)), hnorm_eq]

theorem pairwise_disjoint_slitPlaque_of_irrational {lam : ℝ} (hlam : Irrational lam) {α : ℂ}
    (hα : α ≠ 0) {ε : ℝ} (_ : 0 ≤ ε) (k₀ : ℤ) :
    Pairwise (fun k₁ k₂ : ℤ ↦ Disjoint (slitPlaque lam α ε k₀ k₁) (slitPlaque lam α ε k₀ k₂)) := by
  intro k₁ k₂ hk_ne; rw [Set.disjoint_left]
  rintro p ⟨u₁, v₁, hu₁, hbid₁, rfl⟩ ⟨u₂, v₂, hu₂, hbid₂, heq⟩
  have hre_Ioo : ∀ {u : ℝ}, u ∈ Set.Ioo (2 * (k₀ : ℝ) * Real.pi)
      (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi - ε) → ∀ v : ℝ,
      ((u : ℂ) + (v : ℂ) * Complex.I).re ∈ Set.Ioo (2 * (k₀ : ℝ) * Real.pi)
        (2 * (k₀ : ℝ) * Real.pi + 2 * Real.pi) := fun {u} hu v ↦ by
    have hre : ((u : ℂ) + (v : ℂ) * Complex.I).re = u := by simp
    exact ⟨by rw [hre]; exact hu.1, by rw [hre]; linarith [hu.2]⟩
  have hmem₁ : (((u₁ : ℂ) + (v₁ : ℂ) * Complex.I),
      α * Complex.exp (2 * (k₁ : ℂ) * Real.pi * Complex.I * (lam : ℂ))) ∈
      slitParamDom (lam : ℂ) k₀ 1 :=
    ⟨hre_Ioo hu₁ v₁, mul_ne_zero hα (Complex.exp_ne_zero _), hbid₁⟩
  have hmem₂ : (((u₂ : ℂ) + (v₂ : ℂ) * Complex.I),
      α * Complex.exp (2 * (k₂ : ℂ) * Real.pi * Complex.I * (lam : ℂ))) ∈
      slitParamDom (lam : ℂ) k₀ 1 :=
    ⟨hre_Ioo hu₂ v₂, mul_ne_zero hα (Complex.exp_ne_zero _), hbid₂⟩
  have hinj := (slitInvMap_leftInvOn (lam : ℂ) k₀ 1).injOn hmem₁ hmem₂ heq
  have hp_eq : leafParam (lam : ℂ) α (2 * (k₁ : ℂ) * Real.pi) =
      leafParam (lam : ℂ) α (2 * (k₂ : ℂ) * Real.pi) := by
    rw [← zero_add (2 * (k₁ : ℂ) * Real.pi), ← zero_add (2 * (k₂ : ℂ) * Real.pi),
      leafParam_add_int_mul_two_pi, leafParam_add_int_mul_two_pi,
      mul_left_cancel₀ hα (congrArg Prod.snd hinj)]
  have hζ_eq := injective_leafParam_of_irrational hlam hα hp_eq
  exact hk_ne (Int.cast_injective (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (mul_left_cancel₀ two_ne_zero (by linear_combination hζ_eq))))

/-! ### 4. Complementary Opposite-Slit Biholomorphism Covering `𝔻² \ ({z = 0} ∪ {w = 0})` -/

/-- Closed nonpositive real ray `ℝ_{≤ 0} = {z ∈ ℂ : Im z = 0 ∧ Re z ≤ 0}`. -/
@[expose] def nonposRealRay : Set ℂ := {z | z.im = 0 ∧ z.re ≤ 0}
lemma nonposRealRay_def : nonposRealRay = {z | z.im = 0 ∧ z.re ≤ 0} := by rfl
@[simp, grind =] lemma mem_nonposRealRay_iff {z : ℂ} :
    z ∈ nonposRealRay ↔ z.im = 0 ∧ z.re ≤ 0 := Iff.rfl
theorem notMem_nonposRealRay_iff {z : ℂ} :
    z ∉ nonposRealRay ↔ z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, mem_nonposRealRay_iff]
  refine ⟨fun h ↦ ?_, fun h ⟨him, hre⟩ ↦ ?_⟩
  · by_cases him : z.im = 0
    · left; by_contra hle; push Not at hle; exact h ⟨him, hle⟩
    · right; exact him
  · rcases h with hlt | hne <;> [linarith; exact hne him]
theorem ne_zero_of_notMem_nonposRealRay {z : ℂ} (hz : z ∉ nonposRealRay) : z ≠ 0 :=
  Complex.slitPlane_ne_zero (notMem_nonposRealRay_iff.mp hz)
theorem isClosed_nonposRealRay : IsClosed nonposRealRay := by
  rw [← isOpen_compl_iff, show nonposRealRayᶜ = Complex.slitPlane from
    Set.ext fun _ ↦ notMem_nonposRealRay_iff]
  exact Complex.isOpen_slitPlane

theorem log_exp_mul_I_of_mem_Ioo {k₀ : ℤ} {ζ : ℂ} (hζ : ζ.re ∈ Set.Ioo
    (2 * (k₀ : ℝ) * Real.pi - Real.pi) (2 * (k₀ : ℝ) * Real.pi + Real.pi)) :
    Complex.log (Complex.exp (Complex.I * ζ)) =
      -(ζ.im : ℂ) + ((ζ.re - 2 * (k₀ : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
  set θ : ℝ := ζ.re - 2 * (k₀ : ℝ) * Real.pi
  have hexp : Complex.exp (Complex.I * ζ) = Complex.exp (-(ζ.im : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [show Complex.I * ζ = (-(ζ.im : ℂ) + (θ : ℂ) * Complex.I) +
        (k₀ : ℂ) * (2 * Real.pi * Complex.I) from by apply Complex.ext <;> simp [θ]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp, Complex.log_exp (by simp [θ]; linarith [hζ.1]) (by simp [θ]; linarith [hζ.2])]
theorem exp_notMem_nonposRealRay {k₀ : ℤ} {ζ : ℂ} (hζ : ζ.re ∈ Set.Ioo
    (2 * (k₀ : ℝ) * Real.pi - Real.pi) (2 * (k₀ : ℝ) * Real.pi + Real.pi)) :
    Complex.exp (Complex.I * ζ) ∉ nonposRealRay := by
  have harg : (Complex.exp (Complex.I * ζ)).arg = ζ.re - 2 * (k₀ : ℝ) * Real.pi := by
    simpa [Complex.log_im] using congrArg Complex.im (log_exp_mul_I_of_mem_Ioo hζ)
  exact notMem_nonposRealRay_iff.mpr (Complex.mem_slitPlane_iff_arg.mpr
    ⟨by linarith [hζ.2], Complex.exp_ne_zero _⟩)

/-- Opposite-slit bidisc `{(z, w) ∈ R 𝔻² : z ∉ ℝ_{≤ 0} ∧ w ≠ 0}` of radius `R`. -/
@[expose] def negSlitBidisc (R : ℝ) : Set AmbientSpace :=
  {p ∈ bidisc R | zCoord p ∉ nonposRealRay ∧ wCoord p ≠ 0}
lemma negSlitBidisc_def (R : ℝ) :
    negSlitBidisc R = {p ∈ bidisc R | zCoord p ∉ nonposRealRay ∧ wCoord p ≠ 0} := by rfl
@[simp, grind =] lemma mem_negSlitBidisc_iff {R : ℝ} {p : AmbientSpace} :
    p ∈ negSlitBidisc R ↔ p ∈ bidisc R ∧ zCoord p ∉ nonposRealRay ∧ wCoord p ≠ 0 := Iff.rfl
theorem isOpen_negSlitBidisc (R : ℝ) : IsOpen (negSlitBidisc R) :=
  (isOpen_bidisc R).inter ((isClosed_nonposRealRay.isOpen_compl.preimage continuous_zCoord).inter
    (isOpen_compl_singleton.preimage continuous_wCoord))
theorem monodromyMap_mem_negSlitBidisc_iff (lam : ℝ) (k : ℤ) {R : ℝ}
    {p : AmbientSpace} : monodromyMap (lam : ℂ) k p ∈ negSlitBidisc R ↔ p ∈ negSlitBidisc R := by
  simp [norm_exp_monodromy_real, Complex.exp_ne_zero]

theorem puncturedBidisc_diff_separatrices_eq_union :
    puncturedBidisc \ (zSeparatrix ∪ wSeparatrix) = unitSlitBidisc ∪ negSlitBidisc 1 := by
  ext p; simp only [Set.mem_sdiff, mem_union, mem_puncturedBidisc_iff, mem_zSeparatrix_iff,
    mem_wSeparatrix_iff, mem_unitSlitBidisc_iff, mem_negSlitBidisc_iff, ← unitBidisc_def]
  constructor
  · rintro ⟨⟨hp_bid, hp_ne0⟩, hsep⟩; push Not at hsep
    have hz : zCoord p ≠ 0 := hsep.1 ⟨hp_bid, hp_ne0⟩
    have hw : wCoord p ≠ 0 := hsep.2 ⟨hp_bid, hp_ne0⟩
    by_cases hnneg : zCoord p ∉ nonnegRealRay
    · exact Or.inl ⟨hp_bid, hnneg, hw⟩
    · push Not at hnneg; exact Or.inr ⟨hp_bid, fun hnpos ↦ hz
        (Complex.ext (le_antisymm hnpos.2 hnneg.2) hnneg.1), hw⟩
  · rintro (⟨hp_bid, hnneg, hw⟩ | ⟨hp_bid, hnpos, hw⟩)
    · have hz := ne_zero_of_notMem_nonnegRealRay hnneg
      exact ⟨⟨hp_bid, fun h0 ↦ hz (by simp [h0])⟩, fun h ↦ h.elim (hz ∘ And.right) (hw ∘ And.right)⟩
    · have hz := ne_zero_of_notMem_nonposRealRay hnpos
      exact ⟨⟨hp_bid, fun h0 ↦ hz (by simp [h0])⟩, fun h ↦ h.elim (hz ∘ And.right) (hw ∘ And.right)⟩

/-- Parameter domain `{(ζ, α) : Re ζ ∈ (2 k₀ π - π, 2 k₀ π + π), α ≠ 0, ψ_α(ζ) ∈ R 𝔻²}` for the
opposite-slit trivialization away from `ℝ_{≤ 0}`. -/
@[expose] def negSlitParamDom (lam : ℂ) (k₀ : ℤ) (R : ℝ) : Set (ℂ × ℂ) :=
  {q | q.1.re ∈ Set.Ioo (2 * (k₀ : ℝ) * Real.pi - Real.pi) (2 * (k₀ : ℝ) * Real.pi + Real.pi) ∧
    q.2 ≠ 0 ∧ leafParam lam q.2 q.1 ∈ bidisc R}
lemma negSlitParamDom_def (lam : ℂ) (k₀ : ℤ) (R : ℝ) : negSlitParamDom lam k₀ R =
    {q | q.1.re ∈ Set.Ioo (2 * (k₀ : ℝ) * Real.pi - Real.pi) (2 * (k₀ : ℝ) * Real.pi + Real.pi) ∧
      q.2 ≠ 0 ∧ leafParam lam q.2 q.1 ∈ bidisc R} := by rfl
@[simp, grind =] lemma mem_negSlitParamDom_iff {lam : ℂ} {k₀ : ℤ} {R : ℝ} {q : ℂ × ℂ} :
    q ∈ negSlitParamDom lam k₀ R ↔
      q.1.re ∈ Set.Ioo (2 * (k₀ : ℝ) * Real.pi - Real.pi) (2 * (k₀ : ℝ) * Real.pi + Real.pi) ∧
        q.2 ≠ 0 ∧ leafParam lam q.2 q.1 ∈ bidisc R := Iff.rfl
theorem isOpen_negSlitParamDom (lam : ℂ) (k₀ : ℤ) (R : ℝ) : IsOpen (negSlitParamDom lam k₀ R) :=
  (isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)).inter
    ((isOpen_compl_singleton.preimage continuous_snd).inter
      ((isOpen_bidisc R).preimage (differentiable_coveringMap lam).continuous))

/-- Branch of `-i log z` on `ℂ \ ℝ_{≤ 0}` with real part in `(2 k₀ π - π, 2 k₀ π + π)`. -/
noncomputable def negSlitInvZeta (k₀ : ℤ) (z : ℂ) : ℂ :=
  (2 * (k₀ : ℝ) * Real.pi : ℝ) - Complex.I * Complex.log z
lemma negSlitInvZeta_def (k₀ : ℤ) (z : ℂ) :
    negSlitInvZeta k₀ z = (2 * (k₀ : ℝ) * Real.pi : ℝ) - Complex.I * Complex.log z := by rfl

/-- Holomorphic inverse of `coveringMap lam` on `negSlitBidisc R` with sheet index `k₀`. -/
noncomputable def negSlitInvMap (lam : ℂ) (k₀ : ℤ) (p : AmbientSpace) : ℂ × ℂ :=
  let ζ := negSlitInvZeta k₀ (zCoord p); (ζ, wCoord p * Complex.exp (-(Complex.I * lam * ζ)))
lemma negSlitInvMap_def (lam : ℂ) (k₀ : ℤ) : negSlitInvMap lam k₀ = fun p : AmbientSpace ↦
    let ζ := negSlitInvZeta k₀ (zCoord p)
    (ζ, wCoord p * Complex.exp (-(Complex.I * lam * ζ))) := by rfl
@[simp, grind =] lemma negSlitInvMap_fst (lam : ℂ) (k₀ : ℤ) (p : AmbientSpace) :
    (negSlitInvMap lam k₀ p).1 = negSlitInvZeta k₀ (zCoord p) := by rfl
@[simp, grind =] lemma negSlitInvMap_snd (lam : ℂ) (k₀ : ℤ) (p : AmbientSpace) :
    (negSlitInvMap lam k₀ p).2 =
      wCoord p * Complex.exp (-(Complex.I * lam * negSlitInvZeta k₀ (zCoord p))) := by rfl
theorem differentiableOn_negSlitInvMap (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    DifferentiableOn ℂ (negSlitInvMap lam k₀) (negSlitBidisc R) := fun p hp ↦ by
  have hζ : DifferentiableAt ℂ (fun q ↦ negSlitInvZeta k₀ (zCoord q)) p :=
    (differentiableAt_const ((2 * (k₀ : ℝ) * Real.pi : ℝ) : ℂ)).sub
      ((differentiable_zCoord.differentiableAt.clog
        (notMem_nonposRealRay_iff.mp hp.2.1)).const_mul Complex.I)
  exact (hζ.prodMk (differentiable_wCoord.differentiableAt.mul
    ((hζ.const_mul (Complex.I * lam)).neg.cexp))).differentiableWithinAt
lemma negSlitInvMap_leftInvOn (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    Set.LeftInvOn (negSlitInvMap lam k₀) (coveringMap lam) (negSlitParamDom lam k₀ R) := by
  rintro ⟨ζ, α⟩ ⟨hζ, _, _⟩
  have hζb : negSlitInvZeta k₀ (Complex.exp (Complex.I * ζ)) = ζ := by
    rw [negSlitInvZeta, log_exp_mul_I_of_mem_Ioo hζ]; apply Complex.ext <;> simp
  ext <;> simp [negSlitInvMap, coveringMap, hζb, mul_assoc, ← Complex.exp_add]
lemma negSlitInvMap_rightInvOn (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    Set.RightInvOn (negSlitInvMap lam k₀) (coveringMap lam) (negSlitBidisc R) := fun p hp ↦ by
  set ζ := negSlitInvZeta k₀ (zCoord p)
  have hIζ : Complex.I * ζ = (k₀ : ℂ) * (2 * Real.pi * Complex.I) + Complex.log (zCoord p) := by
    dsimp [ζ, negSlitInvZeta]; rw [mul_sub, ← mul_assoc, Complex.I_mul_I]; push_cast; ring
  have hexp_z : Complex.exp (Complex.I * ζ) = zCoord p := by
    rw [hIζ, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_log (ne_zero_of_notMem_nonposRealRay hp.2.1)]
  ext <;> [simpa [coveringMap, negSlitInvMap, ζ] using hexp_z;
           simp [coveringMap, negSlitInvMap, mul_assoc, ← Complex.exp_add]]
lemma coveringMap_mapsTo_negSlitBidisc (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    Set.MapsTo (coveringMap lam) (negSlitParamDom lam k₀ R) (negSlitBidisc R) :=
  fun ⟨_, _⟩ ⟨hζ, hα, hbid⟩ ↦
    ⟨hbid, exp_notMem_nonposRealRay hζ, mul_ne_zero hα (Complex.exp_ne_zero _)⟩
lemma negSlitInvMap_mapsTo_negSlitParamDom (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    Set.MapsTo (negSlitInvMap lam k₀) (negSlitBidisc R) (negSlitParamDom lam k₀ R) := fun p hp ↦ by
  have hslit := notMem_nonposRealRay_iff.mp hp.2.1
  have harg_lt : (zCoord p).arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hslit)
  have harg_gt : -Real.pi < (zCoord p).arg := Complex.neg_pi_lt_arg _
  have hre : (negSlitInvZeta k₀ (zCoord p)).re = 2 * (k₀ : ℝ) * Real.pi + (zCoord p).arg := by
    simp [negSlitInvZeta, Complex.log_im]
  refine ⟨by rw [negSlitInvMap_fst, hre]; exact ⟨by linarith, by linarith⟩,
    mul_ne_zero hp.2.2 (Complex.exp_ne_zero _), ?_⟩
  change coveringMap lam (negSlitInvMap lam k₀ p) ∈ bidisc R
  rw [negSlitInvMap_rightInvOn lam k₀ R hp]; exact hp.1

/-- Partial biholomorphism given by `coveringMap lam` from `negSlitParamDom lam k₀ R` onto
`negSlitBidisc R`. -/
noncomputable def negSlitPartialBiholomorphism (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    Complex.PartialBiholomorphism (ℂ × ℂ) AmbientSpace :=
  Complex.PartialBiholomorphism.mkOfOpen (coveringMap lam) (negSlitInvMap lam k₀)
    (negSlitParamDom lam k₀ R) (negSlitBidisc R) (isOpen_negSlitParamDom lam k₀ R)
    (isOpen_negSlitBidisc R) (coveringMap_mapsTo_negSlitBidisc lam k₀ R)
    (negSlitInvMap_mapsTo_negSlitParamDom lam k₀ R) (negSlitInvMap_leftInvOn lam k₀ R)
    (negSlitInvMap_rightInvOn lam k₀ R) (differentiable_coveringMap lam).differentiableOn
    (differentiableOn_negSlitInvMap lam k₀ R)
@[simp, grind =] lemma negSlitPartialBiholomorphism_source (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    (negSlitPartialBiholomorphism lam k₀ R).source = negSlitParamDom lam k₀ R := by
  simp [negSlitPartialBiholomorphism]
@[simp, grind =] lemma negSlitPartialBiholomorphism_target (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    (negSlitPartialBiholomorphism lam k₀ R).target = negSlitBidisc R := by
  simp [negSlitPartialBiholomorphism]
@[simp, grind =] lemma negSlitPartialBiholomorphism_apply (lam : ℂ) (k₀ : ℤ) (R : ℝ) (q : ℂ × ℂ) :
    negSlitPartialBiholomorphism lam k₀ R q = coveringMap lam q := by
  simp [negSlitPartialBiholomorphism]
@[simp, grind =] lemma negSlitPartialBiholomorphism_symm_apply (lam : ℂ) (k₀ : ℤ) (R : ℝ)
    (p : AmbientSpace) :
    (negSlitPartialBiholomorphism lam k₀ R).symm p = negSlitInvMap lam k₀ p := by
  simp [negSlitPartialBiholomorphism]
theorem isBiholomorphicOn_coveringMap_negSlitParamDom (lam : ℂ) (k₀ : ℤ) (R : ℝ) :
    Complex.IsBiholomorphicOn (coveringMap lam) (negSlitParamDom lam k₀ R) (negSlitBidisc R) :=
  Complex.IsBiholomorphicOn.of_inv (differentiable_coveringMap lam).differentiableOn
    (differentiableOn_negSlitInvMap lam k₀ R) (coveringMap_mapsTo_negSlitBidisc lam k₀ R)
    (negSlitInvMap_mapsTo_negSlitParamDom lam k₀ R) (negSlitInvMap_leftInvOn lam k₀ R)
    (negSlitInvMap_rightInvOn lam k₀ R)

/-! ### 5. Levi-Flat Norm Identity, Singularity Avoidance for `λ < 0`, and Torus Slices -/

theorem norm_wCoord_eq_norm_mul_rpow_norm_zCoord {lam : ℝ} {α : ℂ} {p : AmbientSpace}
    (hp : p ∈ genericLeaf (lam : ℂ) α) : ‖wCoord p‖ = ‖α‖ * ‖zCoord p‖ ^ lam := by
  obtain ⟨ζ, rfl⟩ := hp
  rw [← Complex.re_add_im ζ, norm_zCoord_leafParam, norm_wCoord_leafParam, ← Real.exp_mul,
    show -ζ.im * lam = -lam * ζ.im by ring]

theorem exists_bidisc_disjoint_genericLeaf_of_neg {lam : ℝ} (hlam : lam < 0) {α : ℂ}
    (hα : α ≠ 0) : ∃ r : ℝ, 0 < r ∧ Disjoint (genericLeaf (lam : ℂ) α) (bidisc r) := by
  set r := min 1 ‖α‖; have hr_pos : 0 < r := lt_min zero_lt_one (norm_pos_iff.mpr hα)
  have hr_le : r ^ (1 - lam) ≤ ‖α‖ := (Real.rpow_le_rpow_of_exponent_ge hr_pos
    (min_le_left 1 ‖α‖) (by linarith)).trans ((Real.rpow_one r).le.trans (min_le_right 1 ‖α‖))
  refine ⟨r, hr_pos, Set.disjoint_iff_inter_eq_empty.mpr ?_⟩
  rw [← localLeaf_def]; exact localLeaf_eq_empty_of_neg hlam hr_pos hr_le
theorem zero_notMem_closure_genericLeaf_of_neg {lam : ℝ} (hlam : lam < 0) {α : ℂ}
    (hα : α ≠ 0) : (0 : AmbientSpace) ∉ closure (genericLeaf (lam : ℂ) α) := by
  obtain ⟨r, hr_pos, hdisj⟩ := exists_bidisc_disjoint_genericLeaf_of_neg hlam hα; intro hcl
  obtain ⟨p, hp_bid, hp_leaf⟩ :=
    mem_closure_iff.mp hcl (bidisc r) (isOpen_bidisc r) (zero_mem_bidisc_iff.mpr hr_pos)
  exact Set.disjoint_left.mp hdisj hp_leaf hp_bid

/-- Torus slice `𝕋²_r = {(z, w) ∈ 𝔻² : |z| = r ∧ |w| = |α| r^λ}` inside the unit bidisc. -/
@[expose] noncomputable def leafTorus (lam : ℝ) (α : ℂ) (r : ℝ) : Set AmbientSpace :=
  {p ∈ unitBidisc | ‖zCoord p‖ = r ∧ ‖wCoord p‖ = ‖α‖ * r ^ lam}
lemma leafTorus_def (lam : ℝ) (α : ℂ) (r : ℝ) :
    leafTorus lam α r = {p ∈ unitBidisc | ‖zCoord p‖ = r ∧ ‖wCoord p‖ = ‖α‖ * r ^ lam} := by rfl
@[simp, grind =] lemma mem_leafTorus_iff {lam : ℝ} {α : ℂ} {r : ℝ} {p : AmbientSpace} :
    p ∈ leafTorus lam α r ↔ p ∈ unitBidisc ∧ ‖zCoord p‖ = r ∧ ‖wCoord p‖ = ‖α‖ * r ^ lam := Iff.rfl
theorem isCompact_leafTorus (lam : ℝ) (α : ℂ) (r : ℝ) : IsCompact (leafTorus lam α r) := by
  by_cases h : r < 1 ∧ ‖α‖ * r ^ lam < 1
  · have heq : leafTorus lam α r =
        prodCLE '' (Metric.sphere (0 : ℂ) r ×ˢ Metric.sphere (0 : ℂ) (‖α‖ * r ^ lam)) := by
      ext p; refine ⟨fun ⟨_, hz, hw⟩ ↦ ⟨(zCoord p, wCoord p),
        ⟨by simpa using hz, by simpa using hw⟩, mkVec2_zCoord_wCoord p⟩, ?_⟩
      rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hz' : ‖z‖ = r := by simpa using hz
      have hw' : ‖w‖ = ‖α‖ * r ^ lam := by simpa using hw
      exact ⟨⟨by simp [hz', h.1], by simp [hw', h.2]⟩, by simp [hz'], by simp [hw']⟩
    rw [heq]; exact ((isCompact_sphere (0 : ℂ) r).prod
      (isCompact_sphere (0 : ℂ) (‖α‖ * r ^ lam))).image prodCLE.continuous
  · convert isCompact_empty
    ext p; simp only [mem_leafTorus_iff, mem_unitBidisc_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hz_lt, hw_lt⟩, hz_eq, hw_eq⟩; exact h ⟨hz_eq ▸ hz_lt, hw_eq ▸ hw_lt⟩
theorem isClosed_leafTorus (lam : ℝ) (α : ℂ) (r : ℝ) : IsClosed (leafTorus lam α r) :=
  (isCompact_leafTorus lam α r).isClosed

/-- Real 1-dimensional curve `L_{α, r} = L_α ∩ 𝕋²_r` obtained by intersecting `L_α` with `𝕋²_r`. -/
@[expose] noncomputable def leafTorusCurve (lam : ℝ) (α : ℂ) (r : ℝ) : Set AmbientSpace :=
  genericLeaf (lam : ℂ) α ∩ leafTorus lam α r
lemma leafTorusCurve_def (lam : ℝ) (α : ℂ) (r : ℝ) :
    leafTorusCurve lam α r = genericLeaf (lam : ℂ) α ∩ leafTorus lam α r := by rfl
@[simp, grind =] lemma mem_leafTorusCurve_iff {lam : ℝ} {α : ℂ} {r : ℝ} {p : AmbientSpace} :
    p ∈ leafTorusCurve lam α r ↔ p ∈ genericLeaf (lam : ℂ) α ∧ p ∈ leafTorus lam α r := Iff.rfl
theorem leafTorusCurve_eq_range (lam : ℝ) (α : ℂ) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hw₁ : ‖α‖ * r ^ lam < 1) : leafTorusCurve lam α r =
      Set.range (fun u : ℝ ↦ leafParam (lam : ℂ) α ((u : ℂ) + (-Real.log r : ℂ) * Complex.I)) := by
  ext p; constructor
  · rintro ⟨⟨ζ, rfl⟩, _, hz, _⟩; rw [← Complex.re_add_im ζ] at hz ⊢
    rw [norm_zCoord_leafParam] at hz
    have him : ζ.im = -Real.log r := by
      have hlog := congrArg Real.log hz; rw [Real.log_exp] at hlog; linarith
    exact ⟨ζ.re, by rw [him, Complex.ofReal_neg]⟩
  · rintro ⟨u, rfl⟩
    have hz : ‖zCoord (leafParam (lam : ℂ) α ((u : ℂ) + ((-Real.log r : ℝ) : ℂ) * Complex.I))‖ =
        r := by rw [norm_zCoord_leafParam, neg_neg, Real.exp_log hr₀]
    have hw : ‖wCoord (leafParam (lam : ℂ) α ((u : ℂ) + ((-Real.log r : ℝ) : ℂ) * Complex.I))‖ =
        ‖α‖ * r ^ lam := by
      rw [norm_wCoord_leafParam, show -lam * -Real.log r = Real.log r * lam by ring,
        ← Real.rpow_def_of_pos hr₀]
    simp only [Complex.ofReal_neg] at hz hw
    exact ⟨⟨_, rfl⟩, ⟨⟨by rw [hz]; exact hr₁, by rw [hw]; exact hw₁⟩, hz, hw⟩⟩
theorem nonempty_leafTorusCurve (lam : ℝ) (α : ℂ) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hw₁ : ‖α‖ * r ^ lam < 1) :
    (leafTorusCurve lam α r).Nonempty := by
  rw [leafTorusCurve_eq_range lam α hr₀ hr₁ hw₁]; exact Set.range_nonempty _

theorem isCompact_leafTorusCurve_of_rat {lam : ℝ} (hlam : ¬ Irrational lam) (α : ℂ) (r : ℝ) :
    IsCompact (leafTorusCurve lam α r) := by
  by_cases h : 0 < r ∧ r < 1 ∧ ‖α‖ * r ^ lam < 1
  · obtain ⟨hr₀, hr₁, hw₁⟩ := h; rw [Irrational, not_not] at hlam; obtain ⟨q, rfl⟩ := hlam
    rw [leafTorusCurve_eq_range (q : ℝ) α hr₀ hr₁ hw₁]
    set γ : ℝ → AmbientSpace :=
      fun u ↦ leafParam (q : ℂ) α ((u : ℂ) + (-Real.log r : ℂ) * Complex.I)
    have hγ_cont : Continuous γ := (differentiable_leafParam _ _).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)
    set T : ℝ := 2 * (q.den : ℝ) * Real.pi
    have hT_pos : 0 < T := by
      have hden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos; positivity [Real.pi_pos]
    have hdenC : ((q.den : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr q.pos.ne')
    have hrange : Set.range (fun u : ℝ ↦
        leafParam ((q : ℝ) : ℂ) α ((u : ℂ) + (-Real.log r : ℂ) * Complex.I)) =
        γ '' Set.Icc 0 T := by
      ext p; simp only [Complex.ofReal_ratCast]; constructor
      · rintro ⟨u, rfl⟩; set k : ℤ := ⌊u / T⌋; set u₀ : ℝ := u - (k : ℝ) * T
        refine ⟨u₀, ⟨Int.sub_floor_div_mul_nonneg u hT_pos,
          (Int.sub_floor_div_mul_lt u hT_pos).le⟩, ?_⟩
        have hu_eq : ((u : ℂ) + (-Real.log r : ℂ) * Complex.I) =
            ((u₀ : ℂ) + (-Real.log r : ℂ) * Complex.I) +
              2 * ((k * (q.den : ℤ) : ℤ) : ℂ) * Real.pi := by dsimp [u₀, T]; push_cast; ring
        have hexp1 : Complex.exp
            (2 * ((k * (q.den : ℤ) : ℤ) : ℂ) * Real.pi * Complex.I * (q : ℂ)) = 1 := by
          rw [show 2 * ((k * (q.den : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I * (q : ℂ) =
              ((k * q.num : ℤ) : ℂ) * (2 * Real.pi * Complex.I) from by
                rw [Rat.cast_def]; push_cast; field_simp [hdenC],
            Complex.exp_int_mul_two_pi_mul_I]
        dsimp [γ]; rw [hu_eq, leafParam_add_int_mul_two_pi, hexp1, mul_one]
      · rintro ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
    rw [hrange]; exact isCompact_Icc.image hγ_cont
  · convert isCompact_empty
    ext p; simp only [mem_leafTorusCurve_iff, mem_genericLeaf_iff, mem_leafTorus_iff,
      mem_unitBidisc_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨ζ, rfl⟩, ⟨hz_lt, hw_lt⟩, hz_eq, hw_eq⟩
    exact h ⟨hz_eq ▸ norm_pos_iff.mpr (Complex.exp_ne_zero _), hz_eq ▸ hz_lt, hw_eq ▸ hw_lt⟩
theorem isClosed_leafTorusCurve_of_rat {lam : ℝ} (hlam : ¬ Irrational lam) (α : ℂ) (r : ℝ) :
    IsClosed (leafTorusCurve lam α r) := (isCompact_leafTorusCurve_of_rat hlam α r).isClosed

private lemma dense_int_linear_comb_two_pi {lam : ℝ} (hlam : Irrational lam) :
    Dense {x : ℝ | ∃ k m : ℤ, x = (k : ℝ) * (2 * Real.pi * lam) + (m : ℝ) * (2 * Real.pi)} := by
  let H : AddSubgroup ℝ :=
    { carrier := {x : ℝ | ∃ k m : ℤ, x = (k : ℝ) * (2 * Real.pi * lam) + (m : ℝ) * (2 * Real.pi)}
      add_mem' := by
        rintro _ _ ⟨k₁, m₁, rfl⟩ ⟨k₂, m₂, rfl⟩; exact ⟨k₁ + k₂, m₁ + m₂, by push_cast; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by rintro _ ⟨k, m, rfl⟩; exact ⟨-k, -m, by push_cast; ring⟩ }
  have hcl_dense : Dense (AddSubgroup.closure {2 * Real.pi * lam, 2 * Real.pi} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff,
      mul_div_cancel_left₀ lam (mul_ne_zero two_ne_zero Real.pi_ne_zero)]; exact hlam
  refine hcl_dense.mono ?_
  change (AddSubgroup.closure {2 * Real.pi * lam, 2 * Real.pi} : Set ℝ) ⊆ (H : Set ℝ)
  rw [SetLike.coe_subset_coe, AddSubgroup.closure_le]; rintro x (rfl | h2)
  · exact ⟨1, 0, by simp⟩
  · rw [mem_singleton_iff.mp h2]; exact ⟨0, 1, by simp⟩

theorem closure_leafTorusCurve_eq_of_irrational {lam : ℝ} (hlam : Irrational lam)
    {α : ℂ} (hα : α ≠ 0) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hw₁ : ‖α‖ * r ^ lam < 1) :
    closure (leafTorusCurve lam α r) = leafTorus lam α r := by
  refine Subset.antisymm (closure_minimal inter_subset_right (isClosed_leafTorus lam α r)) ?_
  intro p ⟨_, hp_z, hp_w⟩; rw [Metric.mem_closure_iff]; intro ε hε
  set θ₁ : ℝ := (zCoord p).arg; set θ₂ : ℝ := (wCoord p / α).arg
  have hz_polar : zCoord p = (r : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) := by
    simpa [hp_z] using (Complex.norm_mul_exp_arg_mul_I (zCoord p)).symm
  have hw_div_norm : ‖wCoord p / α‖ = r ^ lam := by
    rw [norm_div, hp_w, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hα)]
  have hw_polar : wCoord p = α * ((r ^ lam : ℝ) : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    have hpol := (Complex.norm_mul_exp_arg_mul_I (wCoord p / α)).symm
    rw [hw_div_norm] at hpol; nth_rw 1 [← mul_div_cancel₀ (wCoord p) hα]; rw [hpol, mul_assoc]
  set g : ℝ → ℂ := fun t ↦ α * ((r ^ lam : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hg_cont : ContinuousAt g θ₂ := (continuous_const.mul (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const))).continuousAt
  obtain ⟨δ, hδ_pos, hδ_approx⟩ := Metric.continuousAt_iff.mp hg_cont ε hε
  obtain ⟨x, hx_ball, ⟨k, m, rfl⟩⟩ :=
    Metric.dense_iff.mp (dense_int_linear_comb_two_pi hlam) (θ₂ - lam * θ₁) δ hδ_pos
  set u : ℝ := θ₁ + 2 * (k : ℝ) * Real.pi
  set q : AmbientSpace := leafParam (lam : ℂ) α ((u : ℂ) + (-Real.log r : ℂ) * Complex.I)
  have hq_mem : q ∈ leafTorusCurve lam α r := by
    rw [leafTorusCurve_eq_range lam α hr₀ hr₁ hw₁]; exact ⟨u, rfl⟩
  have hq_z : zCoord q = zCoord p := by
    have hI : Complex.I * ((u : ℂ) + (-Real.log r : ℂ) * Complex.I) =
        ((Real.log r : ℂ) + (θ₁ : ℂ) * Complex.I) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [u]; push_cast; linear_combination -(Real.log r : ℂ) * Complex.I_mul_I
    rw [zCoord_leafParam, hI, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr₀, hz_polar]
  set t₀ : ℝ := lam * θ₁ + ((k : ℝ) * (2 * Real.pi * lam) + (m : ℝ) * (2 * Real.pi))
  have hq_w : wCoord q = g t₀ := by
    have hIl : Complex.I * (lam : ℂ) * ((u : ℂ) + (-Real.log r : ℂ) * Complex.I) +
        (m : ℂ) * (2 * Real.pi * Complex.I) =
        ((Real.log r * lam : ℝ) : ℂ) + (t₀ : ℂ) * Complex.I := by
      dsimp [u, t₀]; push_cast; linear_combination -(Real.log r : ℂ) * (lam : ℂ) * Complex.I_mul_I
    dsimp [q, g]; rw [wCoord_leafParam, show Complex.exp (Complex.I * (lam : ℂ) *
        ((u : ℂ) + (-Real.log r : ℂ) * Complex.I)) =
        Complex.exp (Complex.I * (lam : ℂ) * ((u : ℂ) + (-Real.log r : ℂ) * Complex.I) +
          (m : ℂ) * (2 * Real.pi * Complex.I)) from by
          rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one],
      hIl, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr₀, ← mul_assoc]
  refine ⟨q, hq_mem, ?_⟩; rw [dist_comm, dist_eq_norm]
  refine (norm_le_norm_zCoord_add_norm_wCoord (q - p)).trans_lt ?_
  rw [zCoord_sub, hq_z, sub_self, norm_zero, zero_add, wCoord_sub, hq_w, hw_polar]
  have hdist_t : dist t₀ θ₂ < δ := by
    rw [mem_ball, Real.dist_eq] at hx_ball; rw [Real.dist_eq]
    dsimp [t₀]; convert hx_ball using 2; ring
  simpa [dist_eq_norm, g] using hδ_approx hdist_t

end Papers.arxiv_2011_05909
end
