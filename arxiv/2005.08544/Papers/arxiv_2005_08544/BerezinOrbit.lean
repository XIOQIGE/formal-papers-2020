module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter D. van Suijlekom, "Gromov-Hausdorff
   convergence of state spaces for spectral truncations", arXiv:2005.08544v1,
   https://arxiv.org/abs/2005.08544v1, DOI: https://doi.org/10.1016/j.geomphys.2020.104075.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_08544.FuzzySphereDirac
public import Papers.arxiv_2005_08544.SphereDirac
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
import TauCeti.RepresentationTheory.SU2.Adjoint

/-!
# The `SU(2)` Orbit Map to `S²`, Highest-Weight Projection, and Schur Resolution

This module provides the geometric and representation-theoretic foundations for Section 3.3.1
(`L638-681`) of Walter D. van Suijlekom, *Gromov--Hausdorff convergence of state spaces for
spectral truncations* (`arXiv:2005.08544v1`):

- The orbit map `su2ToSphere : SU(2) → S²` sending `g ↦ toSO3 g • e₂`, its right-`U(1)`
  invariance, quotient-map property, and `MeasurePreserving` pushforward of Haar probability
  measure to the normalized uniform measure on `S²`;
- The highest-weight rank-one projection `P = |v₀⟩⟨v₀| ∈ L(V_{d+1})` and Schur's resolution of
  the identity `(d + 1) ∫_{SU(2)} α_g(P) dg = 1`.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal
open scoped Papers.arxiv_2005_08544

namespace Papers.arxiv_2005_08544

noncomputable section

private lemma continuous_sum_fin {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. The `SU(2)` Orbit Map to `S²` and Haar Pushforward -/

section OrbitMap

/-- The north pole `e₂ = (0, 0, 1) ∈ S²`. -/
def northPole : SphereSpace :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

@[simp]
theorem coe_northPole :
    (northPole : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 1 := by rfl

private lemma su2_mulVec_norm_sq (g : TauCeti.SU2) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 ((TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp)‖ = ‖x‖ := by
  have hsq :
      ‖WithLp.toLp 2 ((TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp)‖ ^ 2 =
        ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hdot := TauCeti.dotProduct_pauliRotation_mulVec
      (U := Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g) x.ofLp x.ofLp
    simp only [TauCeti.SU2.coe_toSO3]
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hdot
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Linear isometry of `ℝ³` induced by `g ∈ SU(2)` via `TauCeti.SU2.toSO3`. -/
def su2SphereIso (g : TauCeti.SU2) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ((TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp)
  invFun x := WithLp.toLp 2 ((TauCeti.SU2.toSO3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]
  left_inv x := by
    ext i
    have hmul : (TauCeti.SU2.toSO3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *
        (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
      congrArg Subtype.val (show TauCeti.SU2.toSO3 g⁻¹ * TauCeti.SU2.toSO3 g = 1 by
        rw [← map_mul, inv_mul_cancel, map_one])
    change ((TauCeti.SU2.toSO3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      ((TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp)) i = x.ofLp i
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  right_inv x := by
    ext i
    have hmul : (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *
        (TauCeti.SU2.toSO3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
      congrArg Subtype.val (show TauCeti.SU2.toSO3 g * TauCeti.SU2.toSO3 g⁻¹ = 1 by
        rw [← map_mul, mul_inv_cancel, map_one])
    change ((TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      ((TauCeti.SU2.toSO3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp)) i = x.ofLp i
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  norm_map' x := su2_mulVec_norm_sq g x

@[simp]
theorem su2SphereIso_apply (g : TauCeti.SU2) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    su2SphereIso g x i = ((TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp) i := by
  rfl

@[simp]
theorem su2SphereIso_one (x : EuclideanSpace ℝ (Fin 3)) : su2SphereIso 1 x = x := by
  ext i; simp

theorem su2SphereIso_mul (g h : TauCeti.SU2) (x : EuclideanSpace ℝ (Fin 3)) :
    su2SphereIso (g * h) x = su2SphereIso g (su2SphereIso h x) := by
  ext i
  have hmul : (TauCeti.SU2.toSO3 (g * h) : Matrix (Fin 3) (Fin 3) ℝ) =
      (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *
        (TauCeti.SU2.toSO3 h : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [map_mul]; rfl
  change ((TauCeti.SU2.toSO3 (g * h) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp) i =
    ((TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      ((TauCeti.SU2.toSO3 h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp)) i
  rw [hmul, Matrix.mulVec_mulVec]

/-- Left action of `SU(2)` on the unit two-sphere `S²` via `toSO3`. -/
def su2SphereAct (g : TauCeti.SU2) (x : SphereSpace) : SphereSpace :=
  ⟨su2SphereIso g x, by simp⟩

@[simp]
theorem coe_su2SphereAct (g : TauCeti.SU2) (x : SphereSpace) :
    (su2SphereAct g x : EuclideanSpace ℝ (Fin 3)) = su2SphereIso g x := by rfl

@[simp]
theorem su2SphereAct_one (x : SphereSpace) : su2SphereAct 1 x = x :=
  Subtype.ext (su2SphereIso_one x)

theorem su2SphereAct_mul (g h : TauCeti.SU2) (x : SphereSpace) :
    su2SphereAct (g * h) x = su2SphereAct g (su2SphereAct h x) :=
  Subtype.ext (su2SphereIso_mul g h x)

theorem continuous_su2SphereAct :
    Continuous (fun p : TauCeti.SU2 × SphereSpace ↦ su2SphereAct p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hto : Continuous fun g : TauCeti.SU2 ↦ (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) :=
    continuous_subtype_val.comp TauCeti.SU2.continuous_toSO3
  have hmul : Continuous fun p : TauCeti.SU2 × SphereSpace ↦
      ∑ j : Fin 3, (TauCeti.SU2.toSO3 p.1 : Matrix (Fin 3) (Fin 3) ℝ) i j * p.2.1 j :=
    continuous_sum_fin _ fun j _ ↦
      (((continuous_apply j).comp ((continuous_apply i).comp hto)).comp continuous_fst).mul
      (((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).comp continuous_snd)
  simpa [Matrix.mulVec, dotProduct] using hmul

theorem continuous_su2SphereAct_right (g : TauCeti.SU2) :
    Continuous (su2SphereAct g) :=
  continuous_su2SphereAct.comp (continuous_const.prodMk continuous_id)

theorem measurePreserving_su2SphereAct (g : TauCeti.SU2) :
    MeasurePreserving (su2SphereAct g) sphereMeasure sphereMeasure := by
  refine ⟨(continuous_su2SphereAct_right g).measurable, ?_⟩
  exact LinearIsometryEquiv.map_uniformSphereMeasure (su2SphereIso g)

/-- The orbit projection `SU(2) → S²` sending `g` to `toSO3 g • e₂`. -/
def su2ToSphere (g : TauCeti.SU2) : SphereSpace :=
  su2SphereAct g northPole

theorem su2ToSphere_def (g : TauCeti.SU2) : su2ToSphere g = su2SphereAct g northPole := by rfl

@[simp]
theorem coe_su2ToSphere (g : TauCeti.SU2) (i : Fin 3) :
    (su2ToSphere g : EuclideanSpace ℝ (Fin 3)) i =
      ((TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1) i := by rfl

@[simp]
theorem su2ToSphere_one : su2ToSphere 1 = northPole :=
  su2SphereAct_one northPole

theorem su2ToSphere_mul (g h : TauCeti.SU2) :
    su2ToSphere (g * h) = su2SphereAct g (su2ToSphere h) :=
  su2SphereAct_mul g h northPole

theorem continuous_su2ToSphere : Continuous su2ToSphere :=
  continuous_su2SphereAct.comp (continuous_id.prodMk continuous_const)

/-- Explicit formula for the third coordinate of `su2ToSphere g` in terms of `g 0 0`. -/
theorem su2ToSphere_coord_two (g : TauCeti.SU2) :
    (su2ToSphere g : EuclideanSpace ℝ (Fin 3)) 2 = 2 * Complex.normSq (g.1 0 0) - 1 := by
  have h2 := congrArg (fun v : Fin 3 → ℝ ↦ v 2)
    (TauCeti.pauliRotation_mulVec_single_two
      (U := Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g))
  simpa [coe_su2ToSphere, TauCeti.SU2.coe_toSO3] using h2

theorem su2ToSphere_torusHom (g : TauCeti.SU2) (z : Circle) :
    su2ToSphere (g * TauCeti.SU2.torusHom z) = su2ToSphere g := by
  rw [su2ToSphere_mul]
  congr 1
  apply Subtype.ext
  ext i
  simp only [coe_su2ToSphere, TauCeti.SU2.coe_toSO3_torusHom, coe_northPole,
    EuclideanSpace.single]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem su2ToSphere_eq_iff (g h : TauCeti.SU2) :
    su2ToSphere g = su2ToSphere h ↔ ∃ z : Circle, h = g * TauCeti.SU2.torusHom z := by
  constructor
  · intro heq
    set u : TauCeti.SU2 := g⁻¹ * h
    have hu_pole : su2ToSphere u = northPole := by
      rw [show u = g⁻¹ * h from rfl, su2ToSphere_mul, ← heq, ← su2ToSphere_mul, inv_mul_cancel,
        su2ToSphere_one]
    have hcoord := su2ToSphere_coord_two u
    rw [hu_pole, coe_northPole] at hcoord
    have hsingle : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp 2 = 1 := by simp
    rw [hsingle] at hcoord
    have hn00 : Complex.normSq (u.1 0 0) = 1 := by linarith
    have hunit : (u.1)ᴴ * u.1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup u.2)
    have hunit' : u.1 * (u.1)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup u.2)
    have hdet : u.1.det = 1 := u.2.2
    have h10 : u.1 1 0 = 0 := by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hunit
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fin.sum_univ_two, Complex.add_re, Complex.one_re, RCLike.star_def] at h00
      have hc0 : (starRingEnd ℂ (u.1 0 0) * u.1 0 0).re = Complex.normSq (u.1 0 0) := by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have hc1 : (starRingEnd ℂ (u.1 1 0) * u.1 1 0).re = Complex.normSq (u.1 1 0) := by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [hc0, hc1, hn00] at h00
      exact Complex.normSq_eq_zero.mp (by linarith)
    have h01 : u.1 0 1 = 0 := by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hunit'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fin.sum_univ_two, Complex.add_re, Complex.one_re, RCLike.star_def] at h00
      have hc0 : (u.1 0 0 * starRingEnd ℂ (u.1 0 0)).re = Complex.normSq (u.1 0 0) := by
        rw [Complex.mul_conj, Complex.ofReal_re]
      have hc1 : (u.1 0 1 * starRingEnd ℂ (u.1 0 1)).re = Complex.normSq (u.1 0 1) := by
        rw [Complex.mul_conj, Complex.ofReal_re]
      rw [hc0, hc1, hn00] at h00
      exact Complex.normSq_eq_zero.mp (by linarith)
    have h11 : u.1 1 1 = starRingEnd ℂ (u.1 0 0) := by
      rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero] at hdet
      have hmul : u.1 0 0 * starRingEnd ℂ (u.1 0 0) = 1 := by
        rw [Complex.mul_conj, hn00]; simp
      have hne : u.1 0 0 ≠ 0 := by
        intro h0; rw [h0, Complex.normSq_zero] at hn00; norm_num at hn00
      exact mul_left_cancel₀ hne (hdet.trans hmul.symm)
    have hnorm00 : ‖u.1 0 0‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        (by rw [one_pow, ← Complex.normSq_eq_norm_sq]; exact hn00)
    let z : Circle := ⟨u.1 0 0, mem_sphere_zero_iff_norm.mpr hnorm00⟩
    have huz : u = TauCeti.SU2.torusHom z := by
      apply Subtype.ext
      ext a b
      rw [TauCeti.SU2.coe_torusHom]
      fin_cases a <;> fin_cases b
      · exact (TauCeti.SU2.torusMatrix_apply_zero_zero z).symm
      · change u.1 0 1 = TauCeti.SU2.torusMatrix z 0 1
        rw [h01, TauCeti.SU2.torusMatrix_apply_zero_one]
      · change u.1 1 0 = TauCeti.SU2.torusMatrix z 1 0
        rw [h10, TauCeti.SU2.torusMatrix_apply_one_zero]
      · change u.1 1 1 = TauCeti.SU2.torusMatrix z 1 1
        rw [h11, TauCeti.SU2.torusMatrix_apply_one_one]
        change starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹
        rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    refine ⟨z, ?_⟩
    rw [← huz, mul_inv_cancel_left]
  · rintro ⟨z, rfl⟩
    exact (su2ToSphere_torusHom g z).symm

theorem su2ToSphere_surjective : Function.Surjective su2ToSphere := by
  intro x
  have hnorm : (x.1 0) ^ 2 + (x.1 1) ^ 2 + (x.1 2) ^ 2 = 1 := by
    have hx : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hx
    simpa [Real.norm_eq_abs, sq_abs] using hx
  by_cases hx2 : x.1 2 = -1
  · have hx0 : x.1 0 = 0 := by nlinarith
    have hx1 : x.1 1 = 0 := by nlinarith
    let g : TauCeti.SU2 := ⟨!![(0 : ℂ), -1; 1, 0], by
      refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
      · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.det_fin_two]⟩
    refine ⟨g, Subtype.ext ?_⟩
    ext i
    have hrot := congrArg (fun v : Fin 3 → ℝ ↦ v i)
      (TauCeti.pauliRotation_mulVec_single_two
        (U := Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g))
    simp only [coe_su2ToSphere, TauCeti.SU2.coe_toSO3]
    rw [hrot]
    fin_cases i <;> simp [g, hx0, hx1, hx2]
  · have hpos : 0 < (1 + x.1 2) / 2 := by
      have hge : -1 ≤ x.1 2 := by nlinarith
      have hgt : -1 < x.1 2 := lt_of_le_of_ne hge (Ne.symm hx2)
      linarith
    let r : ℝ := Real.sqrt ((1 + x.1 2) / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = (1 + x.1 2) / 2 := Real.sq_sqrt hpos.le
    let a : ℂ := (r : ℂ)
    let b : ℂ := ⟨x.1 0 / (2 * r), x.1 1 / (2 * r)⟩
    have hnorm_a : Complex.normSq a = (1 + x.1 2) / 2 := by
      simp [a, Complex.normSq_ofReal, ← sq, hr_sq]
    have hnorm_b : Complex.normSq b = (1 - x.1 2) / 2 := by
      simp only [b, Complex.normSq_mk]
      have hne : 2 * r ≠ 0 := by positivity
      field_simp [hne]
      nlinarith [hr_sq, hnorm]
    have hab : Complex.normSq a + Complex.normSq b = 1 := by linarith
    have hab_c : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, hab, Complex.ofReal_one]
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![a, -starRingEnd ℂ b; b, starRingEnd ℂ a]
    have hM_unit : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
      · simpa [mul_comm] using hab_c
      · ring
      · ring
      · simpa [mul_comm, add_comm] using hab_c
    have hM_det : M.det = 1 := by
      simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      simpa [mul_comm] using hab_c
    let g : TauCeti.SU2 := ⟨M, hM_unit, hM_det⟩
    have hg00 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = a := rfl
    have hg10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = b := rfl
    refine ⟨g, Subtype.ext ?_⟩
    ext i
    have hrot := congrArg (fun v : Fin 3 → ℝ ↦ v i)
      (TauCeti.pauliRotation_mulVec_single_two
        (U := Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g))
    simp only [coe_su2ToSphere, TauCeti.SU2.coe_toSO3]
    rw [hrot]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    fin_cases i
    · change 2 * ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
        starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)).re = x.1 0
      rw [hg00, hg10]
      simp only [a, b, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      field_simp [hr_ne]
    · change 2 * ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
        starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)).im = x.1 1
      rw [hg00, hg10]
      simp only [a, b, Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add]
      field_simp [hr_ne]
    · change 2 * Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) - 1 = x.1 2
      rw [hg00, hnorm_a]
      linarith

theorem isQuotientMap_su2ToSphere : Topology.IsQuotientMap su2ToSphere :=
  (continuous_su2ToSphere.isClosedMap).isQuotientMap continuous_su2ToSphere su2ToSphere_surjective

/-- The orbit map `su2ToSphere : SU(2) → S²` pushes normalized Haar measure on `SU(2)` forward
to the normalized uniform probability measure `sphereMeasure` on `S²`. -/
theorem measurePreserving_su2ToSphere :
    MeasurePreserving su2ToSphere (TauCeti.haarProb TauCeti.SU2) sphereMeasure := by
  refine ⟨continuous_su2ToSphere.measurable, ?_⟩
  ext s hs
  let F : TauCeti.SU2 × SphereSpace → ℝ≥0∞ :=
    fun p ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (su2SphereAct p.1 p.2)
  have hF_meas : Measurable F :=
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp continuous_su2SphereAct.measurable
  have hL : ∫⁻ g, ∫⁻ x, F (g, x) ∂sphereMeasure ∂TauCeti.haarProb TauCeti.SU2 =
      sphereMeasure s := by
    have hinner (g : TauCeti.SU2) :
        ∫⁻ x, F (g, x) ∂sphereMeasure = sphereMeasure s := by
      have hmp := measurePreserving_su2SphereAct g
      have h1 := hmp.lintegral_comp ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs)
      simpa [F, lintegral_indicator hs] using h1
    simp_rw [hinner]
    simp
  have hR : ∫⁻ x, ∫⁻ g, F (g, x) ∂TauCeti.haarProb TauCeti.SU2 ∂sphereMeasure =
      ((TauCeti.haarProb TauCeti.SU2).map su2ToSphere) s := by
    have hinner (x : SphereSpace) :
        ∫⁻ g, F (g, x) ∂TauCeti.haarProb TauCeti.SU2 =
          ((TauCeti.haarProb TauCeti.SU2).map su2ToSphere) s := by
      obtain ⟨h, rfl⟩ := su2ToSphere_surjective x
      have heq : (fun g : TauCeti.SU2 ↦ F (g, su2ToSphere h)) =
          fun g ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (su2ToSphere (g * h)) := by
        funext g; simp [F, su2ToSphere_mul]
      rw [heq, MeasureTheory.lintegral_mul_right_eq_self
        (fun g ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (su2ToSphere g)) h]
      have hmap := MeasureTheory.lintegral_map (μ := TauCeti.haarProb TauCeti.SU2)
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs) continuous_su2ToSphere.measurable
      simpa [lintegral_indicator hs] using hmap.symm
    simp_rw [hinner]
    simp
  rw [← hR, ← hL]
  exact (MeasureTheory.lintegral_lintegral_swap hF_meas.aemeasurable).symm

theorem integral_sphereMeasure_eq_haar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SphereSpace → E} (hf : Continuous f) :
    ∫ x, f x ∂sphereMeasure = ∫ g, f (su2ToSphere g) ∂TauCeti.haarProb TauCeti.SU2 := by
  rw [← measurePreserving_su2ToSphere.map_eq,
    MeasureTheory.integral_map continuous_su2ToSphere.measurable.aemeasurable
      hf.aestronglyMeasurable]

end OrbitMap

/-! ### 2. Highest-Weight Projection and Schur Resolution of the Identity -/

section HighestWeightProjection

/-- Highest-weight unit vector `v₀ = e_d ∈ FuzzyV d = ℂ^{d+1}`. -/
def highestWeightVec (d : ℕ) : FuzzyV d :=
  EuclideanSpace.single (Fin.last d) 1

theorem highestWeightVec_eq_coherentVec (d : ℕ) :
    highestWeightVec d = coherentVec d ![1, 0] := by
  ext i
  by_cases hi : i = Fin.last d
  · subst hi
    simp [highestWeightVec, coherentVec_apply]
  · have hlt : (i : ℕ) < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
      (fun h ↦ hi (Fin.ext h))
    have hne : d - (i : ℕ) ≠ 0 := by omega
    simp [highestWeightVec, coherentVec_apply, EuclideanSpace.single, hi, zero_pow hne]

@[simp]
theorem norm_highestWeightVec (d : ℕ) : ‖highestWeightVec d‖ = 1 := by
  simp [highestWeightVec]

theorem inner_highestWeightVec_fuzzyRep (d : ℕ) (g : TauCeti.SU2) :
    ⟪highestWeightVec d, fuzzyRep d g (highestWeightVec d)⟫_ℂ = (g.1 0 0) ^ d := by
  rw [highestWeightVec_eq_coherentVec, fuzzyRep_coherentVec, inner_coherentVec]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Rank-one projection `P = |v₀⟩⟨v₀|` onto the highest-weight vector of `FuzzyV d`. -/
def highestWeightProj (d : ℕ) : FuzzyV d →L[ℂ] FuzzyV d :=
  InnerProductSpace.rankOne ℂ (highestWeightVec d) (highestWeightVec d)

@[simp]
theorem highestWeightProj_apply (d : ℕ) (v : FuzzyV d) :
    highestWeightProj d v = ⟪highestWeightVec d, v⟫_ℂ • highestWeightVec d := by
  simp [highestWeightProj, InnerProductSpace.rankOne_apply]

theorem highestWeightProj_adjoint (d : ℕ) :
    ContinuousLinearMap.adjoint (highestWeightProj d) = highestWeightProj d := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (highestWeightProj d)
    (highestWeightProj d)).mpr fun u v ↦ ?_).symm
  simp only [highestWeightProj_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

theorem highestWeightProj_mul_self (d : ℕ) :
    highestWeightProj d * highestWeightProj d = highestWeightProj d := by
  ext v i
  simp [ContinuousLinearMap.mul_def]

theorem highestWeightProj_nonneg (d : ℕ) : 0 ≤ highestWeightProj d := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have h : ⟪highestWeightProj d v, v⟫_ℂ = ((‖⟪highestWeightVec d, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [highestWeightProj_apply, inner_smul_left, Complex.conj_mul']
    push_cast
    rfl
  rw [h]
  exact ⟨rfl, sq_nonneg _⟩

private lemma trace_mul_rankOne_self (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) (u : FuzzyV d) :
    LinearMap.trace ℂ (FuzzyV d)
        ((T * InnerProductSpace.rankOne ℂ u u : FuzzyV d →L[ℂ] FuzzyV d) :
          FuzzyV d →ₗ[ℂ] FuzzyV d) =
      ⟪u, T u⟫_ℂ := by
  rw [trace_fuzzyCLM_eq_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fuzzyMatEquiv_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    InnerProductSpace.rankOne_apply, map_smul, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, one_mul, RCLike.inner_apply, mul_comm]

theorem trace_highestWeightProj (d : ℕ) :
    LinearMap.trace ℂ (FuzzyV d) (highestWeightProj d : FuzzyV d →ₗ[ℂ] FuzzyV d) = 1 := by
  have h := trace_mul_rankOne_self d 1 (highestWeightVec d)
  rw [one_mul] at h
  rw [highestWeightProj, h, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    norm_highestWeightVec]
  simp

theorem fuzzyConjugation_highestWeightProj (d : ℕ) (g : TauCeti.SU2) :
    fuzzyConjugation d g (highestWeightProj d) =
      InnerProductSpace.rankOne ℂ (fuzzyRep d g (highestWeightVec d))
        (fuzzyRep d g (highestWeightVec d)) := by
  ext v i
  rw [fuzzyConjugation_apply, highestWeightProj_apply, map_smul,
    InnerProductSpace.rankOne_apply, ← fuzzyRep_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem fuzzyConjugation_highestWeightProj_torusHom (d : ℕ) (z : Circle) :
    fuzzyConjugation d (TauCeti.SU2.torusHom z) (highestWeightProj d) = highestWeightProj d := by
  rw [fuzzyConjugation_highestWeightProj]
  ext v i
  rw [InnerProductSpace.rankOne_apply, highestWeightProj_apply, highestWeightVec,
    fuzzyRep_torusHom_single, inner_smul_left, smul_smul]
  have hunit : starRingEnd ℂ ((z : ℂ) ^ TauCeti.SU2.weight d (Fin.last d)) *
      ((z : ℂ) ^ TauCeti.SU2.weight d (Fin.last d)) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zpow, Circle.norm_coe,
      one_zpow, one_pow, Complex.ofReal_one]
  have hcoeff : starRingEnd ℂ ((z : ℂ) ^ TauCeti.SU2.weight d (Fin.last d)) *
      ⟪EuclideanSpace.single (Fin.last d) (1 : ℂ), v⟫_ℂ *
      ((z : ℂ) ^ TauCeti.SU2.weight d (Fin.last d)) =
      ⟪EuclideanSpace.single (Fin.last d) (1 : ℂ), v⟫_ℂ := by
    rw [mul_right_comm, hunit, one_mul]
  rw [hcoeff]

theorem trace_mul_fuzzyConjugation_highestWeightProj (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d)
    (g : TauCeti.SU2) :
    LinearMap.trace ℂ (FuzzyV d)
        ((T * fuzzyConjugation d g (highestWeightProj d) : FuzzyV d →L[ℂ] FuzzyV d) :
          FuzzyV d →ₗ[ℂ] FuzzyV d) =
      ⟪fuzzyRep d g (highestWeightVec d), T (fuzzyRep d g (highestWeightVec d))⟫_ℂ := by
  rw [fuzzyConjugation_highestWeightProj, trace_mul_rankOne_self]

/-- **Schur resolution of the identity**: `(d + 1) ∫_{SU(2)} α_g(P) dg = 1`. -/
theorem schur_resolution_identity (d : ℕ) :
    ((d + 1 : ℂ) • ∫ g, fuzzyConjugation d g (highestWeightProj d)
      ∂TauCeti.haarProb TauCeti.SU2) = 1 := by
  have havg := ContRepresentation.averageOperator_eq_finrank_inv_mul_trace_smul_id
    (fuzzyRep d) (continuous_fuzzyRep d) (isIrreducible_fuzzyRep d) (highestWeightProj d)
  have hdim : (Module.finrank ℂ (FuzzyV d) : ℂ) = (d + 1 : ℂ) := by
    rw [finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]
  rw [hdim, trace_highestWeightProj, mul_one] at havg
  have hint : Integrable (fun g : TauCeti.SU2 ↦ fuzzyConjugation d g (highestWeightProj d))
      (TauCeti.haarProb TauCeti.SU2) :=
    (continuous_fuzzyConjugation d (highestWeightProj d)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq_avg : ∫ g, fuzzyConjugation d g (highestWeightProj d) ∂TauCeti.haarProb TauCeti.SU2 =
      ContRepresentation.averageOperator (fuzzyRep d) (continuous_fuzzyRep d)
        (fuzzyRep d) (continuous_fuzzyRep d) (highestWeightProj d) := by
    ext v i
    have h2 : (∫ g, fuzzyConjugation d g (highestWeightProj d) ∂TauCeti.haarProb TauCeti.SU2) v =
        ∫ g, fuzzyConjugation d g (highestWeightProj d) v ∂TauCeti.haarProb TauCeti.SU2 :=
      ContinuousLinearMap.integral_apply hint v
    rw [h2, ContRepresentation.averageOperator_apply]
    have hinv := MeasureTheory.integral_inv_eq_self
      (fun g : TauCeti.SU2 ↦ fuzzyConjugation d g (highestWeightProj d) v)
      (TauCeti.haarProb TauCeti.SU2)
    rw [← hinv]
    simp only [fuzzyConjugation_apply, inv_inv]
  rw [heq_avg, havg, smul_smul]
  have hne : (d + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  rw [mul_inv_cancel₀ hne, one_smul]
  rfl

theorem integral_norm_sq_inner_highestWeight (d : ℕ) (v : FuzzyV d) :
    (d + 1 : ℝ) * ∫ g, ‖⟪fuzzyRep d g (highestWeightVec d), v⟫_ℂ‖ ^ 2
        ∂TauCeti.haarProb TauCeti.SU2 = ‖v‖ ^ 2 := by
  have hres := congrArg (fun L : FuzzyV d →L[ℂ] FuzzyV d ↦ (⟪v, L v⟫_ℂ).re)
    (schur_resolution_identity d)
  have hint : Integrable (fun g : TauCeti.SU2 ↦ fuzzyConjugation d g (highestWeightProj d))
      (TauCeti.haarProb TauCeti.SU2) :=
    (continuous_fuzzyConjugation d (highestWeightProj d)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinner : ⟪v, ((d + 1 : ℂ) •
      ∫ g, fuzzyConjugation d g (highestWeightProj d) ∂TauCeti.haarProb TauCeti.SU2) v⟫_ℂ =
      (d + 1 : ℂ) * ∫ g, ((‖⟪fuzzyRep d g (highestWeightVec d), v⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
        ∂TauCeti.haarProb TauCeti.SU2 := by
    rw [smul_apply, inner_smul_right, ContinuousLinearMap.integral_apply hint v]
    congr 1
    let φ : FuzzyV d →L[ℂ] ℂ := innerSL ℂ v
    have hint_v : Integrable (fun g : TauCeti.SU2 ↦ fuzzyConjugation d g (highestWeightProj d) v)
        (TauCeti.haarProb TauCeti.SU2) :=
      ((continuous_fuzzyConjugation d (highestWeightProj d)).clm_apply
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomm := ContinuousLinearMap.integral_comp_comm φ hint_v
    change φ (∫ g, fuzzyConjugation d g (highestWeightProj d) v ∂TauCeti.haarProb TauCeti.SU2) = _
    rw [← hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    simp only [φ, innerSL_apply_apply, fuzzyConjugation_highestWeightProj,
      InnerProductSpace.rankOne_apply, inner_smul_right]
    rw [← inner_conj_symm v (fuzzyRep d g (highestWeightVec d)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [hinner, integral_complex_ofReal, one_apply_eq_self,
    show (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) v] at hres
  have hd : ((d + 1 : ℂ) *
      ((∫ g, ‖⟪fuzzyRep d g (highestWeightVec d), v⟫_ℂ‖ ^ 2 ∂TauCeti.haarProb TauCeti.SU2 : ℝ) :
        ℂ)).re = (d + 1 : ℝ) *
      ∫ g, ‖⟪fuzzyRep d g (highestWeightVec d), v⟫_ℂ‖ ^ 2 ∂TauCeti.haarProb TauCeti.SU2 := by
    norm_cast
  rw [← hd]
  exact hres

end HighestWeightProjection

end

end Papers.arxiv_2005_08544
