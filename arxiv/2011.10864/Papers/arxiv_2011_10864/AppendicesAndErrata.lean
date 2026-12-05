module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip J. Morrison, Yoshifumi Kimura, "A
   Hamiltonian description of finite-time singularity in Euler's fluid equations",
   arXiv:2011.10864 (v2), https://arxiv.org/abs/2011.10864. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10864.HamiltonianBracket
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Analysis.PlanarHamiltonian.Quadrature

/-!
# Appendices A–C and Compiled Errata Counterexamples

Formalization of Appendix A (non-Hamiltonian spectrum at `κ = 0`), Appendix B (the Leray
reduced Hamiltonian, 2D bracket, canonical coordinates, repaired quadrature, and Leray scaling),
Appendix C (`κ` as a clock, repaired clock ODEs, quadratures, and incomplete-gamma / `erf`
evaluation), and genuine-carrier counterexamples and repairs for all seven compiled errata in
`arXiv:2011.10864v2` under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2011_10864

open Filter Manifold MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Manifold Matrix Topology

private lemma eq_const_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : ∀ t ∈ I, HasDerivWithinAt f 0 I t) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    f t = f t₀ := by
  simpa [sub_eq_zero] using hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf
    (fun _ _ ↦ by norm_num) ht₀ ht

private lemma hasDerivAt_integral_on {f : ℝ → ℝ} {S : Set ℝ}
    (hSo : IsOpen S) (hSc : Convex ℝ S) (hf : ContinuousOn f S) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) : HasDerivAt (fun x ↦ ∫ t in a..x, f t) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (hSc.ordConnected.uIcc_subset ha hb)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter hSo b hb) (hf.continuousAt (hSo.mem_nhds hb))

private lemma hasDerivWithinAt_invFunOn_of_pos {f f' : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : ∀ t ∈ I, HasDerivWithinAt f (f' t) I t) (hpos : ∀ t ∈ I, 0 < f' t) :
    StrictMonoOn f I ∧ Convex ℝ (f '' I) ∧ ∀ k ∈ f '' I, HasDerivWithinAt
      (Function.invFunOn f I) ((f' (Function.invFunOn f I k))⁻¹) (f '' I) k := by
  have hcont : ContinuousOn f I := fun t ht ↦ (hf t ht).continuousWithinAt
  have hmono : StrictMonoOn f I := strictMonoOn_of_deriv_pos hI hcont fun t ht ↦ by
    rw [((hf t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
    exact hpos t (interior_subset ht)
  refine ⟨hmono, (hI.isPreconnected.image f hcont).convex, fun k hk ↦ ?_⟩
  let τ := Function.invFunOn f I
  have hten := (ODE.strictMono_inv_continuousOn hmono (fun _ ↦ Function.invFunOn_mem)
    (fun _ ↦ Function.invFunOn_eq) hI k hk).tendsto_nhdsWithin fun _ ↦ Function.invFunOn_mem
  let e' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (f' (τ k)) (hpos (τ k) (Function.invFunOn_mem hk)).ne')
  exact ((((show ContinuousLinearMap.toSpanSingleton ℝ (f' (τ k)) = (e' : ℝ →L[ℝ] ℝ) by
    ext; simp [e', mul_comm]) ▸ (hf (τ k) (Function.invFunOn_mem hk)).hasFDerivWithinAt
    ).of_local_left_inverse hten hk (eventually_nhdsWithin_of_forall
      fun _ ↦ Function.invFunOn_eq)).hasDerivWithinAt).congr_deriv (by simp [e', τ])

/-! ### Appendix A: Non-Hamiltonian spectrum -/

section NonHamiltonianSpectrum

/-- At the `κ = 0` locus, the Poisson vector `mkPoissonV α β₁` vanishes identically. -/
theorem mkPoissonV_eq_zero_of_kappa_zero {α β₁ : ℝ} {z : mkPhaseOpen}
    (hκ : (z : EuclideanSpace ℝ (Fin 3)) 2 = 0) : mkPoissonV α β₁ z = 0 := by
  ext i; rw [mkPoissonV_apply, hκ]; fin_cases i <;> simp

/-- At `κ = 0`, the characteristic distribution of `mkPoissonBracket α β₁` is `⊥` (rank `0`). -/
theorem characteristicDist_mkPoissonBracket_kappa_zero {α β₁ : ℝ} {z : mkPhaseOpen}
    (hκ : (z : EuclideanSpace ℝ (Fin 3)) 2 = 0) :
    (isPoissonBracket_mkPoissonBracket α β₁).characteristicDist z = ⊥ ∧
      Module.finrank ℝ ((isPoissonBracket_mkPoissonBracket α β₁).characteristicDist z) = 0 := by
  have hbot : (isPoissonBracket_mkPoissonBracket α β₁).characteristicDist z = ⊥ :=
    (show ∀ (B : _ →ₗ[ℝ] _ →ₗ[ℝ] _) (hB : B.IsPoissonBracket),
        B = EuclideanSpace.crossBracket mkPhaseOpen (mkPoissonV α β₁) →
        hB.characteristicDist z = ⊥ by
      rintro _ hB rfl
      exact EuclideanSpace.characteristicDist_crossBracket_eq_bot hB
        (mkPoissonV_eq_zero_of_kappa_zero hκ)) _ _ (mkPoissonBracket_def α β₁)
  exact ⟨hbot, by rw [hbot, finrank_bot]⟩

/-- For `0 < α < π / 2` and `κ ≠ 0`, the characteristic distribution has rank `2`. -/
theorem finrank_characteristicDist_mkPoissonBracket_kappa_ne_zero {α β₁ : ℝ}
    (hα : 0 < α ∧ α < Real.pi / 2) {z : mkPhaseOpen}
    (hκ : (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0) :
    Module.finrank ℝ ((isPoissonBracket_mkPoissonBracket α β₁).characteristicDist z) = 2 :=
  finrank_characteristicDist_mkPoissonBracket (c₂_pos hα).ne' hκ

/-- Every point on the `κ = 0` plane is an equilibrium of `mkVectorField α β₁`. -/
theorem mkVectorField_eq_zero_of_kappa_zero {α β₁ : ℝ} {z : mkPhaseOpen}
    (hκ : (z : EuclideanSpace ℝ (Fin 3)) 2 = 0) : mkVectorField α β₁ z = 0 := by
  ext i; rw [mkVectorField_apply, hκ]; fin_cases i <;> simp

/-- For `0 < α < π / 2`, the equilibria of `mkVectorField α β₁` are precisely `κ = 0`. -/
theorem mkVectorField_eq_zero_iff {α β₁ : ℝ} (hα : 0 < α ∧ α < Real.pi / 2) (z : mkPhaseOpen) :
    mkVectorField α β₁ z = 0 ↔ (z : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
  refine ⟨fun hz ↦ ?_, mkVectorField_eq_zero_of_kappa_zero⟩
  have h2 := congrFun hz 2; rw [mkVectorField_apply] at h2
  simp only [Matrix.cons_val_two, Pi.zero_apply] at h2
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left (c₁_pos hα).ne')).resolve_right
    (pow_ne_zero 2 ((mem_mkPhaseOpen_iff _).mp z.2).2.ne')

/-- Ambient Moffatt–Kimura vector field on `EuclideanSpace ℝ (Fin 3)`. -/
def mkRawVectorField (α β₁ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  ![-(c₂ α / 2) * (w 2 * w 0 / w 1), -c₂ α * w 2 * mkLambda β₁ (w 0) (w 1),
    c₁ α * (w 2 / w 1 ^ 2)]
/-- Definitional formula for `mkRawVectorField`. -/
theorem mkRawVectorField_def (α β₁ : ℝ) : mkRawVectorField α β₁ =
    fun w : EuclideanSpace ℝ (Fin 3) ↦ ![-(c₂ α / 2) * (w 2 * w 0 / w 1),
      -c₂ α * w 2 * mkLambda β₁ (w 0) (w 1), c₁ α * (w 2 / w 1 ^ 2)] := by rfl
/-- Pointwise evaluation formula for `mkRawVectorField`. -/
@[simp, grind =] theorem mkRawVectorField_apply (α β₁ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    mkRawVectorField α β₁ w = ![-(c₂ α / 2) * (w 2 * w 0 / w 1),
      -c₂ α * w 2 * mkLambda β₁ (w 0) (w 1), c₁ α * (w 2 / w 1 ^ 2)] := by rfl
/-- On `mkPhaseOpen`, `mkRawVectorField` agrees with `mkVectorField`. -/
theorem mkRawVectorField_coe_eq (α β₁ : ℝ) (z : mkPhaseOpen) :
    mkRawVectorField α β₁ (z : EuclideanSpace ℝ (Fin 3)) = mkVectorField α β₁ z := by
  rw [mkRawVectorField_apply, mkVectorField_apply]

/-- Linearization Jacobian matrix Eq. (A2) at the equilibrium `(δ₀, s₀, 0)`. -/
def mkJacobianMatrix (α β₁ δ₀ s₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, -(c₂ α * δ₀ / (2 * s₀)); 0, 0, -c₂ α * mkLambda β₁ δ₀ s₀; 0, 0, c₁ α / s₀ ^ 2]
/-- Definitional formula for `mkJacobianMatrix`. -/
theorem mkJacobianMatrix_def (α β₁ δ₀ s₀ : ℝ) :
    mkJacobianMatrix α β₁ δ₀ s₀ = !![0, 0, -(c₂ α * δ₀ / (2 * s₀));
      0, 0, -c₂ α * mkLambda β₁ δ₀ s₀; 0, 0, c₁ α / s₀ ^ 2] := by rfl

private lemma hasFDerivAt_euc3Proj (i : Fin 3) (w₀ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) (EuclideanSpace.proj (𝕜 := ℝ) i) w₀ :=
  by simpa only [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma mkJacobianMatrix_mulVec (α β₁ δ₀ s₀ : ℝ) (v : Fin 3 → ℝ) :
    mkJacobianMatrix α β₁ δ₀ s₀ *ᵥ v = ![-(c₂ α * δ₀ / (2 * s₀)) * v 2,
      -c₂ α * mkLambda β₁ δ₀ s₀ * v 2, c₁ α / s₀ ^ 2 * v 2] := by
  ext i
  fin_cases i <;> simp [mkJacobianMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Fréchet derivative of `mkRawVectorField α β₁` at `!₂[δ₀, s₀, 0]` (`0 < δ₀, 0 < s₀`). -/
theorem hasFDerivAt_mkRawVectorField_kappa_zero (α β₁ : ℝ) {δ₀ s₀ : ℝ}
    (hδ : 0 < δ₀) (hs : 0 < s₀) :
    HasFDerivAt (mkRawVectorField α β₁)
      ((mkJacobianMatrix α β₁ δ₀ s₀).mulVecLin.toContinuousLinearMap.comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap) !₂[δ₀, s₀, 0] := by
  let w₀ : EuclideanSpace ℝ (Fin 3) := !₂[δ₀, s₀, 0]
  have hw0 : w₀ 0 = δ₀ := rfl; have hw1 : w₀ 1 = s₀ := rfl; have hw2 : w₀ 2 = 0 := rfl
  have hp (i : Fin 3) := hasFDerivAt_euc3Proj i w₀
  have hinv0 := (hasDerivAt_inv (x := w₀ 0) (hw0 ▸ hδ.ne')).comp_hasFDerivAt w₀ (hp 0)
  have hinv1 := (hasDerivAt_inv (x := w₀ 1) (hw1 ▸ hs.ne')).comp_hasFDerivAt w₀ (hp 1)
  have hinv1_sq := (hasDerivAt_inv (x := w₀ 1 ^ 2)
    (by rw [hw1]; exact (sq_pos_of_pos hs).ne')).comp_hasFDerivAt w₀ ((hp 1).pow 2)
  have hlog := (((Real.hasDerivAt_log (mul_ne_zero hs.ne' (inv_ne_zero hδ.ne'))).add_const
      β₁).comp_hasFDerivAt w₀ ((hp 1).mul hinv0)).congr_of_eventuallyEq
    (f₁ := fun w : EuclideanSpace ℝ (Fin 3) ↦ mkLambda β₁ (w 0) (w 1))
    (Eventually.of_forall fun w ↦ by simp [mkLambda_def, div_eq_mul_inv])
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ -(c₂ α / 2) * (w 2 * w 0 / w 1))
      ((-(c₂ α * δ₀ / (2 * s₀))) • EuclideanSpace.proj (𝕜 := ℝ) 2) w₀ :=
    (((hp 2).mul ((hp 0).mul hinv1)).const_mul (-(c₂ α / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        simp only [Function.comp_apply, Pi.mul_apply, div_eq_mul_inv]; ring)
      |>.congr_fderiv (by ext v; simp [hw0, hw1, hw2, smul_eq_mul]; ring)
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦
      -c₂ α * w 2 * mkLambda β₁ (w 0) (w 1))
      ((-c₂ α * mkLambda β₁ δ₀ s₀) • EuclideanSpace.proj (𝕜 := ℝ) 2) w₀ :=
    (((hp 2).mul hlog).const_mul (-c₂ α)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
      |>.congr_fderiv (by ext v; simp [hw0, hw1, hw2, smul_eq_mul]; ring)
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ c₁ α * (w 2 / w 1 ^ 2))
      ((c₁ α / s₀ ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 2) w₀ :=
    (((hp 2).mul hinv1_sq).const_mul (c₁ α)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        simp only [Function.comp_apply, Pi.mul_apply, div_eq_mul_inv])
      |>.congr_fderiv (by ext v; simp [hw1, hw2, smul_eq_mul, div_eq_mul_inv]; ring)
  refine ((hasFDerivAt_pi (φ' := ![(-(c₂ α * δ₀ / (2 * s₀))) • EuclideanSpace.proj (𝕜 := ℝ) 2,
      (-c₂ α * mkLambda β₁ δ₀ s₀) • EuclideanSpace.proj (𝕜 := ℝ) 2,
      (c₁ α / s₀ ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 2])).mpr fun i ↦ by
    fin_cases i <;> simp only [mkRawVectorField_def]; exacts [h0, h1, h2]).congr_fderiv ?_
  ext v i; fin_cases i <;>
    simp [mkJacobianMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Matrix of `fderiv ℝ (mkRawVectorField α β₁) !₂[δ₀, s₀, 0]` equals `mkJacobianMatrix`. -/
theorem toMatrix_fderiv_mkRawVectorField (α β₁ : ℝ) {δ₀ s₀ : ℝ} (hδ : 0 < δ₀) (hs : 0 < s₀) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Pi.basisFun ℝ (Fin 3))
        (fderiv ℝ (mkRawVectorField α β₁) !₂[δ₀, s₀, 0]).toLinearMap =
      mkJacobianMatrix α β₁ δ₀ s₀ := by
  rw [(hasFDerivAt_mkRawVectorField_kappa_zero α β₁ hδ hs).fderiv]; ext i j
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    OrthonormalBasis.coe_toBasis, Matrix.mulVecLin_apply, mkJacobianMatrix_def,
    EuclideanSpace.basisFun_apply]
  fin_cases i <;> fin_cases j <;> simp [dotProduct, PiLp.single_apply]

/-- Characteristic polynomial Eq. (A3): `X ^ 2 * (X - C (c₁ α / s₀ ^ 2))`. -/
theorem charpoly_mkJacobianMatrix (α β₁ δ₀ s₀ : ℝ) :
    (mkJacobianMatrix α β₁ δ₀ s₀).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (c₁ α / s₀ ^ 2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]; conv_lhs => simp [mkJacobianMatrix_def]
  ring

/-- Eigenvalues (roots of `charpoly`) of `mkJacobianMatrix` are `{0, c₁ α / s₀ ^ 2}`. -/
theorem isRoot_charpoly_mkJacobianMatrix_iff (α β₁ δ₀ s₀ μ : ℝ) :
    (mkJacobianMatrix α β₁ δ₀ s₀).charpoly.IsRoot μ ↔ μ = 0 ∨ μ = c₁ α / s₀ ^ 2 := by
  rw [Polynomial.IsRoot, charpoly_mkJacobianMatrix]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_C, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]

/-- Explicit coordinate-change matrix `P` diagonalizing `mkJacobianMatrix`. -/
def mkJacobianDiagP (α β₁ δ₀ s₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, -(c₂ α * δ₀ / (2 * s₀)) / (c₁ α / s₀ ^ 2);
     0, 1, (-c₂ α * mkLambda β₁ δ₀ s₀) / (c₁ α / s₀ ^ 2); 0, 0, 1]
/-- Definitional formula for `mkJacobianDiagP`. -/
theorem mkJacobianDiagP_def (α β₁ δ₀ s₀ : ℝ) :
    mkJacobianDiagP α β₁ δ₀ s₀ = !![1, 0, -(c₂ α * δ₀ / (2 * s₀)) / (c₁ α / s₀ ^ 2);
      0, 1, (-c₂ α * mkLambda β₁ δ₀ s₀) / (c₁ α / s₀ ^ 2); 0, 0, 1] := by rfl

/-- Explicit diagonalization `P⁻¹ * M * P = diagonal ![0, 0, c₁ α / s₀ ^ 2]`. -/
theorem mkJacobianMatrix_diagonalize {α β₁ δ₀ s₀ : ℝ} (hc₁ : c₁ α ≠ 0) (hs : s₀ ≠ 0) :
    let P := mkJacobianDiagP α β₁ δ₀ s₀
    P⁻¹ * mkJacobianMatrix α β₁ δ₀ s₀ * P = Matrix.diagonal ![0, 0, c₁ α / s₀ ^ 2] := by
  dsimp only; let a := -(c₂ α * δ₀ / (2 * s₀)); let b := -c₂ α * mkLambda β₁ δ₀ s₀
  let L := c₁ α / s₀ ^ 2; have hL : L ≠ 0 := div_ne_zero hc₁ (pow_ne_zero 2 hs)
  let Q : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, -(a / L); 0, 1, -(b / L); 0, 0, 1]
  rw [Matrix.inv_eq_right_inv (show mkJacobianDiagP α β₁ δ₀ s₀ * Q = 1 by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, mkJacobianDiagP_def, Matrix.mul_apply, Fin.sum_univ_three, a, b, L])]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q, mkJacobianDiagP_def, mkJacobianMatrix_def,
    Matrix.mul_apply, Fin.sum_univ_three, a, b, L] <;> field_simp [hL] <;> ring

/-- Exact solution of `z'(t) = M *ᵥ z(t)` with `κ̃(t) = κ̃₀ exp(L t)` and constant `(δ̄, s̄)`. -/
theorem mkLinearSpectrumODE_sol {α β₁ δ₀ s₀ : ℝ} (hc₁ : c₁ α ≠ 0) (hs : s₀ ≠ 0)
    (δtilde₀ stilde₀ κtilde₀ : ℝ) :
    let a := -(c₂ α * δ₀ / (2 * s₀)); let b := -c₂ α * mkLambda β₁ δ₀ s₀; let L := c₁ α / s₀ ^ 2
    let δbar := δtilde₀ - (a / L) * κtilde₀; let sbar := stilde₀ - (b / L) * κtilde₀
    let κtilde := fun t : ℝ ↦ κtilde₀ * Real.exp (L * t)
    let δtilde := fun t : ℝ ↦ δbar + (a / L) * κtilde t
    let stilde := fun t : ℝ ↦ sbar + (b / L) * κtilde t
    ![δtilde 0, stilde 0, κtilde 0] = ![δtilde₀, stilde₀, κtilde₀] ∧
      ∀ t : ℝ, HasDerivAt (fun u ↦ ![δtilde u, stilde u, κtilde u])
        (mkJacobianMatrix α β₁ δ₀ s₀ *ᵥ ![δtilde t, stilde t, κtilde t]) t := by
  intro a b L δbar sbar κtilde δtilde stilde
  have hL : L ≠ 0 := div_ne_zero hc₁ (pow_ne_zero 2 hs)
  refine ⟨by ext i; fin_cases i <;> simp [δtilde, stilde, κtilde, δbar, sbar], fun t ↦ ?_⟩
  have hk : HasDerivAt κtilde (L * κtilde t) t :=
    (((hasDerivAt_id t).const_mul L).exp.const_mul κtilde₀).congr_deriv (by simp [κtilde]; ring)
  rw [mkJacobianMatrix_mulVec]; refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
  · exact ((hk.const_mul (a / L)).const_add δbar).congr_deriv (by dsimp [a, L]; field_simp [hL])
  · exact ((hk.const_mul (b / L)).const_add sbar).congr_deriv (by dsimp [b, L]; field_simp [hL])
  · exact hk.congr_deriv (by dsimp [L])

/-- Every solution `v` of `v'(t) = M *ᵥ v(t)` has constant `δ̄, s̄` and `κ̃(t) = κ̃₀ exp(L t)`. -/
theorem mkLinearSpectrumODE_invariants {α β₁ δ₀ s₀ : ℝ} (hc₁ : c₁ α ≠ 0) (hs : s₀ ≠ 0)
    {v : ℝ → Fin 3 → ℝ}
    (hv : ∀ t : ℝ, HasDerivAt v (mkJacobianMatrix α β₁ δ₀ s₀ *ᵥ v t) t) (t : ℝ) :
    let a := -(c₂ α * δ₀ / (2 * s₀)); let b := -c₂ α * mkLambda β₁ δ₀ s₀; let L := c₁ α / s₀ ^ 2
    v t 0 - (a / L) * v t 2 = v 0 0 - (a / L) * v 0 2 ∧
      v t 1 - (b / L) * v t 2 = v 0 1 - (b / L) * v 0 2 ∧ v t 2 = v 0 2 * Real.exp (L * t) := by
  intro a b L; have hL : L ≠ 0 := div_ne_zero hc₁ (pow_ne_zero 2 hs)
  have hcomp (i : Fin 3) (u : ℝ) : HasDerivAt (fun r ↦ v r i)
      ((mkJacobianMatrix α β₁ δ₀ s₀ *ᵥ v u) i) u := (hasDerivAt_pi.mp (hv u)) i
  have hconst (r : ℝ → ℝ) (hd : ∀ u : ℝ, HasDerivAt r 0 u) : r t = r 0 :=
    eq_const_of_hasDerivWithinAt_zero convex_univ (fun u _ ↦ (hd u).hasDerivWithinAt) ⟨⟩ ⟨⟩
  have h2eq := hconst (fun r ↦ v r 2 * Real.exp (-L * r)) fun u ↦ (((hcomp 2 u).mul
    ((hasDerivAt_id u).const_mul (-L)).exp).congr_deriv
      (by simp [mkJacobianMatrix_mulVec, L]; ring))
  refine ⟨hconst _ fun u ↦ ((hcomp 0 u).sub ((hcomp 2 u).const_mul (a / L))).congr_deriv
      (by simp [mkJacobianMatrix_mulVec, a, L]; field_simp [hL]; ring),
    hconst _ fun u ↦ ((hcomp 1 u).sub ((hcomp 2 u).const_mul (b / L))).congr_deriv
      (by simp [mkJacobianMatrix_mulVec, b, L]; field_simp [hL]; ring),
    by simpa [mul_assoc, ← Real.exp_add] using congrArg (· * Real.exp (L * t)) h2eq⟩

end NonHamiltonianSpectrum

/-! ### Appendix B: The Leray Hamiltonian -/

section LerayHamiltonian

/-- Near-singularity reduced MK system Eqs. (B1)–(B2) (`r = mkCriticalX β₁`). -/
def IsReducedMKSolution (α β₁ ε : ℝ) (δ κ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, 0 < δ t ∧
    HasDerivWithinAt δ (-(c₂ α / (2 * mkCriticalX β₁)) * κ t + ε / (2 * δ t)) I t ∧
    HasDerivWithinAt κ (c₁ α / mkCriticalX β₁ ^ 2 * (κ t / δ t ^ 2)) I t
/-- Definitional expansion of `IsReducedMKSolution`. -/
theorem isReducedMKSolution_def : IsReducedMKSolution = fun α β₁ ε δ κ I ↦ ∀ t ∈ I, 0 < δ t ∧
    HasDerivWithinAt δ (-(c₂ α / (2 * mkCriticalX β₁)) * κ t + ε / (2 * δ t)) I t ∧
    HasDerivWithinAt κ (c₁ α / mkCriticalX β₁ ^ 2 * (κ t / δ t ^ 2)) I t := by rfl
/-- Pointwise characterization of `IsReducedMKSolution`. -/
@[simp, grind =] theorem isReducedMKSolution_iff (α β₁ ε : ℝ) (δ κ : ℝ → ℝ) (I : Set ℝ) :
    IsReducedMKSolution α β₁ ε δ κ I ↔ ∀ t ∈ I, 0 < δ t ∧
      HasDerivWithinAt δ (-(c₂ α / (2 * mkCriticalX β₁)) * κ t + ε / (2 * δ t)) I t ∧
      HasDerivWithinAt κ (c₁ α / mkCriticalX β₁ ^ 2 * (κ t / δ t ^ 2)) I t := by rfl
/-- Positivity of `δ t` along a reduced MK solution. -/
theorem IsReducedMKSolution.delta_pos {α β₁ ε : ℝ} {δ κ : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsReducedMKSolution α β₁ ε δ κ I) {t : ℝ} (ht : t ∈ I) : 0 < δ t :=
  ((isReducedMKSolution_iff α β₁ ε δ κ I).mp hsol t ht).1
/-- `δ` ODE equation along a reduced MK solution. -/
theorem IsReducedMKSolution.hasDerivWithinAt_delta {α β₁ ε : ℝ} {δ κ : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsReducedMKSolution α β₁ ε δ κ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt δ (-(c₂ α / (2 * mkCriticalX β₁)) * κ t + ε / (2 * δ t)) I t :=
  ((isReducedMKSolution_iff α β₁ ε δ κ I).mp hsol t ht).2.1
/-- `κ` ODE equation along a reduced MK solution. -/
theorem IsReducedMKSolution.hasDerivWithinAt_kappa {α β₁ ε : ℝ} {δ κ : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsReducedMKSolution α β₁ ε δ κ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt κ (c₁ α / mkCriticalX β₁ ^ 2 * (κ t / δ t ^ 2)) I t :=
  ((isReducedMKSolution_iff α β₁ ε δ κ I).mp hsol t ht).2.2

/-- Reduced Leray Casimir Eq. (B3): `c₂ α / 2 * κ - c₁ α / (mkCriticalX β₁ * δ)`. -/
def lerayCasimir (α β₁ δ κ : ℝ) : ℝ := c₂ α / 2 * κ - c₁ α / (mkCriticalX β₁ * δ)
/-- Definitional formula for `lerayCasimir`. -/
theorem lerayCasimir_def (α β₁ δ κ : ℝ) :
    lerayCasimir α β₁ δ κ = c₂ α / 2 * κ - c₁ α / (mkCriticalX β₁ * δ) := by rfl

/-- Differential conservation of `lerayCasimir` along inviscid (`ε = 0`) reduced solutions. -/
theorem IsReducedMKSolution.hasDerivWithinAt_lerayCasimir {α β₁ : ℝ} {δ κ : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsReducedMKSolution α β₁ 0 δ κ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun u ↦ lerayCasimir α β₁ (δ u) (κ u)) 0 I t := by
  have hδ := (hsol.delta_pos ht).ne'; have hr := (mkCriticalX_pos β₁).ne'
  refine (((hsol.hasDerivWithinAt_kappa ht).const_mul (c₂ α / 2)).sub
    ((((hsol.hasDerivWithinAt_delta ht).const_mul (mkCriticalX β₁)).inv
      (mul_ne_zero hr hδ)).const_mul (c₁ α))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [lerayCasimir_def, div_eq_mul_inv])
    (by simp [lerayCasimir_def, div_eq_mul_inv]) |>.congr_deriv (by field_simp [hr, hδ]; ring)

/-- Constancy of `lerayCasimir` along inviscid (`ε = 0`) reduced solutions on convex sets. -/
theorem IsReducedMKSolution.lerayCasimir_eq_const {α β₁ : ℝ} {δ κ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hsol : IsReducedMKSolution α β₁ 0 δ κ I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    lerayCasimir α β₁ (δ t) (κ t) = lerayCasimir α β₁ (δ t₀) (κ t₀) :=
  eq_const_of_hasDerivWithinAt_zero hI (fun _ hu ↦ hsol.hasDerivWithinAt_lerayCasimir hu) ht₀ ht

/-- Along `s = mkCriticalX β₁ * δ`, `mkCasimir` equals `lerayCasimir` exactly. -/
theorem mkCasimir_critical_eq_lerayCasimir (α β₁ : ℝ) {δ : ℝ} (κ : ℝ) (hδ : 0 < δ) :
    mkCasimir α β₁ δ (mkCriticalX β₁ * δ) κ = lerayCasimir α β₁ δ κ := by
  rw [mkCasimir_def, mul_div_cancel_right₀ _ hδ.ne', mkCasimirLambda_def, mkCriticalX_def,
    Real.log_exp, lerayCasimir_def, mkCriticalX_def,
    show 1 / 2 - β₁ + β₁ - 1 / 2 = (0 : ℝ) by ring, show 1 / 2 - β₁ = (1 - 2 * β₁) / 2 by ring]
  field_simp [hδ.ne', (Real.exp_pos ((1 - 2 * β₁) / 2)).ne']; ring

/-- Along `H = h`, `mkCasimir` agrees with `lerayCasimir` to leading order (`δ → 0⁺`). -/
theorem tendsto_mkCasimir_sub_lerayCasimir_levelSet (α β₁ h κ : ℝ) :
    Tendsto (fun δ : ℝ ↦
      mkCasimir α β₁ δ (δ * Real.exp (δ ^ 2 * h - β₁ + 1 / 2)) κ -
        lerayCasimir α β₁ δ κ) (𝓝[>] 0) (𝓝 0) := by
  let r := mkCriticalX β₁; let x : ℝ → ℝ := fun δ ↦ r * Real.exp (δ ^ 2 * h)
  have hdiff : ∀ᶠ δ in 𝓝[>] (0 : ℝ), mkCasimir α β₁ δ (δ * Real.exp (δ ^ 2 * h - β₁ + 1 / 2)) κ -
      lerayCasimir α β₁ δ κ = -2 * mkPoissonCoeffA α β₁ (x δ) * x δ * δ * h +
      (c₁ α / r) * ((1 - Real.exp (-(δ ^ 2 * h))) / δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 := (Set.mem_Ioi.mp hδ).ne'; have hr := (mkCriticalX_pos β₁).ne'
    have hx_ne : x δ ≠ 0 := mul_ne_zero hr (Real.exp_pos _).ne'
    have hx_eq : δ * Real.exp (δ ^ 2 * h - β₁ + 1 / 2) / δ = x δ := by
      rw [mul_div_cancel_left₀ _ hδ0, show δ ^ 2 * h - β₁ + 1 / 2 = (1 / 2 - β₁) + δ ^ 2 * h by
        ring, Real.exp_add, ← mkCriticalX_def]
    have hlog : Real.log (x δ) + β₁ - 1 / 2 = δ ^ 2 * h := by dsimp [x, r]; rw [Real.log_mul hr
      (Real.exp_pos _).ne', mkCriticalX_def, Real.log_exp, Real.log_exp]; ring
    rw [mkCasimir_def, lerayCasimir_def, hx_eq, mkCasimirLambda_def, hlog]
    calc _ = -2 * mkPoissonCoeffA α β₁ (x δ) * x δ * δ * h + (c₁ α / r - c₁ α / x δ) / δ := by
          dsimp only [r]; field_simp [hδ0, hx_ne, hr]; ring
      _ = _ := by dsimp [x]; rw [Real.exp_neg]; field_simp [hr, (Real.exp_pos _).ne']
  have hx0 : Tendsto x (𝓝 (0 : ℝ)) (𝓝 r) := by
    simpa [x] using (by fun_prop : Continuous x).tendsto 0
  have hA_lim : Tendsto (fun δ ↦ -2 * mkPoissonCoeffA α β₁ (x δ) * x δ * δ * h)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (((((((contDiffOn_mkPoissonCoeffA α β₁).continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds (mkCriticalX_pos β₁))).tendsto.comp hx0).const_mul (-2)).mul hx0).mul
      tendsto_id).mul_const h).mono_left nhdsWithin_le_nhds
  have hE_lim : Tendsto (fun δ ↦ (c₁ α / r) * ((1 - Real.exp (-(δ ^ 2 * h))) / δ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (mul_zero (c₁ α / r)) ▸ (tendsto_const_nhds (x := c₁ α / r)).mul
      (((hasDerivAt_iff_tendsto_slope.mp (by
        simpa using (((hasDerivAt_pow 2 (0 : ℝ)).mul_const h).neg.exp).const_sub 1)).congr'
        (f₂ := fun δ ↦ (1 - Real.exp (-(δ ^ 2 * h))) / δ)
        (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp [slope_def_field])).mono_left
        (nhdsWithin_mono _ fun _ hx ↦ (Set.mem_Ioi.mp hx).ne'))
  exact (zero_add (0 : ℝ) ▸ hA_lim.add hE_lim).congr' (hdiff.mono fun _ h ↦ h.symm)

private lemma cont_euc2Proj (i : Fin 2) : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) :=
  by simpa only [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private lemma contDiffAt_euc2Proj (i : Fin 2) (w₀ : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) w₀ := by
  simpa only [EuclideanSpace.coe_proj] using
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ∞)).contDiffAt (x := w₀)

private lemma hasFDerivAt_euc2Proj (i : Fin 2) (w₀ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) (EuclideanSpace.proj (𝕜 := ℝ) i) w₀ :=
  by simpa only [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private def mkSmoothReal2 {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ∀ z : U, ContDiffAt ℝ ∞ f (z : EuclideanSpace ℝ (Fin 2))) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), U; ℝ⟯ :=
  ⟨fun z ↦ f z, fun z₀ ↦ (hf z₀).contMDiffAt.comp z₀ contMDiff_subtype_val.contMDiffAt⟩

private lemma opensLineDeriv2_eq_fderiv {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), U; ℝ⟯} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {z : U}
    (hg : HasFDerivAt g L (z : EuclideanSpace ℝ (Fin 2))) (hfg : ∀ w : U, f w = g w) (i : Fin 2) :
    EuclideanSpace.opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ i) f z =
      L (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  rw [EuclideanSpace.opensLineDerivation_eq_fderiv _ hg.differentiableAt
    (Filter.eventually_of_mem (U.isOpen.mem_nhds z.2) fun y hy ↦ ⟨hy, hfg ⟨y, hy⟩⟩), hg.fderiv]

/-- Reduced Leray phase open set `U₂ = {(δ, κ) ∈ ℝ² | 0 < δ}`. -/
def lerayPhaseOpen : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{z : EuclideanSpace ℝ (Fin 2) | 0 < z 0}, isOpen_lt continuous_const (cont_euc2Proj 0)⟩
/-- Underlying set of `lerayPhaseOpen`. -/
theorem lerayPhaseOpen_def :
    (lerayPhaseOpen : Set (EuclideanSpace ℝ (Fin 2))) = {z | 0 < z 0} := by rfl
/-- Membership characterization for `lerayPhaseOpen`. -/
@[simp, grind =] theorem mem_lerayPhaseOpen_iff (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ lerayPhaseOpen ↔ 0 < z 0 := by rfl

/-- Smooth coordinate projection `z ↦ z i` on `lerayPhaseOpen`. -/
def lerayCoord (i : Fin 2) : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), lerayPhaseOpen; ℝ⟯ :=
  mkSmoothReal2 (fun w ↦ w i) fun z₀ ↦ contDiffAt_euc2Proj i z₀
/-- Definitional formula for `lerayCoord`. -/
theorem lerayCoord_def (i : Fin 2) :
    ⇑(lerayCoord i) = fun z : lerayPhaseOpen ↦ (z : EuclideanSpace ℝ (Fin 2)) i := by rfl
/-- Pointwise evaluation formula for `lerayCoord`. -/
@[simp, grind =] theorem lerayCoord_apply (i : Fin 2) (z : lerayPhaseOpen) :
    lerayCoord i z = (z : EuclideanSpace ℝ (Fin 2)) i := by rfl

/-- Smooth 2D bracket weight `φ(δ, κ) = -κ / r` (`r = mkCriticalX β₁`) on `lerayPhaseOpen`. -/
def lerayBracketWeight (β₁ : ℝ) : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), lerayPhaseOpen; ℝ⟯ :=
  mkSmoothReal2 (fun w ↦ -w 1 / mkCriticalX β₁) fun z₀ ↦
    ((contDiffAt_euc2Proj 1 z₀).neg).div_const (mkCriticalX β₁)
/-- Definitional formula for `lerayBracketWeight`. -/
theorem lerayBracketWeight_def (β₁ : ℝ) : ⇑(lerayBracketWeight β₁) = fun z : lerayPhaseOpen ↦
    -(z : EuclideanSpace ℝ (Fin 2)) 1 / mkCriticalX β₁ := by rfl
/-- Pointwise evaluation formula for `lerayBracketWeight`. -/
@[simp, grind =] theorem lerayBracketWeight_apply (β₁ : ℝ) (z : lerayPhaseOpen) :
    lerayBracketWeight β₁ z = -(z : EuclideanSpace ℝ (Fin 2)) 1 / mkCriticalX β₁ := by rfl

/-- Noncanonical 2D Leray Poisson bracket on `lerayPhaseOpen` via `twoDimBracket`. -/
def lerayPoissonBracket (β₁ : ℝ) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), lerayPhaseOpen; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), lerayPhaseOpen; ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), lerayPhaseOpen; ℝ⟯ :=
  EuclideanSpace.twoDimBracket lerayPhaseOpen (lerayBracketWeight β₁)
/-- Definitional formula for `lerayPoissonBracket`. -/
theorem lerayPoissonBracket_def (β₁ : ℝ) : lerayPoissonBracket β₁ =
    EuclideanSpace.twoDimBracket lerayPhaseOpen (lerayBracketWeight β₁) := by rfl
/-- Pointwise evaluation formula for `lerayPoissonBracket`. -/
@[simp, grind =] theorem lerayPoissonBracket_apply (β₁ : ℝ)
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), lerayPhaseOpen; ℝ⟯) (z : lerayPhaseOpen) :
    lerayPoissonBracket β₁ f g z =
      EuclideanSpace.twoDimBracket lerayPhaseOpen (lerayBracketWeight β₁) f g z := by rfl
/-- `lerayPoissonBracket β₁` is unconditionally a Poisson bracket on `lerayPhaseOpen`. -/
theorem isPoissonBracket_lerayPoissonBracket (β₁ : ℝ) :
    (lerayPoissonBracket β₁).IsPoissonBracket :=
  EuclideanSpace.isPoissonBracket_twoDimBracket lerayPhaseOpen (lerayBracketWeight β₁)

/-- Smooth Leray Casimir `c(δ, κ) = (c₂ α / 2) κ - c₁ α / (r δ)` on `lerayPhaseOpen`. -/
def lerayCasimirSmooth (α β₁ : ℝ) : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), lerayPhaseOpen; ℝ⟯ :=
  mkSmoothReal2 (fun w ↦ lerayCasimir α β₁ (w 0) (w 1)) fun z₀ ↦
    ((contDiffAt_const.mul (contDiffAt_euc2Proj 1 z₀)).sub
      (contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_euc2Proj 0 z₀))
        (mul_ne_zero (mkCriticalX_pos β₁).ne' ((mem_lerayPhaseOpen_iff _).mp z₀.2).ne'))
      ).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ lerayCasimir_def α β₁ (w 0) (w 1))
/-- Definitional formula for `lerayCasimirSmooth`. -/
theorem lerayCasimirSmooth_def (α β₁ : ℝ) : ⇑(lerayCasimirSmooth α β₁) = fun z : lerayPhaseOpen ↦
    lerayCasimir α β₁ ((z : EuclideanSpace ℝ (Fin 2)) 0)
      ((z : EuclideanSpace ℝ (Fin 2)) 1) := by rfl
/-- Pointwise evaluation formula for `lerayCasimirSmooth`. -/
@[simp, grind =] theorem lerayCasimirSmooth_apply (α β₁ : ℝ) (z : lerayPhaseOpen) :
    lerayCasimirSmooth α β₁ z = lerayCasimir α β₁
      ((z : EuclideanSpace ℝ (Fin 2)) 0) ((z : EuclideanSpace ℝ (Fin 2)) 1) := by rfl

private lemma opensLineDeriv2_lerayCasimir (α β₁ : ℝ) (z : lerayPhaseOpen) (i : Fin 2) :
    EuclideanSpace.opensLineDerivation lerayPhaseOpen
        (EuclideanSpace.basisFun (Fin 2) ℝ i) (lerayCasimirSmooth α β₁) z =
      if i = 0 then c₁ α / (mkCriticalX β₁ * (z : EuclideanSpace ℝ (Fin 2)) 0 ^ 2)
      else c₂ α / 2 := by
  have hz := ((mem_lerayPhaseOpen_iff _).mp z.2).ne'; let w₀ : EuclideanSpace ℝ (Fin 2) := z
  have hf : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ lerayCasimir α β₁ (w 0) (w 1))
      ((c₂ α / 2) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        (c₁ α / (mkCriticalX β₁ * w₀ 0 ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) 0) w₀ := by
    have hinv := (hasDerivAt_inv (x := mkCriticalX β₁ * w₀ 0)
      (mul_ne_zero (mkCriticalX_pos β₁).ne' hz)).comp_hasFDerivAt w₀
      ((hasFDerivAt_euc2Proj 0 w₀).const_mul (mkCriticalX β₁))
    refine (((hasFDerivAt_euc2Proj 1 w₀).const_mul (c₂ α / 2)).sub (hinv.const_mul (c₁ α)))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        simp [lerayCasimir_def, div_eq_mul_inv]) |>.congr_fderiv
      (by ext v; simp [smul_eq_mul]; field_simp [hz, (mkCriticalX_pos β₁).ne'])
  rw [opensLineDeriv2_eq_fderiv hf (fun _ ↦ rfl) i]
  fin_cases i <;> simp [w₀, EuclideanSpace.basisFun_apply]

/-- Reduced Hamilton equations Eqs. (B1)–(B2) (`ε = 0`) from
`{z_i, \mathfrak{c}}` and `-X_{\mathfrak{c}}`. -/
theorem lerayPoissonBracket_coord_lerayCasimirSmooth (α β₁ : ℝ) (i : Fin 2)
    (z : lerayPhaseOpen) :
    let δ := (z : EuclideanSpace ℝ (Fin 2)) 0; let κ := (z : EuclideanSpace ℝ (Fin 2)) 1
    let r := mkCriticalX β₁
    lerayPoissonBracket β₁ (lerayCoord i) (lerayCasimirSmooth α β₁) z =
        ![-(c₂ α / (2 * r)) * κ, c₁ α / r ^ 2 * (κ / δ ^ 2)] i ∧
      EuclideanSpace.equiv (Fin 2) ℝ
          (-((isPoissonBracket_lerayPoissonBracket β₁).hamiltonianVectorField
            (lerayCasimirSmooth α β₁) z)) i =
        ![-(c₂ α / (2 * r)) * κ, c₁ α / r ^ 2 * (κ / δ ^ 2)] i := by
  have hz := ((mem_lerayPhaseOpen_iff _).mp z.2).ne'; have hr := (mkCriticalX_pos β₁).ne'
  have hc (j k : Fin 2) : EuclideanSpace.opensLineDerivation lerayPhaseOpen
      (EuclideanSpace.basisFun (Fin 2) ℝ j) (lerayCoord k) z = if k = j then 1 else 0 := by
    rw [opensLineDeriv2_eq_fderiv (hasFDerivAt_euc2Proj k _) (fun _ ↦ rfl) j]
    simp [EuclideanSpace.basisFun_apply]
  have hvf := EuclideanSpace.hamiltonianVectorField_twoDimBracket_coord lerayPhaseOpen
    (lerayBracketWeight β₁) (lerayCasimirSmooth α β₁) z
  simp only [lerayPoissonBracket_apply, EuclideanSpace.twoDimBracket_apply,
    lerayBracketWeight_apply, opensLineDeriv2_lerayCasimir, hc]
  let w : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.isPoissonBracket_twoDimBracket
    lerayPhaseOpen (lerayBracketWeight β₁)).hamiltonianVectorField (lerayCasimirSmooth α β₁) z
  fin_cases i
  · exact ⟨by simp; field_simp [hr], by
      change EuclideanSpace.equiv (Fin 2) ℝ (-w) 0 = _
      rw [map_neg, Pi.neg_apply, hvf.1, neg_neg, lerayBracketWeight_apply,
        opensLineDeriv2_lerayCasimir]; simp; field_simp [hr]⟩
  · exact ⟨by simp; field_simp [hr, hz], by
      change EuclideanSpace.equiv (Fin 2) ℝ (-w) 1 = _
      rw [map_neg, Pi.neg_apply, hvf.2, lerayBracketWeight_apply,
        opensLineDeriv2_lerayCasimir]; simp; field_simp [hr, hz]⟩

/-- Positive-curvature open subset `{(δ, κ) ∈ ℝ² | 0 < δ ∧ 0 < κ}` for `(q, p)`. -/
def lerayPosOpen : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ 0 < z 1},
    (isOpen_lt continuous_const (cont_euc2Proj 0)).inter
      (isOpen_lt continuous_const (cont_euc2Proj 1))⟩
/-- Underlying set of `lerayPosOpen`. -/
theorem lerayPosOpen_def :
    (lerayPosOpen : Set (EuclideanSpace ℝ (Fin 2))) = {z | 0 < z 0 ∧ 0 < z 1} := by rfl
/-- Membership characterization for `lerayPosOpen`. -/
@[simp, grind =] theorem mem_lerayPosOpen_iff (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ lerayPosOpen ↔ 0 < z 0 ∧ 0 < z 1 := by rfl

/-- Smooth 2D bracket weight `φ(δ, κ) = -κ / r` on `lerayPosOpen`. -/
def lerayPosWeight (β₁ : ℝ) : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), lerayPosOpen; ℝ⟯ :=
  mkSmoothReal2 (fun w ↦ -w 1 / mkCriticalX β₁) fun z₀ ↦
    ((contDiffAt_euc2Proj 1 z₀).neg).div_const (mkCriticalX β₁)
/-- Definitional formula for `lerayPosWeight`. -/
theorem lerayPosWeight_def (β₁ : ℝ) : ⇑(lerayPosWeight β₁) = fun z : lerayPosOpen ↦
    -(z : EuclideanSpace ℝ (Fin 2)) 1 / mkCriticalX β₁ := by rfl
/-- Pointwise evaluation formula for `lerayPosWeight`. -/
@[simp, grind =] theorem lerayPosWeight_apply (β₁ : ℝ) (z : lerayPosOpen) :
    lerayPosWeight β₁ z = -(z : EuclideanSpace ℝ (Fin 2)) 1 / mkCriticalX β₁ := by rfl

/-- Canonical position coordinate `q(δ, κ) = mkCriticalX β₁ * δ` on `lerayPosOpen`. -/
def lerayCoordQ (β₁ : ℝ) : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), lerayPosOpen; ℝ⟯ :=
  mkSmoothReal2 (fun w ↦ mkCriticalX β₁ * w 0) fun z₀ ↦
    contDiffAt_const.mul (contDiffAt_euc2Proj 0 z₀)
/-- Definitional formula for `lerayCoordQ`. -/
theorem lerayCoordQ_def (β₁ : ℝ) : ⇑(lerayCoordQ β₁) = fun z : lerayPosOpen ↦
    mkCriticalX β₁ * (z : EuclideanSpace ℝ (Fin 2)) 0 := by rfl
/-- Pointwise evaluation formula for `lerayCoordQ`. -/
@[simp, grind =] theorem lerayCoordQ_apply (β₁ : ℝ) (z : lerayPosOpen) :
    lerayCoordQ β₁ z = mkCriticalX β₁ * (z : EuclideanSpace ℝ (Fin 2)) 0 := by rfl

/-- Canonical momentum coordinate `p(δ, κ) = -Real.log κ` on `lerayPosOpen`. -/
def lerayCoordP : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), lerayPosOpen; ℝ⟯ :=
  mkSmoothReal2 (fun w ↦ -Real.log (w 1)) fun z₀ ↦
    ((contDiffAt_euc2Proj 1 z₀).log ((mem_lerayPosOpen_iff _).mp z₀.2).2.ne').neg
/-- Definitional formula for `lerayCoordP`. -/
theorem lerayCoordP_def :
    ⇑lerayCoordP = fun z : lerayPosOpen ↦ -Real.log ((z : EuclideanSpace ℝ (Fin 2)) 1) := by rfl
/-- Pointwise evaluation formula for `lerayCoordP`. -/
@[simp, grind =] theorem lerayCoordP_apply (z : lerayPosOpen) :
    lerayCoordP z = -Real.log ((z : EuclideanSpace ℝ (Fin 2)) 1) := by rfl

/-- The 2D bracket on `lerayPosOpen` is a Poisson bracket. -/
theorem isPoissonBracket_lerayPosBracket (β₁ : ℝ) :
    (EuclideanSpace.twoDimBracket lerayPosOpen (lerayPosWeight β₁)).IsPoissonBracket :=
  EuclideanSpace.isPoissonBracket_twoDimBracket lerayPosOpen (lerayPosWeight β₁)

/-- Canonical bracket relation `{q, p}_{2D} = 1` on `lerayPosOpen`. -/
theorem lerayPosBracket_coordQ_coordP (β₁ : ℝ) (z : lerayPosOpen) :
    EuclideanSpace.twoDimBracket lerayPosOpen (lerayPosWeight β₁)
      (lerayCoordQ β₁) lerayCoordP z = 1 := by
  have hz := (mem_lerayPosOpen_iff _).mp z.2; let w₀ : EuclideanSpace ℝ (Fin 2) := z
  have hQ (i : Fin 2) : EuclideanSpace.opensLineDerivation lerayPosOpen
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (lerayCoordQ β₁) z =
      if i = 0 then mkCriticalX β₁ else 0 := by
    rw [opensLineDeriv2_eq_fderiv ((hasFDerivAt_euc2Proj 0 w₀).const_mul (mkCriticalX β₁))
      (fun _ ↦ rfl) i]; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hP (i : Fin 2) : EuclideanSpace.opensLineDerivation lerayPosOpen
      (EuclideanSpace.basisFun (Fin 2) ℝ i) lerayCoordP z =
      if i = 1 then -((z : EuclideanSpace ℝ (Fin 2)) 1)⁻¹ else 0 := by
    rw [opensLineDeriv2_eq_fderiv (((Real.hasDerivAt_log hz.2.ne').comp_hasFDerivAt w₀
      (hasFDerivAt_euc2Proj 1 w₀)).neg) (fun _ ↦ rfl) i]
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  simp only [EuclideanSpace.twoDimBracket_apply, hQ, hP, lerayPosWeight_apply,
    ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, sub_zero]
  field_simp [(mkCriticalX_pos β₁).ne', hz.2.ne']

/-- Natural Leray Hamiltonian Eq. (B7) in canonical coordinates `(q, p)`. -/
def lerayCanonicalH (α q p : ℝ) : ℝ := c₂ α / 2 * Real.exp (-p) - c₁ α / q
/-- Definitional formula for `lerayCanonicalH`. -/
theorem lerayCanonicalH_def (α q p : ℝ) :
    lerayCanonicalH α q p = c₂ α / 2 * Real.exp (-p) - c₁ α / q := by rfl

/-- Identification `lerayCanonicalH α (r * δ) (-Real.log κ) = lerayCasimir α β₁ δ κ` (`0 < κ`). -/
theorem lerayCanonicalH_eq_lerayCasimir (α β₁ δ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    lerayCanonicalH α (mkCriticalX β₁ * δ) (-Real.log κ) = lerayCasimir α β₁ δ κ := by
  rw [lerayCanonicalH_def, lerayCasimir_def, neg_neg, Real.exp_log hκ]

/-- Canonical partial derivatives `∂H/∂p = -(c₂/2) e^{-p}` and `∂H/∂q = c₁/q^2`. -/
theorem hasDerivAt_lerayCanonicalH (α : ℝ) {q : ℝ} (hq : q ≠ 0) (p : ℝ) :
    HasDerivAt (fun p' ↦ lerayCanonicalH α q p') (-(c₂ α / 2) * Real.exp (-p)) p ∧
      HasDerivAt (fun q' ↦ lerayCanonicalH α q' p) (c₁ α / q ^ 2) q :=
  ⟨((((hasDerivAt_neg p).exp).const_mul (c₂ α / 2)).sub_const (c₁ α / q)).congr_deriv (by ring),
   (((hasDerivAt_inv hq).const_mul (c₁ α)).const_sub (c₂ α / 2 * Real.exp (-p)))
     |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
       simp [lerayCanonicalH_def, div_eq_mul_inv]) |>.congr_deriv (by ring)⟩

/-- Canonical Hamilton equations `q̇ = -(c₂/2) e^{-p}`, `ṗ = -c₁/q^2` along reduced solutions. -/
theorem IsReducedMKSolution.hasDerivWithinAt_canonical_qp {α β₁ : ℝ} {δ κ : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsReducedMKSolution α β₁ 0 δ κ I) {t : ℝ} (ht : t ∈ I) (hκ : 0 < κ t) :
    let q := fun u ↦ mkCriticalX β₁ * δ u; let p := fun u ↦ -Real.log (κ u)
    HasDerivWithinAt q (-(c₂ α / 2) * Real.exp (-p t)) I t ∧
      HasDerivWithinAt p (-c₁ α / q t ^ 2) I t := by
  intro q p; have hr := (mkCriticalX_pos β₁).ne'; have hδ := (hsol.delta_pos ht).ne'
  refine ⟨((hsol.hasDerivWithinAt_delta ht).const_mul (mkCriticalX β₁)).congr_deriv (by
      simp only [p, neg_neg, Real.exp_log hκ]; field_simp [hr]; ring),
    (((Real.hasDerivAt_log hκ.ne').comp_hasDerivWithinAt t (hsol.hasDerivWithinAt_kappa
      ht)).neg).congr_deriv (by simp only [q]; field_simp [hr, hδ, hκ.ne'])⟩

/-- Repaired quadrature Eq. (B8) (`L1451`): `∫ q₀..q t, q'/(c₀ q' + c₁) = -(t - t₀)`. -/
theorem IsReducedMKSolution.lerayQuadrature_eq {α β₁ : ℝ} {δ κ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hc₂ : 0 < c₂ α)
    (hsol : IsReducedMKSolution α β₁ 0 δ κ I) (hκ : ∀ u ∈ I, 0 < κ u) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) :
    let q := fun u ↦ mkCriticalX β₁ * δ u; let c₀ := lerayCasimir α β₁ (δ t₀) (κ t₀)
    (∀ t ∈ I, 0 < c₀ * q t + c₁ α) ∧
      (∀ t ∈ I, HasDerivWithinAt (fun u ↦ ∫ q' in q t₀..q u, q' / (c₀ * q' + c₁ α)) (-1) I t) ∧
      (∀ t ∈ I, ∫ q' in q t₀..q t, q' / (c₀ * q' + c₁ α) = -(t - t₀)) := by
  intro q c₀
  have hcalc : ∀ t ∈ I, c₀ * q t + c₁ α = c₂ α / 2 * κ t * q t := fun t ht ↦ by
    dsimp only [c₀]; rw [← hsol.lerayCasimir_eq_const hI ht₀ ht, lerayCasimir_def]
    field_simp [(hsol.delta_pos ht).ne', (mkCriticalX_pos β₁).ne']; ring
  have hden_pos : ∀ t ∈ I, 0 < c₀ * q t + c₁ α := fun t ht ↦ hcalc t ht ▸
    mul_pos (mul_pos (half_pos hc₂) (hκ t ht)) (mul_pos (mkCriticalX_pos β₁) (hsol.delta_pos ht))
  let S : Set ℝ := {q' : ℝ | 0 < c₀ * q' + c₁ α}
  have hS_open : IsOpen S := isOpen_lt continuous_const (by fun_prop)
  have hS_conv : Convex ℝ S := fun a ha b hb u v hu hv huv ↦ by
    change 0 < c₀ * (u * a + v * b) + c₁ α; let A := c₀ * a + c₁ α; let B := c₀ * b + c₁ α
    nlinarith [lt_min (show 0 < A from ha) (show 0 < B from hb), min_le_left A B,
      min_le_right A B, show c₀ * (u * a + v * b) + c₁ α = u * A + v * B by
        linear_combination -c₁ α * huv]
  let f : ℝ → ℝ := fun q' ↦ q' / (c₀ * q' + c₁ α)
  have hf_cont : ContinuousOn f S := fun _ hq' ↦
    (continuousAt_id.div (by fun_prop) hq'.ne').continuousWithinAt
  have hd : ∀ t ∈ I, HasDerivWithinAt (fun u ↦ ∫ q' in q t₀..q u, f q') (-1) I t := fun t ht ↦ by
    refine ((hasDerivAt_integral_on hS_open hS_conv hf_cont (hden_pos t₀ ht₀)
      (hden_pos t ht)).comp_hasDerivWithinAt t
      ((hsol.hasDerivWithinAt_delta ht).const_mul (mkCriticalX β₁))).congr_deriv ?_
    dsimp only [f]; rw [hcalc t ht]; dsimp only [q]
    field_simp [hc₂.ne', (hκ t ht).ne', (mkCriticalX_pos β₁).ne', (hsol.delta_pos ht).ne']; ring
  refine ⟨hden_pos, hd, fun t ht ↦ ?_⟩
  have hconst := eq_const_of_hasDerivWithinAt_zero hI (fun u hu ↦ by
    simpa using (hd u hu).fun_add ((hasDerivWithinAt_id u I).sub_const t₀)) ht₀ ht
  simp only [intervalIntegral.integral_same, sub_self, add_zero] at hconst; linarith

/-- Leray scaling Eqs. (B9)–(B10) (`L1455`–`L1460`): as `q(t) → 0⁺` at `t → t_∞⁻`,
`q(t) / √(2 c₁ (t_∞ - t)) → 1` and `κ(t) √(c₂² / (2 c₁) (t_∞ - t)) → 1`. -/
theorem IsReducedMKSolution.tendsto_leray_scaling {α β₁ t₀ t_inf : ℝ} (ht₀ : t₀ < t_inf)
    (hc₁ : 0 < c₁ α) (hc₂ : 0 < c₂ α) {δ κ : ℝ → ℝ}
    (hsol : IsReducedMKSolution α β₁ 0 δ κ (Set.Ico t₀ t_inf))
    (hq_lim : Tendsto (fun t ↦ mkCriticalX β₁ * δ t) (𝓝[<] t_inf) (𝓝 0)) :
    let q := fun t ↦ mkCriticalX β₁ * δ t
    Tendsto (fun t ↦ q t / Real.sqrt (2 * c₁ α * (t_inf - t))) (𝓝[<] t_inf) (𝓝 1) ∧
      Tendsto (fun t ↦ κ t * Real.sqrt (c₂ α ^ 2 / (2 * c₁ α) * (t_inf - t)))
        (𝓝[<] t_inf) (𝓝 1) := by
  intro q; let c₀ := lerayCasimir α β₁ (δ t₀) (κ t₀)
  have hcalc : ∀ t ∈ Set.Ico t₀ t_inf, c₀ * q t + c₁ α = c₂ α / 2 * κ t * q t := fun t ht ↦ by
    dsimp only [c₀]; rw [← hsol.lerayCasimir_eq_const (convex_Ico t₀ t_inf) ⟨le_rfl, ht₀⟩ ht,
      lerayCasimir_def]; field_simp [(hsol.delta_pos ht).ne', (mkCriticalX_pos β₁).ne']; ring
  have hq2_deriv : ∀ t ∈ Set.Ico t₀ t_inf, HasDerivWithinAt (fun u ↦ q u ^ 2 + 2 * c₁ α * u)
      (-2 * c₀ * q t) (Set.Ico t₀ t_inf) t := fun t ht ↦ by
    refine ((((hsol.hasDerivWithinAt_delta ht).const_mul (mkCriticalX β₁)).fun_pow 2).fun_add
      ((hasDerivWithinAt_id t _).const_mul (2 * c₁ α))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [show 2 * q t * (mkCriticalX β₁ * (-(c₂ α / (2 * mkCriticalX β₁)) * κ t +
        0 / (2 * δ t))) + 2 * c₁ α * 1 = -2 * (c₂ α / 2 * κ t * q t - c₁ α) by
      field_simp [(mkCriticalX_pos β₁).ne']; ring, ← hcalc t ht]; ring
  have hq2_lim : Tendsto (fun t ↦ q t ^ 2 / (t_inf - t)) (𝓝[<] t_inf) (𝓝 (2 * c₁ α)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hlim : Tendsto (fun s ↦ ‖-2 * c₀ * q s‖) (𝓝[<] t_inf) (𝓝 0) := by
      simpa only [mul_zero, norm_zero, q] using (hq_lim.const_mul (-2 * c₀)).norm
    obtain ⟨η, _, hη_bd⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hlim.eventually (gt_mem_nhds (half_pos hε))))
    let t₁ := max t₀ (t_inf - η); have ht₁ : t₁ < t_inf := max_lt ht₀ (by linarith)
    have hid : Tendsto id (𝓝[<] t_inf) (𝓝 t_inf) := tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ht₁),
      self_mem_nhdsWithin] with t ht₁_t ht_inf
    have hL : Tendsto (fun u ↦ ‖(q u ^ 2 + 2 * c₁ α * u) - (q t ^ 2 + 2 * c₁ α * t)‖)
        (𝓝[<] t_inf) (𝓝 ‖2 * c₁ α * (t_inf - t) - q t ^ 2‖) := by
      have h := (((hq_lim.pow 2).add (hid.const_mul (2 * c₁ α))).sub_const
        (q t ^ 2 + 2 * c₁ α * t)).norm
      rwa [show ‖(0 : ℝ) ^ 2 + 2 * c₁ α * t_inf - (q t ^ 2 + 2 * c₁ α * t)‖ =
        ‖2 * c₁ α * (t_inf - t) - q t ^ 2‖ by congr 1; ring] at h
    have hle := le_of_tendsto_of_tendsto hL ((hid.sub_const t).const_mul (ε / 2)) (by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ht_inf),
        self_mem_nhdsWithin] with u htu hu_inf
      have hsub : Set.Icc t u ⊆ Set.Ico t₀ t_inf :=
        fun s hs ↦ ⟨(le_max_left _ _).trans (ht₁_t.le.trans hs.1), hs.2.trans_lt hu_inf⟩
      simpa only [Real.norm_of_nonneg (sub_nonneg.mpr htu.le), id_eq] using
        (convex_Icc t u).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs ↦ (hq2_deriv s (hsub hs)).mono hsub) (fun s hs ↦ (hη_bd (by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hs.2.trans_lt hu_inf))]
            linarith [(le_max_right t₀ (t_inf - η)).trans_lt (ht₁_t.trans_le hs.1)])
            (hs.2.trans_lt hu_inf)).le) ⟨le_rfl, htu.le⟩ ⟨htu.le, le_rfl⟩)
    have hpos : 0 < t_inf - t := sub_pos.mpr (Set.mem_Iio.mp ht_inf)
    rw [Real.dist_eq, show q t ^ 2 / (t_inf - t) - 2 * c₁ α =
        -(2 * c₁ α * (t_inf - t) - q t ^ 2) / (t_inf - t) by field_simp [hpos.ne']; ring,
      abs_div, abs_neg, abs_of_pos hpos, div_lt_iff₀ hpos]
    exact hle.trans_lt (mul_lt_mul_of_pos_right (by linarith) hpos)
  have hmem : ∀ᶠ t in 𝓝[<] t_inf, t ∈ Set.Ico t₀ t_inf :=
    (eventually_nhdsWithin_of_eventually_nhds (le_mem_nhds ht₀)).and self_mem_nhdsWithin
  have hq_norm :
      Tendsto (fun t ↦ q t / Real.sqrt (2 * c₁ α * (t_inf - t))) (𝓝[<] t_inf) (𝓝 1) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp (show Tendsto
        (fun t ↦ q t ^ 2 / (2 * c₁ α * (t_inf - t))) (𝓝[<] t_inf) (𝓝 1) by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hc₁.ne'] using
        hq2_lim.div_const (2 * c₁ α))
    rw [Real.sqrt_one] at hsqrt; refine hsqrt.congr' (hmem.mono fun t ht ↦ ?_)
    dsimp only [Function.comp_apply, q]; rw [Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (mul_pos (mkCriticalX_pos β₁) (hsol.delta_pos ht)).le]
  refine ⟨hq_norm, ?_⟩
  have hcas : Tendsto (fun t ↦ (c₀ * q t + c₁ α) / c₁ α) (𝓝[<] t_inf) (𝓝 1) := by
    simpa [hc₁.ne'] using ((hq_lim.const_mul c₀).add_const (c₁ α)).div_const (c₁ α)
  have hprod := hcas.mul (hq_norm.inv₀ one_ne_zero); rw [inv_one, mul_one] at hprod
  refine hprod.congr' (hmem.mono fun t ht ↦ ?_)
  have hqne : q t ≠ 0 := (mul_pos (mkCriticalX_pos β₁) (hsol.delta_pos ht)).ne'
  dsimp only; rw [hcalc t ht, show c₂ α ^ 2 / (2 * c₁ α) * (t_inf - t) =
      (c₂ α / (2 * c₁ α)) ^ 2 * (2 * c₁ α * (t_inf - t)) by field_simp [hc₁.ne'],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  field_simp [hc₁.ne', hqne,
    (Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two hc₁) (sub_pos.mpr ht.2))).ne']

end LerayHamiltonian

/-! ### Appendix C: Using `κ` as a clock -/

section KappaClock

/-- Clock ODEs Eqs. (C1)–(C3) (repaired) for `κ̄ = (c₂ / c₁) κ` and `κ`. -/
theorem IsMKSolution.kappaClock_odes {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hα : 0 < α ∧ α < Real.pi / 2) (hsol : IsMKSolution α β₁ δ s κ I)
    (hκ : ∀ t ∈ I, 0 < κ t) :
    let κbar := fun t ↦ (c₂ α / c₁ α) * κ t; let τ := Function.invFunOn κbar I
    let τ₀ := Function.invFunOn κ I
    (StrictMonoOn κbar I ∧ Convex ℝ (κbar '' I) ∧
      ∀ k ∈ κbar '' I, τ k ∈ I ∧ κbar (τ k) = k ∧
        HasDerivWithinAt (δ ∘ τ) (-(1 / 2) * s (τ k) * δ (τ k)) (κbar '' I) k ∧
        HasDerivWithinAt (δ ∘ τ) (-(1 / 2) * (s (τ k) / δ (τ k)) * δ (τ k) ^ 2) (κbar '' I) k ∧
        HasDerivWithinAt (s ∘ τ) (-s (τ k) ^ 2 * mkLambda β₁ (δ (τ k)) (s (τ k))) (κbar '' I) k ∧
        HasDerivWithinAt (fun k' ↦ s (τ k') / δ (τ k'))
          (-δ (τ k) * (s (τ k) / δ (τ k)) ^ 2 * (mkLambda β₁ (δ (τ k)) (s (τ k)) - 1 / 2))
          (κbar '' I) k) ∧
    (StrictMonoOn κ I ∧ Convex ℝ (κ '' I) ∧
      ∀ k ∈ κ '' I, τ₀ k ∈ I ∧ κ (τ₀ k) = k ∧
        HasDerivWithinAt (fun k' ↦ s (τ₀ k') / δ (τ₀ k'))
          (-(c₂ α / c₁ α) * (s (τ₀ k) / δ (τ₀ k)) ^ 2 *
            (mkLambda β₁ (δ (τ₀ k)) (s (τ₀ k)) - 1 / 2) * δ (τ₀ k)) (κ '' I) k) := by
  intro κbar τ τ₀; have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα
  have hκbar_d : ∀ t ∈ I, HasDerivWithinAt κbar (c₂ α * (κ t / s t ^ 2)) I t := fun t ht ↦
    ((hsol.hasDerivWithinAt_kappa ht).const_mul (c₂ α / c₁ α)).congr_deriv
      (by field_simp [hc₁.ne'])
  obtain ⟨hmb, hJb, hτb⟩ := hasDerivWithinAt_invFunOn_of_pos hI hκbar_d fun t ht ↦
    mul_pos hc₂ (div_pos (hκ t ht) (sq_pos_of_pos (hsol.s_pos ht)))
  obtain ⟨hm₀, hJ₀, hτ₀⟩ := hasDerivWithinAt_invFunOn_of_pos hI
    (fun t ht ↦ hsol.hasDerivWithinAt_kappa ht) fun t ht ↦
    mul_pos hc₁ (div_pos (hκ t ht) (sq_pos_of_pos (hsol.s_pos ht)))
  refine ⟨⟨hmb, hJb, fun k hk ↦ ?_⟩, ⟨hm₀, hJ₀, fun k hk ↦ ?_⟩⟩
  · have hm := Function.invFunOn_mem hk; have hδ := (hsol.delta_pos hm).ne'
    have hs := (hsol.s_pos hm).ne'; have hκne := (hκ _ hm).ne'
    have hmap : MapsTo τ (κbar '' I) I := fun _ ↦ Function.invFunOn_mem
    have hdδ := (hsol.hasDerivWithinAt_delta hm).comp k (hτb k hk) hmap
    refine ⟨hm, Function.invFunOn_eq hk, hdδ.congr_deriv ?_, hdδ.congr_deriv ?_,
      ((hsol.hasDerivWithinAt_s hm).comp k (hτb k hk) hmap).congr_deriv ?_,
      ((hsol.hasDerivWithinAt_ratio hm).comp k (hτb k hk) hmap).congr_deriv ?_⟩ <;>
      · dsimp only [τ]; field_simp [hc₂.ne', hκne, hδ, hs]
  · have hm := Function.invFunOn_mem hk
    exact ⟨hm, Function.invFunOn_eq hk, ((hsol.hasDerivWithinAt_ratio hm).comp k (hτ₀ k hk)
      fun _ ↦ Function.invFunOn_mem).congr_deriv (by
        dsimp only [τ₀]
        field_simp [hc₁.ne', (hκ _ hm).ne', (hsol.delta_pos hm).ne', (hsol.s_pos hm).ne'])⟩

private lemma continuousOn_exp_neg_sq_mul_div_sq (H₀ : ℝ) :
    ContinuousOn (fun d' : ℝ ↦ Real.exp (-(d' ^ 2) * H₀) / d' ^ 2) (Set.Ioi 0) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hd ↦ pow_ne_zero 2 (Set.mem_Ioi.mp hd).ne'

private lemma continuousOn_exp_neg_div_rpow_three_halves :
    ContinuousOn (fun u' : ℝ ↦ Real.exp (-u') / u' ^ (3 / 2 : ℝ)) (Set.Ioi 0) := fun _ hu ↦
  ((Real.continuous_exp.comp continuous_neg).continuousAt.div
    (Real.continuousAt_rpow_const _ _ (Or.inl (Set.mem_Ioi.mp hu).ne'))
    (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hu) _).ne').continuousWithinAt

/-- Quadrature Eq. (C4) along `H = H₀`: differential clock ODE and integral identity. -/
theorem IsMKSolution.kappaBar_quadrature_eq {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hα : 0 < α ∧ α < Real.pi / 2) (hsol : IsMKSolution α β₁ δ s κ I)
    (hκ : ∀ t ∈ I, 0 < κ t) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    let κbar := fun t ↦ (c₂ α / c₁ α) * κ t; let τ := Function.invFunOn κbar I
    let H₀ := mkHamiltonian β₁ (δ t₀) (s t₀)
    (∀ k ∈ κbar '' I, HasDerivWithinAt (δ ∘ τ)
      (-(Real.exp (1 / 2 - β₁) / 2) * δ (τ k) ^ 2 * Real.exp (δ (τ k) ^ 2 * H₀)) (κbar '' I) k) ∧
      ∀ t ∈ I, ∫ d' in δ t₀..δ t, Real.exp (-(d' ^ 2) * H₀) / d' ^ 2 =
        -(Real.exp (1 / 2 - β₁) / 2) * (κbar t - κbar t₀) := by
  intro κbar τ H₀; have hc₁ := c₁_pos hα; have hclock := (hsol.kappaClock_odes hI hα hκ).1
  refine ⟨fun k hk ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hmem, _, hdδ, _⟩ := hclock.2.2 k hk
    refine hdδ.congr_deriv (by
      rw [(mkHamiltonian_eq_iff (hsol.delta_pos hmem) (hsol.s_pos hmem)).mp
        (hsol.mkHamiltonian_eq_const hI ht₀ hmem), show δ (τ k) ^ 2 * H₀ - β₁ + 1 / 2 =
        (1 / 2 - β₁) + δ (τ k) ^ 2 * H₀ by ring, Real.exp_add]; ring)
  · have hd : ∀ u ∈ I, HasDerivWithinAt
        (fun v ↦ (∫ d' in δ t₀..δ v, Real.exp (-(d' ^ 2) * H₀) / d' ^ 2) +
          (Real.exp (1 / 2 - β₁) / 2) * (κbar v - κbar t₀)) 0 I u := fun u hu ↦ by
      have hF_d := (hasDerivAt_integral_on isOpen_Ioi (convex_Ioi 0)
        (continuousOn_exp_neg_sq_mul_div_sq H₀) (hsol.delta_pos ht₀)
        (hsol.delta_pos hu)).comp_hasDerivWithinAt u (hsol.hasDerivWithinAt_delta hu)
      have hκb_d : HasDerivWithinAt (fun v ↦ (Real.exp (1 / 2 - β₁) / 2) * (κbar v - κbar t₀))
          ((Real.exp (1 / 2 - β₁) / 2) * (c₂ α * (κ u / s u ^ 2))) I u :=
        ((((hsol.hasDerivWithinAt_kappa hu).const_mul (c₂ α / c₁ α)).congr_deriv
          (by field_simp [hc₁.ne'])).sub_const (κbar t₀)).const_mul _
      refine (hF_d.fun_add hκb_d).congr_deriv ?_
      rw [(mkHamiltonian_eq_iff (hsol.delta_pos hu) (hsol.s_pos hu)).mp
          (hsol.mkHamiltonian_eq_const hI ht₀ hu),
        show -(δ u ^ 2) * H₀ = (1 / 2 - β₁) - (δ u ^ 2 * H₀ - β₁ + 1 / 2) by ring, Real.exp_sub]
      field_simp [(hsol.delta_pos hu).ne', (Real.exp_pos (δ u ^ 2 * H₀ - β₁ + 1 / 2)).ne']; ring
    have hconst := eq_const_of_hasDerivWithinAt_zero hI hd ht₀ ht
    simp only [intervalIntegral.integral_same, sub_self, mul_zero, add_zero] at hconst; linarith

/-- Change-of-variables quadrature Eq. (C5) for `0 < H₀`. -/
theorem IsMKSolution.kappa_deka_integral_eq {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hα : 0 < α ∧ α < Real.pi / 2) (hsol : IsMKSolution α β₁ δ s κ I)
    (hκ : ∀ t ∈ I, 0 < κ t) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hH₀ : 0 < mkHamiltonian β₁ (δ t₀) (s t₀)) (t : ℝ) (ht : t ∈ I) :
    let H₀ := mkHamiltonian β₁ (δ t₀) (s t₀)
    ∫ u' in (H₀ * δ t₀ ^ 2)..(H₀ * δ t ^ 2), Real.exp (-u') / u' ^ (3 / 2 : ℝ) =
      -(c₂ α / c₁ α) * (Real.exp (1 / 2 - β₁) / Real.sqrt H₀) * (κ t - κ t₀) := by
  intro H₀; have hHne : H₀ ≠ 0 := hH₀.ne'
  have hd_diff : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun y ↦
      (∫ u' in (H₀ * δ t₀ ^ 2)..(H₀ * y ^ 2), Real.exp (-u') / u' ^ (3 / 2 : ℝ)) -
        (2 / Real.sqrt H₀) * ∫ d' in δ t₀..y, Real.exp (-(d' ^ 2) * H₀) / d' ^ 2)
      0 (Set.Ioi 0) x := fun x hx ↦ by
    have hx0 : 0 < x := Set.mem_Ioi.mp hx; have hux : 0 < H₀ * x ^ 2 := by positivity
    have h1_d := (hasDerivAt_integral_on isOpen_Ioi (convex_Ioi 0)
      continuousOn_exp_neg_div_rpow_three_halves (mul_pos hH₀ (sq_pos_of_pos
        (hsol.delta_pos ht₀))) hux).comp x ((hasDerivAt_pow 2 x).const_mul H₀)
    have h2_d := (hasDerivAt_integral_on isOpen_Ioi (convex_Ioi 0)
      (continuousOn_exp_neg_sq_mul_div_sq H₀) (hsol.delta_pos ht₀) hx0).const_mul
      (2 / Real.sqrt H₀)
    refine (h1_d.sub h2_d).hasDerivWithinAt.congr_deriv ?_
    rw [show (H₀ * x ^ 2) ^ (3 / 2 : ℝ) = H₀ * Real.sqrt H₀ * x ^ 3 by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hux, Real.rpow_one,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul hH₀.le, Real.sqrt_sq hx0.le]; ring,
      show -(H₀ * x ^ 2) = -(x ^ 2) * H₀ by ring]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [(Real.sqrt_pos.mpr hH₀).ne', hHne, hx0.ne']; ring
  have hconst := eq_const_of_hasDerivWithinAt_zero (convex_Ioi 0) hd_diff
    (hsol.delta_pos ht₀) (hsol.delta_pos ht)
  simp only [intervalIntegral.integral_same, mul_zero, sub_self] at hconst
  rw [show ∫ u' in (H₀ * δ t₀ ^ 2)..(H₀ * δ t ^ 2), Real.exp (-u') / u' ^ (3 / 2 : ℝ) =
      (2 / Real.sqrt H₀) * ∫ d' in δ t₀..δ t, Real.exp (-(d' ^ 2) * H₀) / d' ^ 2 by linarith,
    (hsol.kappaBar_quadrature_eq hI hα hκ ht₀).2 t ht]; ring

/-- Antiderivative of `exp (-u) / u ^ (3 / 2)` on `(0, ∞)` via `TauCeti.Real.erf`
and `TauCeti.lowerIncompleteGamma (1 / 2)` (`L1499`). -/
theorem integral_exp_neg_div_rpow_three_halves {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u' in a..b, Real.exp (-u') / u' ^ (3 / 2 : ℝ) =
      (-2 * Real.exp (-b) / Real.sqrt b -
          2 * Real.sqrt Real.pi * TauCeti.Real.erf (Real.sqrt b)) -
        (-2 * Real.exp (-a) / Real.sqrt a -
          2 * Real.sqrt Real.pi * TauCeti.Real.erf (Real.sqrt a)) ∧
      ∫ u' in a..b, Real.exp (-u') / u' ^ (3 / 2 : ℝ) =
        (-2 * Real.exp (-b) / Real.sqrt b - 2 * TauCeti.lowerIncompleteGamma (1 / 2) b) -
          (-2 * Real.exp (-a) / Real.sqrt a - 2 * TauCeti.lowerIncompleteGamma (1 / 2) a) := by
  let F : ℝ → ℝ := fun u ↦ -2 * Real.exp (-u) / Real.sqrt u -
    2 * Real.sqrt Real.pi * TauCeti.Real.erf (Real.sqrt u)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := fun u' ↦
      Real.exp (-u') / u' ^ (3 / 2 : ℝ)) (fun u hu ↦ by
    have hu0 : 0 < u := (convex_Ioi 0).ordConnected.uIcc_subset ha hb hu
    have hsq := Real.hasDerivAt_sqrt hu0.ne'
    refine (((((hasDerivAt_neg u).exp).const_mul (-2 : ℝ)).div hsq
      (Real.sqrt_pos.mpr hu0).ne').sub (((TauCeti.Real.hasDerivAt_erf (Real.sqrt u)).comp u
      hsq).const_mul (2 * Real.sqrt Real.pi))).congr_deriv ?_
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu0, Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt hu0.le]
    field_simp [hu0.ne', (Real.sqrt_pos.mpr hu0).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [Real.sq_sqrt hu0.le]; ring)
    ((continuousOn_exp_neg_div_rpow_three_halves.mono
      ((convex_Ioi 0).ordConnected.uIcc_subset ha hb)).intervalIntegrable)
  refine ⟨heq, by rw [heq]; simp only [F, mul_assoc,
    ← Real.lowerIncompleteGamma_half_eq_sqrt_pi_mul_erf ha.le,
    ← Real.lowerIncompleteGamma_half_eq_sqrt_pi_mul_erf hb.le]⟩

end KappaClock

/-! ### Compiled Errata Counterexamples (`arXiv:2011.10864v2`) -/

section CompiledErrata

private lemma pi_div_12_props :
    0 < Real.pi / 12 ∧ Real.pi / 12 < Real.pi / 2 ∧ Real.cos (Real.pi / 12) ≠ 0 ∧
      0 < Real.sin (Real.pi / 12) ∧ Real.sin (Real.pi / 12) < 1 / 2 := by
  have h2 : Real.pi / 12 < Real.pi / 2 := by linarith [Real.pi_pos]
  refine ⟨by positivity, h2, (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩).ne',
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]), ?_⟩
  simpa [Real.sin_pi_div_six] using Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos] : Real.pi / 12 < Real.pi / 6)

/-- **Erratum 1** (`L781`, Section 3.3, Eq. (57)): at `α = π / 4, β₁ = gaussianBeta₁`,
`(s / c₁) C - (c₂ / (2 c₁)) κ s < 0 < mkF Λ` at `(1, 2, 1)` (dropped minus sign on `-F(Λ)`). -/
theorem erratum_casimir_F_sign :
    let α := Real.pi / 4; let β₁ := gaussianBeta₁
    (2 / c₁ α) * mkCasimir α β₁ 1 2 1 - (c₂ α / (2 * c₁ α)) * 1 * 2 < 0 ∧
      0 < mkF (mkLambda β₁ 1 2) ∧
      (2 / c₁ α) * mkCasimir α β₁ 1 2 1 - (c₂ α / (2 * c₁ α)) * 1 * 2 ≠
        mkF (mkLambda β₁ 1 2) := by
  intro α β₁; have hrel := mkCasimir_range_eq_neg_mkF (α := α) (β₁ := β₁) (δ := 1) (s := 2) 1
    (c₁_pos ⟨by dsimp [α]; positivity, by dsimp [α]; linarith [Real.pi_pos]⟩).ne'
    zero_lt_one zero_lt_two
  have hF := mkF_pos_of_nonneg (show 0 ≤ mkLambda β₁ 1 2 by
    dsimp [β₁]; rw [mkLambda_def, gaussianBeta₁_def, div_one]; linarith [Real.log_two_gt_d9])
  exact ⟨by linarith, hF, by linarith⟩

/-- General repaired relation for `L959`: `1 / δ = √(H / (Λ - 1 / 2))` for `0 < δ, Λ ≠ 1/2`. -/
theorem one_div_eq_sqrt_mkHamiltonian_div (β₁ : ℝ) {δ s : ℝ} (hδ : 0 < δ)
    (hΛ : mkLambda β₁ δ s ≠ 1 / 2) :
    1 / δ = Real.sqrt (mkHamiltonian β₁ δ s / (mkLambda β₁ δ s - 1 / 2)) := by
  rw [mkHamiltonian_def, div_div, mul_comm (δ ^ 2), ← div_div, div_self (sub_ne_zero.mpr hΛ),
    show 1 / δ ^ 2 = (1 / δ) ^ 2 by ring, Real.sqrt_sq (one_div_nonneg.mpr hδ.le)]

/-- **Erratum 2** (`L959`, Section 4.1): at `(δ, s, κ) = (2, 2 e, 0.01)` (`mkAdmissible`),
`δ ≠ √(H / (Λ - 1 / 2))` (instead `1 / δ = √(H / (Λ - 1 / 2))`). -/
theorem erratum_K_delta_reciprocal :
    let β₁ := gaussianBeta₁; let δ : ℝ := 2; let s : ℝ := 2 * Real.exp 1; let κ : ℝ := 0.01
    mkAdmissible δ s κ ∧ 1 / δ = Real.sqrt (mkHamiltonian β₁ δ s / (mkLambda β₁ δ s - 1 / 2)) ∧
      δ ≠ Real.sqrt (mkHamiltonian β₁ δ s / (mkLambda β₁ δ s - 1 / 2)) := by
  intro β₁ δ s κ
  have he1 := Real.one_lt_exp_iff.mpr one_pos; have he3 := Real.exp_one_lt_d9
  have hrec := one_div_eq_sqrt_mkHamiltonian_div β₁ (by norm_num : 0 < δ) (by
    dsimp [β₁]; rw [mkLambda_def, gaussianBeta₁_def,
      show s / δ = Real.exp 1 by dsimp [s, δ]; ring, Real.log_exp]; norm_num)
  exact ⟨by rw [mkAdmissible_iff]; dsimp [δ, s, κ]; refine ⟨by norm_num, ?_, by norm_num, ?_⟩ <;>
    linarith, hrec, fun h ↦ by dsimp [δ] at h; linarith⟩

/-- **Erratum 3** (`L1192`, Section 4.3): at `α = π / 12` (`2 sin α < 1`),
`2 c₁ / c₂ = 2 sin(π/12) < 1 < 2 / sin(π/12) = 2 c₂ / c₁`, refuting `κ s ~ 2 c₂ / c₁`. -/
theorem erratum_kappa_s_asymptotic :
    let α := Real.pi / 12
    2 * c₁ α / c₂ α = 2 * Real.sin α ∧ 2 * Real.sin α < 1 ∧ 1 < 2 / Real.sin α ∧
      2 * c₂ α / c₁ α = 2 / Real.sin α ∧ 2 * c₁ α / c₂ α ≠ 2 * c₂ α / c₁ α := by
  intro α; obtain ⟨_, _, hcos, hsinp, hsin_lt⟩ := pi_div_12_props
  have hcos' : Real.cos α ≠ 0 := hcos; have hsinp' : 0 < Real.sin α := hsinp
  have hr2 : 2 * c₂ α / c₁ α = 2 / Real.sin α := by
    rw [c₁_def, c₂_def]; field_simp [hcos', hsinp'.ne', Real.pi_pos.ne']
  have hgt : 1 < 2 / Real.sin α :=
    (one_lt_div hsinp').mpr (by linarith [show Real.sin α < 1 / 2 from hsin_lt])
  exact ⟨two_mul_c₁_div_c₂ hcos', by linarith [show Real.sin α < 1 / 2 from hsin_lt], hgt, hr2,
    by linarith [two_mul_c₁_div_c₂ hcos', show Real.sin α < 1 / 2 from hsin_lt]⟩

/-- General repaired identity for `D(t) = (√u₁(t) - √u₂(t)) ^ 2` (`L1273`):
along positive solutions of Eq. (99), `D'(t) = (f₀ / √(u₁(t) u₂(t))) D(t)`. -/
theorem hasDerivAt_sqrtDiffSq {u₁ u₂ : ℝ → ℝ} {f₀ g₀ t : ℝ} (hu₁ : 0 < u₁ t) (hu₂ : 0 < u₂ t)
    (hd₁ : HasDerivAt u₁ (Real.sqrt (u₁ t) * g₀ - f₀) t)
    (hd₂ : HasDerivAt u₂ (Real.sqrt (u₂ t) * g₀ - f₀) t) :
    HasDerivAt (fun s ↦ (Real.sqrt (u₁ s) - Real.sqrt (u₂ s)) ^ 2)
      (f₀ * (Real.sqrt (u₁ t) - Real.sqrt (u₂ t)) ^ 2 / Real.sqrt (u₁ t * u₂ t)) t := by
  refine ((((Real.hasDerivAt_sqrt hu₁.ne').comp t hd₁).sub
    ((Real.hasDerivAt_sqrt hu₂.ne').comp t hd₂)).pow 2).congr_deriv ?_
  rw [Real.sqrt_mul hu₁.le]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
    Pi.sub_apply, Function.comp_apply]
  field_simp [(Real.sqrt_pos.mpr hu₁).ne', (Real.sqrt_pos.mpr hu₂).ne']; ring

/-- **Erratum 4** (`L1273`, Section 4.4, Eq. (100)): distinct positive solutions
`u₁(t) = 2 - t, u₂(t) = 1 - t` of Eq. (99) (`f₀ = 1, g₀ = 0`) on `(0, 1 / 2)`
have `deriv D t = (√(2 - t) - √(1 - t))^2 / √((2 - t)(1 - t)) > 0 ≠ 0`. -/
theorem erratum_D_dot_nonzero {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let u₁ := fun s : ℝ ↦ 2 - s; let u₂ := fun s : ℝ ↦ 1 - s
    let D := fun s : ℝ ↦ (Real.sqrt (u₁ s) - Real.sqrt (u₂ s)) ^ 2
    0 < u₁ t ∧ 0 < u₂ t ∧ HasDerivAt u₁ (Real.sqrt (u₁ t) * 0 - 1) t ∧
      HasDerivAt u₂ (Real.sqrt (u₂ t) * 0 - 1) t ∧
      deriv D t = (Real.sqrt (2 - t) - Real.sqrt (1 - t)) ^ 2 / Real.sqrt ((2 - t) * (1 - t)) ∧
      0 < deriv D t ∧ deriv D t ≠ 0 := by
  intro u₁ u₂ D; have hu₁ : 0 < u₁ t := by dsimp [u₁]; linarith [ht.2]
  have hu₂ : 0 < u₂ t := by dsimp [u₂]; linarith [ht.2]
  have hd₁ : HasDerivAt u₁ (Real.sqrt (u₁ t) * 0 - 1) t := by
    simpa [u₁] using (hasDerivAt_id t).const_sub (2 : ℝ)
  have hd₂ : HasDerivAt u₂ (Real.sqrt (u₂ t) * 0 - 1) t := by
    simpa [u₂] using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hderiv : deriv D t = (Real.sqrt (2 - t) - Real.sqrt (1 - t)) ^ 2 /
      Real.sqrt ((2 - t) * (1 - t)) := by
    simpa [D, u₁, u₂] using (hasDerivAt_sqrtDiffSq hu₁ hu₂ hd₁ hd₂).deriv
  have hpos : 0 < deriv D t := hderiv ▸ div_pos (sq_pos_of_pos (sub_pos.mpr
    (Real.sqrt_lt_sqrt hu₂.le (by linarith)))) (Real.sqrt_pos.mpr (mul_pos hu₁ hu₂))
  exact ⟨hu₁, hu₂, hd₁, hd₂, hderiv, hpos, hpos.ne'⟩

/-- **Erratum 5** (`L1279`–`L1281`, Section 4.4, Eq. (101)): for `0 < c₁ α`, `C₀ > 0` admits NO
nonnegative equilibrium of Eq. (99) (equilibria exist iff `C₀ < 0`). -/
theorem erratum_u0_sign {α β₁ : ℝ} (hc₁ : 0 < c₁ α) (C₀ : ℝ) :
    (0 < C₀ → ∀ u ≥ (0 : ℝ), Real.sqrt u * (-Real.sqrt 2 * C₀ * Real.exp (β₁ - 1 / 2)) -
      c₁ α * Real.exp (2 * β₁ - 1) < 0) ∧
    ((∃ u ≥ (0 : ℝ), Real.sqrt u * (-Real.sqrt 2 * C₀ * Real.exp (β₁ - 1 / 2)) -
      c₁ α * Real.exp (2 * β₁ - 1) = 0) ↔ C₀ < 0) := by
  have hf : 0 < c₁ α * Real.exp (2 * β₁ - 1) := mul_pos hc₁ (Real.exp_pos _)
  have hnonpos : ∀ C₀ ≥ (0 : ℝ), ∀ u : ℝ, Real.sqrt u * (-Real.sqrt 2 * C₀ *
      Real.exp (β₁ - 1 / 2)) ≤ 0 := fun C₀ hC₀ u ↦ mul_nonpos_of_nonneg_of_nonpos
    (Real.sqrt_nonneg u) (by rw [neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity))
  refine ⟨fun hC₀ u _ ↦ by linarith [hnonpos C₀ hC₀.le u], ⟨fun ⟨u, _, _⟩ ↦ ?_, fun hneg ↦ ?_⟩⟩
  · by_contra hge; push Not at hge; linarith [hnonpos C₀ hge u]
  · let r₀ := c₁ α * Real.exp (β₁ - 1 / 2) / (Real.sqrt 2 * (-C₀))
    refine ⟨r₀ ^ 2, sq_nonneg _, ?_⟩
    rw [Real.sqrt_sq (div_nonneg (mul_pos hc₁ (Real.exp_pos _)).le (mul_pos
        (Real.sqrt_pos.mpr zero_lt_two) (neg_pos.mpr hneg)).le), show r₀ * (-Real.sqrt 2 * C₀ *
        Real.exp (β₁ - 1 / 2)) = c₁ α * Real.exp (2 * β₁ - 1) by
      dsimp [r₀]; rw [show 2 * β₁ - 1 = (β₁ - 1 / 2) + (β₁ - 1 / 2) by ring, Real.exp_add]
      field_simp [hneg.ne, (Real.sqrt_pos.mpr zero_lt_two).ne'], sub_self]

/-- **Erratum 6** (`L1451`, Appendix B, Eq. (B8)): for `c₀ = 0, c₁ > 0`,
`q(t) = √(2 c₁ (1 - t))` solves `q̇ = -c₁ / q` whereas `HasDerivAt (∫ q₀..q u, 1/(c₀ q'+c₁))`
is `-1 / q t ≠ -1` whenever `2 * c₁ * (1 - t) ≠ 1`. -/
theorem erratum_leray_quadrature_missing_q {c₁_val t : ℝ} (hc₁ : 0 < c₁_val) (ht : t < 1)
    (hne : 2 * c₁_val * (1 - t) ≠ 1) :
    let q := fun u : ℝ ↦ Real.sqrt (2 * c₁_val * (1 - u))
    HasDerivAt q (-c₁_val / q t) t ∧
      HasDerivAt (fun u ↦ ∫ q' in q 0..q u, (1 : ℝ) / (0 * q' + c₁_val)) (-1 / q t) t ∧
      ¬ HasDerivAt (fun u ↦ ∫ q' in q 0..q u, (1 : ℝ) / (0 * q' + c₁_val)) (-1) t := by
  intro q; have hpos : 0 < 2 * c₁_val * (1 - t) := mul_pos (by positivity) (sub_pos.mpr ht)
  have hq : HasDerivAt q (-c₁_val / q t) t := ((Real.hasDerivAt_sqrt hpos.ne').comp t (by
    simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (2 * c₁_val))).congr_deriv
    (by dsimp [q]; field_simp [(Real.sqrt_pos.mpr hpos).ne'])
  have hd_int : HasDerivAt (fun u ↦ ∫ q' in q 0..q u, (1 : ℝ) / (0 * q' + c₁_val))
      (-1 / q t) t := (((hq.sub_const (q 0)).div_const c₁_val).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])).congr_deriv
    (by field_simp [hc₁.ne', (Real.sqrt_pos.mpr hpos).ne'])
  refine ⟨hq, hd_int, fun hbad ↦ hne ?_⟩
  have hsq := congrArg (· ^ 2) (show q t = 1 by
    have := congrArg (· * q t) (hbad.unique hd_int)
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'] at this; linarith)
  dsimp [q] at hsq; rwa [Real.sq_sqrt hpos.le, one_pow] at hsq

private lemma hasDerivAt_Ioo_image_mem_nhds {f : ℝ → ℝ} {a b t₀ : ℝ} (ha : a < t₀) (hb : t₀ < b)
    (hm : StrictMonoOn f (Set.Ioo a b)) (hc : ContinuousOn f (Set.Ioo a b)) :
    f '' Set.Ioo a b ∈ 𝓝 (f t₀) := by
  have hsub : Set.Icc ((a + t₀) / 2) ((t₀ + b) / 2) ⊆ Set.Ioo a b :=
    fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  exact mem_of_superset (Icc_mem_nhds (hm (hsub ⟨le_rfl, by linarith⟩) ⟨ha, hb⟩ (by linarith))
    (hm ⟨ha, hb⟩ (hsub ⟨by linarith, le_rfl⟩) (by linarith)))
    ((intermediate_value_Icc (by linarith) (hc.mono hsub)).trans (Set.image_mono hsub))

/-- **Erratum 7** (`L1474` Eq. (C1), `L1483` Eq. (C3), `L1503` Eq. (C6)):
(1) Explicit `H₀ = 0, C₀ = 0` `IsMKSolution` (`α = π / 12`) proving `dδ/dκ̄ = -(1/2) s δ ≠ -s δ`.
(2) `IsPicardLindelof.of_contDiffAt_one` local `IsMKSolution` through `(1, 2, 1)` proving
`dx/dκ̄ = -δ x^2 (Λ - 1/2) ≠ -δ x (Λ - 1/2)` and `dx/dκ = -(c₂/c₁) x^2 (Λ - 1/2) δ ≠ ...`. -/
theorem erratum_kac_delta_and_x_factors :
    let α := Real.pi / 12; let β₁ := gaussianBeta₁
    (∃ δ s κ : ℝ → ℝ, IsMKSolution α β₁ δ s κ (Set.Ioo 0 1) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, mkAdmissible (δ t) (s t) (κ t)) ∧
      let κbar := fun t ↦ (c₂ α / c₁ α) * κ t; let τ := Function.invFunOn κbar (Set.Ioo 0 1)
      HasDerivWithinAt (δ ∘ τ) (-(1 / 2) * s (1 / 2) * δ (1 / 2))
        (κbar '' Set.Ioo 0 1) (κbar (1 / 2)) ∧
      ¬ HasDerivWithinAt (δ ∘ τ) (-s (1 / 2) * δ (1 / 2)) (κbar '' Set.Ioo 0 1) (κbar (1 / 2))) ∧
    (∃ δ s κ : ℝ → ℝ, ∃ ε > (0 : ℝ), δ 0 = 1 ∧ s 0 = 2 ∧ κ 0 = 1 ∧
      IsMKSolution α β₁ δ s κ (Set.Ioo (-ε) ε) ∧ (∀ t ∈ Set.Ioo (-ε) ε, 0 < κ t) ∧
      let κbar := fun t ↦ (c₂ α / c₁ α) * κ t; let τ := Function.invFunOn κbar (Set.Ioo (-ε) ε)
      let τ₀ := Function.invFunOn κ (Set.Ioo (-ε) ε)
      HasDerivWithinAt (fun k ↦ s (τ k) / δ (τ k))
        (-1 * (2 : ℝ) ^ 2 * (mkLambda β₁ 1 2 - 1 / 2)) (κbar '' Set.Ioo (-ε) ε) (κbar 0) ∧
      ¬ HasDerivWithinAt (fun k ↦ s (τ k) / δ (τ k))
        (-1 * (2 : ℝ) * (mkLambda β₁ 1 2 - 1 / 2)) (κbar '' Set.Ioo (-ε) ε) (κbar 0) ∧
      HasDerivWithinAt (fun k ↦ s (τ₀ k) / δ (τ₀ k))
        (-(c₂ α / c₁ α) * (2 : ℝ) ^ 2 * (mkLambda β₁ 1 2 - 1 / 2) * 1)
        (κ '' Set.Ioo (-ε) ε) (κ 0) ∧
      ¬ HasDerivWithinAt (fun k ↦ s (τ₀ k) / δ (τ₀ k))
        (-(c₂ α / c₁ α) * (2 : ℝ) * (mkLambda β₁ 1 2 - 1 / 2) * 1)
        (κ '' Set.Ioo (-ε) ε) (κ 0)) := by
  intro α β₁; obtain ⟨h1, h2, hcos, _, _⟩ := pi_div_12_props
  have hα : 0 < α ∧ α < Real.pi / 2 := ⟨h1, h2⟩
  have hc₁ := c₁_pos hα; have hc₂ := c₂_pos hα; have hr := mkCriticalX_pos β₁
  refine ⟨?_, ?_⟩
  · let κ : ℝ → ℝ := fun t ↦ (Real.sqrt (c₂ α ^ 2 / (2 * c₁ α) * (1 - t)))⁻¹
    let s : ℝ → ℝ := fun t ↦ Real.sqrt (2 * c₁ α * (1 - t))
    let δ : ℝ → ℝ := fun t ↦ s t / mkCriticalX β₁
    have ha : ∀ t < (1 : ℝ), 0 < 2 * c₁ α * (1 - t) :=
      fun t ht ↦ mul_pos (mul_pos zero_lt_two hc₁) (sub_pos.mpr ht)
    have hsk_eq : ∀ t < (1 : ℝ), s t * κ t = 2 * c₁ α / c₂ α := fun t ht ↦ by
      dsimp [s, κ]; rw [← div_eq_mul_inv, ← Real.sqrt_div (ha t ht).le,
        show 2 * c₁ α * (1 - t) / (c₂ α ^ 2 / (2 * c₁ α) * (1 - t)) = (2 * c₁ α / c₂ α) ^ 2 by
          field_simp [(sub_pos.mpr ht).ne', hc₁.ne', hc₂.ne'], Real.sqrt_sq (by positivity)]
    have hκ_eq : ∀ t < (1 : ℝ), κ t = 2 * c₁ α / (c₂ α * s t) := fun t ht ↦ by
      rw [eq_div_iff (mul_ne_zero hc₂.ne' (Real.sqrt_pos.mpr (ha t ht)).ne'), mul_left_comm,
        mul_comm (κ t), hsk_eq t ht]; field_simp [hc₂.ne']
    have hsol : IsMKSolution α β₁ δ s κ (Set.Ioo 0 1) := by
      rw [isMKSolution_iff]; intro t ht
      have hs : 0 < s t := Real.sqrt_pos.mpr (ha t ht.2); have hδ : 0 < δ t := div_pos hs hr
      have hlam := (mkLambda_eq_half_iff hδ hs).mpr (by dsimp [δ]; field_simp [hr.ne', hs.ne'])
      have hds : HasDerivAt s (-c₁ α / s t) t := ((Real.hasDerivAt_sqrt (ha t ht.2).ne').comp t
        (by simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (2 * c₁ α))).congr_deriv
        (by dsimp [s]; field_simp [hs.ne'])
      have hdκ : HasDerivAt κ (c₁ α * (κ t / s t ^ 2)) t := ((((hds.const_mul (c₂ α)).inv
          (mul_ne_zero hc₂.ne' hs.ne')).const_mul (2 * c₁ α)).congr_of_eventuallyEq
        (Filter.EventuallyEq.symm ((gt_mem_nhds ht.2).mono fun u hu ↦ by
          dsimp only; rw [hκ_eq u hu, div_eq_mul_inv, Pi.inv_apply]))).congr_deriv
        (by rw [hκ_eq t ht.2]; field_simp [hc₁.ne', hc₂.ne', hs.ne'])
      exact ⟨hδ, hs, ((hds.div_const (mkCriticalX β₁)).congr_deriv (by
          rw [hκ_eq t ht.2]; dsimp [δ]; field_simp [hc₂.ne', hr.ne', hs.ne'])).hasDerivWithinAt,
        (hds.congr_deriv (by
          rw [hlam, hκ_eq t ht.2]; field_simp [hc₂.ne', hs.ne'])).hasDerivWithinAt,
        hdκ.hasDerivWithinAt⟩
    have hadm : ∀ t ∈ Set.Ioo (0 : ℝ) 1, mkAdmissible (δ t) (s t) (κ t) := fun t ht ↦ by
      have hs := Real.sqrt_pos.mpr (ha t ht.2); have h1t := sub_pos.mpr ht.2
      have hκ : 0 < κ t := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      have hrx : 1 < mkCriticalX β₁ := by dsimp [β₁]; linarith [gaussianCriticalX_bounds.1]
      rw [mkAdmissible_iff]; exact ⟨div_pos hs hr, div_lt_self hs hrx, hκ,
        (lt_div_iff₀ hκ).mpr (by rw [hsk_eq t ht.2, two_mul_c₁_div_c₂ hcos]; linarith)⟩
    have hclock := (hsol.kappaClock_odes (convex_Ioo 0 1) hα
      fun t ht ↦ ((mkAdmissible_iff _ _ _).mp (hadm t ht)).2.2.1).1
    have ht12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨hmem, hτk, hdδ, _⟩ := hclock.2.2 _ (Set.mem_image_of_mem _ ht12)
    rw [hclock.1.injOn hmem ht12 hτk] at hdδ
    have hnhds := hasDerivAt_Ioo_image_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hclock.1 fun t ht ↦
      ((hsol.hasDerivWithinAt_kappa ht).const_mul (c₂ α / c₁ α)).continuousWithinAt
    have hadm12 := (mkAdmissible_iff _ _ _).mp (hadm (1 / 2) ht12)
    exact ⟨δ, s, κ, hsol, hadm, hdδ, fun hbad ↦ absurd ((hdδ.hasDerivAt hnhds).unique
      (hbad.hasDerivAt hnhds)) (by linarith [mul_pos (hadm12.1.trans hadm12.2.1) hadm12.1])⟩
  · let f := fun w ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm (mkRawVectorField α β₁ w)
    let w₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 2, 1]
    have hw₀ : w₀ 0 = 1 ∧ w₀ 1 = 2 ∧ w₀ 2 = 1 := ⟨rfl, rfl, rfl⟩
    have hcd : ContDiffAt ℝ ∞ f w₀ := by
      have hp (i : Fin 3) : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) w₀ := by
        simpa only [EuclideanSpace.coe_proj] using
          ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ∞)).contDiffAt (x := w₀)
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp w₀ ?_
      rw [mkRawVectorField_def, contDiffAt_pi]; intro i; fin_cases i
      · exact contDiffAt_const.mul (((hp 2).mul (hp 0)).div (hp 1) (by norm_num [hw₀.2.1]))
      · exact (contDiffAt_const.mul (hp 2)).mul (((((hp 1).div (hp 0) (by norm_num [hw₀.1])).log
          (by norm_num [hw₀.1, hw₀.2.1])).add (contDiffAt_const (c := β₁))).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ mkLambda_def β₁ (w 0) (w 1)))
      · exact contDiffAt_const.mul ((hp 2).div ((hp 1).pow 2) (by norm_num [hw₀.2.1]))
    obtain ⟨ε₀, hε₀, _, r, _, _, hr_pos, hpl⟩ :=
      IsPicardLindelof.of_contDiffAt_one (hcd.of_le (by simp))
    obtain ⟨γ, hγ0, hγd⟩ := (hpl 0).exists_eq_forall_mem_Icc_hasDerivWithinAt
      (mem_closedBall_self hr_pos.le)
    have hγc : ContinuousAt γ 0 := ((hγd 0 ⟨by linarith, by linarith⟩).hasDerivAt
      (Icc_mem_nhds (by linarith) (by linarith))).continuousAt
    have hlt (i : Fin 3) (hi : 0 < w₀ i) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < γ t i :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp hγc).eventually
        (lt_mem_nhds (by simpa [hγ0] using hi))
    obtain ⟨η, hη, hη_mem⟩ := Metric.eventually_nhds_iff.mp ((hlt 0 (by simp [hw₀.1])).and
      ((hlt 1 (by simp [hw₀.2.1])).and (hlt 2 (by simp [hw₀.2.2]))))
    let ε := min ε₀ η; have hε : 0 < ε := lt_min hε₀ hη
    let δ := fun t ↦ γ t 0; let s := fun t ↦ γ t 1; let κ := fun t ↦ γ t 2
    have hpos : ∀ t ∈ Set.Ioo (-ε) ε, 0 < δ t ∧ 0 < s t ∧ 0 < κ t := fun t ht ↦ hη_mem (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1, min_le_right ε₀ η], by linarith [ht.2, min_le_right ε₀ η]⟩)
    have hsol : IsMKSolution α β₁ δ s κ (Set.Ioo (-ε) ε) := by
      rw [isMKSolution_iff]; intro t ht
      obtain ⟨h1, h2⟩ := Set.Ioo_subset_Ioo (neg_le_neg (min_le_left ε₀ η)) (min_le_left ε₀ η) ht
      have hcomp (i : Fin 3) : HasDerivWithinAt (fun u ↦ γ u i) (mkRawVectorField α β₁ (γ t) i)
          (Set.Ioo (-ε) ε) t := (((hasFDerivAt_euc3Proj i (γ t)).comp_hasDerivAt t ((hγd t
        ⟨by linarith, by linarith⟩).hasDerivAt (Icc_mem_nhds (by linarith)
          (by linarith)))).congr_deriv (by simp [f])).hasDerivWithinAt
      exact ⟨(hpos t ht).1, (hpos t ht).2.1, hcomp 0, hcomp 1, hcomp 2⟩
    have hclock := hsol.kappaClock_odes (convex_Ioo (-ε) ε) hα fun t ht ↦ (hpos t ht).2.2
    have ht0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
    have h0 : δ 0 = 1 ∧ s 0 = 2 ∧ κ 0 = 1 := by simp [δ, s, κ, hγ0, hw₀.1, hw₀.2.1, hw₀.2.2]
    obtain ⟨hmem1, hτ1, _, _, _, hdx1⟩ := hclock.1.2.2 _ (Set.mem_image_of_mem _ ht0)
    obtain ⟨hmem2, hτ2, hdx2⟩ := hclock.2.2.2 _ (Set.mem_image_of_mem _ ht0)
    simp only [hclock.1.1.injOn hmem1 ht0 hτ1, h0.1, h0.2.1, div_one] at hdx1
    simp only [hclock.2.1.injOn hmem2 ht0 hτ2, h0.1, h0.2.1, div_one] at hdx2
    have hnhds1 := hasDerivAt_Ioo_image_mem_nhds (by linarith : -ε < 0) hε hclock.1.1
      fun t ht ↦ ((hsol.hasDerivWithinAt_kappa ht).const_mul (c₂ α / c₁ α)).continuousWithinAt
    have hnhds2 := hasDerivAt_Ioo_image_mem_nhds (by linarith : -ε < 0) hε hclock.2.1
      fun t ht ↦ (hsol.hasDerivWithinAt_kappa ht).continuousWithinAt
    have hlam : mkLambda β₁ 1 2 - 1 / 2 ≠ 0 := by
      dsimp [β₁]; rw [mkLambda_def, gaussianBeta₁_def, div_one]; linarith [Real.log_two_gt_d9]
    refine ⟨δ, s, κ, ε, hε, h0.1, h0.2.1, h0.2.2, hsol, fun t ht ↦ (hpos t ht).2.2, hdx1,
      fun hbad ↦ ?_, hdx2, fun hbad ↦ ?_⟩
    · have heq := (hdx1.hasDerivAt hnhds1).unique (hbad.hasDerivAt hnhds1)
      exact absurd (mul_left_cancel₀ hlam (by linarith) : (2 : ℝ) ^ 2 = 2) (by norm_num)
    · have heq := (hdx2.hasDerivAt hnhds2).unique (hbad.hasDerivAt hnhds2)
      exact absurd (mul_left_cancel₀ (mul_ne_zero (div_pos hc₂ hc₁).ne' hlam)
        (by linear_combination -heq) : (2 : ℝ) ^ 2 = 2) (by norm_num)

end CompiledErrata
end Papers.arxiv_2011_10864
end
