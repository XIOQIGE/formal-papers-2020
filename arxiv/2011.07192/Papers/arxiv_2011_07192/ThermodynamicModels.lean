module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Chun Liu, Andrei Tarfulea,
   "Positivity of temperature for some non-isothermal fluid models", arXiv:2011.07192,
   https://arxiv.org/abs/2011.07192, DOI: https://doi.org/10.1016/j.jde.2022.08.025. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07192.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Thermodynamic Framework, Variational Darcy Law, and Non-Isothermal Models

Formalization of Sections 2 and 3 (`main.tex:161-502`) of `arXiv:2011.07192` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2011_07192.internalEnergy_eq_sub_theta_deriv`, `deriv_legendre_entropy`,
  `deriv_legendre_density`, `deriv_thermoPressure_theta`, `gradient_thermoPressure`,
  `gradient_thermoPressure_legendre`: thermodynamic Legendre identities and pressure derivatives.
- `Papers.arxiv_2011_07192.jacobi_det_variation`,
  `integral_mul_pointwiseDiv_eq_integral_neg_gradient_inner`, `lagrangianIntegrand_hasDerivAt`,
  `lagrangianAction_hasDerivAt`, `dissipation_hasDerivAt`, `darcy_of_force_balance`,
  `darcy_variational`: variational derivation of Darcy's law `\nabla p = -\rho u`.
- `Papers.arxiv_2011_07192.firstLaw_iff_entropyLaw`, `entropy_to_temp_eq`: equivalence of the
  first law and entropy balance equation, and general temperature transport equation.
- `Papers.arxiv_2011_07192.idealGas_specificEntropy`, `idealGas_thermoPressure`,
  `idealGas_deriv_thermoPressure_theta`, `idealGas_deriv_specificEntropy_theta`,
  `isIdealGasPDE_of_thermoLaws`, and their porous media (`porousMedia_*`, `isPorousMediaPDE_*`)
  and generalized porous media (`genPorousMedia_*`, `isGenPorousMediaPDE_*`) counterparts.

## Formalization Notes

Clarifies two minor typographical errors in `main.tex`:
- `main.tex:172` prints `\Psi - \partial_\theta \Psi` for `e = \Psi + \eta\theta`, omitting
  `\theta` (`internalEnergy_eq_sub_theta_deriv`).
- `main.tex:430` prints `\theta \rho^{\alpha - 1} \nabla \cdot u` in `\eqref{pmpre3}` instead of
  `\rho^\alpha \nabla \cdot u` from `\partial_\theta p` (`\eqref{pmp}`).
-/

public section

namespace Papers.arxiv_2011_07192

open Filter InnerProductSpace Laplacian MeasureTheory Set Topology
open scoped ContDiff Distributions Gradient InnerProductSpace

/-! ### Private calculus, gradient, matrix, and divergence helpers -/

private lemma deriv_uncurry_fst {F : ℝ × ℝ → ℝ} {a b : ℝ} (hF : DifferentiableAt ℝ F (a, b)) :
    deriv (fun r ↦ F (r, b)) a = fderiv ℝ F (a, b) (1, 0) := by
  have hc : HasDerivAt (fun r ↦ F (r, b)) _ a :=
    (hF.hasFDerivAt.comp a ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))).hasDerivAt
  simpa using hc.deriv

private lemma deriv_uncurry_snd {F : ℝ × ℝ → ℝ} {a b : ℝ} (hF : DifferentiableAt ℝ F (a, b)) :
    deriv (fun s ↦ F (a, s)) b = fderiv ℝ F (a, b) (0, 1) := by
  have hc : HasDerivAt (fun s ↦ F (a, s)) _ b :=
    (hF.hasFDerivAt.comp b ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))).hasDerivAt
  simpa using hc.deriv

private lemma fderiv_prod_apply_pair {F : ℝ × ℝ → ℝ} {a b : ℝ}
    (hF : DifferentiableAt ℝ F (a, b)) (u v : ℝ) :
    fderiv ℝ F (a, b) (u, v) =
      u * deriv (fun r ↦ F (r, b)) a + v * deriv (fun s ↦ F (a, s)) b := by
  have huv : (u, v) = u • (1, (0 : ℝ)) + v • ((0 : ℝ), 1) := by ext <;> simp
  rw [huv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    deriv_uncurry_fst hF, deriv_uncurry_snd hF]

private lemma hasDerivAt_comp₂ {F : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {t f' g' : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (f t, g t))
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ F (f s) (g s))
      (f' * deriv (fun r ↦ F r (g t)) (f t) + g' * deriv (fun ϑ ↦ F (f t) ϑ) (g t)) t := by
  have hc := (hF.hasFDerivAt.comp t (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).hasDerivAt
  change HasDerivAt (fun s ↦ F (f s) (g s)) _ t at hc
  simpa [ContinuousLinearMap.comp_apply, fderiv_prod_apply_pair hF f' g'] using hc

private lemma hasDerivWithinAt_comp₂ {F : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {S : Set ℝ} {t f' g' : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (f t, g t))
    (hf : HasDerivWithinAt f f' S t) (hg : HasDerivWithinAt g g' S t) :
    HasDerivWithinAt (fun s ↦ F (f s) (g s))
      (f' * deriv (fun r ↦ F r (g t)) (f t) + g' * deriv (fun ϑ ↦ F (f t) ϑ) (g t)) S t := by
  have hc := (hF.hasFDerivAt.comp_hasFDerivWithinAt t
    (hf.hasFDerivWithinAt.prodMk hg.hasFDerivWithinAt)).hasDerivWithinAt
  change HasDerivWithinAt (fun s ↦ F (f s) (g s)) _ S t at hc
  simpa [ContinuousLinearMap.comp_apply, fderiv_prod_apply_pair hF f' g'] using hc

private lemma diffAt_fst {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (a, b)) :
    DifferentiableAt ℝ (fun r ↦ F r b) a := by
  change DifferentiableAt ℝ (Function.uncurry F ∘ fun r ↦ (r, b)) a
  exact hF.comp a (differentiableAt_id.prodMk (differentiableAt_const b))

private lemma diffAt_snd {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (a, b)) :
    DifferentiableAt ℝ (fun s ↦ F a s) b := by
  change DifferentiableAt ℝ (Function.uncurry F ∘ fun s ↦ (a, s)) b
  exact hF.comp b ((differentiableAt_const a).prodMk differentiableAt_id)

private lemma diffAt_comp₂ {F : ℝ → ℝ → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hF : DifferentiableAt ℝ (Function.uncurry F) (f x, g x))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ F (f y) (g y)) x := by
  change DifferentiableAt ℝ (Function.uncurry F ∘ fun y ↦ (f y, g y)) x
  exact hF.comp x (hf.prodMk hg)

private lemma contDiffAt_eventually_diff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ p in 𝓝 x, DifferentiableAt ℝ f p :=
  (hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)

private lemma contDiffAt_uncurry_partials {Ψ : ℝ → ℝ → ℝ} {a b : ℝ}
    (hΨ : ContDiffAt ℝ 2 (Function.uncurry Ψ) (a, b)) :
    ContDiffAt ℝ 1 (Function.uncurry fun r ϑ ↦ deriv (fun s ↦ Ψ s ϑ) r) (a, b) ∧
    ContDiffAt ℝ 1 (Function.uncurry (specificEntropy Ψ)) (a, b) := by
  have hDF := hΨ.fderiv_right (m := 1) le_rfl
  have hev := contDiffAt_eventually_diff hΨ
  refine ⟨((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.contDiffAt.comp (a, b)
      hDF).congr_of_eventuallyEq (hev.mono fun _ hp ↦ deriv_uncurry_fst hp), ?_⟩
  exact (((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.contDiffAt.comp (a, b)
    hDF).neg).congr_of_eventuallyEq
    (hev.mono fun _ hp ↦ by
      rw [Function.uncurry_apply_pair, specificEntropy_apply]
      exact congrArg Neg.neg (deriv_uncurry_snd hp))

private lemma gradient_eq_of_fderiv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hf : HasFDerivAt f L x) (g : EuclideanSpace ℝ (Fin n)) (hg : ∀ v, L v = ⟪g, v⟫_ℝ) :
    ∇ f x = g :=
  ext_inner_right ℝ fun v ↦ by rw [inner_gradient_left, hf.fderiv, hg v]

private lemma gradient_comp₂ {n : ℕ} {F : ℝ → ℝ → ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (f x, g x))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ F (f y) (g y)) x =
      deriv (fun r ↦ F r (g x)) (f x) • ∇ f x + deriv (fun ϑ ↦ F (f x) ϑ) (g x) • ∇ g x := by
  have hcomp := hF.hasFDerivAt.comp x (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  change HasFDerivAt (fun y ↦ F (f y) (g y)) _ x at hcomp
  refine gradient_eq_of_fderiv hcomp _ fun v ↦ ?_
  change fderiv ℝ (Function.uncurry F) (f x, g x) (fderiv ℝ f x v, fderiv ℝ g x v) = _
  rw [fderiv_prod_apply_pair hF, inner_add_left, inner_smul_left, inner_smul_left,
    inner_gradient_left, inner_gradient_left]
  simp [mul_comm]

private lemma gradient_mul_at {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = g x • ∇ f x + f x • ∇ g x :=
  gradient_eq_of_fderiv (hf.hasFDerivAt.mul hg.hasFDerivAt) _ fun v ↦ by
    simp [inner_add_left, inner_smul_left, inner_gradient_left]; ring

private lemma gradient_inv_at {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hf0 : f x ≠ 0) :
    ∇ (fun y ↦ (f y)⁻¹) x = (-(f x ^ 2)⁻¹) • ∇ f x :=
  gradient_eq_of_fderiv ((hasDerivAt_inv hf0).comp_hasFDerivAt x hf.hasFDerivAt) _ fun v ↦ by
    simp [inner_smul_left, inner_gradient_left]

private lemma gradient_rpow_const_at {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ} (hf : DifferentiableAt ℝ f x) (hf0 : 0 < f x) :
    ∇ (fun y ↦ f y ^ α) x = (α * f x ^ (α - 1)) • ∇ f x :=
  gradient_eq_of_fderiv
    ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hf0.ne')).comp_hasFDerivAt x hf.hasFDerivAt)
    _ fun v ↦ by simp [inner_smul_left, inner_gradient_left]

private lemma gradient_const_mul_at {n : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    ∇ (fun y ↦ c * f y) x = c • ∇ f x :=
  gradient_eq_of_fderiv (hf.hasFDerivAt.const_mul c) _ fun v ↦ by
    simp [inner_smul_left, inner_gradient_left]

private lemma clm_det_eq_matrix_det {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    L.det = ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L).det := by
  simpa using Matrix.det_toEuclideanCLM ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L)

private lemma pointwiseDiv_gradient {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.pointwiseDiv (∇ f) x = Δ f x := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
    TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]

private lemma trace_symm_comp_eq_pointwiseDiv {n : ℕ}
    {Dx DyT : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hdet : IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm Dx).det)
    {yTilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n)}
    (hDyT : DyT = fderiv ℝ yTilde z) :
    Matrix.trace (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm Dx)⁻¹ *
        (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DyT.comp Dx)) =
      TauCeti.PDE.pointwiseDiv yTilde z := by
  let Ax := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm Dx
  let AyT := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm DyT
  have htr : Matrix.trace (Ax⁻¹ * (AyT * Ax)) = Matrix.trace AyT := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Ax⁻¹ * AyT) Ax, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Ax hdet, Matrix.one_mul]
  have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DyT.comp Dx) = AyT * Ax :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm.map_mul DyT Dx
  rw [hmul, htr, TauCeti.PDE.pointwiseDiv_apply,
    ← hDyT, ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply DyT).symm,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  congr 1; ext i j
  rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr,
    ContinuousLinearMap.coe_coe, Matrix.toEuclideanCLM_apply_apply]
  simp [AyT]

private lemma spaceSlice_contDiff {n : ℕ} {T : ℝ} {m : WithTop ℕ∞}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ m f (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ m (fun y ↦ f (t, y)) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ ↦ ⟨ht, trivial⟩

private lemma timeSlice_hasDerivWithinAt {n : ℕ} {T : ℝ} {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivWithinAt (fun s ↦ f (s, x)) (timeDeriv (Ico 0 T) f t x) (Ico 0 T) t := by
  have ht_diff : ContDiffOn ℝ 1 (fun s ↦ f (s, x)) (Ico 0 T) :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hs ↦ ⟨hs, trivial⟩
  rw [timeDeriv_apply]
  exact (ht_diff.differentiableOn one_ne_zero t ht).hasDerivWithinAt

private lemma timeDeriv_mul_at {n : ℕ} {T : ℝ} {f g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} (ht : t ∈ Ico 0 T) {x : EuclideanSpace ℝ (Fin n)}
    (hf : HasDerivWithinAt (fun s ↦ f (s, x)) (timeDeriv (Ico 0 T) f t x) (Ico 0 T) t)
    (hg : HasDerivWithinAt (fun s ↦ g (s, x)) (timeDeriv (Ico 0 T) g t x) (Ico 0 T) t) :
    timeDeriv (Ico 0 T) (fun p ↦ f p * g p) t x =
      timeDeriv (Ico 0 T) f t x * g (t, x) + f (t, x) * timeDeriv (Ico 0 T) g t x := by
  rw [timeDeriv_apply]
  exact (hf.mul hg).derivWithin (uniqueDiffOn_Ico 0 T t ht)

private lemma spaceDiv_const_smul {n : ℕ} (c : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (hu : DifferentiableAt ℝ (fun y ↦ u (t, y)) x) :
    spaceDiv (fun p ↦ c • u p) t x = c * spaceDiv u t x := by
  have hfd : fderiv ℝ (fun y ↦ c • u (t, y)) x = c • fderiv ℝ (fun y ↦ u (t, y)) x :=
    (hu.hasFDerivAt.const_smul c : HasFDerivAt (fun y ↦ c • u (t, y)) _ x).fderiv
  rw [spaceDiv_apply, spaceDiv_apply, TauCeti.PDE.pointwiseDiv_apply,
    TauCeti.PDE.pointwiseDiv_apply, hfd, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.map_smul, smul_eq_mul]

private lemma spaceDiv_smul_eq {n : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ (fun y ↦ f (t, y)) x)
    (hu : DifferentiableAt ℝ (fun y ↦ u (t, y)) x) :
    spaceDiv (fun p ↦ f p • u p) t x =
      ⟪spaceGrad f t x, u (t, x)⟫_ℝ + f (t, x) * spaceDiv u t x := by
  rw [spaceDiv_apply, spaceDiv_apply, spaceGrad_apply, TauCeti.PDE.pointwiseDiv_apply,
    TauCeti.PDE.pointwiseDiv_apply, TauCeti.trace_fderiv_smul hf hu, inner_gradient_left,
    add_comm]

private lemma theta_mul_spaceDiv_inv_heatFlux {n : ℕ} {T : ℝ} {t : ℝ} (ht : t ∈ Ico 0 T)
    {x : EuclideanSpace ℝ (Fin n)} {κ₃ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : ContDiffOn ℝ 2 θ (Ico 0 T ×ˢ univ))
    (hκ₃ : DifferentiableAt ℝ (fun y ↦ κ₃ (t, y)) x) (hθ_ne : θ (t, x) ≠ 0) :
    θ (t, x) * spaceDiv (fun p ↦ (θ p)⁻¹ • (κ₃ p • spaceGrad θ p.1 p.2)) t x +
        κ₃ (t, x) * ‖spaceGrad θ t x‖ ^ 2 / θ (t, x) =
      spaceDiv (fun p ↦ κ₃ p • spaceGrad θ p.1 p.2) t x := by
  have hθ_c2 := spaceSlice_contDiff hθ ht
  have hθ_diff := (hθ_c2.differentiable (by norm_num)) x
  have hgrad_diff : DifferentiableAt ℝ (fun y ↦ spaceGrad θ t y) x := by
    simpa only [spaceGrad_def] using
      (hθ_c2.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [spaceDiv_smul_eq (fun p ↦ (θ p)⁻¹) (fun p ↦ κ₃ p • spaceGrad θ p.1 p.2) t x
    (hθ_diff.inv hθ_ne) (hκ₃.smul hgrad_diff)]
  have hgrad_inv : spaceGrad (fun p ↦ (θ p)⁻¹) t x = (-(θ (t, x) ^ 2)⁻¹) • spaceGrad θ t x := by
    simpa only [spaceGrad_apply] using gradient_inv_at hθ_diff hθ_ne
  rw [hgrad_inv, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [starRingEnd_apply, star_trivial]
  field_simp [hθ_ne]; ring

/-! ### Section 1: Thermodynamic State Identities (`main.tex:166-203`) -/

/-- Clarified definition of specific internal energy (`main.tex:172`, where `\theta` was omitted):
`e(\rho, \theta) = \Psi(\rho, \theta) - \theta\,\partial_\theta \Psi(\rho, \theta)`. -/
theorem internalEnergy_eq_sub_theta_deriv (Ψ : ℝ → ℝ → ℝ) (ρ θ : ℝ) :
    internalEnergy Ψ ρ θ = Ψ ρ θ - θ * deriv (fun ϑ ↦ Ψ ρ ϑ) θ := by
  simp only [internalEnergy_apply, specificEntropy_apply]; ring

/-- Legendre entropy derivative identity (`\eqref{deentropy}`, `main.tex:186`):
`\partial_\eta e_1(\rho, \eta) = \theta(\rho, \eta)`. -/
theorem deriv_legendre_entropy {Ψ θFun : ℝ → ℝ → ℝ} {ρ η : ℝ}
    (hΨ : ContDiffAt ℝ 1 (Function.uncurry Ψ) (ρ, θFun ρ η))
    (hθ : ContDiffAt ℝ 1 (Function.uncurry θFun) (ρ, η))
    (hinv : ∀ᶠ p : ℝ × ℝ in 𝓝 (ρ, η), specificEntropy Ψ p.1 (θFun p.1 p.2) = p.2) :
    deriv (fun s ↦ internalEnergy Ψ ρ (θFun ρ s)) η = θFun ρ η := by
  have hΨ_ϑ := diffAt_snd (hΨ.differentiableAt one_ne_zero)
  have hθ_s := diffAt_snd (hθ.differentiableAt one_ne_zero)
  have hinv_s : ∀ᶠ s in 𝓝 η, specificEntropy Ψ ρ (θFun ρ s) = s :=
    (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun s ↦ (ρ, s)) η).eventually hinv
  have hderiv_Ψ : deriv (fun ϑ ↦ Ψ ρ ϑ) (θFun ρ η) = -η := by
    rw [← neg_neg (deriv _ _), ← specificEntropy_apply, hinv.self_of_nhds]
  have hsum : HasDerivAt (fun s ↦ Ψ ρ (θFun ρ s) + s * θFun ρ s) (θFun ρ η) η := by
    have hd : HasDerivAt (fun s ↦ Ψ ρ (θFun ρ s) + s * θFun ρ s) _ η :=
      (hΨ_ϑ.hasDerivAt.comp η hθ_s.hasDerivAt).add ((hasDerivAt_id η).mul hθ_s.hasDerivAt)
    rw [hderiv_Ψ] at hd
    refine hd.congr_deriv ?_
    simp
  exact (hsum.congr_of_eventuallyEq (hinv_s.mono fun s hs ↦ by
    rw [internalEnergy_apply, hs])).deriv

/-- Legendre density derivative identity (`\eqref{deentropy}`, `main.tex:186`):
`\partial_\rho e_1(\rho, \eta) = \partial_\rho \Psi(\rho, \theta(\rho, \eta))`. -/
theorem deriv_legendre_density {Ψ θFun : ℝ → ℝ → ℝ} {ρ η : ℝ}
    (hΨ : ContDiffAt ℝ 1 (Function.uncurry Ψ) (ρ, θFun ρ η))
    (hθ : ContDiffAt ℝ 1 (Function.uncurry θFun) (ρ, η))
    (hinv : ∀ᶠ p : ℝ × ℝ in 𝓝 (ρ, η), specificEntropy Ψ p.1 (θFun p.1 p.2) = p.2) :
    deriv (fun r ↦ internalEnergy Ψ r (θFun r η)) ρ =
      deriv (fun r ↦ Ψ r (θFun ρ η)) ρ := by
  have hθ_r := diffAt_fst (hθ.differentiableAt one_ne_zero)
  have hinv_r : ∀ᶠ r in 𝓝 ρ, specificEntropy Ψ r (θFun r η) = η :=
    (continuousAt_id.prodMk continuousAt_const : ContinuousAt (fun r ↦ (r, η)) ρ).eventually hinv
  have hderiv_Ψ : deriv (fun ϑ ↦ Ψ ρ ϑ) (θFun ρ η) = -η := by
    rw [← neg_neg (deriv _ _), ← specificEntropy_apply, hinv.self_of_nhds]
  have hsum : HasDerivAt (fun r ↦ Ψ r (θFun r η) + η * θFun r η)
      (deriv (fun r ↦ Ψ r (θFun ρ η)) ρ) ρ := by
    have hd : HasDerivAt (fun r ↦ Ψ r (θFun r η) + η * θFun r η) _ ρ :=
      (hasDerivAt_comp₂ (hΨ.differentiableAt one_ne_zero)
        ((hasDerivAt_id ρ) : HasDerivAt (fun r : ℝ ↦ r) 1 ρ)
        hθ_r.hasDerivAt).add (hθ_r.hasDerivAt.const_mul η)
    dsimp only [id_eq] at hd
    rw [hderiv_Ψ] at hd
    refine hd.congr_deriv ?_
    ring
  exact (hsum.congr_of_eventuallyEq (hinv_r.mono fun r hr ↦ by
    rw [internalEnergy_apply, hr])).deriv

/-- Temperature derivative of thermodynamic pressure (`\eqref{ptheta}`, `main.tex:192`):
`\partial_\theta p = \rho \Psi_{\rho\theta} - \Psi_\theta = \eta - \rho \eta_\rho`. -/
theorem deriv_thermoPressure_theta {Ψ : ℝ → ℝ → ℝ} {ρ θ : ℝ}
    (hΨ : ContDiffAt ℝ 2 (Function.uncurry Ψ) (ρ, θ)) :
    deriv (fun ϑ ↦ thermoPressure Ψ ρ ϑ) θ =
      ρ * deriv (fun ϑ ↦ deriv (fun r ↦ Ψ r ϑ) ρ) θ - deriv (fun ϑ ↦ Ψ ρ ϑ) θ ∧
    deriv (fun ϑ ↦ thermoPressure Ψ ρ ϑ) θ =
      specificEntropy Ψ ρ θ - ρ * deriv (fun r ↦ specificEntropy Ψ r θ) ρ := by
  let F : ℝ × ℝ → ℝ := Function.uncurry Ψ
  have hF_ev : ∀ᶠ p in 𝓝 (ρ, θ), HasFDerivAt F (fderiv ℝ F p) p :=
    (contDiffAt_eventually_diff hΨ).mono fun _ hp ↦ hp.hasFDerivAt
  have hDF_diff := (hΨ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ F) (ρ, θ) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ F) (ρ, θ) (0, 1) (1, 0) :=
    second_derivative_symmetric_of_eventually_of_real hF_ev hDF_diff.hasFDerivAt (1, 0) (0, 1)
  have hΨ_ϑ : HasDerivAt (fun ϑ ↦ Ψ ρ ϑ) (fderiv ℝ F (ρ, θ) (0, 1)) θ := by
    have hc := (hF_ev.self_of_nhds.comp θ
      ((hasDerivAt_const θ ρ).prodMk (hasDerivAt_id θ))).hasDerivAt
    change HasDerivAt (fun ϑ ↦ Ψ ρ ϑ) _ θ at hc
    simpa using hc
  have hΨ_ρϑ : HasDerivAt (fun ϑ ↦ deriv (fun r ↦ Ψ r ϑ) ρ)
      (fderiv ℝ (fderiv ℝ F) (ρ, θ) (0, 1) (1, 0)) θ := by
    have h1 : HasDerivAt (fun ϑ ↦ fderiv ℝ F (ρ, ϑ) (1, 0))
        (fderiv ℝ (fderiv ℝ F) (ρ, θ) (0, 1) (1, 0)) θ := by
      have hc := (((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (ρ, θ)
        hDF_diff.hasFDerivAt).comp θ
        ((hasDerivAt_const θ ρ).prodMk (hasDerivAt_id θ))).hasDerivAt
      change HasDerivAt (fun ϑ ↦ fderiv ℝ F (ρ, ϑ) (1, 0)) _ θ at hc
      simpa using hc
    have hev : ∀ᶠ ϑ in 𝓝 θ, deriv (fun r ↦ Ψ r ϑ) ρ = fderiv ℝ F (ρ, ϑ) (1, 0) :=
      ((continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun ϑ ↦ (ρ, ϑ)) θ).eventually
        (contDiffAt_eventually_diff hΨ)).mono fun _ hϑ ↦ deriv_uncurry_fst hϑ
    exact h1.congr_of_eventuallyEq hev
  have hp_ϑ : HasDerivAt (fun ϑ ↦ thermoPressure Ψ ρ ϑ)
      (ρ * fderiv ℝ (fderiv ℝ F) (ρ, θ) (0, 1) (1, 0) - fderiv ℝ F (ρ, θ) (0, 1)) θ :=
    ((hΨ_ρϑ.const_mul ρ).sub hΨ_ϑ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ϑ ↦ by
      simp [thermoPressure_apply])
  have hη_r : HasDerivAt (fun r ↦ specificEntropy Ψ r θ)
      (-(fderiv ℝ (fderiv ℝ F) (ρ, θ) (1, 0) (0, 1))) ρ := by
    have h1 : HasDerivAt (fun r ↦ fderiv ℝ F (r, θ) (0, 1))
        (fderiv ℝ (fderiv ℝ F) (ρ, θ) (1, 0) (0, 1)) ρ := by
      have hc := (((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (ρ, θ)
        hDF_diff.hasFDerivAt).comp ρ
        ((hasDerivAt_id ρ).prodMk (hasDerivAt_const ρ θ))).hasDerivAt
      change HasDerivAt (fun r ↦ fderiv ℝ F (r, θ) (0, 1)) _ ρ at hc
      simpa using hc
    have hev : ∀ᶠ r in 𝓝 ρ, specificEntropy Ψ r θ = -(fderiv ℝ F (r, θ) (0, 1)) :=
      ((continuousAt_id.prodMk continuousAt_const : ContinuousAt (fun r ↦ (r, θ)) ρ).eventually
        (contDiffAt_eventually_diff hΨ)).mono fun _ hr ↦ by
          rw [specificEntropy_apply]
          exact congrArg Neg.neg (deriv_uncurry_snd hr)
    exact h1.neg.congr_of_eventuallyEq hev
  refine ⟨by rw [hp_ϑ.deriv, hΨ_ρϑ.deriv, hΨ_ϑ.deriv], ?_⟩
  rw [hp_ϑ.deriv, hη_r.deriv, specificEntropy_apply, hΨ_ϑ.deriv, hsymm]; ring

/-- Spatial gradient of thermodynamic pressure (`\eqref{nablap}`, `main.tex:198-200`):
`\nabla p = (\Psi_{\rho\rho}\nabla\rho + \Psi_{\rho\theta}\nabla\theta)\rho + \eta\nabla\theta`.
-/
theorem gradient_thermoPressure {n : ℕ} {Ψ : ℝ → ℝ → ℝ}
    {ρ θ : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n))
    (hΨ : ContDiff ℝ 2 (Function.uncurry Ψ)) (hρ : ContDiff ℝ 2 ρ) (hθ : ContDiff ℝ 2 θ) :
    ∇ (fun y ↦ thermoPressure Ψ (ρ y) (θ y)) x =
      ρ x • (deriv (fun r ↦ deriv (fun s ↦ Ψ s (θ x)) r) (ρ x) • ∇ ρ x +
        deriv (fun ϑ ↦ deriv (fun s ↦ Ψ s ϑ) (ρ x)) (θ x) • ∇ θ x) +
        specificEntropy Ψ (ρ x) (θ x) • ∇ θ x := by
  let Ψρ : ℝ → ℝ → ℝ := fun r ϑ ↦ deriv (fun s ↦ Ψ s ϑ) r
  have hΨ_diff := (hΨ.differentiable (by norm_num)) (ρ x, θ x)
  have hΨρ_diff :=
    (contDiffAt_uncurry_partials (hΨ.contDiffAt (x := (ρ x, θ x)))).1.differentiableAt
      one_ne_zero
  have hρ_diff := (hρ.differentiable (by norm_num)) x
  have hθ_diff := (hθ.differentiable (by norm_num)) x
  have hcomp : DifferentiableAt ℝ (fun y ↦ Ψρ (ρ y) (θ y)) x :=
    diffAt_comp₂ hΨρ_diff hρ_diff hθ_diff
  have hΨcomp : DifferentiableAt ℝ (fun y ↦ Ψ (ρ y) (θ y)) x :=
    diffAt_comp₂ hΨ_diff hρ_diff hθ_diff
  have hmul_diff : DifferentiableAt ℝ (fun y ↦ ρ y * Ψρ (ρ y) (θ y)) x := hρ_diff.mul hcomp
  have hp_eq : (fun y ↦ thermoPressure Ψ (ρ y) (θ y)) =
      (fun y ↦ ρ y * Ψρ (ρ y) (θ y)) - fun y ↦ Ψ (ρ y) (θ y) :=
    funext fun y ↦ by simp [thermoPressure_apply, Ψρ]
  rw [hp_eq, TauCeti.gradient_sub hmul_diff hΨcomp,
    gradient_mul_at hρ_diff hcomp, gradient_comp₂ hΨρ_diff hρ_diff hθ_diff,
    gradient_comp₂ hΨ_diff hρ_diff hθ_diff]
  simp only [Ψρ, specificEntropy_apply, smul_add, smul_smul]; module

/-- Legendre-variable gradient identity (`\eqref{nablap}`, `main.tex:201`):
`\nabla p = \rho \nabla e_{1\rho} + \eta \nabla \theta` and `\nabla \theta = \nabla e_{1\eta}`.
-/
theorem gradient_thermoPressure_legendre {n : ℕ} {Ψ e₁ : ℝ → ℝ → ℝ}
    {ρ θ : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n))
    (hΨ : ContDiff ℝ 2 (Function.uncurry Ψ)) (hρ : ContDiff ℝ 2 ρ) (hθ : ContDiff ℝ 2 θ)
    (he₁ : ∀ᶠ q : ℝ × ℝ in 𝓝 (ρ x, θ x),
      deriv (fun s ↦ e₁ q.1 s) (specificEntropy Ψ q.1 q.2) = q.2 ∧
      deriv (fun r ↦ e₁ r (specificEntropy Ψ q.1 q.2)) q.1 = deriv (fun r ↦ Ψ r q.2) q.1) :
    ∇ (fun y ↦ thermoPressure Ψ (ρ y) (θ y)) x =
      ρ x • ∇ (fun y ↦ deriv (fun r ↦ e₁ r (specificEntropy Ψ (ρ y) (θ y))) (ρ y)) x +
        specificEntropy Ψ (ρ x) (θ x) • ∇ θ x ∧
    ∇ (fun y ↦ thermoPressure Ψ (ρ y) (θ y)) x =
      ρ x • ∇ (fun y ↦ deriv (fun r ↦ e₁ r (specificEntropy Ψ (ρ y) (θ y))) (ρ y)) x +
        specificEntropy Ψ (ρ x) (θ x) •
          ∇ (fun y ↦ deriv (fun s ↦ e₁ (ρ y) s) (specificEntropy Ψ (ρ y) (θ y))) x := by
  let Ψρ : ℝ → ℝ → ℝ := fun r ϑ ↦ deriv (fun s ↦ Ψ s ϑ) r
  have hΨρ_diff :=
    (contDiffAt_uncurry_partials (hΨ.contDiffAt (x := (ρ x, θ x)))).1.differentiableAt
      one_ne_zero
  have hρ_diff := (hρ.differentiable (by norm_num)) x
  have hθ_diff := (hθ.differentiable (by norm_num)) x
  have hev : ∀ᶠ y in 𝓝 x,
      deriv (fun s ↦ e₁ (ρ y) s) (specificEntropy Ψ (ρ y) (θ y)) = θ y ∧
      deriv (fun r ↦ e₁ r (specificEntropy Ψ (ρ y) (θ y))) (ρ y) = Ψρ (ρ y) (θ y) :=
    (hρ_diff.continuousAt.prodMk hθ_diff.continuousAt :
      ContinuousAt (fun y ↦ (ρ y, θ y)) x).eventually he₁
  have hg1_eq : (fun y ↦ deriv (fun r ↦ e₁ r (specificEntropy Ψ (ρ y) (θ y))) (ρ y)) =ᶠ[𝓝 x]
      fun y ↦ Ψρ (ρ y) (θ y) := hev.mono fun _ hy ↦ hy.2
  have hg2_eq : (fun y ↦ deriv (fun s ↦ e₁ (ρ y) s) (specificEntropy Ψ (ρ y) (θ y))) =ᶠ[𝓝 x] θ :=
    hev.mono fun _ hy ↦ hy.1
  have hg1 : ∇ (fun y ↦ deriv (fun r ↦ e₁ r (specificEntropy Ψ (ρ y) (θ y))) (ρ y)) x =
      ∇ (fun y ↦ Ψρ (ρ y) (θ y)) x := by
    simp only [gradient, hg1_eq.fderiv_eq]
  have hg2 : ∇ (fun y ↦ deriv (fun s ↦ e₁ (ρ y) s) (specificEntropy Ψ (ρ y) (θ y))) x =
      ∇ θ x := by
    simp only [gradient, hg2_eq.fderiv_eq]
  have hmain : ∇ (fun y ↦ thermoPressure Ψ (ρ y) (θ y)) x =
      ρ x • ∇ (fun y ↦ Ψρ (ρ y) (θ y)) x + specificEntropy Ψ (ρ x) (θ x) • ∇ θ x := by
    rw [gradient_thermoPressure x hΨ hρ hθ, gradient_comp₂ hΨρ_diff hρ_diff hθ_diff]
  rw [hg1, hg2]; exact ⟨hmain, hmain⟩

/-! ### Section 2: Variational Derivation of Darcy's Law (`main.tex:206-262`) -/

/-- Jacobi's first-variation formula for the deformation gradient determinant (`main.tex:238`). -/
theorem jacobi_det_variation {n : ℕ}
    {x y yTilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : EuclideanSpace ℝ (Fin n)}
    (hx : ContDiffAt ℝ 1 x X) (hyT : ContDiffAt ℝ 1 yTilde (x X))
    (hdet : IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ x X)).det)
    (hcomp : ∀ᶠ Z in 𝓝 X, y Z = yTilde (x Z)) :
    HasDerivAt (fun ε : ℝ ↦ (fderiv ℝ (fun Z ↦ x Z + ε • y Z) X).det)
      ((fderiv ℝ x X).det * TauCeti.PDE.pointwiseDiv yTilde (x X)) 0 := by
  let Dx := fderiv ℝ x X
  let DyT := fderiv ℝ yTilde (x X)
  have hx_diff := hx.differentiableAt one_ne_zero
  have hy_fderiv : HasFDerivAt y (DyT.comp Dx) X :=
    ((hyT.differentiableAt one_ne_zero).hasFDerivAt.comp X
      hx_diff.hasFDerivAt).congr_of_eventuallyEq hcomp
  let Ax := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm Dx
  let Ay := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (DyT.comp Dx)
  have heq : (fun ε : ℝ ↦ (fderiv ℝ (fun Z ↦ x Z + ε • y Z) X).det) =
      fun ε : ℝ ↦ Ax.det * (1 + ε • (Ax⁻¹ * Ay)).det := funext fun ε ↦ by
    have hfd : fderiv ℝ (fun Z ↦ x Z + ε • y Z) X = Dx + ε • (DyT.comp Dx) :=
      (hx_diff.hasFDerivAt.add (hy_fderiv.const_smul ε)).fderiv
    have hmat : Ax + ε • Ay = Ax * (1 + ε • (Ax⁻¹ * Ay)) := by
      rw [mul_add, mul_one, mul_smul_comm, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv Ax hdet, Matrix.one_mul]
    rw [clm_det_eq_matrix_det, hfd, map_add, map_smul, hmat, Matrix.det_mul]
  have hdet_deriv : HasDerivAt (fun ε : ℝ ↦ Ax.det * (1 + ε • (Ax⁻¹ * Ay)).det)
      (Ax.det * Matrix.trace (Ax⁻¹ * Ay)) 0 :=
    (Matrix.hasDerivAt_det_one_add_smul (Ax⁻¹ * Ay)).const_mul Ax.det
  rw [trace_symm_comp_eq_pointwiseDiv hdet (rfl : DyT = fderiv ℝ yTilde (x X))] at hdet_deriv
  exact heq ▸ hdet_deriv.congr_deriv (by rw [← clm_det_eq_matrix_det Dx])

/-- Eulerian conservative-force integration by parts (`\eqref{conforce}`, `main.tex:241`). -/
theorem integral_mul_pointwiseDiv_eq_integral_neg_gradient_inner {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : ContDiff ℝ 1 p)
    (yTilde : 𝓓(⊤, EuclideanSpace ℝ (Fin n))) :
    ∫ x, p x * TauCeti.PDE.pointwiseDiv (yTilde : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) x =
      ∫ x, ⟪-∇ p x, yTilde x⟫_ℝ := by
  have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (Ω := ⊤) (μ := volume) hp.contDiffOn
  calc ∫ x, p x * TauCeti.PDE.pointwiseDiv (yTilde : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)) x
      = ∫ x, TestFunction.divergenceCLM yTilde x • p x :=
          integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only
            rw [TestFunction.divergenceCLM_apply, TauCeti.PDE.pointwiseDiv_apply,
              smul_eq_mul, mul_comm])
    _ = -∫ x, innerSL ℝ (∇ p x) (yTilde x) :=
        hw.integral_divergenceCLM_smul_eq_neg_integral yTilde
    _ = ∫ x, ⟪-∇ p x, yTilde x⟫_ℝ := by
          rw [← integral_neg]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [inner_neg_left])

/-- Pointwise first variation of the Lagrangian action integrand
(`\eqref{Lag}` -> `\eqref{conforce}`). -/
theorem lagrangianIntegrand_hasDerivAt {n : ℕ} {Ψ : ℝ → ℝ → ℝ}
    {x y yTilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : EuclideanSpace ℝ (Fin n)} {ρ₀ θ₀ : ℝ}
    (hx : ContDiffAt ℝ 1 x X) (hyT : ContDiffAt ℝ 1 yTilde (x X))
    (hdet : IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ x X)).det)
    (hcomp : ∀ᶠ Z in 𝓝 X, y Z = yTilde (x Z))
    (hΨ : DifferentiableAt ℝ (fun r ↦ Ψ r θ₀) (ρ₀ / (fderiv ℝ x X).det)) :
    HasDerivAt
      (fun ε : ℝ ↦
        -(Ψ (ρ₀ / (fderiv ℝ (fun Z ↦ x Z + ε • y Z) X).det) θ₀ *
          (fderiv ℝ (fun Z ↦ x Z + ε • y Z) X).det))
      (thermoPressure Ψ (ρ₀ / (fderiv ℝ x X).det) θ₀ * (fderiv ℝ x X).det *
        TauCeti.PDE.pointwiseDiv yTilde (x X)) 0 := by
  let J : ℝ → ℝ := fun ε ↦ (fderiv ℝ (fun Z ↦ x Z + ε • y Z) X).det
  let J₀ : ℝ := (fderiv ℝ x X).det
  have hJ0_eq : J 0 = J₀ := by simp [J, J₀]
  have hJ0_ne : J₀ ≠ 0 := by
    rw [show J₀ = ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ x X)).det from
      clm_det_eq_matrix_det _]
    exact hdet.ne_zero
  have hJ : HasDerivAt J (J₀ * TauCeti.PDE.pointwiseDiv yTilde (x X)) 0 :=
    jacobi_det_variation hx hyT hdet hcomp
  have hdiv : HasDerivAt (fun ε ↦ ρ₀ / J ε)
      (-(ρ₀ / J₀) * TauCeti.PDE.pointwiseDiv yTilde (x X)) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) ρ₀).div hJ (by rwa [hJ0_eq])
    refine hd.congr_deriv ?_
    rw [hJ0_eq]; field_simp [hJ0_ne]; ring
  have hΨ_comp : HasDerivAt (fun ε ↦ Ψ (ρ₀ / J ε) θ₀)
      (deriv (fun r ↦ Ψ r θ₀) (ρ₀ / J₀) *
        (-(ρ₀ / J₀) * TauCeti.PDE.pointwiseDiv yTilde (x X))) 0 :=
    hΨ.hasDerivAt.comp_of_eq 0 hdiv (by rw [hJ0_eq])
  have hmul : HasDerivAt (fun ε ↦ -(Ψ (ρ₀ / J ε) θ₀ * J ε)) _ 0 := (hΨ_comp.mul hJ).neg
  refine hmul.congr_deriv ?_
  rw [hJ0_eq, thermoPressure_apply]; ring

/-- Spatial Lagrangian action first variation (`\eqref{Lag}` -> `\eqref{conforce}`,
`main.tex:224-249`). -/
theorem lagrangianAction_hasDerivAt {n : ℕ} {Ψ : ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {ρ₀ θ₀ p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hx : ContDiff ℝ 1 (x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (hx_det : ∀ X, 0 < (fderiv ℝ (x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) X).det)
    (hΨ : ContDiff ℝ 1 (Function.uncurry Ψ)) (hρ₀ : Continuous ρ₀) (hθ₀ : Continuous θ₀)
    (hp : ContDiff ℝ 1 p)
    (hp_eq : ∀ X, p (x X) = thermoPressure Ψ
      (ρ₀ X / (fderiv ℝ (x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) X).det)
      (θ₀ X))
    (hInt : Integrable fun X ↦
      Ψ (ρ₀ X / (fderiv ℝ (x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) X).det)
          (θ₀ X) *
        (fderiv ℝ (x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) X).det)
    (yTilde : 𝓓(⊤, EuclideanSpace ℝ (Fin n))) :
    HasDerivAt
      (fun ε : ℝ ↦
        -∫ X,
          Ψ (ρ₀ X / (fderiv ℝ (fun Z ↦ x Z + ε • yTilde (x Z)) X).det) (θ₀ X) *
            (fderiv ℝ (fun Z ↦ x Z + ε • yTilde (x Z)) X).det)
      (∫ z, ⟪-∇ p z, yTilde z⟫_ℝ) 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let K₀ : Set E := (x : E → E) ⁻¹' tsupport (yTilde : E → E)
  have hK₀ : IsCompact K₀ := by
    rw [show K₀ = x.symm '' tsupport (yTilde : E → E) by ext X; simp [K₀, x.symm_apply_eq]]
    exact yTilde.hasCompactSupport.image x.symm.continuous
  let Dx : E → E →L[ℝ] E := fun X ↦ fderiv ℝ (x : E → E) X
  let DyTx : E → E →L[ℝ] E := fun X ↦ (fderiv ℝ (yTilde : E → E) (x X)).comp (Dx X)
  let J : ℝ → E → ℝ := fun ε X ↦ (Dx X + ε • DyTx X).det
  let J' : ℝ → E → ℝ := fun ε X ↦
    fderiv ℝ (fun L : E →L[ℝ] E ↦ L.det) (Dx X + ε • DyTx X) (DyTx X)
  have hJ_eq (ε : ℝ) (X : E) : (fderiv ℝ (fun Z ↦ x Z + ε • yTilde (x Z)) X).det = J ε X := by
    have hxX := (hx.differentiable one_ne_zero) X
    have hyX := (yTilde.contDiff.differentiable (by simp)) (x X)
    have hfd : fderiv ℝ (fun Z ↦ x Z + ε • yTilde (x Z)) X = Dx X + ε • DyTx X :=
      (hxX.hasFDerivAt.add ((hyX.hasFDerivAt.comp X hxX.hasFDerivAt).const_smul ε)).fderiv
    rw [hfd]
  have hDx_cont : Continuous Dx := hx.continuous_fderiv one_ne_zero
  have hDyTx_cont : Continuous DyTx :=
    ((yTilde.contDiff.continuous_fderiv (by simp)).comp x.continuous).clm_comp hDx_cont
  have hlin_cont : Continuous (fun q : ℝ × E ↦ Dx q.2 + q.1 • DyTx q.2) :=
    (hDx_cont.comp continuous_snd).add (continuous_fst.smul (hDyTx_cont.comp continuous_snd))
  have hdet_smooth : ContDiff ℝ 1 (fun L : E →L[ℝ] E ↦ L.det) :=
    ContinuousLinearMap.contDiff_det
  have hJ_cont : Continuous (Function.uncurry J) :=
    hdet_smooth.continuous.comp hlin_cont
  have hJ'_cont : Continuous (Function.uncurry J') :=
    ((hdet_smooth.continuous_fderiv one_ne_zero).comp hlin_cont).clm_apply
      (hDyTx_cont.comp continuous_snd)
  have hJ0_pos (X : E) : 0 < J 0 X := by
    rw [← hJ_eq 0 X]; simpa [zero_smul, add_zero] using hx_det X
  have hout (X : E) (hX : X ∉ K₀) : DyTx X = 0 := by
    have hev : (fun Z ↦ yTilde (x Z)) =ᶠ[𝓝 X] fun _ ↦ (0 : E) := by
      filter_upwards [((isClosed_tsupport _).isOpen_compl.preimage x.continuous).mem_nhds hX]
        with Z hZ using image_eq_zero_of_notMem_tsupport hZ
    have hfd0 : fderiv ℝ (fun Z ↦ yTilde (x Z)) X = 0 := by rw [hev.fderiv_eq]; simp
    have hfd1 : fderiv ℝ (fun Z ↦ yTilde (x Z)) X = DyTx X :=
      (((yTilde.contDiff.differentiable (by simp)) (x X)).hasFDerivAt.comp X
        ((hx.differentiable one_ne_zero) X).hasFDerivAt).fderiv
    rw [← hfd1, hfd0]
  obtain ⟨δ, hδ0, hδ_pos⟩ : ∃ δ > 0, ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ X ∈ K₀, 0 < J ε X := by
    by_cases hne : K₀.Nonempty
    · obtain ⟨U, V, hU, _, h0U, hK₀V, hUV⟩ := generalized_tube_lemma isCompact_singleton hK₀
        (isOpen_lt continuous_const hJ_cont) (by rintro ⟨ε, X⟩ ⟨rfl, _⟩; exact hJ0_pos X)
      obtain ⟨δ, hδ0, hδU⟩ := Metric.isOpen_iff.mp hU 0 (h0U rfl)
      exact ⟨δ, hδ0, fun ε hε X hX ↦
        show 0 < Function.uncurry J (ε, X) from hUV ⟨hδU hε, hK₀V hX⟩⟩
    · exact ⟨1, one_pos, fun _ _ X hX ↦ False.elim (hne ⟨X, hX⟩)⟩
  have hJ_pos : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ X : E, 0 < J ε X := fun ε hε X ↦ by
    by_cases hX : X ∈ K₀ <;> [exact hδ_pos ε hε X hX; simpa [J, hout X hX] using hJ0_pos X]
  let Ψρ : ℝ × ℝ → ℝ := fun q ↦ deriv (fun r ↦ Ψ r q.2) q.1
  have hΨρ_cont : Continuous Ψρ := by
    rw [show Ψρ = fun q ↦ fderiv ℝ (Function.uncurry Ψ) q (1, 0) from
      funext fun q ↦ deriv_uncurry_fst ((hΨ.differentiable one_ne_zero) q)]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).continuous.comp
      (hΨ.continuous_fderiv one_ne_zero)
  let F : ℝ → E → ℝ := fun ε X ↦ Ψ (ρ₀ X / J ε X) (θ₀ X) * J ε X
  let F' : ℝ → E → ℝ := fun ε X ↦
    (Ψ (ρ₀ X / J ε X) (θ₀ X) - (ρ₀ X / J ε X) * Ψρ (ρ₀ X / J ε X, θ₀ X)) * J' ε X
  let δ' := δ / 2
  have hsub : Metric.closedBall (0 : ℝ) δ' ⊆ Metric.ball (0 : ℝ) δ :=
    Metric.closedBall_subset_ball (by dsimp only [δ']; linarith)
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (F ε) volume := by
    filter_upwards [Metric.ball_mem_nhds 0 hδ0] with ε hε
    have hJc : Continuous (fun X ↦ J ε X) := hJ_cont.comp (continuous_const.prodMk continuous_id)
    exact ((hΨ.continuous.comp ((hρ₀.div hJc fun X ↦
      (hJ_pos ε hε X).ne').prodMk hθ₀)).mul hJc).aestronglyMeasurable
  have hF'_on : ContinuousOn (Function.uncurry F') (Metric.closedBall (0 : ℝ) δ' ×ˢ K₀) := by
    have hd : ContinuousOn (fun q : ℝ × E ↦ ρ₀ q.2 / J q.1 q.2)
        (Metric.closedBall (0 : ℝ) δ' ×ˢ K₀) :=
      (hρ₀.comp continuous_snd).continuousOn.div hJ_cont.continuousOn
        fun q hq ↦ (hJ_pos q.1 (hsub hq.1) q.2).ne'
    exact ((hΨ.continuous.comp_continuousOn
        (hd.prodMk (hθ₀.comp continuous_snd).continuousOn)).sub
      (hd.mul (hΨρ_cont.comp_continuousOn (hd.prodMk
        (hθ₀.comp continuous_snd).continuousOn)))).mul hJ'_cont.continuousOn
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have hJc : Continuous (fun X ↦ J 0 X) := hJ_cont.comp (continuous_const.prodMk continuous_id)
    have hdivc := hρ₀.div hJc fun X ↦ (hJ0_pos X).ne'
    exact (((hΨ.continuous.comp (hdivc.prodMk hθ₀)).sub
      (hdivc.mul (hΨρ_cont.comp (hdivc.prodMk hθ₀)))).mul
      (hJ'_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ ε ∈ Metric.ball (0 : ℝ) δ', ∀ X ∈ K₀, ‖F' ε X‖ ≤ M := by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall 0 δ').prod hK₀).bddAbove_image hF'_on.norm
    exact ⟨max M 0, fun ε hε X hX ↦
      (hM ⟨⟨ε, X⟩, ⟨Metric.ball_subset_closedBall hε, hX⟩, rfl⟩).trans (le_max_left M 0)⟩
  have hbound : ∀ᵐ X ∂volume, ∀ ε ∈ Metric.ball (0 : ℝ) δ',
      ‖F' ε X‖ ≤ K₀.indicator (fun _ ↦ M) X :=
    ae_of_all _ fun X ε hε ↦ by
      by_cases hX : X ∈ K₀
      · simpa [hX] using hM ε hε X hX
      · simp [hX, F', J', hout X hX]
  have hdiff_on : ∀ᵐ X ∂volume, ∀ ε ∈ Metric.ball (0 : ℝ) δ', HasDerivAt (F · X) (F' ε X) ε :=
    ae_of_all _ fun X ε hε ↦ by
      have hJε_pos := hJ_pos ε (Metric.ball_subset_closedBall.trans hsub hε) X
      have hline : HasDerivAt (fun t : ℝ ↦ Dx X + t • DyTx X) (DyTx X) ε := by
        simpa only [id_eq, one_smul] using
          ((hasDerivAt_id ε).smul_const (DyTx X)).const_add (Dx X)
      have hJ_t : HasDerivAt (fun t ↦ J t X) (J' ε X) ε := by
        convert
          (hdet_smooth.differentiable one_ne_zero (Dx X + ε • DyTx X)).hasFDerivAt.comp_hasDerivAt
            ε hline using 1
        rfl
      have hdiv_t : HasDerivAt (fun t ↦ ρ₀ X / J t X) (-(ρ₀ X / J ε X ^ 2) * J' ε X) ε := by
        refine ((hasDerivAt_const ε (ρ₀ X)).div hJ_t hJε_pos.ne').congr_deriv ?_
        field_simp [hJε_pos.ne']; ring
      have hΨ_r := (diffAt_fst ((hΨ.differentiable one_ne_zero) (ρ₀ X / J ε X, θ₀ X))).hasDerivAt
      have hcomp : HasDerivAt (F · X)
          (deriv (fun r ↦ Ψ r (θ₀ X)) (ρ₀ X / J ε X) * (-(ρ₀ X / J ε X ^ 2) * J' ε X) *
            J ε X + Ψ (ρ₀ X / J ε X) (θ₀ X) * J' ε X) ε := by
        simpa only [Function.comp_def, Pi.mul_def, F] using (hΨ_r.comp ε hdiv_t).mul hJ_t
      refine hcomp.congr_deriv ?_
      simp only [F']; field_simp [hJε_pos.ne']; ring
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 (half_pos hδ0)) hF_meas
    (hInt.congr (ae_of_all _ fun X ↦ by simp [F, ← hJ_eq 0 X])) hF'_meas hbound
    ((integrableOn_const (hs := hK₀.measure_lt_top.ne)).integrable_indicator
      hK₀.isClosed.measurableSet) hdiff_on).2.neg
  have hRHS : -(∫ X, F' 0 X) = ∫ z, ⟪-∇ p z, yTilde z⟫_ℝ := by
    have hF'0 (X : E) : -(F' 0 X) = |(fderiv ℝ (x : E → E) X).det| •
        (p (x X) * TauCeti.PDE.pointwiseDiv (yTilde : E → E) (x X)) := by
      have hJ'0 : J' 0 X = J 0 X * TauCeti.PDE.pointwiseDiv (yTilde : E → E) (x X) := by
        have hline0 : HasDerivAt (fun t : ℝ ↦ Dx X + t • DyTx X) (DyTx X) 0 := by
          simpa only [id_eq, one_smul] using
            ((hasDerivAt_id (0 : ℝ)).smul_const (DyTx X)).const_add (Dx X)
        have hd1 : HasDerivAt (fun t : ℝ ↦ (fderiv ℝ (fun Z ↦ x Z + t • yTilde (x Z)) X).det)
            (J' 0 X) 0 := by
          convert
            (hdet_smooth.differentiable one_ne_zero (Dx X)).hasFDerivAt.comp_hasDerivAt_of_eq
              (0 : ℝ) hline0 (by simp) using 1
          · ext t; exact hJ_eq t X
          · simp [J']
        have hdet0 : IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (Dx X)).det := by
          rw [← clm_det_eq_matrix_det]; exact isUnit_iff_ne_zero.mpr (hx_det X).ne'
        have hd2 : HasDerivAt (fun t : ℝ ↦ (fderiv ℝ (fun Z ↦ x Z + t • yTilde (x Z)) X).det)
            (J 0 X * TauCeti.PDE.pointwiseDiv (yTilde : E → E) (x X)) 0 := by
          simpa only [J, Dx, zero_smul, add_zero] using
            jacobi_det_variation (hx.contDiffAt (x := X))
              ((yTilde.contDiff.of_le (by simp)).contDiffAt (x := x X))
              hdet0 (Filter.Eventually.of_forall fun _ ↦ rfl)
        exact hd1.unique hd2
      have hJ0_det : J 0 X = (fderiv ℝ (x : E → E) X).det := by simp [J, Dx]
      simp only [F', hJ'0, hJ0_det, smul_eq_mul, abs_of_pos (hx_det X), hp_eq X,
        thermoPressure_apply, Ψρ]; ring
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
      MeasurableSet.univ
      (fun X _ ↦ ((hx.differentiable one_ne_zero) X).hasFDerivAt.hasFDerivWithinAt)
      x.injective.injOn (fun z ↦ p z * TauCeti.PDE.pointwiseDiv (yTilde : E → E) z)
    rw [image_univ, x.surjective.range_eq, setIntegral_univ] at hcov
    rw [← integral_neg]
    calc ∫ X, -(F' 0 X)
        = ∫ X in univ, |(fderiv ℝ (x : E → E) X).det| •
            (p (x X) * TauCeti.PDE.pointwiseDiv (yTilde : E → E) (x X)) := by
            rw [setIntegral_univ]; exact integral_congr_ae (ae_of_all _ hF'0)
      _ = ∫ z, p z * TauCeti.PDE.pointwiseDiv (yTilde : E → E) z := hcov.symm
      _ = ∫ z, ⟪-∇ p z, yTilde z⟫_ℝ :=
          integral_mul_pointwiseDiv_eq_integral_neg_gradient_inner hp yTilde
  rw [hRHS] at hparam
  refine hparam.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)
  dsimp only; congr 1
  exact integral_congr_ae (ae_of_all _ fun X ↦ by simp [F, hJ_eq ε X])

/-- First variation of the dissipation functional (`\eqref{disforce}`, `main.tex:252-256`). -/
theorem dissipation_hasDerivAt {n : ℕ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρ : LocallyIntegrable ρ volume)
    (hρu : LocallyIntegrable (fun x ↦ ρ x • u x) volume)
    (h𝒟 : Integrable (fun x ↦ ρ x * ‖u x‖ ^ 2) volume)
    (v : 𝓓(⊤, EuclideanSpace ℝ (Fin n))) :
    HasDerivAt
      (fun ε : ℝ ↦
        (1 / 2 : ℝ) * ∫ x, ρ x * ‖u x + ε • (v : EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n)) x‖ ^ 2)
      (∫ x, ⟪ρ x • u x, v x⟫_ℝ) 0 := by
  have hint_uv : Integrable (fun x ↦ ⟪ρ x • u x, v x⟫_ℝ) volume := by
    have hnorm := (hρu.mono hρu.aestronglyMeasurable.norm
      (ae_of_all _ fun _ ↦ by simp)).integrable_smul_right_of_hasCompactSupport
      v.contDiff.continuous.norm v.hasCompactSupport.norm
    exact hnorm.mono' (hρu.aestronglyMeasurable.inner v.contDiff.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simpa [smul_eq_mul, mul_comm] using abs_real_inner_le_norm _ _)
  have hv2_cont : Continuous (fun x ↦ ‖v x‖ ^ 2) := v.contDiff.continuous.norm.pow 2
  have hv2_cs : HasCompactSupport (fun x ↦ ‖v x‖ ^ 2) :=
    v.hasCompactSupport.norm.comp_left (g := fun r : ℝ ↦ r ^ 2) (by norm_num)
  have hint_v2 : Integrable (fun x ↦ ρ x * ‖v x‖ ^ 2) volume :=
    hρ.integrable_smul_right_of_hasCompactSupport hv2_cont hv2_cs
  let A := ∫ x, ρ x * ‖u x‖ ^ 2
  let B := ∫ x, ⟪ρ x • u x, v x⟫_ℝ
  let C := ∫ x, ρ x * ‖v x‖ ^ 2
  have hpoly :
      HasDerivAt (fun ε : ℝ ↦ (1 / 2 : ℝ) * A + ε * B + ((1 / 2 : ℝ) * C) * ε ^ 2) B 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const B).const_add ((1 / 2 : ℝ) * A)
    have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * C)
    convert h1.add h2 using 1
    · ext ε; simp
    · ring
  refine hpoly.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)
  have hpt (x : EuclideanSpace ℝ (Fin n)) :
      ρ x * ‖u x + ε • v x‖ ^ 2 =
        ρ x * ‖u x‖ ^ 2 + (2 * ε) * ⟪ρ x • u x, v x⟫_ℝ + ε ^ 2 * (ρ x * ‖v x‖ ^ 2) := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, inner_smul_left,
      starRingEnd_apply, star_trivial, mul_pow, sq_abs]
    ring
  simp_rw [hpt]
  have hadd : ∫ x, ρ x * ‖u x‖ ^ 2 + (2 * ε) * ⟪ρ x • u x, v x⟫_ℝ + ε ^ 2 * (ρ x * ‖v x‖ ^ 2) =
      A + (2 * ε) * B + ε ^ 2 * C := by
    rw [integral_add
        (f := fun x ↦ ρ x * ‖u x‖ ^ 2 + (2 * ε) * ⟪ρ x • u x, v x⟫_ℝ)
        (g := fun x ↦ ε ^ 2 * (ρ x * ‖v x‖ ^ 2))
        (h𝒟.add (hint_uv.const_mul (2 * ε))) (hint_v2.const_mul (ε ^ 2)),
      integral_add (f := fun x ↦ ρ x * ‖u x‖ ^ 2) (g := fun x ↦ (2 * ε) * ⟪ρ x • u x, v x⟫_ℝ)
        h𝒟 (hint_uv.const_mul (2 * ε)),
      integral_const_mul, integral_const_mul]
  rw [hadd]; ring

/-- Pointwise Darcy law from weak force balance (`\eqref{darcy}`, `main.tex:259-261`). -/
theorem darcy_of_force_balance {n : ℕ}
    {p ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hp : ContDiff ℝ 1 p) (hρ : Continuous ρ) (hu : Continuous u)
    (hbal : ∀ v : 𝓓(⊤, EuclideanSpace ℝ (Fin n)),
      ∫ x, ⟪-∇ p x, v x⟫_ℝ = ∫ x, ⟪ρ x • u x, v x⟫_ℝ) :
    ∀ x, ∇ p x = -(ρ x • u x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : E → E := fun x ↦ -∇ p x - ρ x • u x
  have hg_cont : Continuous g := ((hp.continuous_gradient one_ne_zero).neg).sub (hρ.smul hu)
  have htest : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, φ x • g x = 0 := by
    intro φ hφ hφc
    have hint : Integrable (fun x ↦ φ x • g x) volume :=
      (hφ.continuous.smul hg_cont).integrable_of_hasCompactSupport hφc.smul_right
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    let w : E := ∫ x, φ x • g x
    let v : 𝓓(⊤, E) := ⟨fun x ↦ φ x • w, hφ.smul contDiff_const, hφc.smul_right, subset_univ _⟩
    have hv_cs : HasCompactSupport (v : E → E) := hφc.smul_right
    have hi1 : Integrable (fun x ↦ ⟪-∇ p x, v x⟫_ℝ) volume :=
      (((hp.continuous_gradient one_ne_zero).neg).inner
        v.contDiff.continuous).integrable_of_hasCompactSupport
        (hv_cs.mono fun x hx h ↦ hx (by simp [h]))
    have hi2 : Integrable (fun x ↦ ⟪ρ x • u x, v x⟫_ℝ) volume :=
      ((hρ.smul hu).inner v.contDiff.continuous).integrable_of_hasCompactSupport
        (hv_cs.mono fun x hx h ↦ hx (by simp [h]))
    calc ⟪w, w⟫_ℝ
        = ∫ x, ⟪φ x • g x, w⟫_ℝ := (integral_inner_left hint w).symm
      _ = ∫ x, φ x * ⟪g x, w⟫_ℝ :=
          integral_congr_ae (ae_of_all _ fun _ ↦ by simp [inner_smul_left])
      _ = ∫ x, ⟪g x, v x⟫_ℝ :=
          integral_congr_ae (ae_of_all _ fun _ ↦ by simp [v, inner_smul_right])
      _ = ∫ x, ⟪-∇ p x, v x⟫_ℝ - ⟪ρ x • u x, v x⟫_ℝ :=
          integral_congr_ae (ae_of_all _ fun _ ↦ inner_sub_left _ _ _)
      _ = 0 := by rw [integral_sub hi1 hi2, hbal v, sub_self]
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hg_cont.locallyIntegrable htest
  intro x
  by_contra hne
  have hgx : g x ≠ 0 := fun h ↦ hne (neg_eq_iff_eq_neg.mp (sub_eq_zero.mp h))
  exact ((isOpen_ne.preimage hg_cont).measure_pos volume ⟨x, hgx⟩).ne' (ae_iff.mp hae)

/-- Lemma `darcy` (`\eqref{darcy}`, `main.tex:206-262`). -/
theorem darcy_variational {n : ℕ} {Ψ : ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {ρ₀ θ₀ p ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hx : ContDiff ℝ 1 (x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (hx_det : ∀ X, 0 < (fderiv ℝ (x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) X).det)
    (hΨ : ContDiff ℝ 1 (Function.uncurry Ψ)) (hρ₀ : Continuous ρ₀) (hθ₀ : Continuous θ₀)
    (hp : ContDiff ℝ 1 p)
    (hp_eq : ∀ X, p (x X) = thermoPressure Ψ
      (ρ₀ X / (fderiv ℝ (x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) X).det)
      (θ₀ X))
    (hAct : Integrable fun X ↦
      Ψ (ρ₀ X / (fderiv ℝ (x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) X).det)
          (θ₀ X) *
        (fderiv ℝ (x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) X).det)
    (hρ : Continuous ρ) (hu : Continuous u)
    (h𝒟 : Integrable (fun z ↦ ρ z * ‖u z‖ ^ 2) volume)
    (hforce : ∀ v : 𝓓(⊤, EuclideanSpace ℝ (Fin n)),
      deriv (fun ε : ℝ ↦
        -∫ X,
          Ψ (ρ₀ X / (fderiv ℝ (fun Z ↦ x Z + ε • v (x Z)) X).det) (θ₀ X) *
            (fderiv ℝ (fun Z ↦ x Z + ε • v (x Z)) X).det) 0 =
        deriv (fun ε : ℝ ↦
          (1 / 2 : ℝ) * ∫ z, ρ z * ‖u z + ε • (v : EuclideanSpace ℝ (Fin n) →
            EuclideanSpace ℝ (Fin n)) z‖ ^ 2) 0) :
    ∀ z, ∇ p z = -(ρ z • u z) := by
  refine darcy_of_force_balance hp hρ hu fun v ↦ ?_
  rw [← (lagrangianAction_hasDerivAt hx hx_det hΨ hρ₀ hθ₀ hp hp_eq hAct v).deriv,
    ← (dissipation_hasDerivAt hρ.locallyIntegrable (hρ.smul hu).locallyIntegrable h𝒟 v).deriv]
  exact hforce v

/-! ### Section 3: Entropy / Energy Equivalence & Temperature Equation (`main.tex:264-337`) -/

/-- Equivalence between the first law (`\eqref{firstlaw}`) and entropy balance
(`\eqref{secondlaw}`) with entropy production `\Delta` given by `\eqref{delta}`
(`main.tex:295-316`). -/
theorem firstLaw_iff_entropyLaw {n : ℕ} {T t : ℝ} (ht : t ∈ Ico 0 T)
    (x : EuclideanSpace ℝ (Fin n)) {Ψ e₁ : ℝ → ℝ → ℝ}
    {ρ θ κ₃ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ : ContDiffAt ℝ 2 (Function.uncurry Ψ) (ρ (t, x), θ (t, x)))
    (he₁ : ContDiffAt ℝ 1 (Function.uncurry e₁)
      (ρ (t, x), specificEntropy Ψ (ρ (t, x)) (θ (t, x))))
    (he₁_eq : ∀ᶠ q : ℝ × ℝ in 𝓝 (ρ (t, x), θ (t, x)),
      deriv (fun s ↦ e₁ q.1 s) (specificEntropy Ψ q.1 q.2) = q.2 ∧
      deriv (fun r ↦ e₁ r (specificEntropy Ψ q.1 q.2)) q.1 = deriv (fun r ↦ Ψ r q.2) q.1)
    (hρ : ContDiffOn ℝ 2 ρ (Ico 0 T ×ˢ univ)) (hθ : ContDiffOn ℝ 2 θ (Ico 0 T ×ˢ univ))
    (hu : ContDiffAt ℝ 1 (fun y ↦ u (t, y)) x) (hκ₃ : ContDiffAt ℝ 1 (fun y ↦ κ₃ (t, y)) x)
    (hθ_ne : θ (t, x) ≠ 0)
    (hmass : timeDeriv (Ico 0 T) ρ t x + spaceDiv (fun p ↦ ρ p • u p) t x = 0)
    (hdarcy : spaceGrad (fun p ↦ thermoPressure Ψ (ρ p) (θ p)) t x = -(ρ (t, x) • u (t, x))) :
    let η : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ specificEntropy Ψ (ρ p) (θ p)
    let e₁ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ deriv (fun r ↦ e₁ r (η p)) (ρ p)
    let e₁η : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ deriv (fun s ↦ e₁ (ρ p) s) (η p)
    let W : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ -((e₁ρ p * ρ p + e₁η p * η p) • u p)
    let q : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ κ₃ p • spaceGrad θ p.1 p.2
    let Δprod : ℝ := (θ (t, x))⁻¹ *
      (ρ (t, x) * ‖u (t, x)‖ ^ 2 + ⟪q (t, x), spaceGrad θ t x⟫_ℝ / θ (t, x))
    (timeDeriv (Ico 0 T) (fun p ↦ e₁ (ρ p) (η p)) t x = spaceDiv W t x + spaceDiv q t x) ↔
      (timeDeriv (Ico 0 T) η t x + spaceDiv (fun p ↦ η p • u p) t x =
        spaceDiv (fun p ↦ (θ p)⁻¹ • q p) t x + Δprod) := by
  intro η e₁ρ e₁η W q Δprod
  let Ψρ : ℝ → ℝ → ℝ := fun r ϑ ↦ deriv (fun s ↦ Ψ s ϑ) r
  have hΨ1 := (hΨ.of_le (by norm_num)).differentiableAt one_ne_zero
  have hΨρ_diff := (contDiffAt_uncurry_partials hΨ).1.differentiableAt one_ne_zero
  have hη_diff := (contDiffAt_uncurry_partials hΨ).2.differentiableAt one_ne_zero
  have hρ_diff := ((spaceSlice_contDiff hρ ht).differentiable (by norm_num)) x
  have hθ_diff := ((spaceSlice_contDiff hθ ht).differentiable (by norm_num)) x
  have hu_diff := hu.differentiableAt one_ne_zero
  have hρ_t := timeSlice_hasDerivWithinAt (hρ.of_le (by norm_num)) ht x
  have hθ_t := timeSlice_hasDerivWithinAt (hθ.of_le (by norm_num)) ht x
  have hη_t : HasDerivWithinAt (fun s ↦ η (s, x)) (timeDeriv (Ico 0 T) η t x) (Ico 0 T) t := by
    have hc := hasDerivWithinAt_comp₂ hη_diff hρ_t hθ_t
    rw [timeDeriv_apply, hc.derivWithin (uniqueDiffOn_Ico 0 T t ht)]
    exact hc
  have he₁_t : timeDeriv (Ico 0 T) (fun p ↦ e₁ (ρ p) (η p)) t x =
      e₁ρ (t, x) * timeDeriv (Ico 0 T) ρ t x + e₁η (t, x) * timeDeriv (Ico 0 T) η t x := by
    rw [timeDeriv_apply, (hasDerivWithinAt_comp₂ (he₁.differentiableAt one_ne_zero)
      hρ_t hη_t).derivWithin (uniqueDiffOn_Ico 0 T t ht)]
    simp only [e₁ρ, e₁η]; ring
  have hev_x : ∀ᶠ y in 𝓝 x,
      deriv (fun s ↦ e₁ (ρ (t, y)) s) (specificEntropy Ψ (ρ (t, y)) (θ (t, y))) = θ (t, y) ∧
      deriv (fun r ↦ e₁ r (specificEntropy Ψ (ρ (t, y)) (θ (t, y)))) (ρ (t, y)) =
        Ψρ (ρ (t, y)) (θ (t, y)) :=
    (hρ_diff.continuousAt.prodMk hθ_diff.continuousAt :
      ContinuousAt (fun y ↦ (ρ (t, y), θ (t, y))) x).eventually he₁_eq
  have hg1_eq : (fun y ↦ e₁ρ (t, y)) =ᶠ[𝓝 x] fun y ↦ Ψρ (ρ (t, y)) (θ (t, y)) :=
    hev_x.mono fun _ hy ↦ hy.2
  have hg2_eq : (fun y ↦ e₁η (t, y)) =ᶠ[𝓝 x] fun y ↦ θ (t, y) :=
    hev_x.mono fun _ hy ↦ hy.1
  have hΨρ_x : DifferentiableAt ℝ (fun y ↦ Ψρ (ρ (t, y)) (θ (t, y))) x :=
    diffAt_comp₂ hΨρ_diff hρ_diff hθ_diff
  have he₁ρ_diff : DifferentiableAt ℝ (fun y ↦ e₁ρ (t, y)) x :=
    hΨρ_x.congr_of_eventuallyEq hg1_eq
  have he₁η_diff : DifferentiableAt ℝ (fun y ↦ e₁η (t, y)) x :=
    hθ_diff.congr_of_eventuallyEq hg2_eq
  have hη_x : DifferentiableAt ℝ (fun y ↦ η (t, y)) x :=
    diffAt_comp₂ hη_diff hρ_diff hθ_diff
  have hgrad_e₁ρ : spaceGrad e₁ρ t x = ∇ (fun y ↦ Ψρ (ρ (t, y)) (θ (t, y))) x := by
    simp only [spaceGrad_apply, gradient, hg1_eq.fderiv_eq]
  have hgrad_e₁η : spaceGrad e₁η t x = spaceGrad θ t x := by
    simp only [spaceGrad_apply, gradient, hg2_eq.fderiv_eq]
  have hgrad_p : spaceGrad (fun p ↦ thermoPressure Ψ (ρ p) (θ p)) t x =
      ρ (t, x) • spaceGrad e₁ρ t x + η (t, x) • spaceGrad θ t x := by
    have hp_eq : (fun y ↦ thermoPressure Ψ (ρ (t, y)) (θ (t, y))) =
        (fun y ↦ ρ (t, y) * Ψρ (ρ (t, y)) (θ (t, y))) - fun y ↦ Ψ (ρ (t, y)) (θ (t, y)) :=
      funext fun y ↦ by simp [thermoPressure_apply, Ψρ]
    have hmul_diff : DifferentiableAt ℝ (fun y ↦ ρ (t, y) * Ψρ (ρ (t, y)) (θ (t, y))) x :=
      hρ_diff.mul hΨρ_x
    have hΨ_x :=
      diffAt_comp₂ (f := fun y ↦ ρ (t, y)) (g := fun y ↦ θ (t, y)) hΨ1 hρ_diff hθ_diff
    rw [hgrad_e₁ρ]
    simp only [spaceGrad_apply]
    rw [hp_eq, TauCeti.gradient_sub hmul_diff hΨ_x,
      gradient_mul_at hρ_diff hΨρ_x, gradient_comp₂ hΨ1 hρ_diff hθ_diff]
    simp only [Ψρ, η, specificEntropy_apply]; module
  have hW_exp : spaceDiv W t x =
      -(e₁ρ (t, x) * spaceDiv (fun p ↦ ρ p • u p) t x +
        e₁η (t, x) * spaceDiv (fun p ↦ η p • u p) t x +
        ⟪ρ (t, x) • spaceGrad e₁ρ t x + η (t, x) • spaceGrad e₁η t x, u (t, x)⟫_ℝ) := by
    have hW_eq : W = fun p ↦ -(e₁ρ p * ρ p + e₁η p * η p) • u p :=
      funext fun p ↦ by dsimp [W]; rw [neg_smul]
    rw [hW_eq, spaceDiv_smul_eq _ u t x
      ((he₁ρ_diff.mul hρ_diff).add (he₁η_diff.mul hη_x)).neg hu_diff]
    have hgrad_coeff : spaceGrad (fun p ↦ -(e₁ρ p * ρ p + e₁η p * η p)) t x =
        -((ρ (t, x) • spaceGrad e₁ρ t x + e₁ρ (t, x) • spaceGrad ρ t x) +
          (η (t, x) • spaceGrad e₁η t x + e₁η (t, x) • spaceGrad η t x)) := by
      have hneg : (fun y ↦ -(e₁ρ (t, y) * ρ (t, y) + e₁η (t, y) * η (t, y))) =
          -fun y ↦ e₁ρ (t, y) * ρ (t, y) + e₁η (t, y) * η (t, y) := rfl
      have hadd : (fun y ↦ e₁ρ (t, y) * ρ (t, y) + e₁η (t, y) * η (t, y)) =
          (fun y ↦ e₁ρ (t, y) * ρ (t, y)) + fun y ↦ e₁η (t, y) * η (t, y) := rfl
      have he1ρ_mul : DifferentiableAt ℝ (fun y ↦ e₁ρ (t, y) * ρ (t, y)) x :=
        he₁ρ_diff.mul hρ_diff
      have he1η_mul : DifferentiableAt ℝ (fun y ↦ e₁η (t, y) * η (t, y)) x :=
        he₁η_diff.mul hη_x
      simp only [spaceGrad_apply]
      rw [hneg, TauCeti.gradient_neg, hadd, TauCeti.gradient_add he1ρ_mul he1η_mul,
        gradient_mul_at he₁ρ_diff hρ_diff, gradient_mul_at he₁η_diff hη_x]
    rw [hgrad_coeff, spaceDiv_smul_eq ρ u t x hρ_diff hu_diff,
      spaceDiv_smul_eq η u t x hη_x hu_diff]
    simp only [inner_neg_left, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  have hinner_p : ⟪ρ (t, x) • spaceGrad e₁ρ t x + η (t, x) • spaceGrad e₁η t x, u (t, x)⟫_ℝ =
      -(ρ (t, x) * ‖u (t, x)‖ ^ 2) := by
    rw [hgrad_e₁η, ← hgrad_p, hdarcy, inner_neg_left, inner_smul_left, starRingEnd_apply,
      star_trivial, real_inner_self_eq_norm_sq]
  have he₁η_val : e₁η (t, x) = θ (t, x) := hev_x.self_of_nhds.1
  have hdiff_id :
      timeDeriv (Ico 0 T) (fun p ↦ e₁ (ρ p) (η p)) t x - (spaceDiv W t x + spaceDiv q t x) =
        θ (t, x) * (timeDeriv (Ico 0 T) η t x + spaceDiv (fun p ↦ η p • u p) t x -
          (spaceDiv (fun p ↦ (θ p)⁻¹ • q p) t x + Δprod)) := by
    rw [he₁_t, eq_neg_of_add_eq_zero_left hmass, hW_exp, hinner_p, he₁η_val,
      ← theta_mul_spaceDiv_inv_heatFlux ht hθ (hκ₃.differentiableAt one_ne_zero) hθ_ne]
    simp only [Δprod, q, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq]
    field_simp [hθ_ne]; ring
  constructor <;> intro h
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [← hdiff_id, h, sub_self])).resolve_left hθ_ne)
  · exact sub_eq_zero.mp (by rw [hdiff_id, h, sub_self, mul_zero])

/-- Temperature transport equation (`\eqref{pre3}`, `main.tex:319-336`). -/
theorem entropy_to_temp_eq {n : ℕ} {T t : ℝ} (ht : t ∈ Ico 0 T)
    (x : EuclideanSpace ℝ (Fin n)) {Ψ : ℝ → ℝ → ℝ}
    {ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {u q : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ : ContDiffAt ℝ 2 (Function.uncurry Ψ) (ρ (t, x), θ (t, x)))
    (hρ : ContDiffOn ℝ 1 ρ (Ico 0 T ×ˢ univ)) (hθ : ContDiffOn ℝ 1 θ (Ico 0 T ×ˢ univ))
    (hu : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hmass : timeDeriv (Ico 0 T) ρ t x + spaceDiv (fun p ↦ ρ p • u p) t x = 0)
    (hentropy :
      timeDeriv (Ico 0 T) (fun p ↦ specificEntropy Ψ (ρ p) (θ p)) t x +
        spaceDiv (fun p ↦ specificEntropy Ψ (ρ p) (θ p) • u p) t x =
      spaceDiv (fun p ↦ (θ p)⁻¹ • q p) t x +
        (θ (t, x))⁻¹ * (ρ (t, x) * ‖u (t, x)‖ ^ 2 + ⟪q (t, x), spaceGrad θ t x⟫_ℝ / θ (t, x))) :
    deriv (fun ϑ ↦ specificEntropy Ψ (ρ (t, x)) ϑ) (θ (t, x)) *
        (timeDeriv (Ico 0 T) θ t x + ⟪u (t, x), spaceGrad θ t x⟫_ℝ) +
      deriv (fun ϑ ↦ thermoPressure Ψ (ρ (t, x)) ϑ) (θ (t, x)) * spaceDiv u t x =
      spaceDiv (fun p ↦ (θ p)⁻¹ • q p) t x +
        (θ (t, x))⁻¹ *
          (ρ (t, x) * ‖u (t, x)‖ ^ 2 + ⟪q (t, x), spaceGrad θ t x⟫_ℝ / θ (t, x)) := by
  have hη_diff := (contDiffAt_uncurry_partials hΨ).2.differentiableAt one_ne_zero
  have hρ_diff := ((spaceSlice_contDiff hρ ht).differentiable one_ne_zero) x
  have hθ_diff := ((spaceSlice_contDiff hθ ht).differentiable one_ne_zero) x
  have hη_t : timeDeriv (Ico 0 T) (fun p ↦ specificEntropy Ψ (ρ p) (θ p)) t x =
      timeDeriv (Ico 0 T) ρ t x * deriv (fun r ↦ specificEntropy Ψ r (θ (t, x))) (ρ (t, x)) +
        timeDeriv (Ico 0 T) θ t x *
          deriv (fun ϑ ↦ specificEntropy Ψ (ρ (t, x)) ϑ) (θ (t, x)) := by
    rw [timeDeriv_apply, (hasDerivWithinAt_comp₂ hη_diff (timeSlice_hasDerivWithinAt hρ ht x)
      (timeSlice_hasDerivWithinAt hθ ht x)).derivWithin (uniqueDiffOn_Ico 0 T t ht)]
  have hη_div : spaceDiv (fun p ↦ specificEntropy Ψ (ρ p) (θ p) • u p) t x =
      ⟪deriv (fun r ↦ specificEntropy Ψ r (θ (t, x))) (ρ (t, x)) • spaceGrad ρ t x +
        deriv (fun ϑ ↦ specificEntropy Ψ (ρ (t, x)) ϑ) (θ (t, x)) • spaceGrad θ t x, u (t, x)⟫_ℝ +
        specificEntropy Ψ (ρ (t, x)) (θ (t, x)) * spaceDiv u t x := by
    rw [spaceDiv_smul_eq (fun p ↦ specificEntropy Ψ (ρ p) (θ p)) u t x
      (diffAt_comp₂ hη_diff hρ_diff hθ_diff) hu, spaceGrad_apply,
      gradient_comp₂ hη_diff hρ_diff hθ_diff]
    simp only [spaceGrad_apply]
  have hmass_exp : timeDeriv (Ico 0 T) ρ t x + ⟪spaceGrad ρ t x, u (t, x)⟫_ℝ =
      -(ρ (t, x) * spaceDiv u t x) := by
    rw [spaceDiv_smul_eq ρ u t x hρ_diff hu] at hmass; linarith
  rw [← hentropy, hη_t, hη_div, (deriv_thermoPressure_theta hΨ).2, inner_add_left,
    inner_smul_left, inner_smul_left, real_inner_comm (spaceGrad θ t x) (u (t, x))]
  simp only [starRingEnd_apply, star_trivial]
  linear_combination -(deriv (fun r ↦ specificEntropy Ψ r (θ (t, x))) (ρ (t, x))) * hmass_exp

/-! ### Subsections 3.1–3.3: Specific Free Energies and Non-Isothermal PDE Systems -/

private lemma hasDerivAt_mul_log {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x ↦ x * Real.log x) (Real.log r + 1) r := by
  have h := (hasDerivAt_id r).mul (Real.hasDerivAt_log hr)
  rw [show 1 * Real.log r + id r * r⁻¹ = Real.log r + 1 by simp [mul_inv_cancel₀ hr]] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma freeEnergy_specificEntropy {Ψ : ℝ → ℝ → ℝ} {A B : ℝ → ℝ} {ρ θ B' : ℝ}
    (hΨ : ∀ ϑ, Ψ ρ ϑ = A ρ * ϑ - B ϑ * ρ) (hB : HasDerivAt B B' θ) :
    specificEntropy Ψ ρ θ = ρ * B' - A ρ := by
  have hd : HasDerivAt (fun ϑ ↦ Ψ ρ ϑ) (A ρ * 1 - B' * ρ) θ :=
    (((hasDerivAt_id θ).const_mul (A ρ)).sub (hB.mul_const ρ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ϑ ↦ by simp [hΨ])
  rw [specificEntropy_apply, hd.deriv]; ring

private lemma freeEnergy_thermoPressure {Ψ : ℝ → ℝ → ℝ} {A B : ℝ → ℝ} {ρ θ A' : ℝ}
    (hΨ : ∀ r, Ψ r θ = A r * θ - B θ * r) (hA : HasDerivAt A A' ρ) :
    thermoPressure Ψ ρ θ = θ * (ρ * A' - A ρ) := by
  have hd : HasDerivAt (fun r ↦ Ψ r θ) (A' * θ - B θ * 1) ρ :=
    ((hA.mul_const θ).sub ((hasDerivAt_id ρ).const_mul (B θ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by simp [hΨ])
  rw [thermoPressure_apply, hd.deriv, hΨ ρ]; ring

private lemma pde_of_thermoLaws_core {n : ℕ} {T t c d : ℝ} (ht : t ∈ Ico 0 T)
    (x : EuclideanSpace ℝ (Fin n))
    {Ψ : ℝ → ℝ → ℝ} {κ₃ ρ θ pot f Q : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρ : ContDiffOn ℝ 2 ρ (Ico 0 T ×ˢ univ)) (hθ : ContDiffOn ℝ 2 θ (Ico 0 T ×ˢ univ))
    (hu : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hκ₃ : DifferentiableAt ℝ (fun y ↦ κ₃ (t, y)) x)
    (hpot : ContDiff ℝ 2 (fun y ↦ pot (t, y)))
    (hf_diff : DifferentiableAt ℝ (fun y ↦ f (t, y)) x)
    (hQ_diff : DifferentiableAt ℝ (fun y ↦ Q (t, y)) x)
    (hf_t : HasDerivWithinAt (fun s ↦ f (s, x)) (timeDeriv (Ico 0 T) f t x) (Ico 0 T) t)
    (hθ0 : θ (t, x) ≠ 0)
    (hmass : timeDeriv (Ico 0 T) ρ t x + spaceDiv (fun p ↦ ρ p • u p) t x = 0)
    (hpot_p : ∀ y, thermoPressure Ψ (ρ (t, y)) (θ (t, y)) = c * pot (t, y))
    (hdarcy : ∀ y, spaceGrad (fun p ↦ thermoPressure Ψ (ρ p) (θ p)) t y = -(ρ (t, y) • u (t, y)))
    (hPQ : ∀ y, pot (t, y) • u (t, y) = Q (t, y) • (ρ (t, y) • u (t, y)))
    (h_temp :
      deriv (fun ϑ ↦ specificEntropy Ψ (ρ (t, x)) ϑ) (θ (t, x)) *
          (timeDeriv (Ico 0 T) θ t x + ⟪u (t, x), spaceGrad θ t x⟫_ℝ) +
        deriv (fun ϑ ↦ thermoPressure Ψ (ρ (t, x)) ϑ) (θ (t, x)) * spaceDiv u t x =
      spaceDiv (fun p ↦ (θ p)⁻¹ • (κ₃ p • spaceGrad θ p.1 p.2)) t x +
        (θ (t, x))⁻¹ * (ρ (t, x) * ‖u (t, x)‖ ^ 2 +
          ⟪κ₃ (t, x) • spaceGrad θ t x, spaceGrad θ t x⟫_ℝ / θ (t, x)))
    (h_coeff :
      θ (t, x) * (deriv (fun ϑ ↦ specificEntropy Ψ (ρ (t, x)) ϑ) (θ (t, x)) *
          (timeDeriv (Ico 0 T) θ t x + ⟪u (t, x), spaceGrad θ t x⟫_ℝ) +
        deriv (fun ϑ ↦ thermoPressure Ψ (ρ (t, x)) ϑ) (θ (t, x)) * spaceDiv u t x) =
      d * ρ (t, x) * (timeDeriv (Ico 0 T) f t x + ⟪u (t, x), spaceGrad f t x⟫_ℝ) +
        c * pot (t, x) * spaceDiv u t x) :
    timeDeriv (Ico 0 T) ρ t x = c * spaceLaplacian pot t x ∧
      d * timeDeriv (Ico 0 T) (fun p ↦ ρ p * f p) t x -
        d * c * spaceDiv (fun p ↦ f p • spaceGrad pot p.1 p.2) t x -
        c ^ 2 * spaceDiv (fun p ↦ Q p • spaceGrad pot p.1 p.2) t x =
        spaceDiv (fun p ↦ κ₃ p • spaceGrad θ p.1 p.2) t x := by
  have hρ_diff := ((spaceSlice_contDiff hρ ht).differentiable (by norm_num)) x
  have hgrad_pot : DifferentiableAt ℝ (fun y ↦ spaceGrad pot t y) x := by
    simpa only [spaceGrad_def] using
      (hpot.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hρu (y : EuclideanSpace ℝ (Fin n)) : ρ (t, y) • u (t, y) = (-c) • spaceGrad pot t y := by
    have hp_slice : (fun z ↦ thermoPressure Ψ (ρ (t, z)) (θ (t, z))) = fun z ↦ c * pot (t, z) :=
      funext hpot_p
    have hgrad : spaceGrad (fun p ↦ thermoPressure Ψ (ρ p) (θ p)) t y =
        c • spaceGrad pot t y := by
      simp only [spaceGrad_apply, hp_slice]
      exact gradient_const_mul_at c ((hpot.differentiable (by norm_num)) y)
    have hd := hdarcy y
    rw [hgrad] at hd
    rw [← neg_neg (ρ (t, y) • u (t, y)), ← hd, neg_smul]
  have hdiv_w (g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
      (hg : DifferentiableAt ℝ (fun y ↦ g (t, y)) x) :
      spaceDiv (fun p ↦ g p • (ρ p • u p)) t x =
        (-c) * spaceDiv (fun p ↦ g p • spaceGrad pot p.1 p.2) t x := by
    have hs : (fun y ↦ g (t, y) • (ρ (t, y) • u (t, y))) =
        fun y ↦ (-c) • (g (t, y) • spaceGrad pot t y) := funext fun y ↦ by rw [hρu y, smul_comm]
    calc spaceDiv (fun p ↦ g p • (ρ p • u p)) t x
        = spaceDiv (fun p ↦ (-c) • (g p • spaceGrad pot p.1 p.2)) t x := by
            simp only [spaceDiv_apply, hs]
      _ = (-c) * spaceDiv (fun p ↦ g p • spaceGrad pot p.1 p.2) t x :=
          spaceDiv_const_smul (-c) _ t x (hg.smul hgrad_pot)
  have hdiv_ρu : spaceDiv (fun p ↦ ρ p • u p) t x = (-c) * spaceLaplacian pot t x := by
    have hs : (fun y ↦ ρ (t, y) • u (t, y)) = fun y ↦ (-c) • spaceGrad pot t y := funext hρu
    calc spaceDiv (fun p ↦ ρ p • u p) t x
        = spaceDiv (fun p ↦ (-c) • spaceGrad pot p.1 p.2) t x := by simp only [spaceDiv_apply, hs]
      _ = (-c) * spaceDiv (fun p ↦ spaceGrad pot p.1 p.2) t x :=
          spaceDiv_const_smul (-c) _ t x hgrad_pot
      _ = (-c) * spaceLaplacian pot t x := by
          simp only [spaceDiv_apply, spaceLaplacian_apply, spaceGrad_apply, pointwiseDiv_gradient]
  refine ⟨by linarith, ?_⟩
  have hLHS : d * ρ (t, x) * (timeDeriv (Ico 0 T) f t x + ⟪u (t, x), spaceGrad f t x⟫_ℝ) +
        c * pot (t, x) * spaceDiv u t x =
      d * timeDeriv (Ico 0 T) (fun p ↦ ρ p * f p) t x +
        d * spaceDiv (fun p ↦ f p • (ρ p • u p)) t x +
        c * spaceDiv (fun p ↦ pot p • u p) t x - c * ⟪spaceGrad pot t x, u (t, x)⟫_ℝ := by
    have hρf_t := timeDeriv_mul_at ht
      (timeSlice_hasDerivWithinAt (hρ.of_le (by norm_num)) ht x) hf_t
    have hmass_x : timeDeriv (Ico 0 T) ρ t x = -spaceDiv (fun p ↦ ρ p • u p) t x :=
      eq_neg_of_add_eq_zero_left hmass
    have hdiv1 := spaceDiv_smul_eq f (fun p ↦ ρ p • u p) t x hf_diff (hρ_diff.smul hu)
    have hdiv2 := spaceDiv_smul_eq pot u t x ((hpot.differentiable (by norm_num)) x) hu
    rw [hdiv1, hdiv2, hρf_t, hmass_x, inner_smul_right,
      real_inner_comm (spaceGrad f t x) (u (t, x))]
    ring
  have hdiv_P : spaceDiv (fun p ↦ pot p • u p) t x =
      (-c) * spaceDiv (fun p ↦ Q p • spaceGrad pot p.1 p.2) t x := by
    have h1 : spaceDiv (fun p ↦ pot p • u p) t x = spaceDiv (fun p ↦ Q p • (ρ p • u p)) t x := by
      simp only [spaceDiv_apply, funext hPQ]
    rw [h1, hdiv_w Q hQ_diff]
  have hru_inner : ρ (t, x) * ‖u (t, x)‖ ^ 2 = -(c * ⟪spaceGrad pot t x, u (t, x)⟫_ℝ) := by
    have h := congrArg (fun v ↦ ⟪v, u (t, x)⟫_ℝ) (hρu x)
    simp only [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq] at h
    linarith
  have hmul := congrArg (θ (t, x) * ·) h_temp
  have hRHS : θ (t, x) * (spaceDiv (fun p ↦ (θ p)⁻¹ • (κ₃ p • spaceGrad θ p.1 p.2)) t x +
        (θ (t, x))⁻¹ * (ρ (t, x) * ‖u (t, x)‖ ^ 2 +
          ⟪κ₃ (t, x) • spaceGrad θ t x, spaceGrad θ t x⟫_ℝ / θ (t, x))) =
      spaceDiv (fun p ↦ κ₃ p • spaceGrad θ p.1 p.2) t x -
        c * ⟪spaceGrad pot t x, u (t, x)⟫_ℝ := by
    have hq : ⟪κ₃ (t, x) • spaceGrad θ t x, spaceGrad θ t x⟫_ℝ =
        κ₃ (t, x) * ‖spaceGrad θ t x‖ ^ 2 := by
      rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
    calc θ (t, x) * _ =
          (θ (t, x) * spaceDiv (fun p ↦ (θ p)⁻¹ • (κ₃ p • spaceGrad θ p.1 p.2)) t x +
            κ₃ (t, x) * ‖spaceGrad θ t x‖ ^ 2 / θ (t, x)) + ρ (t, x) * ‖u (t, x)‖ ^ 2 := by
            rw [hq]; field_simp [hθ0]; ring
      _ = _ := by rw [theta_mul_spaceDiv_inv_heatFlux ht hθ hκ₃ hθ0, hru_inner]; ring
  rw [h_coeff, hLHS, hRHS, hdiv_w f hf_diff, hdiv_P] at hmul
  linarith

/-- Specific entropy for the ideal gas free energy (`main.tex:349-356`). -/
theorem idealGas_specificEntropy (κ₁ κ₂ : ℝ) {ρ θ : ℝ} (hθ : 0 < θ) :
    specificEntropy (idealGasFreeEnergy κ₁ κ₂) ρ θ =
      κ₂ * ρ * (Real.log θ + 1) - κ₁ * ρ * Real.log ρ := by
  rw [freeEnergy_specificEntropy (A := fun r ↦ κ₁ * r * Real.log r)
    (B := fun ϑ ↦ κ₂ * (ϑ * Real.log ϑ)) (fun ϑ ↦ by simp; ring)
    ((hasDerivAt_mul_log hθ.ne').const_mul κ₂)]
  ring

/-- Ideal gas thermodynamic pressure (`\eqref{idp}`, `main.tex:354`):
`p = \kappa_1 \rho \theta`. -/
theorem idealGas_thermoPressure (κ₁ κ₂ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    thermoPressure (idealGasFreeEnergy κ₁ κ₂) ρ θ = κ₁ * ρ * θ := by
  rw [freeEnergy_thermoPressure (A := fun r ↦ κ₁ * (r * Real.log r))
    (B := fun ϑ ↦ κ₂ * ϑ * Real.log ϑ) (fun r ↦ by simp; ring)
    ((hasDerivAt_mul_log hρ.ne').const_mul κ₁)]
  ring

/-- Temperature derivative of pressure for ideal gas (`\eqref{idp}`, `main.tex:355`). -/
theorem idealGas_deriv_thermoPressure_theta (κ₁ κ₂ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    deriv (fun ϑ ↦ thermoPressure (idealGasFreeEnergy κ₁ κ₂) ρ ϑ) θ = κ₁ * ρ := by
  rw [funext fun ϑ ↦ idealGas_thermoPressure κ₁ κ₂ hρ ϑ]
  simp

/-- Temperature derivative of specific entropy for ideal gas (`\eqref{idp}`, `main.tex:356`). -/
theorem idealGas_deriv_specificEntropy_theta (κ₁ κ₂ : ℝ) (ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    deriv (fun ϑ ↦ specificEntropy (idealGasFreeEnergy κ₁ κ₂) ρ ϑ) θ = κ₂ * ρ / θ := by
  have hd : HasDerivAt (fun ϑ ↦ κ₂ * ρ * (Real.log ϑ + 1) - κ₁ * ρ * Real.log ρ)
      (κ₂ * ρ / θ) θ := by
    have h1 := (((Real.hasDerivAt_log hθ.ne').add (hasDerivAt_const θ 1)).const_mul
      (κ₂ * ρ)).sub (hasDerivAt_const θ (κ₁ * ρ * Real.log ρ))
    exact h1.congr_deriv (by ring)
  exact (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hθ)
    fun _ hϑ ↦ idealGas_specificEntropy κ₁ κ₂ hϑ)).deriv

/-- Derivation of the non-isothermal ideal gas PDE system
(`\eqref{idmodel}`, `main.tex:360-398`). -/
theorem isIdealGasPDE_of_thermoLaws {n : ℕ} {T κ₁ κ₂ : ℝ}
    {κ₃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρ_pos : ∀ t ∈ Ico 0 T, ∀ x, 0 < ρ (t, x)) (hθ_pos : ∀ t ∈ Ico 0 T, ∀ x, 0 < θ (t, x))
    (hρ : ContDiffOn ℝ 2 ρ (Ico 0 T ×ˢ univ)) (hθ : ContDiffOn ℝ 2 θ (Ico 0 T ×ˢ univ))
    (hu : ∀ t ∈ Ico 0 T, ContDiff ℝ 1 (fun x ↦ u (t, x)))
    (hκ₃ : ∀ t ∈ Ico 0 T, ContDiff ℝ 1 (fun x ↦ κ₃ (t, x)))
    (hmass : ∀ t ∈ Ico 0 T, ∀ x, timeDeriv (Ico 0 T) ρ t x + spaceDiv (fun p ↦ ρ p • u p) t x = 0)
    (hdarcy : ∀ t ∈ Ico 0 T, ∀ x,
      spaceGrad (fun p ↦ thermoPressure (idealGasFreeEnergy κ₁ κ₂) (ρ p) (θ p)) t x =
        -(ρ (t, x) • u (t, x)))
    (htemp : ∀ t ∈ Ico 0 T, ∀ x,
      deriv (fun ϑ ↦ specificEntropy (idealGasFreeEnergy κ₁ κ₂) (ρ (t, x)) ϑ) (θ (t, x)) *
          (timeDeriv (Ico 0 T) θ t x + ⟪u (t, x), spaceGrad θ t x⟫_ℝ) +
        deriv (fun ϑ ↦ thermoPressure (idealGasFreeEnergy κ₁ κ₂) (ρ (t, x)) ϑ) (θ (t, x)) *
          spaceDiv u t x =
        spaceDiv (fun p ↦ (θ p)⁻¹ • (κ₃ p • spaceGrad θ p.1 p.2)) t x +
          (θ (t, x))⁻¹ * (ρ (t, x) * ‖u (t, x)‖ ^ 2 +
            ⟪κ₃ (t, x) • spaceGrad θ t x, spaceGrad θ t x⟫_ℝ / θ (t, x))) :
    IsIdealGasPDE n T κ₁ κ₂ κ₃ ρ θ := by
  rw [isIdealGasPDE_iff]; intro t ht x
  have hρ_c2 := spaceSlice_contDiff hρ ht
  have hθ_c2 := spaceSlice_contDiff hθ ht
  have hc := pde_of_thermoLaws_core (c := κ₁) (d := κ₂) (pot := fun p ↦ ρ p * θ p)
    (f := θ) (Q := θ) ht x hρ hθ ((hu t ht).differentiable one_ne_zero x)
    ((hκ₃ t ht).differentiable one_ne_zero x) (hρ_c2.mul hθ_c2)
    (hθ_c2.differentiable (by norm_num) x) (hθ_c2.differentiable (by norm_num) x)
    (timeSlice_hasDerivWithinAt (hθ.of_le (by norm_num)) ht x) (hθ_pos t ht x).ne'
    (hmass t ht x) (fun y ↦ by rw [idealGas_thermoPressure κ₁ κ₂ (hρ_pos t ht y)]; ring)
    (hdarcy t ht) (fun y ↦ by rw [mul_comm (ρ (t, y)) (θ (t, y)), mul_smul]) (htemp t ht x)
    (by rw [idealGas_deriv_specificEntropy_theta κ₁ κ₂ _ (hθ_pos t ht x),
          idealGas_deriv_thermoPressure_theta κ₁ κ₂ (hρ_pos t ht x)]
        field_simp [(hθ_pos t ht x).ne'])
  exact ⟨hc.1, by linear_combination hc.2⟩

/-- Specific entropy for the porous media free energy
(`\eqref{pmfreeenergy}`, `main.tex:406-414`). -/
theorem porousMedia_specificEntropy (κ₁ κ₂ α ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    specificEntropy (porousMediaFreeEnergy κ₁ κ₂ α) ρ θ =
      κ₂ * ρ * (Real.log θ + 1) - κ₁ * ρ ^ α := by
  rw [freeEnergy_specificEntropy (A := fun r ↦ κ₁ * r ^ α) (B := fun ϑ ↦ κ₂ * (ϑ * Real.log ϑ))
    (fun ϑ ↦ by simp; ring) ((hasDerivAt_mul_log hθ.ne').const_mul κ₂)]
  ring

/-- Porous media thermodynamic pressure (`\eqref{pmp}`, `main.tex:412`):
`p = \kappa_1 (\alpha - 1) \theta \rho^\alpha`. -/
theorem porousMedia_thermoPressure (κ₁ κ₂ α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    thermoPressure (porousMediaFreeEnergy κ₁ κ₂ α) ρ θ = κ₁ * (α - 1) * θ * ρ ^ α := by
  have hpow : ρ * ρ ^ (α - 1) = ρ ^ α := by
    simpa [add_sub_cancel] using (Real.rpow_add hρ 1 (α - 1)).symm
  rw [freeEnergy_thermoPressure (A := fun r ↦ κ₁ * r ^ α) (B := fun ϑ ↦ κ₂ * ϑ * Real.log ϑ)
    (fun r ↦ by simp; ring) ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hρ.ne')).const_mul κ₁)]
  linear_combination κ₁ * α * θ * hpow

/-- Temperature derivative of pressure for porous media (`\eqref{pmp}`, `main.tex:413`). -/
theorem porousMedia_deriv_thermoPressure_theta (κ₁ κ₂ α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    deriv (fun ϑ ↦ thermoPressure (porousMediaFreeEnergy κ₁ κ₂ α) ρ ϑ) θ =
      κ₁ * (α - 1) * ρ ^ α := by
  rw [show (fun ϑ ↦ thermoPressure (porousMediaFreeEnergy κ₁ κ₂ α) ρ ϑ) =
      fun ϑ ↦ (κ₁ * (α - 1) * ρ ^ α) * ϑ from
    funext fun ϑ ↦ by rw [porousMedia_thermoPressure κ₁ κ₂ α hρ ϑ]; ring]
  simp

/-- Temperature derivative of specific entropy for porous media
(`\eqref{pmp}`, `main.tex:414`). -/
theorem porousMedia_deriv_specificEntropy_theta (κ₁ κ₂ α ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    deriv (fun ϑ ↦ specificEntropy (porousMediaFreeEnergy κ₁ κ₂ α) ρ ϑ) θ = κ₂ * ρ / θ := by
  have hd : HasDerivAt (fun ϑ ↦ κ₂ * ρ * (Real.log ϑ + 1) - κ₁ * ρ ^ α) (κ₂ * ρ / θ) θ := by
    have h1 := (((Real.hasDerivAt_log hθ.ne').add (hasDerivAt_const θ 1)).const_mul
      (κ₂ * ρ)).sub (hasDerivAt_const θ (κ₁ * ρ ^ α))
    exact h1.congr_deriv (by ring)
  exact (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hθ)
    fun _ hϑ ↦ porousMedia_specificEntropy κ₁ κ₂ α ρ hϑ)).deriv

/-- Derivation of the non-isothermal porous media PDE system (`\eqref{nonisopm}`,
`main.tex:418-453`) using exact `\partial_\theta p = \kappa_1 (\alpha - 1) \rho^\alpha`
(clarifying `main.tex:430` typo). -/
theorem isPorousMediaPDE_of_thermoLaws {n : ℕ} {T κ₁ κ₂ α : ℝ}
    {κ₃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρ_pos : ∀ t ∈ Ico 0 T, ∀ x, 0 < ρ (t, x)) (hθ_pos : ∀ t ∈ Ico 0 T, ∀ x, 0 < θ (t, x))
    (hρ : ContDiffOn ℝ 2 ρ (Ico 0 T ×ˢ univ)) (hθ : ContDiffOn ℝ 2 θ (Ico 0 T ×ˢ univ))
    (hu : ∀ t ∈ Ico 0 T, ContDiff ℝ 1 (fun x ↦ u (t, x)))
    (hκ₃ : ∀ t ∈ Ico 0 T, ContDiff ℝ 1 (fun x ↦ κ₃ (t, x)))
    (hmass : ∀ t ∈ Ico 0 T, ∀ x, timeDeriv (Ico 0 T) ρ t x + spaceDiv (fun p ↦ ρ p • u p) t x = 0)
    (hdarcy : ∀ t ∈ Ico 0 T, ∀ x,
      spaceGrad (fun p ↦ thermoPressure (porousMediaFreeEnergy κ₁ κ₂ α) (ρ p) (θ p)) t x =
        -(ρ (t, x) • u (t, x)))
    (htemp : ∀ t ∈ Ico 0 T, ∀ x,
      deriv (fun ϑ ↦ specificEntropy (porousMediaFreeEnergy κ₁ κ₂ α) (ρ (t, x)) ϑ) (θ (t, x)) *
          (timeDeriv (Ico 0 T) θ t x + ⟪u (t, x), spaceGrad θ t x⟫_ℝ) +
        deriv (fun ϑ ↦ thermoPressure (porousMediaFreeEnergy κ₁ κ₂ α) (ρ (t, x)) ϑ) (θ (t, x)) *
          spaceDiv u t x =
        spaceDiv (fun p ↦ (θ p)⁻¹ • (κ₃ p • spaceGrad θ p.1 p.2)) t x +
          (θ (t, x))⁻¹ * (ρ (t, x) * ‖u (t, x)‖ ^ 2 +
            ⟪κ₃ (t, x) • spaceGrad θ t x, spaceGrad θ t x⟫_ℝ / θ (t, x))) :
    IsPorousMediaPDE n T κ₁ κ₂ α κ₃ ρ θ := by
  rw [isPorousMediaPDE_iff]; intro t ht x
  have hρ_c2 := spaceSlice_contDiff hρ ht
  have hθ_c2 := spaceSlice_contDiff hθ ht
  have hρα_c2 := hρ_c2.rpow_const_of_ne (p := α) fun y ↦ (hρ_pos t ht y).ne'
  have hρα1_c2 := hρ_c2.rpow_const_of_ne (p := α - 1) fun y ↦ (hρ_pos t ht y).ne'
  have hc := pde_of_thermoLaws_core (c := κ₁ * (α - 1)) (d := κ₂)
    (pot := fun p ↦ θ p * (ρ p) ^ α) (f := θ) (Q := fun p ↦ θ p * (ρ p) ^ (α - 1))
    ht x hρ hθ ((hu t ht).differentiable one_ne_zero x) ((hκ₃ t ht).differentiable one_ne_zero x)
    (hθ_c2.mul hρα_c2) (hθ_c2.differentiable (by norm_num) x)
    ((hθ_c2.mul hρα1_c2).differentiable (by norm_num) x)
    (timeSlice_hasDerivWithinAt (hθ.of_le (by norm_num)) ht x) (hθ_pos t ht x).ne'
    (hmass t ht x) (fun y ↦ by rw [porousMedia_thermoPressure κ₁ κ₂ α (hρ_pos t ht y)]; ring)
    (hdarcy t ht)
    (fun y ↦ by
      have hpow : (ρ (t, y)) ^ α = (ρ (t, y)) ^ (α - 1) * ρ (t, y) := by
        simpa [sub_add_cancel] using Real.rpow_add (hρ_pos t ht y) (α - 1) 1
      rw [hpow, ← mul_assoc, mul_smul])
    (htemp t ht x)
    (by rw [porousMedia_deriv_specificEntropy_theta κ₁ κ₂ α _ (hθ_pos t ht x),
          porousMedia_deriv_thermoPressure_theta κ₁ κ₂ α (hρ_pos t ht x)]
        field_simp [(hθ_pos t ht x).ne'])
  exact ⟨hc.1, by linear_combination hc.2⟩

/-- Specific entropy for generalized porous media (`main.tex:459-466`). -/
theorem genPorousMedia_specificEntropy (k₁ k₂ α β ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    specificEntropy (genPorousMediaFreeEnergy k₁ k₂ α β) ρ θ =
      k₂ * β * ρ * θ ^ (β - 1) - k₁ * ρ ^ α := by
  rw [freeEnergy_specificEntropy (A := fun r ↦ k₁ * r ^ α) (B := fun ϑ ↦ k₂ * ϑ ^ β)
    (fun ϑ ↦ by simp; ring) ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hθ.ne')).const_mul k₂)]
  ring

/-- Generalized porous media thermodynamic pressure (`\eqref{gpmp}`, `main.tex:464`). -/
theorem genPorousMedia_thermoPressure (k₁ k₂ α β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    thermoPressure (genPorousMediaFreeEnergy k₁ k₂ α β) ρ θ = k₁ * (α - 1) * θ * ρ ^ α := by
  have hpow : ρ * ρ ^ (α - 1) = ρ ^ α := by
    simpa [add_sub_cancel] using (Real.rpow_add hρ 1 (α - 1)).symm
  rw [freeEnergy_thermoPressure (A := fun r ↦ k₁ * r ^ α) (B := fun ϑ ↦ k₂ * ϑ ^ β)
    (fun r ↦ by simp; ring) ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hρ.ne')).const_mul k₁)]
  linear_combination k₁ * α * θ * hpow

/-- Temperature derivative of pressure for generalized porous media
(`\eqref{gpmp}`, `main.tex:465`). -/
theorem genPorousMedia_deriv_thermoPressure_theta (k₁ k₂ α β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    deriv (fun ϑ ↦ thermoPressure (genPorousMediaFreeEnergy k₁ k₂ α β) ρ ϑ) θ =
      k₁ * (α - 1) * ρ ^ α := by
  rw [show (fun ϑ ↦ thermoPressure (genPorousMediaFreeEnergy k₁ k₂ α β) ρ ϑ) =
      fun ϑ ↦ (k₁ * (α - 1) * ρ ^ α) * ϑ from
    funext fun ϑ ↦ by rw [genPorousMedia_thermoPressure k₁ k₂ α β hρ ϑ]; ring]
  simp

/-- Temperature derivative of specific entropy for generalized porous media (`\eqref{gpmp}`,
`main.tex:466`). -/
theorem genPorousMedia_deriv_specificEntropy_theta (k₁ k₂ α β ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    deriv (fun ϑ ↦ specificEntropy (genPorousMediaFreeEnergy k₁ k₂ α β) ρ ϑ) θ =
      k₂ * β * (β - 1) * ρ * θ ^ (β - 2) := by
  have hd : HasDerivAt (fun ϑ ↦ k₂ * β * ρ * ϑ ^ (β - 1) - k₁ * ρ ^ α)
      (k₂ * β * (β - 1) * ρ * θ ^ (β - 2)) θ := by
    have h1 := ((Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl hθ.ne')).const_mul
      (k₂ * β * ρ)).sub (hasDerivAt_const θ (k₁ * ρ ^ α))
    refine h1.congr_deriv ?_
    rw [show β - 1 - 1 = β - 2 by ring]; ring
  exact (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hθ)
    fun _ hϑ ↦ genPorousMedia_specificEntropy k₁ k₂ α β ρ hϑ)).deriv

/-- Derivation of the generalized non-isothermal porous media PDE system (`\eqref{gennonisopm}`,
`main.tex:471-502`). -/
theorem isGenPorousMediaPDE_of_thermoLaws {n : ℕ} {T k₁ k₂ α β : ℝ}
    {k₃ ρ θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρ_pos : ∀ t ∈ Ico 0 T, ∀ x, 0 < ρ (t, x)) (hθ_pos : ∀ t ∈ Ico 0 T, ∀ x, 0 < θ (t, x))
    (hρ : ContDiffOn ℝ 2 ρ (Ico 0 T ×ˢ univ)) (hθ : ContDiffOn ℝ 2 θ (Ico 0 T ×ˢ univ))
    (hu : ∀ t ∈ Ico 0 T, ContDiff ℝ 1 (fun x ↦ u (t, x)))
    (hk₃ : ∀ t ∈ Ico 0 T, ContDiff ℝ 1 (fun x ↦ k₃ (t, x)))
    (hmass : ∀ t ∈ Ico 0 T, ∀ x, timeDeriv (Ico 0 T) ρ t x + spaceDiv (fun p ↦ ρ p • u p) t x = 0)
    (hdarcy : ∀ t ∈ Ico 0 T, ∀ x,
      spaceGrad (fun p ↦ thermoPressure (genPorousMediaFreeEnergy k₁ k₂ α β) (ρ p) (θ p)) t x =
        -(ρ (t, x) • u (t, x)))
    (htemp : ∀ t ∈ Ico 0 T, ∀ x,
      deriv (fun ϑ ↦ specificEntropy (genPorousMediaFreeEnergy k₁ k₂ α β) (ρ (t, x)) ϑ)
            (θ (t, x)) *
          (timeDeriv (Ico 0 T) θ t x + ⟪u (t, x), spaceGrad θ t x⟫_ℝ) +
        deriv (fun ϑ ↦ thermoPressure (genPorousMediaFreeEnergy k₁ k₂ α β) (ρ (t, x)) ϑ)
            (θ (t, x)) * spaceDiv u t x =
        spaceDiv (fun p ↦ (θ p)⁻¹ • (k₃ p • spaceGrad θ p.1 p.2)) t x +
          (θ (t, x))⁻¹ * (ρ (t, x) * ‖u (t, x)‖ ^ 2 +
            ⟪k₃ (t, x) • spaceGrad θ t x, spaceGrad θ t x⟫_ℝ / θ (t, x))) :
    IsGenPorousMediaPDE n T k₁ k₂ α β k₃ ρ θ := by
  rw [isGenPorousMediaPDE_iff]; intro t ht x
  have hρ_c2 := spaceSlice_contDiff hρ ht
  have hθ_c2 := spaceSlice_contDiff hθ ht
  have hρα_c2 := hρ_c2.rpow_const_of_ne (p := α) fun y ↦ (hρ_pos t ht y).ne'
  have hρα1_c2 := hρ_c2.rpow_const_of_ne (p := α - 1) fun y ↦ (hρ_pos t ht y).ne'
  have hθβ_c2 := hθ_c2.rpow_const_of_ne (p := β) fun y ↦ (hθ_pos t ht y).ne'
  have hθ_t := timeSlice_hasDerivWithinAt (hθ.of_le (by norm_num)) ht x
  have hθ0 := (hθ_pos t ht x).ne'
  have hd_θβ : HasDerivWithinAt (fun s ↦ (θ (s, x)) ^ β)
      (β * (θ (t, x)) ^ (β - 1) * timeDeriv (Ico 0 T) θ t x) (Ico 0 T) t := by
    have h := (Real.hasDerivAt_rpow_const (p := β) (Or.inl hθ0)).comp_hasDerivWithinAt t hθ_t
    change HasDerivWithinAt (fun s ↦ (θ (s, x)) ^ β) _ (Ico 0 T) t at h
    exact h
  have hθβ_val : timeDeriv (Ico 0 T) (fun p ↦ (θ p) ^ β) t x =
      β * (θ (t, x)) ^ (β - 1) * timeDeriv (Ico 0 T) θ t x := by
    rw [timeDeriv_apply]; exact hd_θβ.derivWithin (uniqueDiffOn_Ico 0 T t ht)
  have hθβ_t : HasDerivWithinAt (fun s ↦ (fun p ↦ (θ p) ^ β) (s, x))
      (timeDeriv (Ico 0 T) (fun p ↦ (θ p) ^ β) t x) (Ico 0 T) t := by
    simpa only [hθβ_val] using hd_θβ
  have hgrad_θβ : spaceGrad (fun q ↦ (θ q) ^ β) t x =
      (β * (θ (t, x)) ^ (β - 1)) • spaceGrad θ t x := by
    simpa only [spaceGrad_apply] using
      gradient_rpow_const_at (hθ_c2.differentiable (by norm_num) x) (hθ_pos t ht x)
  have hpow_θ : θ (t, x) * (θ (t, x)) ^ (β - 2) = (θ (t, x)) ^ (β - 1) := by
    simpa [show 1 + (β - 2) = β - 1 by ring] using (Real.rpow_add (hθ_pos t ht x) 1 (β - 2)).symm
  have hc := pde_of_thermoLaws_core (c := k₁ * (α - 1)) (d := k₂ * (β - 1))
    (pot := fun p ↦ θ p * (ρ p) ^ α) (f := fun p ↦ (θ p) ^ β)
    (Q := fun p ↦ θ p * (ρ p) ^ (α - 1)) ht x hρ hθ ((hu t ht).differentiable one_ne_zero x)
    ((hk₃ t ht).differentiable one_ne_zero x) (hθ_c2.mul hρα_c2)
    (hθβ_c2.differentiable (by norm_num) x) ((hθ_c2.mul hρα1_c2).differentiable (by norm_num) x)
    hθβ_t hθ0 (hmass t ht x)
    (fun y ↦ by rw [genPorousMedia_thermoPressure k₁ k₂ α β (hρ_pos t ht y)]; ring)
    (hdarcy t ht)
    (fun y ↦ by
      have hpow : (ρ (t, y)) ^ α = (ρ (t, y)) ^ (α - 1) * ρ (t, y) := by
        simpa [sub_add_cancel] using Real.rpow_add (hρ_pos t ht y) (α - 1) 1
      rw [hpow, ← mul_assoc, mul_smul])
    (htemp t ht x)
    (by rw [genPorousMedia_deriv_specificEntropy_theta k₁ k₂ α β _ (hθ_pos t ht x),
          genPorousMedia_deriv_thermoPressure_theta k₁ k₂ α β (hρ_pos t ht x),
          hθβ_val, hgrad_θβ, inner_smul_right]
        linear_combination k₂ * β * (β - 1) * ρ (t, x) *
          (timeDeriv (Ico 0 T) θ t x + ⟪u (t, x), spaceGrad θ t x⟫_ℝ) * hpow_θ)
  exact ⟨hc.1, by linear_combination hc.2⟩

end Papers.arxiv_2011_07192
