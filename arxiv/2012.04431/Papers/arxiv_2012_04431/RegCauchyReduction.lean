module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Caudrelier, Matteo Stoppato, Benoît
   Vicedo, "On the Zakharov–Mikhailov action: $$4\hbox {d}$$ Chern–Simons origin and covariant
   Poisson algebra of the Lax connection", arXiv:2012.04431, https://arxiv.org/abs/2012.04431,
   DOI: https://doi.org/10.1007/s11005-021-01425-x. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04431.ChernSimonsDefect
public import Papers.arxiv_2012_04431.WorldsheetCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regularised Cauchy–Pompeiu Kernel Reduction of the 4d Chern–Simons Action

This module formalizes the spectral-plane regularised Cauchy–Pompeiu kernel analysis and the
reduction of the regularised 4d Chern–Simons action on the $\varepsilon$-regularised Lax
connection to the reduced 4d term $S_{4d,\mathrm{red}}$ (Section 2.6 of Caudrelier, Stoppato,
and Vicedo) under standard Lean axioms:

1. **Reduced 4d Chern–Simons 4-form** (`\eqref{CS part of action}`): simplification of
   `regChernSimons4Form` for connections $A = A_\eta\,d\eta + A_\xi\,d\xi$ with $A_z = A_{\bar{z}}
   = 0$.
2. **$\varepsilon$-regularised Cauchy–Pompeiu kernel** $K_\varepsilon(z, c) = \overline{z-c} /
   (|z-c|^2 + \varepsilon^2)$: Wirtinger derivatives $\partial_{\bar{z}} K_\varepsilon$ and
   $\partial_z K_\varepsilon$, normalization $\int_{\mathbb{C}} \partial_{\bar{z}} K_\varepsilon =
   \pi$, and the singular cross-pairing limit
   $\lim_{\varepsilon \to 0^+} \int_{\mathbb{C}} z\,\partial_z K_\varepsilon(z, c_1)\,
   \partial_{\bar{z}} K_\varepsilon(z, c_2)\,dz = -\pi c_2 / (c_1 - c_2)^2$.
3. **Regularised Lax connection reduction** (`\eqref{CS part of action}`–`\eqref{4d CS term}`):
   evaluation of `regChernSimonsAction (laxConnReg ε a_pts b_pts U V)` for $\varepsilon \neq 0$
   and its $\varepsilon \to 0^+$ limit `s4dReducedLax a_pts b_pts U V`.

## Main declarations

- `Papers.«arxiv-2012.04431».regChernSimons4Form_of_no_dz_dzBar`:
  4d Chern–Simons 4-form reduction (`\eqref{CS part of action}`).
- `Papers.«arxiv-2012.04431».regCauchyKernel`,
  `Papers.«arxiv-2012.04431».regCauchyKernel_denom_pos`,
  `Papers.«arxiv-2012.04431».partialZBar_regCauchyKernel`,
  `Papers.«arxiv-2012.04431».partialZ_regCauchyKernel`,
  `Papers.«arxiv-2012.04431».radial_cauchy_integral`,
  `Papers.«arxiv-2012.04431».integrable_radial_cauchy`,
  `Papers.«arxiv-2012.04431».integral_partialZBar_regCauchyKernel`:
  $\varepsilon$-regularised Cauchy–Pompeiu kernel, its Wirtinger derivatives, and radial
  normalization.
- `Papers.«arxiv-2012.04431».cauchyCrossIntegral`,
  `Papers.«arxiv-2012.04431».cauchyCrossIntegral_eq_integral_crossIntegrand`,
  `Papers.«arxiv-2012.04431».crossIntegrand`,
  `Papers.«arxiv-2012.04431».integrable_crossIntegrand`,
  `Papers.«arxiv-2012.04431».tendsto_cauchyCrossIntegral`:
  regularised spectral-plane cross-pairing and its $\varepsilon \to 0^+$ limit.
- `Papers.«arxiv-2012.04431».s4dReducedLax`,
  `Papers.«arxiv-2012.04431».s4dReducedLax_eq_cauchyLimit`:
  reduced 4d Chern–Simons action and its equivalence with the $\varepsilon \to 0^+$ limit.

See `Papers.«arxiv-2012.04431».RegLaxConnection` for the $\varepsilon$-regularised Lax
connection `laxConnReg` and its exact 4d action limit.

## Source correspondence

- Section 2.6 (`\label{CS part of action}`–`\label{4d CS term}`): regularised 4d Chern–Simons
  action reduction and $\varepsilon$-regularised Cauchy–Pompeiu kernel cross-pairing.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2012_04431

attribute [local instance] matAltNormed
attribute [local instance] matAltSpace

section ZakharovMikhailovReduction

private lemma constOfIsEmptyCLM_diffAt {N : ℕ}
    {A : Spacetime → Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hA : DifferentiableAt ℝ A p) :
    DifferentiableAt ℝ
      (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (A q)) p :=
  let L := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ Spacetime
    (Matrix (Fin N) (Fin N) ℂ) (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
  L.differentiableAt.comp p hA

private lemma connOfComponents_zero_zbar_differentiableAt {N : ℕ}
    {A_eta A_xi : Spacetime → Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hη : DifferentiableAt ℝ A_eta p) (hξ : DifferentiableAt ℝ A_xi p) :
    DifferentiableAt ℝ (connOfComponents A_eta A_xi 0) p := by
  have h1 : DifferentiableAt ℝ (fun q ↦ scalarMatWedge dEtaForm
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (A_eta q))) p :=
    (differentiableAt_const (scalarMatMulCLM N)).pairedWedge (differentiableAt_const dEtaForm)
      (constOfIsEmptyCLM_diffAt hη)
  have h2 : DifferentiableAt ℝ (fun q ↦ scalarMatWedge dXiForm
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (A_xi q))) p :=
    (differentiableAt_const (scalarMatMulCLM N)).pairedWedge (differentiableAt_const dXiForm)
      (constOfIsEmptyCLM_diffAt hξ)
  have h3 : DifferentiableAt ℝ (fun _ : Spacetime ↦ scalarMatWedge dzBarForm
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0)
        (0 : Matrix (Fin N) (Fin N) ℂ))) p :=
    differentiableAt_const _
  exact (h1.add h2).add h3

private lemma extDerivMat_apply_pair {N : ℕ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hA : DifferentiableAt ℝ A p) (u w : Spacetime) :
    extDerivMat A p ![u, w] =
      fderiv ℝ (fun q ↦ A q (fun _ ↦ w)) p u - fderiv ℝ (fun q ↦ A q (fun _ ↦ u)) p w :=
  TauCeti.extDeriv_apply_pair_of_differentiableAt hA u w

private lemma matWedge_one_one_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (α β : E [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (u w : E) :
    matWedge α β ![u, w] = α ![u] * β ![w] - α ![w] * β ![u] :=
  ContinuousAlternatingMap.pairedWedge_apply_one_one (matMulCLM N).continuous₂ α β u w

private lemma matCurvature_no_zbar_eval {N : ℕ}
    {A_eta A_xi : Spacetime → Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hη : DifferentiableAt ℝ A_eta p) (hξ : DifferentiableAt ℝ A_xi p)
    (i j : Fin 4) :
    matCurvature (connOfComponents A_eta A_xi 0) p
        ![spacetimeBasis i, spacetimeBasis j] =
      fderiv ℝ (fun q ↦ connOfComponents A_eta A_xi 0 q (fun _ ↦ spacetimeBasis j)) p
          (spacetimeBasis i) -
        fderiv ℝ (fun q ↦ connOfComponents A_eta A_xi 0 q (fun _ ↦ spacetimeBasis i)) p
          (spacetimeBasis j) +
        (connOfComponents A_eta A_xi 0 p (fun _ ↦ spacetimeBasis i) *
          connOfComponents A_eta A_xi 0 p (fun _ ↦ spacetimeBasis j) -
        connOfComponents A_eta A_xi 0 p (fun _ ↦ spacetimeBasis j) *
          connOfComponents A_eta A_xi 0 p (fun _ ↦ spacetimeBasis i)) := by
  have hA := connOfComponents_zero_zbar_differentiableAt hη hξ
  rw [matCurvature_def, ContinuousAlternatingMap.add_apply,
    extDerivMat_apply_pair hA, matWedge_one_one_apply]
  have hfun (u : Spacetime) : ![u] = (fun _ : Fin 1 ↦ u) := by ext k; fin_cases k; rfl
  simp only [hfun]

private def permFin4 (a : Fin 4) (b : Fin 3) (c : Fin 2) : Equiv.Perm (Fin 4) :=
  Equiv.Perm.decomposeFin.symm (a,
    Equiv.Perm.decomposeFin.symm (b,
      Equiv.Perm.decomposeFin.symm (c, 1)))

private lemma permFin4_zero (a : Fin 4) (b : Fin 3) (c : Fin 2) : permFin4 a b c 0 = a := by
  simp [permFin4]

private lemma permFin4_one (a : Fin 4) (b : Fin 3) (c : Fin 2) :
    permFin4 a b c 1 = Equiv.swap 0 a b.succ := by
  simp [permFin4]

private lemma permFin4_two (a : Fin 4) (b : Fin 3) (c : Fin 2) :
    permFin4 a b c 2 = Equiv.swap 0 a (Equiv.swap 0 b c.succ).succ := by
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  rw [permFin4, h2, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.Perm.decomposeFin_symm_apply_one, Equiv.Perm.decomposeFin_symm_apply_zero]

private lemma permFin4_three (a : Fin 4) (b : Fin 3) (c : Fin 2) :
    permFin4 a b c 3 = Equiv.swap 0 a (Equiv.swap 0 b (Equiv.swap 0 c 1).succ).succ := by
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
  rw [permFin4, h3, Equiv.Perm.decomposeFin_symm_apply_succ, h2,
    Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.decomposeFin_symm_apply_one,
    Equiv.Perm.coe_one, id_eq, Fin.succ_zero_eq_one]

private lemma permFin4_sign (a : Fin 4) (b : Fin 3) (c : Fin 2) :
    Equiv.Perm.sign (permFin4 a b c) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) * (if c = 0 then 1 else -1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [permFin4]

private lemma sum_perm_fin4 (f : Equiv.Perm (Fin 4) → ℂ) :
    ∑ σ : Equiv.Perm (Fin 4), f σ =
      ∑ a : Fin 4, ∑ b : Fin 3, ∑ c : Fin 2, f (permFin4 a b c) := by
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin.symm :
      Fin 4 × Equiv.Perm (Fin 3) ≃ Equiv.Perm (Fin 4)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin.symm :
      Fin 3 × Equiv.Perm (Fin 2) ≃ Equiv.Perm (Fin 3)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin.symm :
      Fin 2 × Equiv.Perm (Fin 1) ≃ Equiv.Perm (Fin 2)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_unique]; rfl

private lemma trace_matWedge_self_fin4 {N : ℕ}
    (F : Spacetime [⋀^Fin 2]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    traceForm (matWedge F F) spacetimeBasis =
      (2 : ℂ) * Matrix.trace (
        F ![spacetimeBasis 0, spacetimeBasis 1] * F ![spacetimeBasis 2, spacetimeBasis 3] -
        F ![spacetimeBasis 0, spacetimeBasis 2] * F ![spacetimeBasis 1, spacetimeBasis 3] +
        F ![spacetimeBasis 0, spacetimeBasis 3] * F ![spacetimeBasis 1, spacetimeBasis 2]) := by
  have hswap (i j : Fin 4) :
      F ![spacetimeBasis j, spacetimeBasis i] = -F ![spacetimeBasis i, spacetimeBasis j] := by
    have h := F.map_swap (v := ![spacetimeBasis i, spacetimeBasis j]) (i := (0 : Fin 2))
      (j := (1 : Fin 2)) (by decide)
    have hcomp : (![spacetimeBasis i, spacetimeBasis j] ∘ Equiv.swap (0 : Fin 2) 1) =
        ![spacetimeBasis j, spacetimeBasis i] := by ext k; fin_cases k <;> rfl
    rw [hcomp] at h; exact h
  have hterm (σ : Equiv.Perm (Fin 4)) :
      ((matMulCLM N) (F fun i ↦ spacetimeBasis (σ (Fin.castAdd 2 i)))
        (F fun j ↦ spacetimeBasis (σ (Fin.natAdd 2 j)))) =
      F ![spacetimeBasis (σ 0), spacetimeBasis (σ 1)] *
        F ![spacetimeBasis (σ 2), spacetimeBasis (σ 3)] := by
    have h1 : (fun i : Fin 2 ↦ spacetimeBasis (σ (Fin.castAdd 2 i))) =
        ![spacetimeBasis (σ 0), spacetimeBasis (σ 1)] := by ext i; fin_cases i <;> rfl
    have h2 : (fun j : Fin 2 ↦ spacetimeBasis (σ (Fin.natAdd 2 j))) =
        ![spacetimeBasis (σ 2), spacetimeBasis (σ 3)] := by ext j; fin_cases j <;> rfl
    rw [h1, h2]; rfl
  have hsign (a : Fin 4) (b : Fin 3) (c : Fin 2) :
      (Equiv.Perm.sign : Equiv.Perm (Fin (2 + 2)) →* ℤˣ) (permFin4 a b c) =
        (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) * (if c = 0 then 1 else -1) :=
    permFin4_sign a b c
  rw [traceForm_apply, matWedge_apply, Matrix.trace_smul, Matrix.trace_sum, Complex.real_smul]
  simp_rw [hterm]
  rw [sum_perm_fin4]
  simp_rw [permFin4_zero, permFin4_one, permFin4_two, permFin4_three, hsign]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue,
    Equiv.swap_apply_def, Fin.succ_zero_eq_one,
    show Fin.succ (1 : Fin 2) = 2 from rfl,
    show Fin.succ (1 : Fin 3) = 2 from rfl,
    show Fin.succ (2 : Fin 3) = 3 from rfl]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  simp only [hswap 0 1, hswap 0 2, hswap 0 3, hswap 1 2, hswap 1 3, hswap 2 3,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.trace_neg]
  have hc01 : Matrix.trace (F ![spacetimeBasis 2, spacetimeBasis 3] *
      F ![spacetimeBasis 0, spacetimeBasis 1]) =
      Matrix.trace (F ![spacetimeBasis 0, spacetimeBasis 1] *
        F ![spacetimeBasis 2, spacetimeBasis 3]) := Matrix.trace_mul_comm _ _
  have hc02 : Matrix.trace (F ![spacetimeBasis 1, spacetimeBasis 3] *
      F ![spacetimeBasis 0, spacetimeBasis 2]) =
      Matrix.trace (F ![spacetimeBasis 0, spacetimeBasis 2] *
        F ![spacetimeBasis 1, spacetimeBasis 3]) := Matrix.trace_mul_comm _ _
  have hc03 : Matrix.trace (F ![spacetimeBasis 1, spacetimeBasis 2] *
      F ![spacetimeBasis 0, spacetimeBasis 3]) =
      Matrix.trace (F ![spacetimeBasis 0, spacetimeBasis 3] *
        F ![spacetimeBasis 1, spacetimeBasis 2]) := Matrix.trace_mul_comm _ _
  rw [hc01, hc02, hc03]
  ring

/-- Reduction of the regularised 4d Chern–Simons 4-form (`\eqref{CS part of action}`, Section 2.6)
for a connection $A = A_\eta d\eta + A_\xi d\xi$ with $A_z = A_{\bar{z}} = 0$:
$$-\frac{i}{4\pi} z\,\mathrm{Tr}(F(A)\wedge F(A))(e_\eta, e_\xi, e_x, e_y)
  = \frac{1}{\pi} z\,\mathrm{Tr}(\partial_z A_\eta\,\partial_{\bar{z}} A_\xi
    - \partial_z A_\xi\,\partial_{\bar{z}} A_\eta).$$ -/
theorem regChernSimons4Form_of_no_dz_dzBar {N : ℕ}
    {A_eta A_xi : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (hη : ContDiff ℝ 1 A_eta) (hξ : ContDiff ℝ 1 A_xi) (p : Spacetime) :
    regChernSimons4Form (connOfComponents A_eta A_xi 0) p spacetimeBasis =
      (1 / (Real.pi : ℂ)) * zOf p *
        Matrix.trace (partialZ A_eta p * partialZBar A_xi p -
          partialZ A_xi p * partialZBar A_eta p) := by
  have hηp : DifferentiableAt ℝ A_eta p := (hη.differentiable one_ne_zero) p
  have hξp : DifferentiableAt ℝ A_xi p := (hξ.differentiable one_ne_zero) p
  have hsb (k : Fin 4) : spacetimeBasis k = Pi.single k 1 := Pi.basisFun_apply ℝ (Fin 4) k
  have hc0 : (fun q ↦ connOfComponents A_eta A_xi 0 q (fun _ ↦ spacetimeBasis 0)) = A_eta := by
    ext q; simp [hsb, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have hc1 : (fun q ↦ connOfComponents A_eta A_xi 0 q (fun _ ↦ spacetimeBasis 1)) = A_xi := by
    ext q; simp [hsb, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have hc2 : (fun q ↦ connOfComponents A_eta A_xi 0 q (fun _ ↦ spacetimeBasis 2)) = 0 := by
    ext q; simp [hsb, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have hc3 : (fun q ↦ connOfComponents A_eta A_xi 0 q (fun _ ↦ spacetimeBasis 3)) = 0 := by
    ext q; simp [hsb, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have hF23 : matCurvature (connOfComponents A_eta A_xi 0) p
      ![spacetimeBasis 2, spacetimeBasis 3] = 0 := by
    rw [matCurvature_no_zbar_eval hηp hξp 2 3, hc2, hc3]
    simp [hsb, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have hF02 : matCurvature (connOfComponents A_eta A_xi 0) p
      ![spacetimeBasis 0, spacetimeBasis 2] = -fderiv ℝ A_eta p (Pi.single xIdx 1) := by
    rw [matCurvature_no_zbar_eval hηp hξp 0 2, hc0, hc2]
    simp [hsb, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have hF13 : matCurvature (connOfComponents A_eta A_xi 0) p
      ![spacetimeBasis 1, spacetimeBasis 3] = -fderiv ℝ A_xi p (Pi.single yIdx 1) := by
    rw [matCurvature_no_zbar_eval hηp hξp 1 3, hc1, hc3]
    simp [hsb, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have hF03 : matCurvature (connOfComponents A_eta A_xi 0) p
      ![spacetimeBasis 0, spacetimeBasis 3] = -fderiv ℝ A_eta p (Pi.single yIdx 1) := by
    rw [matCurvature_no_zbar_eval hηp hξp 0 3, hc0, hc3]
    simp [hsb, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have hF12 : matCurvature (connOfComponents A_eta A_xi 0) p
      ![spacetimeBasis 1, spacetimeBasis 2] = -fderiv ℝ A_xi p (Pi.single xIdx 1) := by
    rw [matCurvature_no_zbar_eval hηp hξp 1 2, hc1, hc2]
    simp [hsb, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have h_pZ (A : Spacetime → Matrix (Fin N) (Fin N) ℂ) :
      partialZ A p = (2 : ℂ)⁻¹ •
        (fderiv ℝ A p (Pi.single xIdx 1) - Complex.I • fderiv ℝ A p (Pi.single yIdx 1)) := by
    rw [partialZ_def]; rfl
  have h_pZBar (A : Spacetime → Matrix (Fin N) (Fin N) ℂ) :
      partialZBar A p = (2 : ℂ)⁻¹ •
        (fderiv ℝ A p (Pi.single xIdx 1) + Complex.I • fderiv ℝ A p (Pi.single yIdx 1)) := by
    rw [partialZBar_def]; rfl
  rw [regChernSimons4Form_def, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, trace_matWedge_self_fin4, hF23, hF02, hF13, hF03, hF12,
    h_pZ A_eta, h_pZ A_xi, h_pZBar A_eta, h_pZBar A_xi]
  simp only [Matrix.mul_zero, zero_sub, Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_eq_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul]
  have htr_xx : Matrix.trace (fderiv ℝ A_xi p (Pi.single xIdx 1) *
      fderiv ℝ A_eta p (Pi.single xIdx 1)) =
      Matrix.trace (fderiv ℝ A_eta p (Pi.single xIdx 1) *
        fderiv ℝ A_xi p (Pi.single xIdx 1)) := Matrix.trace_mul_comm _ _
  have htr_yy : Matrix.trace (fderiv ℝ A_xi p (Pi.single yIdx 1) *
      fderiv ℝ A_eta p (Pi.single yIdx 1)) =
      Matrix.trace (fderiv ℝ A_eta p (Pi.single yIdx 1) *
        fderiv ℝ A_xi p (Pi.single yIdx 1)) := Matrix.trace_mul_comm _ _
  have htr_xy : Matrix.trace (fderiv ℝ A_xi p (Pi.single xIdx 1) *
      fderiv ℝ A_eta p (Pi.single yIdx 1)) =
      Matrix.trace (fderiv ℝ A_eta p (Pi.single yIdx 1) *
        fderiv ℝ A_xi p (Pi.single xIdx 1)) := Matrix.trace_mul_comm _ _
  have htr_yx : Matrix.trace (fderiv ℝ A_xi p (Pi.single yIdx 1) *
      fderiv ℝ A_eta p (Pi.single xIdx 1)) =
      Matrix.trace (fderiv ℝ A_eta p (Pi.single xIdx 1) *
        fderiv ℝ A_xi p (Pi.single yIdx 1)) := Matrix.trace_mul_comm _ _
  simp only [Matrix.trace_neg, sub_eq_add_neg]
  rw [htr_xx, htr_yy, htr_xy, htr_yx]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring_nf

/-- $\varepsilon$-regularised Cauchy–Pompeiu kernel
$K_\varepsilon(z, c) = \frac{\overline{z - c}}{|z - c|^2 + \varepsilon^2}$. -/
def regCauchyKernel (ε : ℝ) (z c : ℂ) : ℂ :=
  starRingEnd ℂ (z - c) / ((Complex.normSq (z - c) + ε ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `regCauchyKernel`. -/
theorem regCauchyKernel_def (ε : ℝ) (z c : ℂ) :
    regCauchyKernel ε z c =
      starRingEnd ℂ (z - c) / ((Complex.normSq (z - c) + ε ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Positivity of the regularised Cauchy kernel denominator $|w|^2 + \varepsilon^2$ for
$\varepsilon \neq 0$. -/
theorem regCauchyKernel_denom_pos {ε : ℝ} (hε : ε ≠ 0) (w : ℂ) :
    0 < Complex.normSq w + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (Complex.normSq_nonneg w) (sq_pos_of_ne_zero hε)

private lemma hasFDerivAt_regCauchyKernel {ε : ℝ} (hε : ε ≠ 0) (z c : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ regCauchyKernel ε w c)
      ((((Complex.normSq (z - c) + ε ^ 2 : ℝ) : ℂ)⁻¹) •
        (Complex.conjCLE.toContinuousLinearMap -
          (starRingEnd ℂ (z - c) / ((Complex.normSq (z - c) + ε ^ 2 : ℝ) : ℂ)) •
            (Complex.ofRealCLM.comp
              (((2 : ℝ) * (z.re - c.re)) • Complex.reCLM +
                ((2 : ℝ) * (z.im - c.im)) • Complex.imCLM)))) z := by
  let num : ℂ → ℂ := fun w ↦ starRingEnd ℂ (w - c)
  let den : ℂ → ℂ := fun w ↦ ((Complex.normSq (w - c) + ε ^ 2 : ℝ) : ℂ)
  have hnum : HasFDerivAt num Complex.conjCLE.toContinuousLinearMap z :=
    Complex.conjCLE.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
  have hdenR : HasFDerivAt (fun w : ℂ ↦ Complex.normSq (w - c) + ε ^ 2)
      (((2 : ℝ) * (z.re - c.re)) • Complex.reCLM +
        ((2 : ℝ) * (z.im - c.im)) • Complex.imCLM) z := by
    have heq : (fun w : ℂ ↦ Complex.normSq (w - c) + ε ^ 2) =
        fun w ↦ (w.re - c.re) ^ 2 + (w.im - c.im) ^ 2 + ε ^ 2 := by
      ext w; simp [Complex.normSq_apply, sq]
    have hre : HasFDerivAt (fun w : ℂ ↦ w.re - c.re) Complex.reCLM z :=
      Complex.reCLM.hasFDerivAt.sub_const c.re
    have him : HasFDerivAt (fun w : ℂ ↦ w.im - c.im) Complex.imCLM z :=
      Complex.imCLM.hasFDerivAt.sub_const c.im
    have hsq := ((hre.pow 2).add (him.pow 2)).add_const (ε ^ 2)
    rw [heq]
    exact hsq.congr_fderiv (by ext h; simp)
  have hden : HasFDerivAt den
      (Complex.ofRealCLM.comp
        (((2 : ℝ) * (z.re - c.re)) • Complex.reCLM +
          ((2 : ℝ) * (z.im - c.im)) • Complex.imCLM)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hdenR
  have hden_ne : den z ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (regCauchyKernel_denom_pos hε (z - c)))
  have hinv : HasFDerivAt (fun w : ℂ ↦ (den w)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℂ (den z)⁻¹ (den z)⁻¹).comp
        (Complex.ofRealCLM.comp
          (((2 : ℝ) * (z.re - c.re)) • Complex.reCLM +
            ((2 : ℝ) * (z.im - c.im)) • Complex.imCLM))) z :=
    (hasFDerivAt_inv' (𝕜 := ℝ) hden_ne).comp z hden
  have hq := hnum.mul hinv
  have heq : (fun w : ℂ ↦ regCauchyKernel ε w c) = fun w ↦ num w * (den w)⁻¹ := by
    ext w; simp [regCauchyKernel, num, den, div_eq_mul_inv]
  rw [heq]
  refine hq.congr_fderiv ?_
  ext h
  simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.ofRealCLM_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, num, den]
  have hden_ne' : ((Complex.normSq (z - c) + ε ^ 2 : ℝ) : ℂ) ≠ 0 := hden_ne
  field_simp [hden_ne']
  ring

/-- Anti-holomorphic Wirtinger derivative of the regularised Cauchy kernel:
$\partial_{\bar{z}} K_\varepsilon(z, c) = \frac{\varepsilon^2}{(|z - c|^2 + \varepsilon^2)^2}$. -/
theorem partialZBar_regCauchyKernel {ε : ℝ} (hε : ε ≠ 0) (z c : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w ↦ regCauchyKernel ε w c) z 1 =
      ((ε ^ 2 / (Complex.normSq (z - c) + ε ^ 2) ^ 2 : ℝ) : ℂ) := by
  have hd := (hasFDerivAt_regCauchyKernel hε z c).fderiv
  have hden_ne : ((Complex.normSq (z - c) + ε ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (regCauchyKernel_denom_pos hε (z - c)))
  rw [TauCeti.conjWirtingerDeriv_apply, hd]
  simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.ofRealCLM_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, map_one, mul_one, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, Complex.conj_I, smul_eq_mul, mul_zero, add_zero, zero_add,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hre_c : ((z.re - c.re : ℝ) : ℂ) = ((z - c) + starRingEnd ℂ (z - c)) / 2 := by
    apply Complex.ext <;> simp
  have him_c : ((z.im - c.im : ℝ) : ℂ) = ((z - c) - starRingEnd ℂ (z - c)) / (2 * Complex.I) := by
    apply (eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)).mpr
    apply Complex.ext <;> simp
    ring
  rw [hre_c, him_c]
  field_simp [hden_ne, Complex.I_ne_zero]
  have hden_def : ((Complex.normSq (z - c) + ε ^ 2 : ℝ) : ℂ) =
      starRingEnd ℂ (z - c) * (z - c) + (ε : ℂ) ^ 2 := by
    push_cast; rw [mul_comm (starRingEnd ℂ (z - c)), Complex.mul_conj]
  rw [hden_def]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Holomorphic Wirtinger derivative of the regularised Cauchy kernel:
$\partial_z K_\varepsilon(z, c) = -\frac{(\overline{z - c})^2}{(|z - c|^2 + \varepsilon^2)^2}$. -/
theorem partialZ_regCauchyKernel {ε : ℝ} (hε : ε ≠ 0) (z c : ℂ) :
    TauCeti.wirtingerDeriv (fun w ↦ regCauchyKernel ε w c) z 1 =
      -(starRingEnd ℂ (z - c)) ^ 2 / (((Complex.normSq (z - c) + ε ^ 2) ^ 2 : ℝ) : ℂ) := by
  have hd := (hasFDerivAt_regCauchyKernel hε z c).fderiv
  have hden_ne : ((Complex.normSq (z - c) + ε ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (regCauchyKernel_denom_pos hε (z - c)))
  rw [TauCeti.wirtingerDeriv_apply, hd]
  simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.ofRealCLM_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, map_one, mul_one, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, Complex.conj_I, smul_eq_mul, mul_zero, add_zero, zero_add,
    Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hre_c : ((z.re - c.re : ℝ) : ℂ) = ((z - c) + starRingEnd ℂ (z - c)) / 2 := by
    apply Complex.ext <;> simp
  have him_c : ((z.im - c.im : ℝ) : ℂ) = ((z - c) - starRingEnd ℂ (z - c)) / (2 * Complex.I) := by
    apply (eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)).mpr
    apply Complex.ext <;> simp
    ring
  rw [hre_c, him_c]
  field_simp [hden_ne, Complex.I_ne_zero]
  have hden_def : ((Complex.normSq (z - c) + ε ^ 2 : ℝ) : ℂ) =
      starRingEnd ℂ (z - c) * (z - c) + (ε : ℂ) ^ 2 := by
    push_cast; rw [mul_comm (starRingEnd ℂ (z - c)), Complex.mul_conj]
  rw [hden_def]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma hasDerivAt_radial_cauchy_antideriv {ε : ℝ} (hε : ε ≠ 0) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(ε ^ 2) / (2 * (t ^ 2 + ε ^ 2)))
      (ε ^ 2 * r / (r ^ 2 + ε ^ 2) ^ 2) r := by
  have hden_ne : 2 * (r ^ 2 + ε ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg r)
      (sq_pos_of_ne_zero hε)))
  have hd := (hasDerivAt_const r (-(ε ^ 2))).div
    ((((hasDerivAt_pow 2 r).add_const (ε ^ 2)).const_mul (2 : ℝ))) hden_ne
  convert hd using 1
  field_simp [hden_ne]
  ring

private lemma continuous_radial_cauchy_integrand {ε : ℝ} (hε : ε ≠ 0) :
    Continuous (fun r : ℝ ↦ ε ^ 2 * r / (r ^ 2 + ε ^ 2) ^ 2) := by
  refine Continuous.div (continuous_const.mul continuous_id)
    ((continuous_id.pow 2).add continuous_const |>.pow 2) fun r ↦ ?_
  exact ne_of_gt (sq_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_ne_zero hε)))

private lemma integrableOn_radial_cauchy_Ioi {ε : ℝ} (hε : ε ≠ 0) :
    IntegrableOn (fun r : ℝ ↦ ε ^ 2 * r / (r ^ 2 + ε ^ 2) ^ 2) (Ioi (0 : ℝ)) := by
  have hcont := continuous_radial_cauchy_integrand hε
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 / 2 : ℝ) 0
    (fun i ↦ hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) tendsto_id ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  change (∫ r in (0 : ℝ)..b, ‖ε ^ 2 * r / (r ^ 2 + ε ^ 2) ^ 2‖) ≤ 1 / 2
  have hcongr : (∫ r in (0 : ℝ)..b, ‖ε ^ 2 * r / (r ^ 2 + ε ^ 2) ^ 2‖) =
      ∫ r in (0 : ℝ)..b, ε ^ 2 * r / (r ^ 2 + ε ^ 2) ^ 2 := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
    rw [Set.uIoc_of_le hb] at hr
    have hr0 : 0 < r := hr.1
    exact Real.norm_of_nonneg (by positivity)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_radial_cauchy_antideriv hε r) (hcont.intervalIntegrable 0 b)]
  have h0val : -(ε ^ 2) / (2 * ((0 : ℝ) ^ 2 + ε ^ 2)) = -(1 / 2 : ℝ) := by
    field_simp [hε]; ring
  have hb_le : -(ε ^ 2) / (2 * (b ^ 2 + ε ^ 2)) ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    linarith [sq_nonneg ε]
  linarith

/-- Total spectral-plane integral of the radial Cauchy kernel density equals $\pi$:
$\int_{\mathbb{C}} \frac{\varepsilon^2}{(|z|^2 + \varepsilon^2)^2}\,dz = \pi$. -/
theorem radial_cauchy_integral {ε : ℝ} (hε : ε ≠ 0) :
    (∫ z : ℂ, ε ^ 2 / (Complex.normSq z + ε ^ 2) ^ 2) = Real.pi := by
  have h2d : (∫ z : ℂ, ε ^ 2 / (Complex.normSq z + ε ^ 2) ^ 2) =
      ∫ p : ℝ × ℝ, ε ^ 2 / (p.1 ^ 2 + p.2 ^ 2 + ε ^ 2) ^ 2 := by
    have hp := Complex.volume_preserving_equiv_real_prod.symm.integral_comp'
      (fun z : ℂ ↦ ε ^ 2 / (Complex.normSq z + ε ^ 2) ^ 2)
    simpa [Complex.normSq_apply, sq] using hp.symm
  rw [h2d, ← integral_comp_polarCoord_symm]
  have hpolar (p : ℝ × ℝ) :
      p.1 • (ε ^ 2 / ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + ε ^ 2) ^ 2) =
        ε ^ 2 * p.1 / (p.1 ^ 2 + ε ^ 2) ^ 2 := by
    have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      calc
        (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
            p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    simp only [polarCoord_symm_apply, smul_eq_mul, htrig]
    ring
  simp_rw [hpolar]
  have htTop : Tendsto (fun t : ℝ ↦ -(ε ^ 2) / (2 * (t ^ 2 + ε ^ 2))) atTop (𝓝 0) := by
    have hden_top : Tendsto (fun t : ℝ ↦ 2 * (t ^ 2 + ε ^ 2)) atTop atTop :=
      Tendsto.const_mul_atTop zero_lt_two
        (tendsto_atTop_add_const_right atTop (ε ^ 2) (tendsto_pow_atTop two_ne_zero))
    exact tendsto_const_nhds.div_atTop hden_top
  have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ ε ^ 2 * r / (r ^ 2 + ε ^ 2) ^ 2 := fun r hr ↦ by
    have hr' : 0 < r := hr
    positivity
  have hrad_int := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun r _ ↦ hasDerivAt_radial_cauchy_antideriv hε r) hnonneg htTop
  have hrad_eq : (0 : ℝ) - -(ε ^ 2) / (2 * ((0 : ℝ) ^ 2 + ε ^ 2)) = 1 / 2 := by
    field_simp [hε]; ring
  rw [hrad_eq] at hrad_int
  have hprod_eq :
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ε ^ 2 * p.1 / (p.1 ^ 2 + ε ^ 2) ^ 2) =
        (∫ r in Ioi (0 : ℝ), ε ^ 2 * r / (r ^ 2 + ε ^ 2) ^ 2) *
          (∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hm := MeasureTheory.integral_prod_mul
      (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioo (-Real.pi) Real.pi))
      (fun r : ℝ ↦ ε ^ 2 * r / (r ^ 2 + ε ^ 2) ^ 2) (fun _ : ℝ ↦ (1 : ℝ))
    simpa using hm
  have hθ : (∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    simp only [smul_eq_mul, mul_one]
    ring
  rw [polarCoord_target, hprod_eq, hrad_int, hθ]
  ring

/-- Integrability of the radial Cauchy kernel density
$z \mapsto \frac{\varepsilon^2}{(|z|^2 + \varepsilon^2)^2}$ on $\mathbb{C}$ for
$\varepsilon \neq 0$. -/
theorem integrable_radial_cauchy {ε : ℝ} (hε : ε ≠ 0) :
    Integrable (fun z : ℂ ↦ ε ^ 2 / (Complex.normSq z + ε ^ 2) ^ 2) := by
  have h2d : Integrable (fun z : ℂ ↦ ε ^ 2 / (Complex.normSq z + ε ^ 2) ^ 2) ↔
      Integrable (fun p : ℝ × ℝ ↦ ε ^ 2 / (p.1 ^ 2 + p.2 ^ 2 + ε ^ 2) ^ 2) := by
    have hp := Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding
      (g := fun z : ℂ ↦ ε ^ 2 / (Complex.normSq z + ε ^ 2) ^ 2)
    simpa [Function.comp_def, Complex.measurableEquivRealProd_symm_apply,
      Complex.normSq_apply, sq] using hp.symm
  rw [h2d]
  have hcont : Continuous (fun p : ℝ × ℝ ↦ ε ^ 2 / (p.1 ^ 2 + p.2 ^ 2 + ε ^ 2) ^ 2) := by
    refine continuous_const.div ?_ fun p ↦ ne_of_gt (by positivity)
    fun_prop
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_comp_polarCoord_symm]
  have h1 := integrableOn_radial_cauchy_Ioi hε
  have h2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-Real.pi) Real.pi) :=
    integrableOn_const (by simp)
  have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ ε ^ 2 * p.1 / (p.1 ^ 2 + ε ^ 2) ^ 2)
      polarCoord.target := by
    rw [polarCoord_target, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa [mul_one] using h1.integrable.mul_prod h2.integrable
  calc
    ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • ‖ε ^ 2 / ((polarCoord.symm p).1 ^ 2 +
          (polarCoord.symm p).2 ^ 2 + ε ^ 2) ^ 2‖ₑ
      = ∫⁻ p in polarCoord.target, ‖ε ^ 2 * p.1 / (p.1 ^ 2 + ε ^ 2) ^ 2‖ₑ := by
          refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
          have hp1 : 0 ≤ p.1 := le_of_lt hp.1
          have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
            calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
                  p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
              _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [smul_eq_mul, ← Real.eNorm_eq_ofReal hp1, ← eNorm_mul]
          congr 1
          simp only [polarCoord_symm_apply, htrig]
          ring
    _ < ⊤ := hprod.2

/-- Total spectral-plane integral of $\partial_{\bar{z}} K_\varepsilon(z, c)$ equals $\pi$
for every $\varepsilon \neq 0$. -/
theorem integral_partialZBar_regCauchyKernel {ε : ℝ} (hε : ε ≠ 0) (c : ℂ) :
    (∫ z : ℂ, TauCeti.conjWirtingerDeriv (fun w ↦ regCauchyKernel ε w c) z 1) =
      (Real.pi : ℂ) := by
  simp_rw [partialZBar_regCauchyKernel hε]
  have hshift :
      (∫ z : ℂ, ((ε ^ 2 / (Complex.normSq (z - c) + ε ^ 2) ^ 2 : ℝ) : ℂ)) =
        ∫ z : ℂ, ((ε ^ 2 / (Complex.normSq z + ε ^ 2) ^ 2 : ℝ) : ℂ) := by
    have h := integral_sub_right_eq_self (μ := volume)
      (fun z : ℂ ↦ ((ε ^ 2 / (Complex.normSq z + ε ^ 2) ^ 2 : ℝ) : ℂ)) c
    simpa using h
  rw [hshift, integral_complex_ofReal, radial_cauchy_integral hε]

/-- Regularised spectral-plane cross-pairing
$\int_{\mathbb{C}} z \, \partial_z K_\varepsilon(z, c_1) \, \partial_{\bar{z}} K_\varepsilon(z, c_2)
\, dz$. -/
def cauchyCrossIntegral (ε : ℝ) (c₁ c₂ : ℂ) : ℂ :=
  ∫ z : ℂ, z * TauCeti.wirtingerDeriv (fun w ↦ regCauchyKernel ε w c₁) z 1 *
    TauCeti.conjWirtingerDeriv (fun w ↦ regCauchyKernel ε w c₂) z 1

/-- Explicit integrand of `cauchyCrossIntegral ε c₁ c₂` in rational complex coordinates. -/
def crossIntegrand (ε : ℝ) (c₁ c₂ z : ℂ) : ℂ :=
  z * (-(starRingEnd ℂ (z - c₁)) ^ 2 / (((Complex.normSq (z - c₁) + ε ^ 2) ^ 2 : ℝ) : ℂ)) *
    ((ε ^ 2 / (Complex.normSq (z - c₂) + ε ^ 2) ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `crossIntegrand`. -/
theorem crossIntegrand_def (ε : ℝ) (c₁ c₂ z : ℂ) :
    crossIntegrand ε c₁ c₂ z =
      z * (-(starRingEnd ℂ (z - c₁)) ^ 2 /
          (((Complex.normSq (z - c₁) + ε ^ 2) ^ 2 : ℝ) : ℂ)) *
        ((ε ^ 2 / (Complex.normSq (z - c₂) + ε ^ 2) ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Express `cauchyCrossIntegral ε c₁ c₂` as the integral of `crossIntegrand ε c₁ c₂`. -/
theorem cauchyCrossIntegral_eq_integral_crossIntegrand {ε : ℝ} (hε : ε ≠ 0)
    (c₁ c₂ : ℂ) :
    cauchyCrossIntegral ε c₁ c₂ = ∫ z : ℂ, crossIntegrand ε c₁ c₂ z := by
  unfold cauchyCrossIntegral crossIntegrand
  congr 1; ext z
  rw [partialZ_regCauchyKernel hε, partialZBar_regCauchyKernel hε]

private lemma norm_wirtinger_factor_le {ε : ℝ} (hε : ε ≠ 0) (u : ℂ) :
    ‖-(starRingEnd ℂ u) ^ 2 / (((Complex.normSq u + ε ^ 2) ^ 2 : ℝ) : ℂ)‖ ≤
      1 / (Complex.normSq u + ε ^ 2) := by
  have hden : 0 < Complex.normSq u + ε ^ 2 := regCauchyKernel_denom_pos hε u
  rw [norm_div, norm_neg, norm_pow, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), ← Complex.normSq_eq_norm_sq, div_le_div_iff₀
    (sq_pos_of_pos hden) hden]
  nlinarith [Complex.normSq_nonneg u, sq_pos_of_ne_zero hε]

private lemma norm_crossIntegrand_le_base {ε : ℝ} (hε : ε ≠ 0) (c₁ c₂ z : ℂ) :
    ‖crossIntegrand ε c₁ c₂ z‖ ≤
      ((‖c₁‖ + 1) * (1 / ε ^ 2 + 1)) * (ε ^ 2 / (Complex.normSq (z - c₂) + ε ^ 2) ^ 2) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hden1 : 0 < Complex.normSq (z - c₁) + ε ^ 2 := regCauchyKernel_denom_pos hε (z - c₁)
  have hden2 : 0 < Complex.normSq (z - c₂) + ε ^ 2 := regCauchyKernel_denom_pos hε (z - c₂)
  have h2 : ‖((ε ^ 2 / (Complex.normSq (z - c₂) + ε ^ 2) ^ 2 : ℝ) : ℂ)‖ =
      ε ^ 2 / (Complex.normSq (z - c₂) + ε ^ 2) ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [crossIntegrand, norm_mul, norm_mul, h2]
  have hz : ‖z‖ ≤ ‖z - c₁‖ + ‖c₁‖ := by
    simpa using norm_add_le (z - c₁) c₁
  have hpart1 :
      ‖z‖ * ‖-(starRingEnd ℂ (z - c₁)) ^ 2 /
        (((Complex.normSq (z - c₁) + ε ^ 2) ^ 2 : ℝ) : ℂ)‖ ≤
          (‖c₁‖ + 1) * (1 / ε ^ 2 + 1) := by
    by_cases hle : ‖z - c₁‖ ≤ 1
    · calc
        ‖z‖ * ‖-(starRingEnd ℂ (z - c₁)) ^ 2 /
            (((Complex.normSq (z - c₁) + ε ^ 2) ^ 2 : ℝ) : ℂ)‖
          ≤ (‖c₁‖ + 1) * (1 / (Complex.normSq (z - c₁) + ε ^ 2)) := by
              gcongr
              · linarith
              · exact norm_wirtinger_factor_le hε (z - c₁)
        _ ≤ (‖c₁‖ + 1) * (1 / ε ^ 2) := by
              gcongr; linarith [Complex.normSq_nonneg (z - c₁)]
        _ ≤ (‖c₁‖ + 1) * (1 / ε ^ 2 + 1) := by gcongr; linarith
    · push Not at hle
      have hsq : ‖z - c₁‖ ≤ Complex.normSq (z - c₁) := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith
      have h1_lt : 1 < Complex.normSq (z - c₁) := by linarith
      have hc1_nn : 0 ≤ ‖c₁‖ := norm_nonneg c₁
      have hnum : ‖z‖ ≤ (‖c₁‖ + 1) * Complex.normSq (z - c₁) := by nlinarith
      rw [norm_div, norm_neg, norm_pow, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), ← Complex.normSq_eq_norm_sq]
      have hfrac : Complex.normSq (z - c₁) *
          (Complex.normSq (z - c₁) / (Complex.normSq (z - c₁) + ε ^ 2) ^ 2) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one (sq_pos_of_pos hden1)]
        nlinarith [Complex.normSq_nonneg (z - c₁)]
      calc
        ‖z‖ * (Complex.normSq (z - c₁) / (Complex.normSq (z - c₁) + ε ^ 2) ^ 2)
          ≤ ((‖c₁‖ + 1) * Complex.normSq (z - c₁)) *
              (Complex.normSq (z - c₁) / (Complex.normSq (z - c₁) + ε ^ 2) ^ 2) := by
                refine mul_le_mul_of_nonneg_right hnum ?_
                have := Complex.normSq_nonneg (z - c₁)
                positivity
        _ = (‖c₁‖ + 1) * (Complex.normSq (z - c₁) *
              (Complex.normSq (z - c₁) / (Complex.normSq (z - c₁) + ε ^ 2) ^ 2)) := by ring
        _ ≤ (‖c₁‖ + 1) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ ≤ (‖c₁‖ + 1) * (1 / ε ^ 2 + 1) := by
              gcongr
              linarith [show (0 : ℝ) ≤ 1 / ε ^ 2 by positivity]
  calc
    ‖z‖ * ‖-(starRingEnd ℂ (z - c₁)) ^ 2 /
        (((Complex.normSq (z - c₁) + ε ^ 2) ^ 2 : ℝ) : ℂ)‖ *
        (ε ^ 2 / (Complex.normSq (z - c₂) + ε ^ 2) ^ 2)
      ≤ ((‖c₁‖ + 1) * (1 / ε ^ 2 + 1)) *
          (ε ^ 2 / (Complex.normSq (z - c₂) + ε ^ 2) ^ 2) := by
          gcongr

/-- Integrability of `crossIntegrand ε c₁ c₂` on $\mathbb{C}$ for $\varepsilon \neq 0$. -/
theorem integrable_crossIntegrand {ε : ℝ} (hε : ε ≠ 0) (c₁ c₂ : ℂ) :
    Integrable (crossIntegrand ε c₁ c₂) := by
  have hdom : Integrable (fun z : ℂ ↦
      ((‖c₁‖ + 1) * (1 / ε ^ 2 + 1)) * (ε ^ 2 / (Complex.normSq (z - c₂) + ε ^ 2) ^ 2)) :=
    ((integrable_radial_cauchy hε).comp_sub_right c₂).const_mul _
  refine hdom.mono' ?_ (ae_of_all _ (norm_crossIntegrand_le_base hε c₁ c₂))
  have hcont : Continuous (crossIntegrand ε c₁ c₂) := by
    unfold crossIntegrand
    refine ((continuous_id.mul (Continuous.div ?_ ?_ fun z ↦
      Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos
        (regCauchyKernel_denom_pos hε (z - c₁)))))).mul
      (Complex.continuous_ofReal.comp (continuous_const.div ?_ fun z ↦
        ne_of_gt (sq_pos_of_pos (regCauchyKernel_denom_pos hε (z - c₂))))))
    · fun_prop
    · exact Complex.continuous_ofReal.comp (by fun_prop)
    · fun_prop
  exact hcont.aestronglyMeasurable

private lemma complex_integral_comp_real_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) (f : ℂ → E) :
    (∫ w : ℂ, f w) = (ε ^ 2) • ∫ w : ℂ, f ((ε : ℂ) * w) := by
  have h : (∫ w : ℂ, f ((ε : ℂ) * w)) = (ε ^ 2)⁻¹ • ∫ w : ℂ, f w := by
    simp_rw [← Complex.real_smul]
    rw [Measure.integral_comp_smul (volume : Measure ℂ) f ε, Complex.finrank_real_complex,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε))]
  rw [h, smul_smul, mul_inv_cancel₀ (sq_pos_of_pos hε).ne', one_smul]

private lemma tendsto_cauchyCrossIntegral_ball {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂) :
    Tendsto (fun ε : ℝ ↦ ∫ z in Metric.ball c₂ (‖c₁ - c₂‖ / 2), crossIntegrand ε c₁ c₂ z)
      (𝓝[>] 0) (𝓝 (-(Real.pi : ℂ) * c₂ / (c₁ - c₂) ^ 2)) := by
  set δ : ℝ := ‖c₁ - c₂‖ / 2
  have hδ : 0 < δ := half_pos (norm_sub_pos_iff.mpr hc)
  let g : ℝ → ℂ → ℂ := fun ε w ↦
    (Metric.ball (0 : ℂ) (δ / ε)).indicator
      (fun w ↦ (c₂ + (ε : ℂ) * w) *
        (-(starRingEnd ℂ (c₂ + (ε : ℂ) * w - c₁)) ^ 2 /
          (((Complex.normSq (c₂ + (ε : ℂ) * w - c₁) + ε ^ 2) ^ 2 : ℝ) : ℂ)) *
        ((1 / (Complex.normSq w + 1) ^ 2 : ℝ) : ℂ)) w
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ z in Metric.ball c₂ δ, crossIntegrand ε c₁ c₂ z) = ∫ w : ℂ, g ε w := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← integral_indicator measurableSet_ball]
    have hshift :
        (∫ z : ℂ, (Metric.ball c₂ δ).indicator (crossIntegrand ε c₁ c₂) z) =
          ∫ w : ℂ, (Metric.ball c₂ δ).indicator (crossIntegrand ε c₁ c₂) (c₂ + w) :=
      (integral_add_left_eq_self
        (fun z ↦ (Metric.ball c₂ δ).indicator (crossIntegrand ε c₁ c₂) z) c₂).symm
    rw [hshift, complex_integral_comp_real_mul hε]
    rw [Complex.real_smul, Complex.ofReal_pow, ← integral_const_mul]
    congr 1; ext w
    have hmem : c₂ + (ε : ℂ) * w ∈ Metric.ball c₂ δ ↔ w ∈ Metric.ball (0 : ℂ) (δ / ε) := by
      simp [Metric.mem_ball, dist_eq_norm, Complex.norm_real, abs_of_pos hε, lt_div_iff₀ hε,
        mul_comm]
    by_cases hw : w ∈ Metric.ball (0 : ℂ) (δ / ε)
    · have hw' : c₂ + (ε : ℂ) * w ∈ Metric.ball c₂ δ := hmem.mpr hw
      simp only [g, Set.indicator_of_mem hw, Set.indicator_of_mem hw', crossIntegrand,
        add_sub_cancel_left]
      have hns : Complex.normSq ((ε : ℂ) * w) = ε ^ 2 * Complex.normSq w := by
        rw [Complex.normSq_mul, Complex.normSq_ofReal]; ring
      rw [hns]
      have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      have hw1 : ((Complex.normSq w + 1 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [Complex.normSq_nonneg w]))
      have hden_ne : ((Complex.normSq (c₂ + (ε : ℂ) * w - c₁) + ε ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (regCauchyKernel_denom_pos hε.ne' _))
      simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_one]
      have hden_fac : (((ε : ℂ) ^ 2 * (Complex.normSq w : ℂ) + (ε : ℂ) ^ 2) ^ 2) =
          (ε : ℂ) ^ 4 * ((Complex.normSq w : ℂ) + 1) ^ 2 := by ring
      rw [hden_fac]
      field_simp [hεc, hw1, hden_ne]
    · have hw' : c₂ + (ε : ℂ) * w ∉ Metric.ball c₂ δ := fun h ↦ hw (hmem.mp h)
      simp [g, Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
  have hlim_val :
      (∫ w : ℂ, (-(c₂ / (c₁ - c₂) ^ 2)) * ((1 / (Complex.normSq w + 1) ^ 2 : ℝ) : ℂ)) =
        -(Real.pi : ℂ) * c₂ / (c₁ - c₂) ^ 2 := by
    rw [integral_const_mul]
    have hre : (∫ w : ℂ, ((1 / (Complex.normSq w + 1) ^ 2 : ℝ) : ℂ)) =
        ((∫ w : ℂ, 1 / (Complex.normSq w + 1) ^ 2 : ℝ) : ℂ) :=
      integral_complex_ofReal
    rw [hre]
    have hr := radial_cauchy_integral one_ne_zero
    simp only [one_pow] at hr
    rw [hr]
    ring
  rw [tendsto_congr' heq, ← hlim_val]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun w ↦ ((‖c₂‖ + δ) / δ ^ 2) * (1 / (Complex.normSq w + 1) ^ 2)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine AEStronglyMeasurable.indicator ?_ measurableSet_ball
    refine ((Continuous.mul ?_ ?_).mul ?_).aestronglyMeasurable
    · fun_prop
    · refine Continuous.div (by fun_prop) (Complex.continuous_ofReal.comp (by fun_prop)) fun w ↦ ?_
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos
        (regCauchyKernel_denom_pos hε.ne' _)))
    · refine Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun w ↦ ?_)
      exact ne_of_gt (sq_pos_of_pos (by linarith [Complex.normSq_nonneg w]))
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ae_of_all _ fun w ↦ ?_
    by_cases hw : w ∈ Metric.ball (0 : ℂ) (δ / ε)
    · simp only [g, Set.indicator_of_mem hw, norm_mul]
      have hw_lt : ε * ‖w‖ < δ := by
        have := hw
        simp only [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hε] at this
        linarith
      have h1 : ‖c₂ + (ε : ℂ) * w‖ ≤ ‖c₂‖ + δ := by
        calc ‖c₂ + (ε : ℂ) * w‖ ≤ ‖c₂‖ + ‖(ε : ℂ) * w‖ := norm_add_le _ _
          _ = ‖c₂‖ + ε * ‖w‖ := by simp [Complex.norm_real, abs_of_pos hε]
          _ ≤ ‖c₂‖ + δ := by linarith
      have hdist : δ ≤ ‖c₂ + (ε : ℂ) * w - c₁‖ := by
        have htri : ‖c₂ - c₁‖ ≤ ‖c₂ + (ε : ℂ) * w - c₁‖ + ‖(ε : ℂ) * w‖ := by
          have : c₂ - c₁ = (c₂ + (ε : ℂ) * w - c₁) - (ε : ℂ) * w := by ring
          rw [this]; exact norm_sub_le _ _
        have hc21 : ‖c₂ - c₁‖ = 2 * δ := by
          rw [norm_sub_rev]; dsimp [δ]; ring
        have hew : ‖(ε : ℂ) * w‖ = ε * ‖w‖ := by simp [Complex.norm_real, abs_of_pos hε]
        linarith
      have h2 : ‖-(starRingEnd ℂ (c₂ + (ε : ℂ) * w - c₁)) ^ 2 /
          (((Complex.normSq (c₂ + (ε : ℂ) * w - c₁) + ε ^ 2) ^ 2 : ℝ) : ℂ)‖ ≤ 1 / δ ^ 2 := by
        refine (norm_wirtinger_factor_le hε.ne' _).trans ?_
        rw [div_le_div_iff₀ (regCauchyKernel_denom_pos hε.ne' _) (sq_pos_of_pos hδ), one_mul,
          one_mul]
        have hns : δ ^ 2 ≤ Complex.normSq (c₂ + (ε : ℂ) * w - c₁) := by
          rw [Complex.normSq_eq_norm_sq]; nlinarith
        nlinarith [sq_pos_of_pos hε]
      have h3 : ‖((1 / (Complex.normSq w + 1) ^ 2 : ℝ) : ℂ)‖ = 1 / (Complex.normSq w + 1) ^ 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [h3]
      calc
        ‖c₂ + (ε : ℂ) * w‖ *
            ‖-(starRingEnd ℂ (c₂ + (ε : ℂ) * w - c₁)) ^ 2 /
              (((Complex.normSq (c₂ + (ε : ℂ) * w - c₁) + ε ^ 2) ^ 2 : ℝ) : ℂ)‖ *
            (1 / (Complex.normSq w + 1) ^ 2)
          ≤ (‖c₂‖ + δ) * (1 / δ ^ 2) * (1 / (Complex.normSq w + 1) ^ 2) := by gcongr
        _ = ((‖c₂‖ + δ) / δ ^ 2) * (1 / (Complex.normSq w + 1) ^ 2) := by ring
    · simp only [g, Set.indicator_of_notMem hw, norm_zero]
      positivity
  · simpa [one_pow] using (integrable_radial_cauchy one_ne_zero).const_mul ((‖c₂‖ + δ) / δ ^ 2)
  · refine ae_of_all _ fun w ↦ ?_
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, g ε w =
        (c₂ + (ε : ℂ) * w) *
          (-(starRingEnd ℂ (c₂ + (ε : ℂ) * w - c₁)) ^ 2 /
            (((Complex.normSq (c₂ + (ε : ℂ) * w - c₁) + ε ^ 2) ^ 2 : ℝ) : ℂ)) *
          ((1 / (Complex.normSq w + 1) ^ 2 : ℝ) : ℂ) := by
      have hnhds : Ioo (0 : ℝ) (δ / (‖w‖ + 1)) ∈ 𝓝[>] 0 :=
        Ioo_mem_nhdsGT (div_pos hδ (by positivity))
      filter_upwards [hnhds] with ε hε
      have hw : w ∈ Metric.ball (0 : ℂ) (δ / ε) := by
        simp only [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hε.1]
        have hlt : ε < δ / (‖w‖ + 1) := hε.2
        rw [lt_div_iff₀ (by positivity)] at hlt
        nlinarith [norm_nonneg w]
      simp [g, Set.indicator_of_mem hw]
    rw [tendsto_congr' hev]
    have hden0 : ((Complex.normSq (c₂ + (0 : ℂ) * w - c₁) + (0 : ℝ) ^ 2) ^ 2 : ℝ) ≠ 0 := by
      have : 0 < Complex.normSq (c₂ - c₁) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hc.symm)
      simpa using (sq_pos_of_pos this).ne'
    have ht : Tendsto (fun ε : ℝ ↦
        (c₂ + (ε : ℂ) * w) *
          (-(starRingEnd ℂ (c₂ + (ε : ℂ) * w - c₁)) ^ 2 /
            (((Complex.normSq (c₂ + (ε : ℂ) * w - c₁) + ε ^ 2) ^ 2 : ℝ) : ℂ)) *
          ((1 / (Complex.normSq w + 1) ^ 2 : ℝ) : ℂ)) (𝓝 0)
        (𝓝 ((c₂ + (0 : ℂ) * w) *
          (-(starRingEnd ℂ (c₂ + (0 : ℂ) * w - c₁)) ^ 2 /
            (((Complex.normSq (c₂ + (0 : ℂ) * w - c₁) + 0 ^ 2) ^ 2 : ℝ) : ℂ)) *
          ((1 / (Complex.normSq w + 1) ^ 2 : ℝ) : ℂ))) := by
      refine (Tendsto.mul ?_ tendsto_const_nhds)
      refine Tendsto.mul ?_ (Tendsto.div ?_ ?_ (Complex.ofReal_ne_zero.mpr hden0))
      · exact tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).mul tendsto_const_nhds)
      · refine Tendsto.neg (Tendsto.pow ?_ 2)
        exact Complex.continuous_conj.continuousAt.tendsto.comp
          ((tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).mul
            tendsto_const_nhds)).sub tendsto_const_nhds)
      · refine Complex.continuous_ofReal.continuousAt.tendsto.comp (Tendsto.pow (Tendsto.add ?_
          (tendsto_id.pow 2)) 2)
        exact Complex.continuous_normSq.continuousAt.tendsto.comp
          ((tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).mul
            tendsto_const_nhds)).sub tendsto_const_nhds)
    have hsimp :
        (c₂ + (0 : ℂ) * w) *
          (-(starRingEnd ℂ (c₂ + (0 : ℂ) * w - c₁)) ^ 2 /
            (((Complex.normSq (c₂ + (0 : ℂ) * w - c₁) + 0 ^ 2) ^ 2 : ℝ) : ℂ)) *
          ((1 / (Complex.normSq w + 1) ^ 2 : ℝ) : ℂ) =
        (-(c₂ / (c₁ - c₂) ^ 2)) * ((1 / (Complex.normSq w + 1) ^ 2 : ℝ) : ℂ) := by
      simp only [zero_mul, add_zero, sq (0 : ℝ)]
      have hns : ((Complex.normSq (c₂ - c₁) : ℝ) : ℂ) =
          starRingEnd ℂ (c₂ - c₁) * (c₂ - c₁) := by rw [mul_comm, Complex.mul_conj]
      have hc12 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
      have hc21 : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hc.symm
      have hconj : starRingEnd ℂ (c₂ - c₁) ≠ 0 := star_ne_zero.mpr hc21
      rw [Complex.ofReal_pow, hns]
      field_simp [hc12, hc21, hconj]
      ring
    rw [hsimp] at ht
    exact ht.mono_left nhdsWithin_le_nhds

private lemma tendsto_cauchyCrossIntegral_compl {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂) :
    Tendsto (fun ε : ℝ ↦ ∫ z in (Metric.ball c₂ (‖c₁ - c₂‖ / 2))ᶜ, crossIntegrand ε c₁ c₂ z)
      (𝓝[>] 0) (𝓝 0) := by
  set δ : ℝ := ‖c₁ - c₂‖ / 2
  have hδ : 0 < δ := half_pos (norm_sub_pos_iff.mpr hc)
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ z in (Metric.ball c₂ δ)ᶜ, crossIntegrand ε c₁ c₂ z) =
        ∫ z : ℂ, (Metric.ball c₂ δ)ᶜ.indicator (crossIntegrand ε c₁ c₂) z := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [← integral_indicator measurableSet_ball.compl]
  rw [tendsto_congr' heq, ← integral_zero ℂ ℂ]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ ((2 * (‖c₁‖ + 1)) * ((δ ^ 2 + 1) / δ ^ 2) ^ 2) *
      (1 / (Complex.normSq (z - c₂) + 1) ^ 2))
    ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (integrable_crossIntegrand hε.ne' c₁ c₂).aestronglyMeasurable.indicator
      measurableSet_ball.compl
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    refine ae_of_all _ fun z ↦ ?_
    by_cases hz : z ∈ (Metric.ball c₂ δ)ᶜ
    · rw [Set.indicator_of_mem hz]
      have hz_ge : δ ≤ ‖z - c₂‖ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      have ht_ge : δ ^ 2 ≤ Complex.normSq (z - c₂) := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith
      have ht_pos : 0 < Complex.normSq (z - c₂) := lt_of_lt_of_le (sq_pos_of_pos hδ) ht_ge
      have hbase := norm_crossIntegrand_le_base hε.1.ne' c₁ c₂ z
      have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε.1
      have hε2_le : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
      have hden_le : (Complex.normSq (z - c₂)) ^ 2 ≤ (Complex.normSq (z - c₂) + ε ^ 2) ^ 2 := by
        gcongr; linarith
      have hcomp :
          ((‖c₁‖ + 1) * (1 / ε ^ 2 + 1)) * (ε ^ 2 / (Complex.normSq (z - c₂) + ε ^ 2) ^ 2) ≤
            (2 * (‖c₁‖ + 1)) / (Complex.normSq (z - c₂)) ^ 2 := by
        have hfac : (1 / ε ^ 2 + 1) * ε ^ 2 ≤ 2 := by
          have h1 : (1 / ε ^ 2 + 1) * ε ^ 2 = 1 + ε ^ 2 := by
            rw [add_mul, one_mul, one_div_mul_cancel hε2_pos.ne']
          linarith
        calc
          ((‖c₁‖ + 1) * (1 / ε ^ 2 + 1)) * (ε ^ 2 / (Complex.normSq (z - c₂) + ε ^ 2) ^ 2)
            = ((‖c₁‖ + 1) * ((1 / ε ^ 2 + 1) * ε ^ 2)) /
                (Complex.normSq (z - c₂) + ε ^ 2) ^ 2 := by ring
          _ ≤ ((‖c₁‖ + 1) * 2) / (Complex.normSq (z - c₂) + ε ^ 2) ^ 2 := by
                gcongr
          _ = (2 * (‖c₁‖ + 1)) / (Complex.normSq (z - c₂) + ε ^ 2) ^ 2 := by ring
          _ ≤ (2 * (‖c₁‖ + 1)) / (Complex.normSq (z - c₂)) ^ 2 := by gcongr
      have htail :
          1 / (Complex.normSq (z - c₂)) ^ 2 ≤
            ((δ ^ 2 + 1) / δ ^ 2) ^ 2 * (1 / (Complex.normSq (z - c₂) + 1) ^ 2) := by
        have hlin : Complex.normSq (z - c₂) + 1 ≤
            ((δ ^ 2 + 1) / δ ^ 2) * Complex.normSq (z - c₂) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]
          nlinarith
        have hsq : (Complex.normSq (z - c₂) + 1) ^ 2 ≤
            ((δ ^ 2 + 1) / δ ^ 2) ^ 2 * (Complex.normSq (z - c₂)) ^ 2 := by
          calc (Complex.normSq (z - c₂) + 1) ^ 2
              ≤ (((δ ^ 2 + 1) / δ ^ 2) * Complex.normSq (z - c₂)) ^ 2 := by gcongr
            _ = ((δ ^ 2 + 1) / δ ^ 2) ^ 2 * (Complex.normSq (z - c₂)) ^ 2 := by ring
        rw [div_le_iff₀ (sq_pos_of_pos ht_pos)]
        have hden1_pos : 0 < (Complex.normSq (z - c₂) + 1) ^ 2 := sq_pos_of_pos (by linarith)
        calc
          (1 : ℝ) = (Complex.normSq (z - c₂) + 1) ^ 2 / (Complex.normSq (z - c₂) + 1) ^ 2 :=
              (div_self hden1_pos.ne').symm
          _ ≤ (((δ ^ 2 + 1) / δ ^ 2) ^ 2 * (Complex.normSq (z - c₂)) ^ 2) /
                (Complex.normSq (z - c₂) + 1) ^ 2 := by gcongr
          _ = ((δ ^ 2 + 1) / δ ^ 2) ^ 2 * (1 / (Complex.normSq (z - c₂) + 1) ^ 2) *
                (Complex.normSq (z - c₂)) ^ 2 := by ring
      calc
        ‖crossIntegrand ε c₁ c₂ z‖
          ≤ (2 * (‖c₁‖ + 1)) / (Complex.normSq (z - c₂)) ^ 2 := hbase.trans hcomp
        _ = (2 * (‖c₁‖ + 1)) * (1 / (Complex.normSq (z - c₂)) ^ 2) := by ring
        _ ≤ (2 * (‖c₁‖ + 1)) * (((δ ^ 2 + 1) / δ ^ 2) ^ 2 *
              (1 / (Complex.normSq (z - c₂) + 1) ^ 2)) := by gcongr
        _ = ((2 * (‖c₁‖ + 1)) * ((δ ^ 2 + 1) / δ ^ 2) ^ 2) *
              (1 / (Complex.normSq (z - c₂) + 1) ^ 2) := by ring
    · rw [Set.indicator_of_notMem hz, norm_zero]
      positivity
  · simpa [one_pow] using ((integrable_radial_cauchy one_ne_zero).comp_sub_right c₂).const_mul _
  · refine ae_of_all _ fun z ↦ ?_
    by_cases hz : z ∈ (Metric.ball c₂ δ)ᶜ
    · simp_rw [Set.indicator_of_mem hz]
      have hz_ge : δ ≤ ‖z - c₂‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hden0 : ((Complex.normSq (z - c₂) + 0 ^ 2) ^ 2 : ℝ) ≠ 0 := by
        have : 0 < Complex.normSq (z - c₂) := by rw [Complex.normSq_eq_norm_sq]; nlinarith
        positivity
      by_cases hzc1 : z = c₁
      · subst hzc1
        have hzero_fn : (fun ε : ℝ ↦ crossIntegrand ε z c₂ z) = fun _ ↦ 0 := by
          funext ε; simp [crossIntegrand]
        rw [hzero_fn]
        exact tendsto_const_nhds
      · have hden1 : ((Complex.normSq (z - c₁) + 0 ^ 2) ^ 2 : ℝ) ≠ 0 := by
          have : 0 < Complex.normSq (z - c₁) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hzc1)
          positivity
        have hfac1 : Tendsto (fun ε : ℝ ↦
            z * (-(starRingEnd ℂ (z - c₁)) ^ 2 /
              (((Complex.normSq (z - c₁) + ε ^ 2) ^ 2 : ℝ) : ℂ))) (𝓝 0)
            (𝓝 (z * (-(starRingEnd ℂ (z - c₁)) ^ 2 /
              (((Complex.normSq (z - c₁) + 0 ^ 2) ^ 2 : ℝ) : ℂ)))) :=
          Tendsto.mul tendsto_const_nhds
            (Tendsto.div tendsto_const_nhds
              (Complex.continuous_ofReal.continuousAt.tendsto.comp
                (Tendsto.pow (tendsto_const_nhds.add (tendsto_id.pow 2)) 2))
              (Complex.ofReal_ne_zero.mpr hden1))
        have hfac2 : Tendsto (fun ε : ℝ ↦
            ((ε ^ 2 / (Complex.normSq (z - c₂) + ε ^ 2) ^ 2 : ℝ) : ℂ)) (𝓝 0)
            (𝓝 (((0 ^ 2 / (Complex.normSq (z - c₂) + 0 ^ 2) ^ 2 : ℝ) : ℂ))) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            (Tendsto.div (tendsto_id.pow 2)
              (Tendsto.pow (tendsto_const_nhds.add (tendsto_id.pow 2)) 2) hden0)
        have ht : Tendsto (fun ε : ℝ ↦ crossIntegrand ε c₁ c₂ z) (𝓝 0)
            (𝓝 (crossIntegrand 0 c₁ c₂ z)) := hfac1.mul hfac2
        have h0 : crossIntegrand 0 c₁ c₂ z = 0 := by simp [crossIntegrand]
        rw [h0] at ht
        exact ht.mono_left nhdsWithin_le_nhds
    · simp [Set.indicator_of_notMem hz]

/-- Singular limit $\varepsilon \to 0^+$ of the regularised Cauchy–Pompeiu cross-pairing
(\eqref{CS part of action}–\eqref{4d CS term}, Section 2.6): for $c_1 \neq c_2$,
$$\lim_{\varepsilon \to 0^+} \int_{\mathbb{C}}
  z\,\partial_z K_\varepsilon(z, c_1)\,\partial_{\bar{z}} K_\varepsilon(z, c_2)\,dz
  = -\frac{\pi\,c_2}{(c_1 - c_2)^2}.$$ -/
theorem tendsto_cauchyCrossIntegral {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂) :
    Tendsto (fun ε : ℝ ↦ cauchyCrossIntegral ε c₁ c₂) (𝓝[>] 0)
      (𝓝 (-(Real.pi : ℂ) * c₂ / (c₁ - c₂) ^ 2)) := by
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      cauchyCrossIntegral ε c₁ c₂ =
        (∫ z in Metric.ball c₂ (‖c₁ - c₂‖ / 2), crossIntegrand ε c₁ c₂ z) +
          (∫ z in (Metric.ball c₂ (‖c₁ - c₂‖ / 2))ᶜ, crossIntegrand ε c₁ c₂ z) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [cauchyCrossIntegral_eq_integral_crossIntegrand hε.ne',
      ← integral_add_compl measurableSet_ball (integrable_crossIntegrand hε.ne' c₁ c₂)]
  rw [tendsto_congr' heq, ← add_zero (-(Real.pi : ℂ) * c₂ / (c₁ - c₂) ^ 2)]
  exact (tendsto_cauchyCrossIntegral_ball hc).add (tendsto_cauchyCrossIntegral_compl hc)

/-- Reduced 4d Chern–Simons action (`\eqref{4d CS term}`, Section 2.6) evaluated on the
meromorphic Lax connection $\mathcal{L}$:
$$S_{4d,\mathrm{red}}(a, b, U, V)
  = -\sum_{m=1}^{N_1} \sum_{n=1}^{N_2} \int_\Sigma \frac{\mathrm{Tr}(U_m V_n)}{a_m - b_n}
    \,d\eta \wedge d\xi.$$ -/
def s4dReducedLax {N N₁ N₂ : ℕ} (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  -∑ m : Fin N₁, ∑ n : Fin N₂,
    ∫ s : Worldsheet, (1 / (a_pts m - b_pts n)) * Matrix.trace (U m s * V n s)

/-- Definitional unfolding of `s4dReducedLax`. -/
theorem s4dReducedLax_def {N N₁ N₂ : ℕ} (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ) :
    s4dReducedLax a_pts b_pts U V =
      -∑ m : Fin N₁, ∑ n : Fin N₂,
        ∫ s : Worldsheet, (1 / (a_pts m - b_pts n)) * Matrix.trace (U m s * V n s) :=
  rfl

/-- Equivalence between `s4dReducedLax` and the $\varepsilon \to 0^+$ spectral-plane limit of
the regularised 4d Chern–Simons action (`\eqref{CS part of action}`–`\eqref{4d CS term}`,
Section 2.6), together with integrability of the summed worldsheet density. -/
theorem s4dReducedLax_eq_cauchyLimit {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hab : ∀ m n, a_pts m ≠ b_pts n)
    (hint_uv : ∀ m n, Integrable (fun s : Worldsheet ↦ Matrix.trace (U m s * V n s))) :
    Integrable (fun s : Worldsheet ↦ ∑ m : Fin N₁, ∑ n : Fin N₂,
      (1 / (a_pts m - b_pts n)) * Matrix.trace (U m s * V n s)) ∧
    Tendsto (fun ε : ℝ ↦
        (1 / (Real.pi : ℂ)) * ∑ m : Fin N₁, ∑ n : Fin N₂,
          (cauchyCrossIntegral ε (b_pts n) (a_pts m) -
            cauchyCrossIntegral ε (a_pts m) (b_pts n)) *
          ∫ s : Worldsheet, Matrix.trace (U m s * V n s))
      (𝓝[>] 0) (𝓝 (s4dReducedLax a_pts b_pts U V)) := by
  refine ⟨integrable_finsetSum Finset.univ fun m _ ↦
    integrable_finsetSum Finset.univ fun n _ ↦ (hint_uv m n).const_mul _, ?_⟩
  have hterm (m : Fin N₁) (n : Fin N₂) :
      Tendsto (fun ε : ℝ ↦
          (cauchyCrossIntegral ε (b_pts n) (a_pts m) -
            cauchyCrossIntegral ε (a_pts m) (b_pts n)) *
          ∫ s : Worldsheet, Matrix.trace (U m s * V n s))
        (𝓝[>] 0)
        (𝓝 ((-(Real.pi : ℂ) / (a_pts m - b_pts n)) *
          ∫ s : Worldsheet, Matrix.trace (U m s * V n s))) := by
    have hdiff := (tendsto_cauchyCrossIntegral (hab m n).symm).sub
      (tendsto_cauchyCrossIntegral (hab m n))
    have hlim_eq :
        (-(Real.pi : ℂ) * a_pts m / (b_pts n - a_pts m) ^ 2 -
          -(Real.pi : ℂ) * b_pts n / (a_pts m - b_pts n) ^ 2) =
        -(Real.pi : ℂ) / (a_pts m - b_pts n) := by
      have hne : a_pts m - b_pts n ≠ 0 := sub_ne_zero.mpr (hab m n)
      have hne' : b_pts n - a_pts m ≠ 0 := sub_ne_zero.mpr (hab m n).symm
      field_simp [hne, hne']
      ring
    rw [hlim_eq] at hdiff
    exact hdiff.mul_const _
  have hsum := tendsto_finsetSum Finset.univ fun m _ ↦
    tendsto_finsetSum Finset.univ fun n _ ↦ hterm m n
  have hmul := tendsto_const_nhds (x := (1 / (Real.pi : ℂ))).mul hsum
  have hlim :
      (1 / (Real.pi : ℂ)) * ∑ m : Fin N₁, ∑ n : Fin N₂,
        (-(Real.pi : ℂ) / (a_pts m - b_pts n)) *
          ∫ s : Worldsheet, Matrix.trace (U m s * V n s) =
        s4dReducedLax a_pts b_pts U V := by
    simp only [s4dReducedLax, Finset.mul_sum, ← integral_const_mul]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [← integral_neg]
    congr 1; ext s
    field_simp [hpi]
  rwa [hlim] at hmul

end ZakharovMikhailovReduction

end Papers.arxiv_2012_04431

end
