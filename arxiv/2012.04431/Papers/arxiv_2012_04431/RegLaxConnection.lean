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

public import Papers.arxiv_2012_04431.RegCauchyReduction
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Regularised Lax Connection and 4d Chern–Simons Spectral-Plane Convergence

This module constructs the $\varepsilon$-regularised Lax connection $\mathcal{L}^{(\varepsilon)}$
built from the regularised Cauchy–Pompeiu kernel $K_\varepsilon(z, c) = \overline{z-c}/(|z-c|^2 +
\varepsilon^2)$ (defined in `Papers.«arxiv-2012.04431».RegCauchyReduction`), proves the exact
spacetime factorization of `regChernSimonsAction (laxConnReg ε a_pts b_pts U V)` over $\Sigma
\times \mathbb{C}$, and establishes its $\varepsilon \to 0^+$ limit `s4dReducedLax` (Section 2.6 of
Caudrelier, Stoppato, and Vicedo) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2012.04431».laxEtaReg`: $\varepsilon$-regularised $d\eta$-component
  $\mathcal{L}^{(\varepsilon)}_\eta$.
- `Papers.«arxiv-2012.04431».laxXiReg`: $\varepsilon$-regularised $d\xi$-component
  $\mathcal{L}^{(\varepsilon)}_\xi$.
- `Papers.«arxiv-2012.04431».laxConnReg`: $\varepsilon$-regularised Lax connection 1-form
  $\mathcal{L}^{(\varepsilon)} = \mathcal{L}^{(\varepsilon)}_\eta\,d\eta +
  \mathcal{L}^{(\varepsilon)}_\xi\,d\xi$.
- `Papers.«arxiv-2012.04431».regChernSimonsAction_laxConnReg_eq`: exact 4d action factorization over
  $\Sigma \times \mathbb{C}$ for $\varepsilon \neq 0$.
- `Papers.«arxiv-2012.04431».tendsto_regChernSimonsAction_laxConnReg`: $\varepsilon \to 0^+$
  convergence of `regChernSimonsAction (laxConnReg ...)` to `s4dReducedLax`.

## Source correspondence

- Section 2.6 (`\label{CS part of action}`–`\label{4d CS term}`): regularised 4d Chern–Simons
  action evaluated on the regularised Lax connection and its $\varepsilon \to 0^+$ limit.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2012_04431

section RegLaxConnection

/-- $\varepsilon$-regularised $d\eta$-component of the Lax connection:
$$\mathcal{L}^{(\varepsilon)}_\eta(p) = -\sum_{n=1}^{N_2} K_\varepsilon(z(p), b_n)\,V_n(\eta(p),
\xi(p)).$$ -/
def laxEtaReg {N N₂ : ℕ} (ε : ℝ) (b_pts : Fin N₂ → ℂ)
    (V : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Matrix (Fin N) (Fin N) ℂ :=
  -∑ n : Fin N₂, regCauchyKernel ε (zOf p) (b_pts n) • V n ![p ηIdx, p ξIdx]

/-- Definitional unfolding of `laxEtaReg`. -/
theorem laxEtaReg_def {N N₂ : ℕ} (ε : ℝ) (b_pts : Fin N₂ → ℂ)
    (V : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    laxEtaReg ε b_pts V p =
      -∑ n : Fin N₂, regCauchyKernel ε (zOf p) (b_pts n) • V n ![p ηIdx, p ξIdx] :=
  rfl

/-- $\varepsilon$-regularised $d\xi$-component of the Lax connection:
$$\mathcal{L}^{(\varepsilon)}_\xi(p) = -\sum_{m=1}^{N_1} K_\varepsilon(z(p), a_m)\,U_m(\eta(p),
\xi(p)).$$ -/
def laxXiReg {N N₁ : ℕ} (ε : ℝ) (a_pts : Fin N₁ → ℂ)
    (U : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Matrix (Fin N) (Fin N) ℂ :=
  -∑ m : Fin N₁, regCauchyKernel ε (zOf p) (a_pts m) • U m ![p ηIdx, p ξIdx]

/-- Definitional unfolding of `laxXiReg`. -/
theorem laxXiReg_def {N N₁ : ℕ} (ε : ℝ) (a_pts : Fin N₁ → ℂ)
    (U : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    laxXiReg ε a_pts U p =
      -∑ m : Fin N₁, regCauchyKernel ε (zOf p) (a_pts m) • U m ![p ηIdx, p ξIdx] :=
  rfl

/-- $\varepsilon$-regularised Lax connection 1-form $\mathcal{L}^{(\varepsilon)} =
\mathcal{L}^{(\varepsilon)}_\eta\,d\eta + \mathcal{L}^{(\varepsilon)}_\xi\,d\xi$ on `Spacetime`
with $A_{\bar{z}} = 0$. -/
def laxConnReg {N N₁ N₂ : ℕ} (ε : ℝ) (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  connOfComponents (laxEtaReg ε b_pts V) (laxXiReg ε a_pts U) 0 p

/-- Definitional unfolding of `laxConnReg`. -/
theorem laxConnReg_def {N N₁ N₂ : ℕ} (ε : ℝ) (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    laxConnReg ε a_pts b_pts U V p =
      connOfComponents (laxEtaReg ε b_pts V) (laxXiReg ε a_pts U) 0 p :=
  rfl

private def wsProjCLM : Spacetime →L[ℝ] Worldsheet :=
  ContinuousLinearMap.pi fun i : Fin 2 ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (Fin.castAdd 2 i)

private lemma wsProjCLM_apply (p : Spacetime) : wsProjCLM p = ![p ηIdx, p ξIdx] := by
  ext i
  fin_cases i <;> simp [wsProjCLM, ηIdx_def, ξIdx_def]

private lemma wsProjCLM_single_x : wsProjCLM (Pi.single xIdx 1) = 0 := by
  ext i
  fin_cases i <;> simp [wsProjCLM, xIdx_def]

private lemma wsProjCLM_single_y : wsProjCLM (Pi.single yIdx 1) = 0 := by
  ext i
  fin_cases i <;> simp [wsProjCLM, yIdx_def]

private lemma zOfCLM_single_x : zOfCLM (Pi.single xIdx 1) = 1 := by
  apply Complex.ext <;> simp [zOfCLM_apply, zOf_def, xIdx_def, yIdx_def]

private lemma zOfCLM_single_y : zOfCLM (Pi.single yIdx 1) = Complex.I := by
  apply Complex.ext <;> simp [zOfCLM_apply, zOf_def, xIdx_def, yIdx_def]

private lemma contDiff_zOf : ContDiff ℝ 1 zOf := by
  have heq : zOf = (zOfCLM : Spacetime → ℂ) := funext fun q ↦ (zOfCLM_apply q).symm
  rw [heq]
  exact zOfCLM.contDiff

private lemma contDiff_regCauchyKernel {ε : ℝ} (hε : ε ≠ 0) (c : ℂ) :
    ContDiff ℝ 1 (fun w : ℂ ↦ regCauchyKernel ε w c) := by
  have heq : (fun w : ℂ ↦ regCauchyKernel ε w c) =
      fun w ↦ ((w.re - c.re) ^ 2 + (w.im - c.im) ^ 2 + ε ^ 2)⁻¹ •
        starRingEnd ℂ (w - c) := by
    ext w
    simp [regCauchyKernel_def, Complex.normSq_apply, sq, Complex.real_smul, div_eq_inv_mul]
  rw [heq]
  have hnum : ContDiff ℝ 1 (fun w : ℂ ↦ starRingEnd ℂ (w - c)) :=
    Complex.conjCLE.contDiff.comp (contDiff_id.sub contDiff_const)
  have hdenR : ContDiff ℝ 1 (fun w : ℂ ↦ (w.re - c.re) ^ 2 + (w.im - c.im) ^ 2 + ε ^ 2) :=
    (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)).add contDiff_const
  have hinv : ContDiff ℝ 1
      (fun w : ℂ ↦ ((w.re - c.re) ^ 2 + (w.im - c.im) ^ 2 + ε ^ 2)⁻¹) :=
    hdenR.inv fun w ↦ by
      have hpos : 0 < (w.re - c.re) ^ 2 + (w.im - c.im) ^ 2 + ε ^ 2 := by
        have := regCauchyKernel_denom_pos hε (w - c)
        simpa [Complex.normSq_apply, sq] using this
      exact hpos.ne'
  exact hinv.smul hnum

private lemma contDiff_worldsheetLift {N : ℕ}
    {W : Worldsheet → Matrix (Fin N) (Fin N) ℂ} (hW : ContDiff ℝ 1 W) :
    ContDiff ℝ 1 (fun p : Spacetime ↦ W ![p ηIdx, p ξIdx]) := by
  have heq : (fun p : Spacetime ↦ W ![p ηIdx, p ξIdx]) = W ∘ wsProjCLM :=
    funext fun p ↦ congrArg W (wsProjCLM_apply p).symm
  rw [heq]
  exact hW.comp wsProjCLM.contDiff

private lemma contDiff_regCauchy_smul_worldsheet {N : ℕ} {ε : ℝ} (hε : ε ≠ 0) (c : ℂ)
    {W : Worldsheet → Matrix (Fin N) (Fin N) ℂ} (hW : ContDiff ℝ 1 W) :
    ContDiff ℝ 1 (fun p : Spacetime ↦ regCauchyKernel ε (zOf p) c • W ![p ηIdx, p ξIdx]) :=
  ((contDiff_regCauchyKernel hε c).comp contDiff_zOf).smul (contDiff_worldsheetLift hW)

private lemma contDiff_laxEtaReg {N N₂ : ℕ} {ε : ℝ} (hε : ε ≠ 0) (b_pts : Fin N₂ → ℂ)
    {V : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ} (hV : ∀ n, ContDiff ℝ 1 (V n)) :
    ContDiff ℝ 1 (laxEtaReg ε b_pts V) := by
  have heq : laxEtaReg ε b_pts V =
      fun p ↦ -∑ n : Fin N₂, regCauchyKernel ε (zOf p) (b_pts n) • V n ![p ηIdx, p ξIdx] := rfl
  rw [heq]
  exact (ContDiff.sum fun n _ ↦ contDiff_regCauchy_smul_worldsheet hε (b_pts n) (hV n)).neg

private lemma contDiff_laxXiReg {N N₁ : ℕ} {ε : ℝ} (hε : ε ≠ 0) (a_pts : Fin N₁ → ℂ)
    {U : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ} (hU : ∀ m, ContDiff ℝ 1 (U m)) :
    ContDiff ℝ 1 (laxXiReg ε a_pts U) := by
  have heq : laxXiReg ε a_pts U =
      fun p ↦ -∑ m : Fin N₁, regCauchyKernel ε (zOf p) (a_pts m) • U m ![p ηIdx, p ξIdx] := rfl
  rw [heq]
  exact (ContDiff.sum fun m _ ↦ contDiff_regCauchy_smul_worldsheet hε (a_pts m) (hU m)).neg

private lemma partialZ_worldsheetLift {N : ℕ}
    {W : Worldsheet → Matrix (Fin N) (Fin N) ℂ} (hW : ContDiff ℝ 1 W) (p : Spacetime) :
    partialZ (fun q : Spacetime ↦ W ![q ηIdx, q ξIdx]) p = 0 := by
  have heq : (fun q : Spacetime ↦ W ![q ηIdx, q ξIdx]) = fun q ↦ W (wsProjCLM q) :=
    funext fun q ↦ congrArg W (wsProjCLM_apply q).symm
  have hfd := ((hW.differentiable one_ne_zero (wsProjCLM p)).hasFDerivAt.comp p
    wsProjCLM.hasFDerivAt).fderiv
  have h0 (v : Spacetime) (hv : wsProjCLM v = 0) :
      fderiv ℝ (fun q ↦ W (wsProjCLM q)) p v = 0 := by
    erw [DFunLike.congr_fun hfd v]
    simp [hv]
  rw [partialZ_def, heq]
  erw [h0 _ wsProjCLM_single_x, h0 _ wsProjCLM_single_y]
  simp

private lemma partialZBar_worldsheetLift {N : ℕ}
    {W : Worldsheet → Matrix (Fin N) (Fin N) ℂ} (hW : ContDiff ℝ 1 W) (p : Spacetime) :
    partialZBar (fun q : Spacetime ↦ W ![q ηIdx, q ξIdx]) p = 0 := by
  have heq : (fun q : Spacetime ↦ W ![q ηIdx, q ξIdx]) = fun q ↦ W (wsProjCLM q) :=
    funext fun q ↦ congrArg W (wsProjCLM_apply q).symm
  have hfd := ((hW.differentiable one_ne_zero (wsProjCLM p)).hasFDerivAt.comp p
    wsProjCLM.hasFDerivAt).fderiv
  have h0 (v : Spacetime) (hv : wsProjCLM v = 0) :
      fderiv ℝ (fun q ↦ W (wsProjCLM q)) p v = 0 := by
    erw [DFunLike.congr_fun hfd v]
    simp [hv]
  rw [partialZBar_def, heq]
  erw [h0 _ wsProjCLM_single_x, h0 _ wsProjCLM_single_y]
  simp

private lemma partialZ_regCauchyKernel_zOf {ε : ℝ} (hε : ε ≠ 0) (c : ℂ) (p : Spacetime) :
    partialZ (fun q : Spacetime ↦ regCauchyKernel ε (zOf q) c) p =
      TauCeti.wirtingerDeriv (fun w ↦ regCauchyKernel ε w c) (zOf p) 1 := by
  have heq : (fun q : Spacetime ↦ regCauchyKernel ε (zOf q) c) =
      fun q ↦ regCauchyKernel ε (zOfCLM q) c :=
    funext fun q ↦ by simp
  have hfd : fderiv ℝ (fun q : Spacetime ↦ regCauchyKernel ε (zOfCLM q) c) p =
      (fderiv ℝ (fun w ↦ regCauchyKernel ε w c) (zOf p)).comp zOfCLM := by
    rw [fderiv_fun_comp p (((contDiff_regCauchyKernel hε c).differentiable one_ne_zero)
        (zOfCLM p)) zOfCLM.differentiableAt, zOfCLM.fderiv, zOfCLM_apply]
  have hx : zOf (Pi.single xIdx 1) = 1 := by simpa [zOfCLM_apply] using zOfCLM_single_x
  have hy : zOf (Pi.single yIdx 1) = Complex.I := by simpa [zOfCLM_apply] using zOfCLM_single_y
  rw [partialZ_def, heq, hfd, TauCeti.wirtingerDeriv_apply]
  simp [hx, hy]

private lemma partialZBar_regCauchyKernel_zOf {ε : ℝ} (hε : ε ≠ 0) (c : ℂ) (p : Spacetime) :
    partialZBar (fun q : Spacetime ↦ regCauchyKernel ε (zOf q) c) p =
      TauCeti.conjWirtingerDeriv (fun w ↦ regCauchyKernel ε w c) (zOf p) 1 := by
  have heq : (fun q : Spacetime ↦ regCauchyKernel ε (zOf q) c) =
      fun q ↦ regCauchyKernel ε (zOfCLM q) c :=
    funext fun q ↦ by simp
  have hfd : fderiv ℝ (fun q : Spacetime ↦ regCauchyKernel ε (zOfCLM q) c) p =
      (fderiv ℝ (fun w ↦ regCauchyKernel ε w c) (zOf p)).comp zOfCLM := by
    rw [fderiv_fun_comp p (((contDiff_regCauchyKernel hε c).differentiable one_ne_zero)
        (zOfCLM p)) zOfCLM.differentiableAt, zOfCLM.fderiv, zOfCLM_apply]
  have hx : zOf (Pi.single xIdx 1) = 1 := by simpa [zOfCLM_apply] using zOfCLM_single_x
  have hy : zOf (Pi.single yIdx 1) = Complex.I := by simpa [zOfCLM_apply] using zOfCLM_single_y
  rw [partialZBar_def, heq, hfd, TauCeti.conjWirtingerDeriv_apply]
  simp [hx, hy]

private lemma partialZ_smul_mat {N : ℕ} {c : Spacetime → ℂ}
    {M : Spacetime → Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hc : DifferentiableAt ℝ c p) (hM : DifferentiableAt ℝ M p) :
    partialZ (fun q ↦ c q • M q) p = partialZ c p • M p + c p • partialZ M p := by
  have hv (v : Spacetime) :
      fderiv ℝ (fun q ↦ c q • M q) p v = fderiv ℝ c p v • M p + c p • fderiv ℝ M p v := by
    have hfd := (hc.hasFDerivAt.smul hM.hasFDerivAt).fderiv
    erw [DFunLike.congr_fun hfd v]
    simp [add_comm]
    rfl
  rw [partialZ_def, partialZ_def, partialZ_def]
  erw [hv (Pi.single xIdx 1), hv (Pi.single yIdx 1)]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    mul_sub, mul_comm, mul_left_comm]
  exact (sub_add_sub_comm (α := ℂ) _ _ _ _).symm

private lemma partialZBar_smul_mat {N : ℕ} {c : Spacetime → ℂ}
    {M : Spacetime → Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hc : DifferentiableAt ℝ c p) (hM : DifferentiableAt ℝ M p) :
    partialZBar (fun q ↦ c q • M q) p = partialZBar c p • M p + c p • partialZBar M p := by
  have hv (v : Spacetime) :
      fderiv ℝ (fun q ↦ c q • M q) p v = fderiv ℝ c p v • M p + c p • fderiv ℝ M p v := by
    have hfd := (hc.hasFDerivAt.smul hM.hasFDerivAt).fderiv
    erw [DFunLike.congr_fun hfd v]
    simp [add_comm]
    rfl
  rw [partialZBar_def, partialZBar_def, partialZBar_def]
  erw [hv (Pi.single xIdx 1), hv (Pi.single yIdx 1)]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, mul_comm,
    mul_left_comm]
  exact add_add_add_comm _ _ _ _

private lemma partialZ_neg_mat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℂ F]
    {f : Spacetime → F} {p : Spacetime} :
    partialZ (fun q ↦ -f q) p = -partialZ f p := by
  rw [partialZ_def, partialZ_def, fderiv_fun_neg, neg_apply, neg_apply]
  simp only [smul_neg, sub_eq_add_neg, smul_add, neg_add]

private lemma partialZBar_neg_mat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Module ℂ F] {f : Spacetime → F} {p : Spacetime} :
    partialZBar (fun q ↦ -f q) p = -partialZBar f p := by
  rw [partialZBar_def, partialZBar_def, fderiv_fun_neg, neg_apply, neg_apply]
  simp only [smul_neg, ← neg_add]

private lemma partialZ_finset_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Module ℂ F] (s : Finset ι) {f : ι → Spacetime → F} {p : Spacetime}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    partialZ (fun q ↦ ∑ i ∈ s, f i q) p = ∑ i ∈ s, partialZ (f i) p := by
  have hfd : fderiv ℝ (fun q ↦ ∑ i ∈ s, f i q) p = ∑ i ∈ s, fderiv ℝ (f i) p := by
    simpa using fderiv_fun_sum hf
  rw [partialZ_def, hfd]
  simp only [FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum, partialZ_def,
    ← Finset.sum_sub_distrib, smul_sub]

private lemma partialZBar_finset_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Module ℂ F] (s : Finset ι) {f : ι → Spacetime → F} {p : Spacetime}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    partialZBar (fun q ↦ ∑ i ∈ s, f i q) p = ∑ i ∈ s, partialZBar (f i) p := by
  have hfd : fderiv ℝ (fun q ↦ ∑ i ∈ s, f i q) p = ∑ i ∈ s, fderiv ℝ (f i) p := by
    simpa using fderiv_fun_sum hf
  rw [partialZBar_def, hfd]
  simp only [FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum, partialZBar_def,
    ← Finset.sum_add_distrib, smul_add]

private lemma partialZ_laxSum {K N : ℕ} {ε : ℝ} (hε : ε ≠ 0) (pts : Fin K → ℂ)
    {W : Fin K → Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ k, ContDiff ℝ 1 (W k)) (p : Spacetime) :
    partialZ (fun q ↦ -∑ k : Fin K, regCauchyKernel ε (zOf q) (pts k) • W k ![q ηIdx, q ξIdx])
        p =
      -∑ k : Fin K,
        TauCeti.wirtingerDeriv (fun w ↦ regCauchyKernel ε w (pts k)) (zOf p) 1 •
          W k ![p ηIdx, p ξIdx] := by
  rw [partialZ_neg_mat]
  congr 1
  rw [partialZ_finset_sum Finset.univ fun k _ ↦
    ((contDiff_regCauchy_smul_worldsheet hε (pts k) (hW k)).differentiable one_ne_zero) p]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : DifferentiableAt ℝ (fun q ↦ regCauchyKernel ε (zOf q) (pts k)) p :=
    (((contDiff_regCauchyKernel hε (pts k)).comp contDiff_zOf).differentiable one_ne_zero) p
  have hM : DifferentiableAt ℝ (fun q ↦ W k ![q ηIdx, q ξIdx]) p :=
    ((contDiff_worldsheetLift (hW k)).differentiable one_ne_zero) p
  rw [partialZ_smul_mat hc hM, partialZ_regCauchyKernel_zOf hε (pts k) p,
    partialZ_worldsheetLift (hW k) p, smul_zero, add_zero]

private lemma partialZBar_laxSum {K N : ℕ} {ε : ℝ} (hε : ε ≠ 0) (pts : Fin K → ℂ)
    {W : Fin K → Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ k, ContDiff ℝ 1 (W k)) (p : Spacetime) :
    partialZBar (fun q ↦ -∑ k : Fin K, regCauchyKernel ε (zOf q) (pts k) • W k ![q ηIdx, q ξIdx])
        p =
      -∑ k : Fin K,
        TauCeti.conjWirtingerDeriv (fun w ↦ regCauchyKernel ε w (pts k)) (zOf p) 1 •
          W k ![p ηIdx, p ξIdx] := by
  rw [partialZBar_neg_mat]
  congr 1
  rw [partialZBar_finset_sum Finset.univ fun k _ ↦
    ((contDiff_regCauchy_smul_worldsheet hε (pts k) (hW k)).differentiable one_ne_zero) p]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : DifferentiableAt ℝ (fun q ↦ regCauchyKernel ε (zOf q) (pts k)) p :=
    (((contDiff_regCauchyKernel hε (pts k)).comp contDiff_zOf).differentiable one_ne_zero) p
  have hM : DifferentiableAt ℝ (fun q ↦ W k ![q ηIdx, q ξIdx]) p :=
    ((contDiff_worldsheetLift (hW k)).differentiable one_ne_zero) p
  rw [partialZBar_smul_mat hc hM, partialZBar_regCauchyKernel_zOf hε (pts k) p,
    partialZBar_worldsheetLift (hW k) p, smul_zero, add_zero]

private def spacetimeEquivWorldsheetProdComplex : Spacetime ≃ᵐ Worldsheet × ℂ :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ)
      (finSumFinEquiv (m := 2) (n := 2))).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ))).trans
    ((MeasurableEquiv.refl Worldsheet).prodCongr Complex.measurableEquivPi.symm)

private lemma spacetimeEquivWorldsheetProdComplex_apply (p : Spacetime) :
    spacetimeEquivWorldsheetProdComplex p = (![p ηIdx, p ξIdx], zOf p) := by
  ext1
  · ext i
    fin_cases i <;> rfl
  · apply Complex.ext
    · simp [spacetimeEquivWorldsheetProdComplex, xIdx_def, MeasurableEquiv.prodCongr,
        MeasurableEquiv.trans_apply, Complex.measurableEquivPi_symm_apply,
        MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft]
      rfl
    · simp [spacetimeEquivWorldsheetProdComplex, yIdx_def, MeasurableEquiv.prodCongr,
        MeasurableEquiv.trans_apply, Complex.measurableEquivPi_symm_apply,
        MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft]
      rfl

private lemma volume_preserving_spacetimeEquivWorldsheetProdComplex :
    MeasurePreserving spacetimeEquivWorldsheetProdComplex volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ)
        (finSumFinEquiv (m := 2) (n := 2))).symm volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ ℝ)
      (finSumFinEquiv (m := 2) (n := 2))).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)) volume volume :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl Worldsheet).prodCongr Complex.measurableEquivPi.symm)
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod Complex.volume_preserving_equiv_pi.symm
  exact (h3.comp h2).comp h1

/-- Exact factorization of the regularised 4d Chern–Simons action on the $\varepsilon$-regularised
Lax connection (`\eqref{CS part of action}`–`\eqref{4d CS term}`, Section 2.6):
$$S_{4d}(\mathcal{L}^{(\varepsilon)}) = \frac{1}{\pi} \sum_{m=1}^{N_1} \sum_{n=1}^{N_2}
  \Big( \int_{\mathbb{C}} z\,\partial_z K_\varepsilon(z, b_n)\,\partial_{\bar{z}}
    K_\varepsilon(z, a_m)\,dz
    - \int_{\mathbb{C}} z\,\partial_z K_\varepsilon(z, a_m)\,\partial_{\bar{z}}
    K_\varepsilon(z, b_n)\,dz \Big) \int_\Sigma \mathrm{Tr}(U_m V_n)\,d\eta\wedge d\xi.$$ -/
theorem regChernSimonsAction_laxConnReg_eq {N N₁ N₂ : ℕ} {ε : ℝ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hε : ε ≠ 0) (hU : ∀ m, ContDiff ℝ 1 (U m)) (hV : ∀ n, ContDiff ℝ 1 (V n))
    (hint_uv : ∀ m n, Integrable (fun s : Worldsheet ↦ Matrix.trace (U m s * V n s))) :
    regChernSimonsAction (laxConnReg ε a_pts b_pts U V) =
      (1 / (Real.pi : ℂ)) * ∑ m : Fin N₁, ∑ n : Fin N₂,
        (cauchyCrossIntegral ε (b_pts n) (a_pts m) -
          cauchyCrossIntegral ε (a_pts m) (b_pts n)) *
        ∫ s : Worldsheet, Matrix.trace (U m s * V n s) := by
  have hconn : laxConnReg ε a_pts b_pts U V =
      connOfComponents (laxEtaReg ε b_pts V) (laxXiReg ε a_pts U) 0 := rfl
  have hη : ContDiff ℝ 1 (laxEtaReg ε b_pts V) := contDiff_laxEtaReg hε b_pts hV
  have hξ : ContDiff ℝ 1 (laxXiReg ε a_pts U) := contDiff_laxXiReg hε a_pts hU
  have hpt (p : Spacetime) :
      regChernSimons4Form (laxConnReg ε a_pts b_pts U V) p spacetimeBasis =
        (1 / (Real.pi : ℂ)) * ∑ m : Fin N₁, ∑ n : Fin N₂,
          (crossIntegrand ε (b_pts n) (a_pts m) (zOf p) -
            crossIntegrand ε (a_pts m) (b_pts n) (zOf p)) *
          Matrix.trace (U m ![p ηIdx, p ξIdx] * V n ![p ηIdx, p ξIdx]) := by
    rw [hconn, regChernSimons4Form_of_no_dz_dzBar hη hξ p]
    have hpZ_eta := partialZ_laxSum hε b_pts hV p
    have hpZB_eta := partialZBar_laxSum hε b_pts hV p
    have hpZ_xi := partialZ_laxSum hε a_pts hU p
    have hpZB_xi := partialZBar_laxSum hε a_pts hU p
    change (1 / (Real.pi : ℂ)) * zOf p *
      Matrix.trace (partialZ (fun q ↦ -∑ n : Fin N₂,
          regCauchyKernel ε (zOf q) (b_pts n) • V n ![q ηIdx, q ξIdx]) p *
        partialZBar (fun q ↦ -∑ m : Fin N₁,
          regCauchyKernel ε (zOf q) (a_pts m) • U m ![q ηIdx, q ξIdx]) p -
        partialZ (fun q ↦ -∑ m : Fin N₁,
          regCauchyKernel ε (zOf q) (a_pts m) • U m ![q ηIdx, q ξIdx]) p *
        partialZBar (fun q ↦ -∑ n : Fin N₂,
          regCauchyKernel ε (zOf q) (b_pts n) • V n ![q ηIdx, q ξIdx]) p) = _
    rw [hpZ_eta, hpZB_xi, hpZ_xi, hpZB_eta]
    simp only [neg_mul_neg, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    conv_lhs => simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x x_1 ↦
        TauCeti.conjWirtingerDeriv (fun w ↦ regCauchyKernel ε w (b_pts x)) (zOf p) 1 *
          (TauCeti.wirtingerDeriv (fun w ↦ regCauchyKernel ε w (a_pts x_1)) (zOf p) 1 *
            Matrix.trace (U x_1 ![p ηIdx, p ξIdx] * V x ![p ηIdx, p ξIdx])))]
    rw [mul_assoc, ← Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Matrix.trace_mul_comm (V n ![p ηIdx, p ξIdx]) (U m ![p ηIdx, p ξIdx])]
    simp only [crossIntegrand_def, partialZ_regCauchyKernel hε, partialZBar_regCauchyKernel hε]
    ring
  let termFn : Fin N₁ → Fin N₂ → Spacetime → ℂ := fun m n p ↦
    (crossIntegrand ε (b_pts n) (a_pts m) (zOf p) -
      crossIntegrand ε (a_pts m) (b_pts n) (zOf p)) *
    Matrix.trace (U m ![p ηIdx, p ξIdx] * V n ![p ηIdx, p ξIdx])
  have hint_term (m : Fin N₁) (n : Fin N₂) : Integrable (termFn m n) := by
    let g : Worldsheet × ℂ → ℂ := fun q ↦
      Matrix.trace (U m q.1 * V n q.1) *
        (crossIntegrand ε (b_pts n) (a_pts m) q.2 -
          crossIntegrand ε (a_pts m) (b_pts n) q.2)
    have hg_int : Integrable g := by
      have hz_int : Integrable (fun z : ℂ ↦
          crossIntegrand ε (b_pts n) (a_pts m) z -
            crossIntegrand ε (a_pts m) (b_pts n) z) :=
        (integrable_crossIntegrand hε (b_pts n) (a_pts m)).sub
          (integrable_crossIntegrand hε (a_pts m) (b_pts n))
      simpa [g, Measure.volume_eq_prod] using (hint_uv m n).mul_prod hz_int
    have hcomp := (volume_preserving_spacetimeEquivWorldsheetProdComplex.integrable_comp_emb
      spacetimeEquivWorldsheetProdComplex.measurableEmbedding (g := g)).mpr hg_int
    refine hcomp.congr (ae_of_all _ fun p ↦ ?_)
    simp [g, termFn, spacetimeEquivWorldsheetProdComplex_apply, mul_comm]
  have hint_inner (m : Fin N₁) : Integrable (fun p : Spacetime ↦ ∑ n : Fin N₂, termFn m n p) :=
    integrable_finsetSum Finset.univ fun n _ ↦ hint_term m n
  have hterm_int (m : Fin N₁) (n : Fin N₂) :
      (∫ p : Spacetime, termFn m n p) =
        (cauchyCrossIntegral ε (b_pts n) (a_pts m) -
          cauchyCrossIntegral ε (a_pts m) (b_pts n)) *
        ∫ s : Worldsheet, Matrix.trace (U m s * V n s) := by
    have hpt_eq : termFn m n = fun p ↦
        (fun q : Worldsheet × ℂ ↦
          Matrix.trace (U m q.1 * V n q.1) *
            (crossIntegrand ε (b_pts n) (a_pts m) q.2 -
              crossIntegrand ε (a_pts m) (b_pts n) q.2))
          (spacetimeEquivWorldsheetProdComplex p) := by
      ext p
      simp [termFn, spacetimeEquivWorldsheetProdComplex_apply, mul_comm]
    rw [hpt_eq, volume_preserving_spacetimeEquivWorldsheetProdComplex.integral_comp']
    rw [Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul
        (f := fun s : Worldsheet ↦ Matrix.trace (U m s * V n s))
        (g := fun z : ℂ ↦ crossIntegrand ε (b_pts n) (a_pts m) z -
          crossIntegrand ε (a_pts m) (b_pts n) z),
      mul_comm]
    congr 1
    rw [integral_sub (integrable_crossIntegrand hε (b_pts n) (a_pts m))
        (integrable_crossIntegrand hε (a_pts m) (b_pts n)),
      ← cauchyCrossIntegral_eq_integral_crossIntegrand hε (b_pts n) (a_pts m),
      ← cauchyCrossIntegral_eq_integral_crossIntegrand hε (a_pts m) (b_pts n)]
  rw [regChernSimonsAction_def]
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum Finset.univ fun m _ ↦ hint_inner m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun n _ ↦ hint_term m n]
  exact Finset.sum_congr rfl fun n _ ↦ hterm_int m n

/-- Singular limit $\varepsilon \to 0^+$ of the regularised 4d Chern–Simons action evaluated on
`laxConnReg` recovers the reduced 4d term `s4dReducedLax` (`\eqref{CS part of action}`–
`\eqref{4d CS term}`, Section 2.6). -/
theorem tendsto_regChernSimonsAction_laxConnReg {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hab : ∀ m n, a_pts m ≠ b_pts n)
    (hU : ∀ m, ContDiff ℝ 1 (U m)) (hV : ∀ n, ContDiff ℝ 1 (V n))
    (hint_uv : ∀ m n, Integrable (fun s : Worldsheet ↦ Matrix.trace (U m s * V n s))) :
    Tendsto (fun ε : ℝ ↦ regChernSimonsAction (laxConnReg ε a_pts b_pts U V))
      (𝓝[>] 0) (𝓝 (s4dReducedLax a_pts b_pts U V)) := by
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      regChernSimonsAction (laxConnReg ε a_pts b_pts U V) =
        (1 / (Real.pi : ℂ)) * ∑ m : Fin N₁, ∑ n : Fin N₂,
          (cauchyCrossIntegral ε (b_pts n) (a_pts m) -
            cauchyCrossIntegral ε (a_pts m) (b_pts n)) *
          ∫ s : Worldsheet, Matrix.trace (U m s * V n s) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact regChernSimonsAction_laxConnReg_eq a_pts b_pts U V hε.ne' hU hV hint_uv
  exact (s4dReducedLax_eq_cauchyLimit a_pts b_pts U V hab hint_uv).2.congr'
    (heq.mono fun _ h ↦ h.symm)

end RegLaxConnection

end Papers.arxiv_2012_04431

end
