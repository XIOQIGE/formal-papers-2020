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

public import Papers.arxiv_2012_04431.VariationalBicomplex
public import TauCeti.Algebra.Lie.Coadjoint

/-!
# Multisymplectic Form, KKS Orbit Pullback, and Hamiltonian Lax Forms

This module establishes the first variational decomposition $\delta L_{\mathrm{ZM}}$ of the
Zakharov–Mikhailov Lagrangian, the Kirillov–Kostant–Souriau coadjoint orbit pullback of the
multisymplectic form $\Omega$, well-definedness of the covariant Poisson bracket, the matrix
contraction identities, and the Hamiltonian vector fields $X_{ij}(z)$ of the Zakharov–Shabat Lax
connection (Sections 3.1–3.2 of Caudrelier, Stoppato, and Vicedo) under standard Lean axioms.

## Main declarations

- **First variational formula & KKS orbit pullback**:
  `Papers.«arxiv-2012.04431».vertDeriv_lagrangianZM`,
  `Papers.«arxiv-2012.04431».traceDualFunctional`,
  `Papers.«arxiv-2012.04431».kksPullbackTwoForm`,
  `Papers.«arxiv-2012.04431».multisymplecticForm_kks_pullback`.
- **Covariant Poisson bracket and Hamiltonian vector fields $X_{ij}(z)$**:
  `Papers.«arxiv-2012.04431».IsHamiltonianForm`,
  `Papers.«arxiv-2012.04431».covariantPoissonBracket`,
  `Papers.«arxiv-2012.04431».covariantPoissonBracket_wellDefined`,
  `Papers.«arxiv-2012.04431».matrixRowSwapVF`,
  `Papers.«arxiv-2012.04431».matrixMaurerCartan`,
  `Papers.«arxiv-2012.04431».matrixMCTwoForm`,
  `Papers.«arxiv-2012.04431».vertInteriorProd_maurerCartanTwoForm`,
  `Papers.«arxiv-2012.04431».vertInteriorProd_adjointOrbit`,
  `Papers.«arxiv-2012.04431».laxEntryForm`,
  `Papers.«arxiv-2012.04431».laxHamVectorField`,
  `Papers.«arxiv-2012.04431».isHamiltonianForm_laxEntry`,
  `Papers.«arxiv-2012.04431».covariantPoissonBracket_laxEntry`.

## Source correspondence

- Section 3.1 (`\label{variation LZM}`–`\label{omega}`): variation of $L_{\mathrm{ZM}}$ and
  Kirillov–Kostant–Souriau coadjoint orbit pullback of the multisymplectic form.
- Section 3.2 (`\label{Ham vec field}`–`\label{Lax cov PB}`): Hamiltonian horizontal 1-forms,
  well-definedness of the covariant Poisson bracket, matrix contraction identities
  (`\eqref{identity1}`, `\eqref{identity2}`), and Hamiltonian vector fields $X_{ij}(z)$ for the
  Lax connection entries.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2012_04431

attribute [local instance]
  instNormedAddCommGroupBicomplexFiber
  instSeminormedAddCommGroupBicomplexFiber
  instNormedSpaceBicomplexFiber

section Multisymplectic

private lemma fderiv_add_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y ↦ f y + g y) x v = fderiv ℝ f x v + fderiv ℝ g x v := by
  rw [fderiv_fun_add hf hg, add_apply]
private lemma fderiv_sub_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y ↦ f y - g y) x v = fderiv ℝ f x v - fderiv ℝ g x v := by
  rw [fderiv_fun_sub hf hg, sub_apply]
private lemma fderiv_neg_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (v : E) : fderiv ℝ (fun y ↦ -f y) x v = -fderiv ℝ f x v := by
  rw [fderiv_fun_neg, neg_apply]
private lemma fderiv_mul_const_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (c : ℂ) (v : E) :
    fderiv ℝ (fun y ↦ f y * c) x v = fderiv ℝ f x v * c := by
  rw [fderiv_mul_const hf, smul_apply, smul_eq_mul, mul_comm]
private lemma fderiv_const_mul_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (c : ℂ) (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun y ↦ c * f y) x v = c * fderiv ℝ f x v := by
  rw [fderiv_const_mul hf, smul_apply, smul_eq_mul]
private lemma fderiv_sum_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (v : E) :
    fderiv ℝ (fun y ↦ ∑ i ∈ s, f i y) x v = ∑ i ∈ s, fderiv ℝ (f i) x v := by
  rw [fderiv_fun_sum hf, sum_apply]

private lemma trace_kinetic_var_sub {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (dg δg dδg C : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (-((g⁻¹).1 * δg * (g⁻¹).1) * dg * C + (g⁻¹).1 * dδg * C) -
      Matrix.trace (-((g⁻¹).1 * dg * (g⁻¹).1) * δg * C + (g⁻¹).1 * dδg * C) =
    -Matrix.trace ((dg * C * (g⁻¹).1 - g.1 * C * (g⁻¹).1 * dg * (g⁻¹).1) * (δg * (g⁻¹).1)) := by
  rw [Matrix.trace_add, Matrix.trace_add, add_sub_add_right_eq_sub]
  have h1 : Matrix.trace (-((g⁻¹).1 * dg * (g⁻¹).1) * δg * C) =
      -Matrix.trace (g.1 * C * (g⁻¹).1 * dg * (g⁻¹).1 * (δg * (g⁻¹).1)) := by
    have hmat : δg * C * ((g⁻¹).1 * dg * (g⁻¹).1) =
        (δg * (g⁻¹).1) * (g.1 * C * (g⁻¹).1 * dg * (g⁻¹).1) := by
      conv_lhs => rw [← Matrix.mul_one δg, ← Units.inv_mul g]
      simp only [Matrix.mul_assoc]
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc,
      Matrix.trace_mul_comm, hmat, Matrix.trace_mul_comm (δg * (g⁻¹).1)]
  have h2 : Matrix.trace (-((g⁻¹).1 * δg * (g⁻¹).1) * dg * C) =
      -Matrix.trace (dg * C * (g⁻¹).1 * (δg * (g⁻¹).1)) := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg]
    congr 1
    calc
      Matrix.trace (((g⁻¹).1 * δg * (g⁻¹).1) * dg * C)
          = Matrix.trace (((g⁻¹).1 * (δg * (g⁻¹).1)) * (dg * C)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((dg * C) * ((g⁻¹).1 * (δg * (g⁻¹).1))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (dg * C * (g⁻¹).1 * (δg * (g⁻¹).1)) := by
            simp only [Matrix.mul_assoc]
  rw [h1, h2, sub_neg_eq_add, Matrix.sub_mul, Matrix.trace_sub]; ring

private lemma differentiableAt_gl_inv {N M : ℕ}
    {F : Worldsheet → Fin M → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hF : ∀ i y, DifferentiableAt ℝ (fun w ↦ (F w i).1) y) (i : Fin M) (x : Worldsheet) :
    DifferentiableAt ℝ (fun w ↦ (F w i)⁻¹.1) x := by
  have heq : (fun w ↦ (F w i)⁻¹.1) =
      (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) ∘
        fun w ↦ (F w i).1 := funext fun w ↦ (Ring.inverse_unit (F w i)).symm
  rw [heq]; exact (differentiableAt_matrix_ringInverse (F x i)).comp x (hF i x)

private lemma fderiv_gl_inv_apply {N M : ℕ}
    {F : Worldsheet → Fin M → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hF : ∀ i y, DifferentiableAt ℝ (fun w ↦ (F w i).1) y) (i : Fin M) (x v : Worldsheet) :
    fderiv ℝ (fun y ↦ (F y i)⁻¹.1) x v =
      -((F x i)⁻¹.1 * fderiv ℝ (fun y ↦ (F y i).1) x v * (F x i)⁻¹.1) := by
  have heq : (fun y ↦ (F y i)⁻¹.1) =
      (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) ∘
        fun y ↦ (F y i).1 := funext fun y ↦ (Ring.inverse_unit (F y i)).symm
  have hc := DFunLike.congr_fun
    (((differentiableAt_matrix_ringInverse (F x i)).hasFDerivAt.comp x
      (hF i x).hasFDerivAt).fderiv) v
  rw [heq]; erw [hc]
  exact fderiv_matrix_ringInverse_apply (F x i) (fderiv ℝ (fun y ↦ (F y i).1) x v)

private lemma vertDeriv_multisymplecticPot_extDeriv {N N₁ N₂ : ℕ}
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {Φ : Worldsheet → Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {Ψ : Worldsheet → Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hΦ_diff : ∀ m (y : Worldsheet), DifferentiableAt ℝ (fun w ↦ (Φ w m).1) y)
    (hΨ_diff : ∀ n (y : Worldsheet), DifferentiableAt ℝ (fun w ↦ (Ψ w n).1) y)
    {δX : Worldsheet → VertTangent N N₁ N₂} (hδX : ContDiff ℝ 1 δX) (x : Worldsheet) :
    ((-1 : ℝ) ^ (1 : ℕ)) • extDeriv
      (fun y ↦ multisymplecticPot U₀_orb V₀_orb y (fieldConfigToMatrix (Φ y, Ψ y)) ![δX y]) x =
    (-(∑ m : Fin N₁, Matrix.trace
        (-((Φ x m)⁻¹.1 * partialEta (fun y ↦ (Φ y m).1) x * (Φ x m)⁻¹.1) *
            (δX x).1 m * U₀_orb m +
          (Φ x m)⁻¹.1 * (partialEta δX x).1 m * U₀_orb m)) +
     (∑ n : Fin N₂, Matrix.trace
        (-((Ψ x n)⁻¹.1 * partialXi (fun y ↦ (Ψ y n).1) x * (Ψ x n)⁻¹.1) *
            (δX x).2 n * V₀_orb n +
          (Ψ x n)⁻¹.1 * (partialXi δX x).2 n * V₀_orb n))) •
      horizDEtaWedgeDXi := by
  have hΦ_inv_diff (m : Fin N₁) := differentiableAt_gl_inv hΦ_diff m x
  have hΨ_inv_diff (n : Fin N₂) := differentiableAt_gl_inv hΨ_diff n x
  have hΦ_inv_eta (m : Fin N₁) : partialEta (fun y ↦ (Φ y m)⁻¹.1) x =
      -((Φ x m)⁻¹.1 * partialEta (fun y ↦ (Φ y m).1) x * (Φ x m)⁻¹.1) :=
    fderiv_gl_inv_apply hΦ_diff m x worldsheetEta
  have hΨ_inv_xi (n : Fin N₂) : partialXi (fun y ↦ (Ψ y n)⁻¹.1) x =
      -((Ψ x n)⁻¹.1 * partialXi (fun y ↦ (Ψ y n).1) x * (Ψ x n)⁻¹.1) :=
    fderiv_gl_inv_apply hΨ_diff n x worldsheetXi
  have hδX_diff : DifferentiableAt ℝ δX x := (hδX.differentiable one_ne_zero).differentiableAt
  have hδX_phi_diff (m : Fin N₁) : DifferentiableAt ℝ (fun y ↦ (δX y).1 m) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N₁ ↦ Matrix (Fin N) (Fin N) ℂ) m).comp
      (ContinuousLinearMap.fst ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
        (Fin N₂ → Matrix (Fin N) (Fin N) ℂ))).differentiableAt.comp x hδX_diff
  have hδX_psi_diff (n : Fin N₂) : DifferentiableAt ℝ (fun y ↦ (δX y).2 n) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N₂ ↦ Matrix (Fin N) (Fin N) ℂ) n).comp
      (ContinuousLinearMap.snd ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
        (Fin N₂ → Matrix (Fin N) (Fin N) ℂ))).differentiableAt.comp x hδX_diff
  have hpot_xi_diff (m : Fin N₁) :
      DifferentiableAt ℝ (fun y ↦ Matrix.trace ((Φ y m)⁻¹.1 * (δX y).1 m * U₀_orb m)) x :=
    matrixTraceRCLM.differentiableAt.comp x (differentiableAt_matrix_mul
      (differentiableAt_matrix_mul (hΦ_inv_diff m) (hδX_phi_diff m)) (differentiableAt_const _))
  have hpot_eta_diff (n : Fin N₂) :
      DifferentiableAt ℝ (fun y ↦ Matrix.trace ((Ψ y n)⁻¹.1 * (δX y).2 n * V₀_orb n)) x :=
    matrixTraceRCLM.differentiableAt.comp x (differentiableAt_matrix_mul
      (differentiableAt_matrix_mul (hΨ_inv_diff n) (hδX_psi_diff n)) (differentiableAt_const _))
  have hpot_eq :
      (fun y ↦ multisymplecticPot U₀_orb V₀_orb y (fieldConfigToMatrix (Φ y, Ψ y)) ![δX y]) =
      (fun y ↦ (∑ m : Fin N₁, Matrix.trace ((Φ y m)⁻¹.1 * (δX y).1 m * U₀_orb m)) • horizDXi) +
      (fun y ↦ (∑ n : Fin N₂, Matrix.trace ((Ψ y n)⁻¹.1 * (δX y).2 n * V₀_orb n)) • horizDEta) := by
    ext y; simp
  rw [hpot_eq]
  erw [extDeriv_add
    ((DifferentiableAt.fun_sum fun m _ ↦ hpot_xi_diff m).smul_const _)
    ((DifferentiableAt.fun_sum fun n _ ↦ hpot_eta_diff n).smul_const _)]
  rw [extDeriv_smul_horizDXi (DifferentiableAt.fun_sum fun m _ ↦ hpot_xi_diff m),
    extDeriv_smul_horizDEta (DifferentiableAt.fun_sum fun n _ ↦ hpot_eta_diff n),
    pow_one, neg_one_smul, neg_add_rev, neg_smul, neg_neg, ← neg_smul, ← add_smul]
  congr 1
  simp only [partialEta_def, partialXi_def, fderiv_fun_sum fun m _ ↦ hpot_xi_diff m,
    fderiv_fun_sum fun n _ ↦ hpot_eta_diff n, sum_apply]
  rw [add_comm]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fderiv_matrix_trace_apply
      (differentiableAt_matrix_mul
        (differentiableAt_matrix_mul (hΦ_inv_diff m) (hδX_phi_diff m))
        (differentiableAt_const _)) worldsheetEta,
      fderiv_matrix_mul_apply
        (differentiableAt_matrix_mul (hΦ_inv_diff m) (hδX_phi_diff m))
        (differentiableAt_const _) worldsheetEta,
      fderiv_matrix_mul_apply (hΦ_inv_diff m) (hδX_phi_diff m) worldsheetEta,
      fderiv_gl_inv_apply hΦ_diff m x worldsheetEta]
    have h2 : fderiv ℝ (fun y ↦ (δX y).1 m) x worldsheetEta = (partialEta δX x).1 m := by
      have hp : (fun y ↦ (δX y).1 m) =
          ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin N₁ ↦ Matrix (Fin N) (Fin N) ℂ) m).comp
            (ContinuousLinearMap.fst ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
              (Fin N₂ → Matrix (Fin N) (Fin N) ℂ))) ∘ δX := rfl
      rw [hp]; erw [fderiv_comp x (ContinuousLinearMap.differentiableAt _) hδX_diff,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]; rfl
    have h0 : fderiv ℝ (fun _ : Worldsheet ↦ U₀_orb m) x = 0 := by simp
    rw [h2, partialEta_def, h0]
    simp only [zero_apply, Matrix.mul_zero, zero_add, Matrix.add_mul, Matrix.neg_mul,
      Matrix.trace_add, Matrix.trace_neg, Matrix.mul_assoc]
    exact add_comm _ _
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [fderiv_matrix_trace_apply
      (differentiableAt_matrix_mul
        (differentiableAt_matrix_mul (hΨ_inv_diff n) (hδX_psi_diff n))
        (differentiableAt_const _)) worldsheetXi,
      fderiv_matrix_mul_apply
        (differentiableAt_matrix_mul (hΨ_inv_diff n) (hδX_psi_diff n))
        (differentiableAt_const _) worldsheetXi,
      fderiv_matrix_mul_apply (hΨ_inv_diff n) (hδX_psi_diff n) worldsheetXi,
      fderiv_gl_inv_apply hΨ_diff n x worldsheetXi]
    have h2 : fderiv ℝ (fun y ↦ (δX y).2 n) x worldsheetXi = (partialXi δX x).2 n := by
      have hp : (fun y ↦ (δX y).2 n) =
          ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin N₂ ↦ Matrix (Fin N) (Fin N) ℂ) n).comp
            (ContinuousLinearMap.snd ℝ (Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
              (Fin N₂ → Matrix (Fin N) (Fin N) ℂ))) ∘ δX := rfl
      rw [hp]; erw [fderiv_comp x (ContinuousLinearMap.differentiableAt _) hδX_diff,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]; rfl
    have h0 : fderiv ℝ (fun _ : Worldsheet ↦ V₀_orb n) x = 0 := by simp
    rw [h2, partialXi_def, h0]
    simp only [zero_apply, Matrix.mul_zero, zero_add, Matrix.add_mul, Matrix.neg_mul,
      Matrix.trace_add, Matrix.trace_neg, Matrix.mul_assoc]
    exact add_comm _ _

/-- First-order variational decomposition of the Zakharov–Mikhailov Lagrangian
(`\eqref{variation LZM}`):
$$\delta L_{\mathrm{ZM}} = \mathrm{Tr}\Bigg(
  -\sum_{m=1}^{N_1} \Big(\partial_\eta U_m + \sum_{n=1}^{N_2} \frac{[U_m, V_n]}{a_m - b_n}\Big)
    \delta\phi_m \phi_m^{-1}
  + \sum_{n=1}^{N_2} \Big(\partial_\xi V_n + \sum_{m=1}^{N_1} \frac{[V_n, U_m]}{b_n - a_m}\Big)
    \delta\psi_n \psi_n^{-1}
\Bigg) d\eta \wedge d\xi - d\Omega^{(1)}.$$ -/
theorem vertDeriv_lagrangianZM {N N₁ N₂ : ℕ} {a : Fin N₁ → ℂ} {b : Fin N₂ → ℂ}
    (hab : ∀ (m : Fin N₁) (n : Fin N₂), a m ≠ b n)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {Φ : Worldsheet → Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {Ψ : Worldsheet → Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hΦ : ∀ m : Fin N₁, ContDiff ℝ 2 (fun y : Worldsheet ↦ (Φ y m).1))
    (hΨ : ∀ n : Fin N₂, ContDiff ℝ 2 (fun y : Worldsheet ↦ (Ψ y n).1))
    {δX : Worldsheet → VertTangent N N₁ N₂}
    (hδX : ContDiff ℝ 1 δX) (x : Worldsheet) :
    fderiv ℝ (fun z : VertTangent N N₁ N₂ × VertTangent N N₁ N₂ × VertTangent N N₁ N₂ ↦
        vertJetLagrangianDensityZM a b U₀_orb V₀_orb z.1 z.2.1 z.2.2)
      (fieldConfigToMatrix (Φ x, Ψ x),
        (fun m ↦ partialEta (fun y ↦ (Φ y m).1) x, 0),
        (0, fun n ↦ partialXi (fun y ↦ (Ψ y n).1) x))
      (δX x, partialEta δX x, partialXi δX x) • horizDEtaWedgeDXi =
    Matrix.trace (
      -(∑ m : Fin N₁,
          zmResU 0 a b
            (fun m' ↦ dressedU U₀_orb (Φ x) m')
            (fun n' ↦ dressedV V₀_orb (Ψ x) n')
            (fun m' ↦ partialEta (fun y ↦ dressedU U₀_orb (Φ y) m') x) m *
          rightCurrentPhi (Φ x) m ![δX x]) +
      (∑ n : Fin N₂,
          zmResV 0 a b
            (fun m' ↦ dressedU U₀_orb (Φ x) m')
            (fun n' ↦ dressedV V₀_orb (Ψ x) n')
            (fun n' ↦ partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n') x) n *
          rightCurrentPsi (Ψ x) n ![δX x])) •
      horizDEtaWedgeDXi -
    ((-1 : ℝ) ^ (1 : ℕ)) • extDeriv
      (fun y ↦ multisymplecticPot U₀_orb V₀_orb y
        (fieldConfigToMatrix (Φ y, Ψ y)) ![δX y]) x := by
  let u₀ := fieldConfigToMatrix (Φ x, Ψ x)
  let uEta : VertTangent N N₁ N₂ := (fun m ↦ partialEta (fun y ↦ (Φ y m).1) x, 0)
  let uXi : VertTangent N N₁ N₂ := (0, fun n ↦ partialXi (fun y ↦ (Ψ y n).1) x)
  let z₀ := (u₀, uEta, uXi)
  let δz := (δX x, partialEta δX x, partialXi δX x)
  have hΦ_diff (m : Fin N₁) (y : Worldsheet) : DifferentiableAt ℝ (fun w ↦ (Φ w m).1) y :=
    ((hΦ m).differentiable two_ne_zero).differentiableAt
  have hΨ_diff (n : Fin N₂) (y : Worldsheet) : DifferentiableAt ℝ (fun w ↦ (Ψ w n).1) y :=
    ((hΨ n).differentiable two_ne_zero).differentiableAt
  have hΦ_inv_diff (m : Fin N₁) (y : Worldsheet) := differentiableAt_gl_inv hΦ_diff m y
  have hΨ_inv_diff (n : Fin N₂) (y : Worldsheet) := differentiableAt_gl_inv hΨ_diff n y
  have hΦ_inv_eta (m : Fin N₁) : partialEta (fun y ↦ (Φ y m)⁻¹.1) x =
      -((Φ x m)⁻¹.1 * partialEta (fun y ↦ (Φ y m).1) x * (Φ x m)⁻¹.1) :=
    fderiv_gl_inv_apply hΦ_diff m x worldsheetEta
  have hΨ_inv_xi (n : Fin N₂) : partialXi (fun y ↦ (Ψ y n)⁻¹.1) x =
      -((Ψ x n)⁻¹.1 * partialXi (fun y ↦ (Ψ y n).1) x * (Ψ x n)⁻¹.1) :=
    fderiv_gl_inv_apply hΨ_diff n x worldsheetXi
  have hdEtaU (m : Fin N₁) :
      partialEta (fun y ↦ dressedU U₀_orb (Φ y) m) x =
        partialEta (fun y ↦ (Φ y m).1) x * U₀_orb m * (Φ x m)⁻¹.1 -
          dressedU U₀_orb (Φ x) m * partialEta (fun y ↦ (Φ y m).1) x * (Φ x m)⁻¹.1 := by
    have heq : (fun y ↦ dressedU U₀_orb (Φ y) m) =
        fun y ↦ ((Φ y m).1 * U₀_orb m) * (Φ y m)⁻¹.1 := rfl
    have hm1 := fderiv_matrix_mul_apply
      (differentiableAt_matrix_mul (hΦ_diff m x) (differentiableAt_const (U₀_orb m)))
      (hΦ_inv_diff m x) worldsheetEta
    change fderiv ℝ (fun y ↦ ((Φ y m).1 * U₀_orb m) * (Φ y m)⁻¹.1) x worldsheetEta =
      ((Φ x m).1 * U₀_orb m) * fderiv ℝ (fun y ↦ (Φ y m)⁻¹.1) x worldsheetEta +
        fderiv ℝ (fun y ↦ (Φ y m).1 * U₀_orb m) x worldsheetEta * (Φ x m)⁻¹.1 at hm1
    rw [partialEta_def, heq]
    erw [hm1, fderiv_matrix_mul_apply (hΦ_diff m x) (differentiableAt_const (U₀_orb m))
      worldsheetEta]
    have h0 : fderiv ℝ (fun _ : Worldsheet ↦ U₀_orb m) x = 0 := by simp
    rw [h0]
    change (Φ x m).1 * U₀_orb m * partialEta (fun y ↦ (Φ y m)⁻¹.1) x +
      ((Φ x m).1 * 0 + partialEta (fun y ↦ (Φ y m).1) x * U₀_orb m) * (Φ x m)⁻¹.1 = _
    rw [hΦ_inv_eta m]
    simp [adjointOrbit_def, Matrix.mul_assoc]
    abel
  have hdXiV (n : Fin N₂) :
      partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n) x =
        partialXi (fun y ↦ (Ψ y n).1) x * V₀_orb n * (Ψ x n)⁻¹.1 -
          dressedV V₀_orb (Ψ x) n * partialXi (fun y ↦ (Ψ y n).1) x * (Ψ x n)⁻¹.1 := by
    have heq : (fun y ↦ dressedV V₀_orb (Ψ y) n) =
        fun y ↦ ((Ψ y n).1 * V₀_orb n) * (Ψ y n)⁻¹.1 := rfl
    have hm1 := fderiv_matrix_mul_apply
      (differentiableAt_matrix_mul (hΨ_diff n x) (differentiableAt_const (V₀_orb n)))
      (hΨ_inv_diff n x) worldsheetXi
    change fderiv ℝ (fun y ↦ ((Ψ y n).1 * V₀_orb n) * (Ψ y n)⁻¹.1) x worldsheetXi =
      ((Ψ x n).1 * V₀_orb n) * fderiv ℝ (fun y ↦ (Ψ y n)⁻¹.1) x worldsheetXi +
        fderiv ℝ (fun y ↦ (Ψ y n).1 * V₀_orb n) x worldsheetXi * (Ψ x n)⁻¹.1 at hm1
    rw [partialXi_def, heq]
    erw [hm1, fderiv_matrix_mul_apply (hΨ_diff n x) (differentiableAt_const (V₀_orb n))
      worldsheetXi]
    have h0 : fderiv ℝ (fun _ : Worldsheet ↦ V₀_orb n) x = 0 := by simp
    rw [h0]
    change (Ψ x n).1 * V₀_orb n * partialXi (fun y ↦ (Ψ y n)⁻¹.1) x +
      ((Ψ x n).1 * 0 + partialXi (fun y ↦ (Ψ y n).1) x * V₀_orb n) * (Ψ x n)⁻¹.1 = _
    rw [hΨ_inv_xi n]
    simp [adjointOrbit_def, Matrix.mul_assoc]
    abel
  have hd_omega1 := vertDeriv_multisymplecticPot_extDeriv U₀_orb V₀_orb hΦ_diff hΨ_diff hδX x
  let proj1 : (VertTangent N N₁ N₂ × VertTangent N N₁ N₂ × VertTangent N N₁ N₂) →L[ℝ]
      VertTangent N N₁ N₂ := ContinuousLinearMap.fst ℝ _ _
  let proj2 : (VertTangent N N₁ N₂ × VertTangent N N₁ N₂ × VertTangent N N₁ N₂) →L[ℝ]
      VertTangent N N₁ N₂ := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let proj3 : (VertTangent N N₁ N₂ × VertTangent N N₁ N₂ × VertTangent N N₁ N₂) →L[ℝ]
      VertTangent N N₁ N₂ := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let proj1Phi (m : Fin N₁) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Matrix (Fin N) (Fin N) ℂ) m).comp
      (ContinuousLinearMap.fst ℝ _ _)).comp proj1
  let proj1Psi (n : Fin N₂) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Matrix (Fin N) (Fin N) ℂ) n).comp
      (ContinuousLinearMap.snd ℝ _ _)).comp proj1
  let proj2Phi (m : Fin N₁) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Matrix (Fin N) (Fin N) ℂ) m).comp
      (ContinuousLinearMap.fst ℝ _ _)).comp proj2
  let proj3Psi (n : Fin N₂) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Matrix (Fin N) (Fin N) ℂ) n).comp
      (ContinuousLinearMap.snd ℝ _ _)).comp proj3
  have hinv1_diff (m : Fin N₁) : DifferentiableAt ℝ (fun z ↦ Ring.inverse (z.1.1 m)) z₀ := by
    change DifferentiableAt ℝ
      ((Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) ∘ proj1Phi m) z₀
    exact (differentiableAt_matrix_ringInverse (Φ x m)).comp z₀ (proj1Phi m).differentiableAt
  have hinv2_diff (n : Fin N₂) : DifferentiableAt ℝ (fun z ↦ Ring.inverse (z.1.2 n)) z₀ := by
    change DifferentiableAt ℝ
      ((Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) ∘ proj1Psi n) z₀
    exact (differentiableAt_matrix_ringInverse (Ψ x n)).comp z₀ (proj1Psi n).differentiableAt
  have hU_diff (m : Fin N₁) : DifferentiableAt ℝ (fun z ↦ vertDressedU U₀_orb z.1 m) z₀ := by
    change DifferentiableAt ℝ ((fun M' ↦ matrixAdjointOrbit M' (U₀_orb m)) ∘ proj1Phi m) z₀
    exact (differentiableAt_matrixAdjointOrbit (Φ x m) (U₀_orb m)).comp z₀
      (proj1Phi m).differentiableAt
  have hV_diff (n : Fin N₂) : DifferentiableAt ℝ (fun z ↦ vertDressedV V₀_orb z.1 n) z₀ := by
    change DifferentiableAt ℝ ((fun M' ↦ matrixAdjointOrbit M' (V₀_orb n)) ∘ proj1Psi n) z₀
    exact (differentiableAt_matrixAdjointOrbit (Ψ x n) (V₀_orb n)).comp z₀
      (proj1Psi n).differentiableAt
  have hk1_diff (m : Fin N₁) :
      DifferentiableAt ℝ
        (fun z ↦ Matrix.trace (Ring.inverse (z.1.1 m) * z.2.1.1 m * U₀_orb m)) z₀ :=
    matrixTraceRCLM.differentiableAt.comp z₀ (differentiableAt_matrix_mul
      (differentiableAt_matrix_mul (hinv1_diff m) (proj2Phi m).differentiableAt)
      (differentiableAt_const _))
  have hk2_diff (n : Fin N₂) :
      DifferentiableAt ℝ
        (fun z ↦ Matrix.trace (Ring.inverse (z.1.2 n) * z.2.2.2 n * V₀_orb n)) z₀ :=
    matrixTraceRCLM.differentiableAt.comp z₀ (differentiableAt_matrix_mul
      (differentiableAt_matrix_mul (hinv2_diff n) (proj3Psi n).differentiableAt)
      (differentiableAt_const _))
  have hint_diff (m : Fin N₁) (n : Fin N₂) :
      DifferentiableAt ℝ (fun z ↦ (a m - b n)⁻¹ *
        Matrix.trace (vertDressedU U₀_orb z.1 m * vertDressedV V₀_orb z.1 n)) z₀ :=
    (matrixTraceRCLM.differentiableAt.comp z₀
      (differentiableAt_matrix_mul (hU_diff m) (hV_diff n))).const_mul _
  have hab_inv (m : Fin N₁) (n : Fin N₂) : -(a m - b n)⁻¹ = (b n - a m)⁻¹ := by
    have h1 : a m - b n ≠ 0 := sub_ne_zero.mpr (hab m n)
    have h2 : b n - a m ≠ 0 := sub_ne_zero.mpr (hab m n).symm
    field_simp [h1, h2]
    ring
  have hlhs_fn :
      (fun z : VertTangent N N₁ N₂ × VertTangent N N₁ N₂ × VertTangent N N₁ N₂ ↦
        vertJetLagrangianDensityZM a b U₀_orb V₀_orb z.1 z.2.1 z.2.2) =
      fun z ↦
        (∑ m : Fin N₁, Matrix.trace (Ring.inverse (z.1.1 m) * z.2.1.1 m * U₀_orb m)) -
        (∑ n : Fin N₂, Matrix.trace (Ring.inverse (z.1.2 n) * z.2.2.2 n * V₀_orb n)) -
        (∑ m : Fin N₁, ∑ n : Fin N₂,
          (a m - b n)⁻¹ *
            Matrix.trace (vertDressedU U₀_orb z.1 m * vertDressedV V₀_orb z.1 n)) := by
    ext z
    simp [vertJetLagrangianDensityZM_def, Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul]
  rw [hlhs_fn, hd_omega1, ← sub_smul]
  congr 1
  have hk1_term (m : Fin N₁) :
      fderiv ℝ (fun z ↦ Matrix.trace (Ring.inverse (z.1.1 m) * z.2.1.1 m * U₀_orb m)) z₀ δz =
        Matrix.trace (-((Φ x m)⁻¹.1 * (δX x).1 m * (Φ x m)⁻¹.1) *
            partialEta (fun y ↦ (Φ y m).1) x * U₀_orb m +
          (Φ x m)⁻¹.1 * (partialEta δX x).1 m * U₀_orb m) := by
    have hinv_d : fderiv ℝ (fun z ↦ Ring.inverse (z.1.1 m)) z₀ δz =
        -((Φ x m)⁻¹.1 * (δX x).1 m * (Φ x m)⁻¹.1) := by
      have hc : (fun z ↦ Ring.inverse (z.1.1 m)) =
          (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) ∘ proj1Phi m := rfl
      rw [hc]; erw [fderiv_comp z₀
        (differentiableAt_matrix_ringInverse (Φ x m)) (proj1Phi m).differentiableAt,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
      exact fderiv_matrix_ringInverse_apply (Φ x m) ((δX x).1 m)
    have hp2 : fderiv ℝ (fun z ↦ z.2.1.1 m) z₀ δz = (partialEta δX x).1 m := by
      change fderiv ℝ (proj2Phi m) z₀ δz = _; erw [ContinuousLinearMap.fderiv]; rfl
    have hmul_inner : fderiv ℝ (fun z ↦ Ring.inverse (z.1.1 m) * z.2.1.1 m) z₀ δz =
        (Φ x m)⁻¹.1 * (partialEta δX x).1 m +
          -((Φ x m)⁻¹.1 * (δX x).1 m * (Φ x m)⁻¹.1) * partialEta (fun y ↦ (Φ y m).1) x := by
      have hm := fderiv_matrix_mul_apply (hinv1_diff m) (proj2Phi m).differentiableAt δz
      change fderiv ℝ (fun z ↦ Ring.inverse (z.1.1 m) * z.2.1.1 m) z₀ δz =
        Ring.inverse (Φ x m).1 * fderiv ℝ (fun z ↦ z.2.1.1 m) z₀ δz +
          fderiv ℝ (fun z ↦ Ring.inverse (z.1.1 m)) z₀ δz * uEta.1 m at hm
      rw [hm, hinv_d, hp2]; simp [uEta]
    have htr := fderiv_matrix_trace_apply
      (differentiableAt_matrix_mul
        (differentiableAt_matrix_mul (hinv1_diff m) (proj2Phi m).differentiableAt)
        (differentiableAt_const (U₀_orb m))) δz
    have hmul_outer := fderiv_matrix_mul_apply
      (differentiableAt_matrix_mul (hinv1_diff m) (proj2Phi m).differentiableAt)
      (differentiableAt_const (E := VertTangent N N₁ N₂ ×
        VertTangent N N₁ N₂ × VertTangent N N₁ N₂) (U₀_orb m)) δz
    change fderiv ℝ (fun z ↦ (Ring.inverse (z.1.1 m) * z.2.1.1 m) * U₀_orb m) z₀ δz =
      (Ring.inverse (z₀.1.1 m) * z₀.2.1.1 m) * fderiv ℝ (fun _ ↦ U₀_orb m) z₀ δz +
      fderiv ℝ (fun z ↦ Ring.inverse (z.1.1 m) * z.2.1.1 m) z₀ δz * U₀_orb m at hmul_outer
    have h0 : fderiv ℝ (fun _ : VertTangent N N₁ N₂ ×
        VertTangent N N₁ N₂ × VertTangent N N₁ N₂ ↦ U₀_orb m) z₀ = 0 := by simp
    rw [h0, zero_apply, Matrix.mul_zero, zero_add] at hmul_outer
    erw [htr, hmul_outer, hmul_inner]
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, add_comm]
  have hk2_term (n : Fin N₂) :
      fderiv ℝ (fun z ↦ Matrix.trace (Ring.inverse (z.1.2 n) * z.2.2.2 n * V₀_orb n)) z₀ δz =
        Matrix.trace (-((Ψ x n)⁻¹.1 * (δX x).2 n * (Ψ x n)⁻¹.1) *
            partialXi (fun y ↦ (Ψ y n).1) x * V₀_orb n +
          (Ψ x n)⁻¹.1 * (partialXi δX x).2 n * V₀_orb n) := by
    have hinv_d : fderiv ℝ (fun z ↦ Ring.inverse (z.1.2 n)) z₀ δz =
        -((Ψ x n)⁻¹.1 * (δX x).2 n * (Ψ x n)⁻¹.1) := by
      have hc : (fun z ↦ Ring.inverse (z.1.2 n)) =
          (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) ∘ proj1Psi n := rfl
      rw [hc]; erw [fderiv_comp z₀
        (differentiableAt_matrix_ringInverse (Ψ x n)) (proj1Psi n).differentiableAt,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
      exact fderiv_matrix_ringInverse_apply (Ψ x n) ((δX x).2 n)
    have hp3 : fderiv ℝ (fun z ↦ z.2.2.2 n) z₀ δz = (partialXi δX x).2 n := by
      change fderiv ℝ (proj3Psi n) z₀ δz = _; erw [ContinuousLinearMap.fderiv]; rfl
    have hmul_inner : fderiv ℝ (fun z ↦ Ring.inverse (z.1.2 n) * z.2.2.2 n) z₀ δz =
        (Ψ x n)⁻¹.1 * (partialXi δX x).2 n +
          -((Ψ x n)⁻¹.1 * (δX x).2 n * (Ψ x n)⁻¹.1) * partialXi (fun y ↦ (Ψ y n).1) x := by
      have hm := fderiv_matrix_mul_apply (hinv2_diff n) (proj3Psi n).differentiableAt δz
      change fderiv ℝ (fun z ↦ Ring.inverse (z.1.2 n) * z.2.2.2 n) z₀ δz =
        Ring.inverse (Ψ x n).1 * fderiv ℝ (fun z ↦ z.2.2.2 n) z₀ δz +
          fderiv ℝ (fun z ↦ Ring.inverse (z.1.2 n)) z₀ δz * uXi.2 n at hm
      rw [hm, hinv_d, hp3]; simp [uXi]
    have htr := fderiv_matrix_trace_apply
      (differentiableAt_matrix_mul
        (differentiableAt_matrix_mul (hinv2_diff n) (proj3Psi n).differentiableAt)
        (differentiableAt_const (V₀_orb n))) δz
    have hmul_outer := fderiv_matrix_mul_apply
      (differentiableAt_matrix_mul (hinv2_diff n) (proj3Psi n).differentiableAt)
      (differentiableAt_const (E := VertTangent N N₁ N₂ ×
        VertTangent N N₁ N₂ × VertTangent N N₁ N₂) (V₀_orb n)) δz
    change fderiv ℝ (fun z ↦ (Ring.inverse (z.1.2 n) * z.2.2.2 n) * V₀_orb n) z₀ δz =
      (Ring.inverse (z₀.1.2 n) * z₀.2.2.2 n) * fderiv ℝ (fun _ ↦ V₀_orb n) z₀ δz +
      fderiv ℝ (fun z ↦ Ring.inverse (z.1.2 n) * z.2.2.2 n) z₀ δz * V₀_orb n at hmul_outer
    have h0 : fderiv ℝ (fun _ : VertTangent N N₁ N₂ ×
        VertTangent N N₁ N₂ × VertTangent N N₁ N₂ ↦ V₀_orb n) z₀ = 0 := by simp
    rw [h0, zero_apply, Matrix.mul_zero, zero_add] at hmul_outer
    erw [htr, hmul_outer, hmul_inner]
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, add_comm]
  have hint_term (m : Fin N₁) (n : Fin N₂) :
      fderiv ℝ (fun z ↦
        (a m - b n)⁻¹ *
          Matrix.trace (vertDressedU U₀_orb z.1 m * vertDressedV V₀_orb z.1 n)) z₀ δz =
      (a m - b n)⁻¹ * Matrix.trace (
        (dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n -
          dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m) *
          rightCurrentPhi (Φ x) m ![δX x] +
        (dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m -
          dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n) *
          rightCurrentPsi (Ψ x) n ![δX x]) := by
    erw [fderiv_const_mul_apply' _ (matrixTraceRCLM.differentiableAt.comp z₀
        (differentiableAt_matrix_mul (hU_diff m) (hV_diff n))) δz,
      fderiv_matrix_trace_apply (differentiableAt_matrix_mul (hU_diff m) (hV_diff n)) δz,
      fderiv_matrix_mul_apply (hU_diff m) (hV_diff n) δz]
    have hUd : fderiv ℝ (fun z ↦ vertDressedU U₀_orb z.1 m) z₀ δz =
        rightCurrentPhi (Φ x) m ![δX x] * dressedU U₀_orb (Φ x) m -
          dressedU U₀_orb (Φ x) m * rightCurrentPhi (Φ x) m ![δX x] := by
      have hc : (fun z ↦ vertDressedU U₀_orb z.1 m) =
          (fun u ↦ vertDressedU U₀_orb u m) ∘ proj1 := rfl
      rw [hc]; erw [fderiv_comp z₀
        ((differentiableAt_matrixAdjointOrbit (Φ x m) (U₀_orb m)).comp u₀
          ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ ↦ Matrix (Fin N) (Fin N) ℂ) m).comp
            (ContinuousLinearMap.fst ℝ _ _)).differentiableAt)
        proj1.differentiableAt,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
      exact vertDeriv_dressedU U₀_orb (Φ x, Ψ x) m (δX x)
    have hVd : fderiv ℝ (fun z ↦ vertDressedV V₀_orb z.1 n) z₀ δz =
        rightCurrentPsi (Ψ x) n ![δX x] * dressedV V₀_orb (Ψ x) n -
          dressedV V₀_orb (Ψ x) n * rightCurrentPsi (Ψ x) n ![δX x] := by
      have hc : (fun z ↦ vertDressedV V₀_orb z.1 n) =
          (fun u ↦ vertDressedV V₀_orb u n) ∘ proj1 := rfl
      rw [hc]; erw [fderiv_comp z₀
        ((differentiableAt_matrixAdjointOrbit (Ψ x n) (V₀_orb n)).comp u₀
          ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ ↦ Matrix (Fin N) (Fin N) ℂ) n).comp
            (ContinuousLinearMap.snd ℝ _ _)).differentiableAt)
        proj1.differentiableAt,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
      exact vertDeriv_dressedV V₀_orb (Φ x, Ψ x) n (δX x)
    erw [hUd, hVd]
    simp only [z₀, u₀, vertDressedU_fieldConfig, vertDressedV_fieldConfig]
    congr 1
    let Um := dressedU U₀_orb (Φ x) m
    let Vn := dressedV V₀_orb (Ψ x) n
    let ξm := rightCurrentPhi (Φ x) m ![δX x]
    let ηn := rightCurrentPsi (Ψ x) n ![δX x]
    change Matrix.trace (Um * (ηn * Vn - Vn * ηn) + (ξm * Um - Um * ξm) * Vn) =
      Matrix.trace ((Um * Vn - Vn * Um) * ξm + (Vn * Um - Um * Vn) * ηn)
    rw [Matrix.trace_add, Matrix.trace_add, add_comm]
    congr 1
    · calc
        Matrix.trace ((ξm * Um - Um * ξm) * Vn)
            = Matrix.trace (ξm * (Um * Vn)) - Matrix.trace (Um * (ξm * Vn)) := by
              rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = Matrix.trace ((Um * Vn) * ξm) - Matrix.trace ((ξm * Vn) * Um) := by
              rw [Matrix.trace_mul_comm ξm (Um * Vn), Matrix.trace_mul_comm Um (ξm * Vn)]
        _ = Matrix.trace ((Um * Vn) * ξm) - Matrix.trace ((Vn * Um) * ξm) := by
              rw [Matrix.mul_assoc ξm Vn Um, Matrix.trace_mul_comm ξm (Vn * Um)]
        _ = Matrix.trace ((Um * Vn - Vn * Um) * ξm) := by rw [Matrix.sub_mul, Matrix.trace_sub]
    · calc
        Matrix.trace (Um * (ηn * Vn - Vn * ηn))
            = Matrix.trace ((Um * ηn) * Vn) - Matrix.trace ((Um * Vn) * ηn) := by
              rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = Matrix.trace (Vn * (Um * ηn)) - Matrix.trace ((Um * Vn) * ηn) := by
              rw [Matrix.trace_mul_comm (Um * ηn) Vn]
        _ = Matrix.trace ((Vn * Um - Um * Vn) * ηn) := by
              rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.trace_sub]
  have hs1_diff : DifferentiableAt ℝ
      (fun z ↦ ∑ m : Fin N₁, Matrix.trace (Ring.inverse (z.1.1 m) * z.2.1.1 m * U₀_orb m)) z₀ :=
    DifferentiableAt.fun_sum fun m _ ↦ hk1_diff m
  have hs2_diff : DifferentiableAt ℝ
      (fun z ↦ ∑ n : Fin N₂, Matrix.trace (Ring.inverse (z.1.2 n) * z.2.2.2 n * V₀_orb n)) z₀ :=
    DifferentiableAt.fun_sum fun n _ ↦ hk2_diff n
  have hint_m_diff (m : Fin N₁) : DifferentiableAt ℝ
      (fun z ↦ ∑ n : Fin N₂,
        (a m - b n)⁻¹ * Matrix.trace (vertDressedU U₀_orb z.1 m * vertDressedV V₀_orb z.1 n)) z₀ :=
    DifferentiableAt.fun_sum fun n _ ↦ hint_diff m n
  have hs3_diff : DifferentiableAt ℝ
      (fun z ↦ ∑ m : Fin N₁, ∑ n : Fin N₂,
        (a m - b n)⁻¹ * Matrix.trace (vertDressedU U₀_orb z.1 m * vertDressedV V₀_orb z.1 n)) z₀ :=
    DifferentiableAt.fun_sum fun m _ ↦ hint_m_diff m
  have hL_eval_1 :
      fderiv ℝ (fun z : VertTangent N N₁ N₂ × VertTangent N N₁ N₂ × VertTangent N N₁ N₂ ↦
        (∑ m : Fin N₁, Matrix.trace (Ring.inverse (z.1.1 m) * z.2.1.1 m * U₀_orb m)) -
        (∑ n : Fin N₂, Matrix.trace (Ring.inverse (z.1.2 n) * z.2.2.2 n * V₀_orb n)))
        z₀ δz =
      (∑ m : Fin N₁, Matrix.trace (-((Φ x m)⁻¹.1 * (δX x).1 m * (Φ x m)⁻¹.1) *
            partialEta (fun y ↦ (Φ y m).1) x * U₀_orb m +
          (Φ x m)⁻¹.1 * (partialEta δX x).1 m * U₀_orb m)) -
       (∑ n : Fin N₂, Matrix.trace (-((Ψ x n)⁻¹.1 * (δX x).2 n * (Ψ x n)⁻¹.1) *
            partialXi (fun y ↦ (Ψ y n).1) x * V₀_orb n +
          (Ψ x n)⁻¹.1 * (partialXi δX x).2 n * V₀_orb n)) :=
    (fderiv_sub_apply' hs1_diff hs2_diff δz).trans
      (congrArg₂ Sub.sub
        ((fderiv_sum_apply' Finset.univ (fun m _ ↦ hk1_diff m) δz).trans
          (Finset.sum_congr rfl fun m _ ↦ hk1_term m))
        ((fderiv_sum_apply' Finset.univ (fun n _ ↦ hk2_diff n) δz).trans
          (Finset.sum_congr rfl fun n _ ↦ hk2_term n)))
  have hL_eval_2 :
      fderiv ℝ (fun z : VertTangent N N₁ N₂ × VertTangent N N₁ N₂ × VertTangent N N₁ N₂ ↦
        ∑ m : Fin N₁, ∑ n : Fin N₂,
          (a m - b n)⁻¹ * Matrix.trace (vertDressedU U₀_orb z.1 m * vertDressedV V₀_orb z.1 n))
        z₀ δz =
      ∑ m : Fin N₁, ∑ n : Fin N₂, (a m - b n)⁻¹ * Matrix.trace (
        (dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n -
          dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m) *
          rightCurrentPhi (Φ x) m ![δX x] +
        (dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m -
          dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n) *
          rightCurrentPsi (Ψ x) n ![δX x]) :=
    (fderiv_sum_apply' Finset.univ (fun m _ ↦ hint_m_diff m) δz).trans
      (Finset.sum_congr rfl fun m _ ↦
        (fderiv_sum_apply' Finset.univ (fun n _ ↦ hint_diff m n) δz).trans
          (Finset.sum_congr rfl fun n _ ↦ hint_term m n))
  have hL_eval :
      fderiv ℝ (fun z : VertTangent N N₁ N₂ × VertTangent N N₁ N₂ × VertTangent N N₁ N₂ ↦
        (∑ m : Fin N₁, Matrix.trace (Ring.inverse (z.1.1 m) * z.2.1.1 m * U₀_orb m)) -
        (∑ n : Fin N₂, Matrix.trace (Ring.inverse (z.1.2 n) * z.2.2.2 n * V₀_orb n)) -
        (∑ m : Fin N₁, ∑ n : Fin N₂,
          (a m - b n)⁻¹ * Matrix.trace (vertDressedU U₀_orb z.1 m * vertDressedV V₀_orb z.1 n)))
        z₀ δz =
      ((∑ m : Fin N₁, Matrix.trace (-((Φ x m)⁻¹.1 * (δX x).1 m * (Φ x m)⁻¹.1) *
            partialEta (fun y ↦ (Φ y m).1) x * U₀_orb m +
          (Φ x m)⁻¹.1 * (partialEta δX x).1 m * U₀_orb m)) -
       (∑ n : Fin N₂, Matrix.trace (-((Ψ x n)⁻¹.1 * (δX x).2 n * (Ψ x n)⁻¹.1) *
            partialXi (fun y ↦ (Ψ y n).1) x * V₀_orb n +
          (Ψ x n)⁻¹.1 * (partialXi δX x).2 n * V₀_orb n))) -
      (∑ m : Fin N₁, ∑ n : Fin N₂, (a m - b n)⁻¹ * Matrix.trace (
        (dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n -
          dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m) *
          rightCurrentPhi (Φ x) m ![δX x] +
        (dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m -
          dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n) *
          rightCurrentPsi (Ψ x) n ![δX x])) :=
    (fderiv_sub_apply' (hs1_diff.sub hs2_diff) hs3_diff δz).trans
      (congrArg₂ Sub.sub hL_eval_1 hL_eval_2)
  rw [hL_eval]
  have hkin_phi (m : Fin N₁) :
      Matrix.trace (-((Φ x m)⁻¹.1 * (δX x).1 m * (Φ x m)⁻¹.1) *
          partialEta (fun y ↦ (Φ y m).1) x * U₀_orb m +
        (Φ x m)⁻¹.1 * (partialEta δX x).1 m * U₀_orb m) -
      Matrix.trace (-((Φ x m)⁻¹.1 * partialEta (fun y ↦ (Φ y m).1) x * (Φ x m)⁻¹.1) *
          (δX x).1 m * U₀_orb m +
        (Φ x m)⁻¹.1 * (partialEta δX x).1 m * U₀_orb m) =
      -Matrix.trace (partialEta (fun y ↦ dressedU U₀_orb (Φ y) m) x *
        rightCurrentPhi (Φ x) m ![δX x]) := by
    rw [hdEtaU m, rightCurrentPhi_apply]
    exact trace_kinetic_var_sub (Φ x m) (partialEta (fun y ↦ (Φ y m).1) x)
      ((δX x).1 m) ((partialEta δX x).1 m) (U₀_orb m)
  have hkin_psi (n : Fin N₂) :
      Matrix.trace (-((Ψ x n)⁻¹.1 * partialXi (fun y ↦ (Ψ y n).1) x * (Ψ x n)⁻¹.1) *
          (δX x).2 n * V₀_orb n +
        (Ψ x n)⁻¹.1 * (partialXi δX x).2 n * V₀_orb n) -
      Matrix.trace (-((Ψ x n)⁻¹.1 * (δX x).2 n * (Ψ x n)⁻¹.1) *
          partialXi (fun y ↦ (Ψ y n).1) x * V₀_orb n +
        (Ψ x n)⁻¹.1 * (partialXi δX x).2 n * V₀_orb n) =
      Matrix.trace (partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n) x *
        rightCurrentPsi (Ψ x) n ![δX x]) := by
    rw [hdXiV n, rightCurrentPsi_apply, ← neg_sub]
    have ht := trace_kinetic_var_sub (Ψ x n) (partialXi (fun y ↦ (Ψ y n).1) x)
      ((δX x).2 n) ((partialXi δX x).2 n) (V₀_orb n)
    rw [ht, neg_neg, dressedV_def]
    rfl
  have hS_phi :
      (∑ m : Fin N₁, Matrix.trace (-((Φ x m)⁻¹.1 * (δX x).1 m * (Φ x m)⁻¹.1) *
          partialEta (fun y ↦ (Φ y m).1) x * U₀_orb m +
        (Φ x m)⁻¹.1 * (partialEta δX x).1 m * U₀_orb m)) -
      (∑ m : Fin N₁, Matrix.trace (-((Φ x m)⁻¹.1 * partialEta (fun y ↦ (Φ y m).1) x *
          (Φ x m)⁻¹.1) * (δX x).1 m * U₀_orb m +
        (Φ x m)⁻¹.1 * (partialEta δX x).1 m * U₀_orb m)) =
      -∑ m : Fin N₁, Matrix.trace (partialEta (fun y ↦ dressedU U₀_orb (Φ y) m) x *
        rightCurrentPhi (Φ x) m ![δX x]) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ hkin_phi m
  have hS_psi :
      (∑ n : Fin N₂, Matrix.trace (-((Ψ x n)⁻¹.1 * partialXi (fun y ↦ (Ψ y n).1) x *
          (Ψ x n)⁻¹.1) * (δX x).2 n * V₀_orb n +
        (Ψ x n)⁻¹.1 * (partialXi δX x).2 n * V₀_orb n)) -
      (∑ n : Fin N₂, Matrix.trace (-((Ψ x n)⁻¹.1 * (δX x).2 n * (Ψ x n)⁻¹.1) *
          partialXi (fun y ↦ (Ψ y n).1) x * V₀_orb n +
        (Ψ x n)⁻¹.1 * (partialXi δX x).2 n * V₀_orb n)) =
      ∑ n : Fin N₂, Matrix.trace (partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n) x *
        rightCurrentPsi (Ψ x) n ![δX x]) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ hkin_psi n
  have hS_int :
      (∑ m : Fin N₁, ∑ n : Fin N₂, (a m - b n)⁻¹ * Matrix.trace (
        (dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n -
          dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m) *
          rightCurrentPhi (Φ x) m ![δX x] +
        (dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m -
          dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n) *
          rightCurrentPsi (Ψ x) n ![δX x])) =
      (∑ m : Fin N₁, ∑ n : Fin N₂, (a m - b n)⁻¹ *
        Matrix.trace ((dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n -
          dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m) *
          rightCurrentPhi (Φ x) m ![δX x])) -
      (∑ n : Fin N₂, ∑ m : Fin N₁, (b n - a m)⁻¹ *
        Matrix.trace ((dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m -
          dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n) *
          rightCurrentPsi (Ψ x) n ![δX x])) := by
    have hsplit :
        (∑ m : Fin N₁, ∑ n : Fin N₂, (a m - b n)⁻¹ * Matrix.trace (
          (dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n -
            dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m) *
            rightCurrentPhi (Φ x) m ![δX x] +
          (dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m -
            dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n) *
            rightCurrentPsi (Ψ x) n ![δX x])) =
        (∑ m : Fin N₁, ∑ n : Fin N₂, (a m - b n)⁻¹ *
          Matrix.trace ((dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n -
            dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m) *
            rightCurrentPhi (Φ x) m ![δX x])) +
        (∑ m : Fin N₁, ∑ n : Fin N₂, (a m - b n)⁻¹ *
          Matrix.trace ((dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m -
            dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n) *
            rightCurrentPsi (Ψ x) n ![δX x])) := by
      simp only [Matrix.trace_add, mul_add, Finset.sum_add_distrib]
    rw [hsplit, sub_eq_add_neg, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun m n ↦ (a m - b n)⁻¹ *
        Matrix.trace ((dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m -
          dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n) *
          rightCurrentPsi (Ψ x) n ![δX x])),
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← hab_inv m n, neg_mul, neg_neg]
  have hRHS :
      Matrix.trace (
        -(∑ m : Fin N₁,
            zmResU 0 a b
              (fun m' ↦ dressedU U₀_orb (Φ x) m')
              (fun n' ↦ dressedV V₀_orb (Ψ x) n')
              (fun m' ↦ partialEta (fun y ↦ dressedU U₀_orb (Φ y) m') x) m *
            rightCurrentPhi (Φ x) m ![δX x]) +
        (∑ n : Fin N₂,
            zmResV 0 a b
              (fun m' ↦ dressedU U₀_orb (Φ x) m')
              (fun n' ↦ dressedV V₀_orb (Ψ x) n')
              (fun n' ↦ partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n') x) n *
            rightCurrentPsi (Ψ x) n ![δX x])) =
      ((-∑ m : Fin N₁, Matrix.trace (partialEta (fun y ↦ dressedU U₀_orb (Φ y) m) x *
          rightCurrentPhi (Φ x) m ![δX x])) -
       (∑ m : Fin N₁, ∑ n : Fin N₂, (a m - b n)⁻¹ *
          Matrix.trace ((dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n -
            dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m) *
            rightCurrentPhi (Φ x) m ![δX x]))) +
      ((∑ n : Fin N₂, Matrix.trace (partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n) x *
          rightCurrentPsi (Ψ x) n ![δX x])) +
       (∑ n : Fin N₂, ∑ m : Fin N₁, (b n - a m)⁻¹ *
          Matrix.trace ((dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m -
            dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n) *
            rightCurrentPsi (Ψ x) n ![δX x]))) := by
    have hU_term (m : Fin N₁) :
        Matrix.trace (zmResU 0 a b (fun m' ↦ dressedU U₀_orb (Φ x) m')
            (fun n' ↦ dressedV V₀_orb (Ψ x) n')
            (fun m' ↦ partialEta (fun y ↦ dressedU U₀_orb (Φ y) m') x) m *
            rightCurrentPhi (Φ x) m ![δX x]) =
          Matrix.trace (partialEta (fun y ↦ dressedU U₀_orb (Φ y) m) x *
            rightCurrentPhi (Φ x) m ![δX x]) +
          ∑ n : Fin N₂, (a m - b n)⁻¹ * Matrix.trace
            ((dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n -
              dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m) *
              rightCurrentPhi (Φ x) m ![δX x]) := by
      rw [zmResU_def, zero_add, Matrix.add_mul, Matrix.trace_add]
      congr 1
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul,
        Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        ← mul_sub, ← Matrix.trace_sub, ← Matrix.sub_mul]
    have hV_term (n : Fin N₂) :
        Matrix.trace (zmResV 0 a b (fun m' ↦ dressedU U₀_orb (Φ x) m')
            (fun n' ↦ dressedV V₀_orb (Ψ x) n')
            (fun n' ↦ partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n') x) n *
            rightCurrentPsi (Ψ x) n ![δX x]) =
          Matrix.trace (partialXi (fun y ↦ dressedV V₀_orb (Ψ y) n) x *
            rightCurrentPsi (Ψ x) n ![δX x]) +
          ∑ m : Fin N₁, (b n - a m)⁻¹ * Matrix.trace
            ((dressedV V₀_orb (Ψ x) n * dressedU U₀_orb (Φ x) m -
              dressedU U₀_orb (Φ x) m * dressedV V₀_orb (Ψ x) n) *
              rightCurrentPsi (Ψ x) n ![δX x]) := by
      rw [zmResV_def, zero_add, Matrix.add_mul, Matrix.trace_add]
      congr 1
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul,
        Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        ← mul_sub, ← Matrix.trace_sub, ← Matrix.sub_mul]
    rw [Matrix.trace_add, Matrix.trace_neg, Matrix.trace_sum, Matrix.trace_sum]
    simp only [hU_term, hV_term, Finset.sum_add_distrib]
    ring
  rw [hRHS, hS_int]
  linear_combination hS_phi + hS_psi

/-- Trace dual linear functional $\nu_C(X) = \mathrm{Tr}(C X)$ on $\mathfrak{gl}_N(\mathbb{C})$. -/
def traceDualFunctional {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) :
    Module.Dual ℂ (Matrix (Fin N) (Fin N) ℂ) where
  toFun X := Matrix.trace (C * X)
  map_add' X Y := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul]

@[simp, grind =]
theorem traceDualFunctional_apply {N : ℕ} (C X : Matrix (Fin N) (Fin N) ℂ) :
    traceDualFunctional C X = Matrix.trace (C * X) := rfl

/-- Pullback of the Kirillov–Kostant–Souriau symplectic form to $GL_N(\mathbb{C})$ at $g$:
the left-invariant 2-form $-\mathrm{Tr}\big((g^{-1}\delta g \wedge g^{-1}\delta g) C\big)$. -/
def kksPullbackTwoForm {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ [⋀^Fin 2]→L[ℝ] ℂ :=
  -matrixTraceRCLM.compContinuousAlternatingMap
    ((matrixMulRightCLM C).compContinuousAlternatingMap
      (ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (groupMaurerCartan g) (groupMaurerCartan g)))

@[simp, grind =]
theorem kksPullbackTwoForm_apply {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) (v : Fin 2 → Matrix (Fin N) (Fin N) ℂ) :
    kksPullbackTwoForm g C v =
      -Matrix.trace (ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (groupMaurerCartan g) (groupMaurerCartan g) v * C) := rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Kirillov–Kostant–Souriau orbit pullback**: evaluating
$-\mathrm{Tr}\big((g^{-1}\delta g \wedge g^{-1}\delta g) C\big)$ on left-invariant tangent vectors
$(g\xi, g\eta)$ at $g \in GL_N(\mathbb{C})$ recovers the Kirillov–Kostant–Souriau form
`Module.Dual.kksForm (traceDualFunctional (-C))` on $\mathfrak{gl}_N(\mathbb{C}) /
\mathfrak{g}_{-C}$. -/
theorem multisymplecticForm_kks_pullback {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C ξ η : Matrix (Fin N) (Fin N) ℂ) :
    kksPullbackTwoForm g C ![g.1 * ξ, g.1 * η] =
      Module.Dual.kksForm (traceDualFunctional (-C))
        (Submodule.Quotient.mk ξ) (Submodule.Quotient.mk η) := by
  have hmc1 : groupMaurerCartan g ![g.1 * ξ] = ξ := by
    simp [groupMaurerCartan_apply, ← Matrix.mul_assoc]
  have hmc2 : groupMaurerCartan g ![g.1 * η] = η := by
    simp [groupMaurerCartan_apply, ← Matrix.mul_assoc]
  have hpw :
      ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (groupMaurerCartan g) (groupMaurerCartan g) ![g.1 * ξ, g.1 * η] = ξ * η - η * ξ := by
    erw [ContinuousAlternatingMap.pairedWedge_apply_one_one]; simp [hmc1, hmc2]
  rw [kksPullbackTwoForm_apply, hpw, Module.Dual.kksForm_mk, traceDualFunctional_apply]
  simp only [Ring.lie_def, Matrix.neg_mul, Matrix.trace_neg]
  congr 1; exact Matrix.trace_mul_comm (ξ * η - η * ξ) C

end Multisymplectic

/-! ### 3. Covariant Poisson Bracket, Matrix Contractions, and Lax Hamiltonian Vector Fields -/

section CovariantPoisson

/-- A horizontal 1-form $F$ is *Hamiltonian* with respect to
$\Omega$ (`multisymplecticForm U₀_orb V₀_orb`) with Hamiltonian vector field $X_F$ if
$\delta F = X_F \lrcorner \Omega$ at all group-valued field configurations
(`\eqref{Ham vec field}`). -/
def IsHamiltonianForm {N N₁ N₂ : ℕ}
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (F : BicomplexForm N N₁ N₂ 0 1)
    (X_F : VertTangent N N₁ N₂ → VertTangent N N₁ N₂) : Prop :=
  ∀ (x : Worldsheet) (cfg : FieldConfig N N₁ N₂),
    vertDeriv F x (fieldConfigToMatrix cfg) =
      vertInteriorProd X_F (multisymplecticForm U₀_orb V₀_orb) x
        (fieldConfigToMatrix cfg)

/-- Covariant Poisson bracket $\{F, G\} = - X_F \lrcorner \delta G$ of Hamiltonian horizontal
1-forms (`\eqref{cov PB def}` with $q = 1$). -/
def covariantPoissonBracket {N N₁ N₂ : ℕ}
    (X_F : VertTangent N N₁ N₂ → VertTangent N N₁ N₂)
    (G : BicomplexForm N N₁ N₂ 0 1) :
    BicomplexForm N N₁ N₂ 0 1 :=
  fun x u ↦ (-1 : ℝ) • vertInteriorProd X_F (vertDeriv G) x u

/-- **Well-definedness of the covariant Poisson bracket**: $\{F, G\}$ is independent of the choice
of Hamiltonian vector fields $X_F, X_G$ even when $\Omega$ has a nontrivial kernel. -/
theorem covariantPoissonBracket_wellDefined {N N₁ N₂ : ℕ}
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {F G : BicomplexForm N N₁ N₂ 0 1}
    {X_F X_F' X_G X_G' : VertTangent N N₁ N₂ → VertTangent N N₁ N₂}
    (hF : IsHamiltonianForm U₀_orb V₀_orb F X_F) (hF' : IsHamiltonianForm U₀_orb V₀_orb F X_F')
    (hG : IsHamiltonianForm U₀_orb V₀_orb G X_G) (hG' : IsHamiltonianForm U₀_orb V₀_orb G X_G')
    (x : Worldsheet) (cfg : FieldConfig N N₁ N₂) :
    covariantPoissonBracket X_F G x (fieldConfigToMatrix cfg) =
      covariantPoissonBracket X_F' G x (fieldConfigToMatrix cfg) ∧
    covariantPoissonBracket X_F G x (fieldConfigToMatrix cfg) =
      (-1 : ℝ) • vertInteriorProd X_F' (vertInteriorProd X_G'
        (multisymplecticForm U₀_orb V₀_orb)) x (fieldConfigToMatrix cfg) := by
  let u := fieldConfigToMatrix cfg
  have h1 : vertInteriorProd X_F (vertDeriv G) x u = vertInteriorProd X_F' (vertDeriv G) x u := by
    calc vertInteriorProd X_F (vertDeriv G) x u
        = vertInteriorProd X_F (vertInteriorProd X_G
            (multisymplecticForm U₀_orb V₀_orb)) x u := by
          ext v w; simp only [vertInteriorProd_apply]; dsimp only [u]; rw [hG x cfg]; rfl
      _ = (-vertInteriorProd X_G (vertInteriorProd X_F
            (multisymplecticForm U₀_orb V₀_orb))) x u := by rw [vertInteriorProd_anticomm]
      _ = -vertInteriorProd X_G (vertDeriv F) x u := by
          ext v w; simp only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
            vertInteriorProd_apply]; dsimp only [u]; rw [hF x cfg]; rfl
      _ = -vertInteriorProd X_G (vertInteriorProd X_F'
            (multisymplecticForm U₀_orb V₀_orb)) x u := by
          ext v w; simp only [ContinuousAlternatingMap.neg_apply, vertInteriorProd_apply]
          dsimp only [u]; rw [hF' x cfg]; rfl
      _ = vertInteriorProd X_F' (vertInteriorProd X_G
            (multisymplecticForm U₀_orb V₀_orb)) x u := by
          have ha := congrFun (congrFun (vertInteriorProd_anticomm X_G X_F'
            (multisymplecticForm U₀_orb V₀_orb)) x) u
          rw [ha, Pi.neg_apply, Pi.neg_apply, neg_neg]
      _ = vertInteriorProd X_F' (vertDeriv G) x u := by
          ext v w; simp only [vertInteriorProd_apply]; dsimp only [u]; rw [hG x cfg]; rfl
  have h2 : vertInteriorProd X_F' (vertDeriv G) x u =
      vertInteriorProd X_F' (vertInteriorProd X_G' (multisymplecticForm U₀_orb V₀_orb)) x u := by
    ext v w; simp only [vertInteriorProd_apply]; dsimp only [u]; rw [hG' x cfg]; rfl
  exact ⟨by simp [covariantPoissonBracket, u, h1], by simp [covariantPoissonBracket, u, h1, h2]⟩

/-- Matrix vector field $V_{ij}(M) = E_{ji} M$. -/
def matrixRowSwapVF {N : ℕ} (i j : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ := Matrix.single j i (1 : ℂ) * M

@[simp, grind =]
theorem matrixRowSwapVF_apply {N : ℕ} (i j p q : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) :
    matrixRowSwapVF i j M p q = if p = j then M i q else 0 := by
  rw [matrixRowSwapVF, Matrix.mul_apply, Finset.sum_eq_single i]
  · by_cases hpj : p = j <;> simp [Matrix.single, hpj, Ne.symm]
  · intro r _ hri; simp [Matrix.single, Ne.symm hri]
  · simp

/-- Maurer–Cartan 1-form $M^{-1}\delta M$ extended to ambient matrices via `Ring.inverse`. -/
def matrixMaurerCartan {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Matrix (Fin N) (Fin N) ℂ)
    (Matrix (Fin N) (Fin N) ℂ) (0 : Fin 1) (matrixMulBL (Ring.inverse M))

@[simp, grind =]
theorem matrixMaurerCartan_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin 1 → Matrix (Fin N) (Fin N) ℂ) :
    matrixMaurerCartan M v = Ring.inverse M * v 0 := rfl

/-- Left-invariant Maurer–Cartan 2-form $\mathrm{Tr}\big((M^{-1}\delta M \wedge M^{-1}\delta M)
C\big)$. -/
def matrixMCTwoForm {N : ℕ} (C M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ [⋀^Fin 2]→L[ℝ] ℂ :=
  matrixTraceRCLM.compContinuousAlternatingMap
    ((matrixMulRightCLM C).compContinuousAlternatingMap
      (ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (matrixMaurerCartan M) (matrixMaurerCartan M)))

@[simp, grind =]
theorem matrixMCTwoForm_apply {N : ℕ} (C M : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin 2 → Matrix (Fin N) (Fin N) ℂ) :
    matrixMCTwoForm C M v =
      Matrix.trace (ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (matrixMaurerCartan M) (matrixMaurerCartan M) v * C) := rfl

private lemma trace_single_mul_eq_apply {N : ℕ} (i j : Fin N) (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (Matrix.single j i (1 : ℂ) * A) = A i j := by
  simp only [Matrix.trace, Matrix.diag]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [Matrix.single]
    · intro r _ hri; simp [Matrix.single, Ne.symm hri]
    · simp
  · intro r _ hrj
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun s _ ↦ by simp [Matrix.single, Ne.symm hrj]
  · simp

/-- **First matrix contraction identity** (`\eqref{identity1}`):
$$V_{ij} \lrcorner \mathrm{Tr}\big((M^{-1}\delta M \wedge M^{-1}\delta M) C\big)
  = \delta(M C M^{-1})_{ij}.$$ -/
theorem vertInteriorProd_maurerCartanTwoForm {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) ℂ) (C : Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) :
    (matrixMCTwoForm C g.1).curryLeft (matrixRowSwapVF i j g.1) =
      extDeriv (fun M' ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Matrix (Fin N) (Fin N) ℂ)
        (Fin 0) (matrixAdjointOrbit M' C i j)) g.1 := by
  ext v
  have hv : v = ![v 0] := by funext k; fin_cases k; rfl
  rw [hv]
  have hfent := fderiv_matrix_entry_apply (differentiableAt_matrixAdjointOrbit g C) i j (v 0)
  have hrhs :
      (extDeriv (fun M' ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Matrix (Fin N) (Fin N) ℂ)
        (Fin 0) (matrixAdjointOrbit M' C i j)) g.1) ![v 0] =
      fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' C) g.1 (v 0) i j := by
    erw [extDeriv_constOfIsEmpty]; exact hfent
  have hlhs : ((matrixMCTwoForm C g.1).curryLeft (matrixRowSwapVF i j g.1)) ![v 0] =
      matrixMCTwoForm C g.1 ![matrixRowSwapVF i j g.1, v 0] := rfl
  rw [hlhs, hrhs, fderiv_matrixAdjointOrbit_apply g C (v 0)]
  have hmc_v : matrixMaurerCartan g.1 ![v 0] = (g⁻¹).1 * v 0 := by simp
  have hmc_vf : matrixMaurerCartan g.1 ![matrixRowSwapVF i j g.1] =
      (g⁻¹).1 * Matrix.single j i (1 : ℂ) * g.1 := by
    simp [matrixRowSwapVF, Matrix.mul_assoc]
  have hpw :
      ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (matrixMaurerCartan g.1) (matrixMaurerCartan g.1) ![matrixRowSwapVF i j g.1, v 0] =
      ((g⁻¹).1 * Matrix.single j i (1 : ℂ) * g.1) * ((g⁻¹).1 * v 0) -
        ((g⁻¹).1 * v 0) * ((g⁻¹).1 * Matrix.single j i (1 : ℂ) * g.1) := by
    erw [ContinuousAlternatingMap.pairedWedge_apply_one_one]; simp [hmc_vf, hmc_v]
  rw [matrixMCTwoForm_apply, hpw, Matrix.sub_mul, Matrix.trace_sub]
  have ht1 :
      Matrix.trace ((g⁻¹).1 * Matrix.single j i (1 : ℂ) * g.1 * ((g⁻¹).1 * v 0) * C) =
        (v 0 * (g⁻¹).1 * adjointOrbit g C) i j := by
    have hunit : g.1 * (g⁻¹).1 = 1 := Units.mul_inv g
    have hunit2 : (g⁻¹).1 * g.1 = 1 := Units.inv_mul g
    calc Matrix.trace ((g⁻¹).1 * Matrix.single j i (1 : ℂ) * g.1 * ((g⁻¹).1 * v 0) * C)
        = Matrix.trace ((g⁻¹).1 * (Matrix.single j i (1 : ℂ) * v 0 * C)) := by
          congr 1
          calc (g⁻¹).1 * Matrix.single j i (1 : ℂ) * g.1 * ((g⁻¹).1 * v 0) * C
              = (g⁻¹).1 * Matrix.single j i (1 : ℂ) * (g.1 * (g⁻¹).1) * v 0 * C := by
                simp [Matrix.mul_assoc]
            _ = (g⁻¹).1 * (Matrix.single j i (1 : ℂ) * v 0 * C) := by
                rw [hunit]; simp [Matrix.mul_assoc]
      _ = Matrix.trace ((Matrix.single j i (1 : ℂ) * v 0 * C) * (g⁻¹).1) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Matrix.single j i (1 : ℂ) * (v 0 * C * (g⁻¹).1)) := by
          simp [Matrix.mul_assoc]
      _ = (v 0 * C * (g⁻¹).1) i j := trace_single_mul_eq_apply i j _
      _ = (v 0 * (g⁻¹).1 * adjointOrbit g C) i j := by
          have hmat : v 0 * C * (g⁻¹).1 = v 0 * (g⁻¹).1 * adjointOrbit g C := by
            calc v 0 * C * (g⁻¹).1
                = v 0 * ((g⁻¹).1 * g.1) * C * (g⁻¹).1 := by rw [hunit2, Matrix.mul_one]
              _ = v 0 * (g⁻¹).1 * adjointOrbit g C := by simp [adjointOrbit_def, Matrix.mul_assoc]
          rw [hmat]
  have ht2 :
      Matrix.trace ((g⁻¹).1 * v 0 * ((g⁻¹).1 * Matrix.single j i (1 : ℂ) * g.1) * C) =
        (adjointOrbit g C * (v 0 * (g⁻¹).1)) i j := by
    calc Matrix.trace ((g⁻¹).1 * v 0 * ((g⁻¹).1 * Matrix.single j i (1 : ℂ) * g.1) * C)
        = Matrix.trace (((g⁻¹).1 * v 0 * (g⁻¹).1) * (Matrix.single j i (1 : ℂ) * (g.1 * C))) := by
          simp [Matrix.mul_assoc]
      _ = Matrix.trace ((Matrix.single j i (1 : ℂ) * (g.1 * C)) * ((g⁻¹).1 * v 0 * (g⁻¹).1)) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Matrix.single j i (1 : ℂ) * (adjointOrbit g C * (v 0 * (g⁻¹).1))) := by
          simp [adjointOrbit_def, Matrix.mul_assoc]
      _ = (adjointOrbit g C * (v 0 * (g⁻¹).1)) i j := trace_single_mul_eq_apply i j _
  rw [ht1, ht2, Matrix.sub_apply]

/-- **Second matrix contraction identity** (`\eqref{identity2}`):
$$V_{ij} \lrcorner \delta(M C M^{-1})_{kl}
  = \delta_{jk} (M C M^{-1})_{il} - \delta_{il} (M C M^{-1})_{kj}.$$ -/
theorem vertInteriorProd_adjointOrbit {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) ℂ) (C : Matrix (Fin N) (Fin N) ℂ)
    (i j k l : Fin N) :
    (extDeriv (fun M' ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Matrix (Fin N) (Fin N) ℂ)
        (Fin 0) (matrixAdjointOrbit M' C k l)) g.1).curryLeft
        (matrixRowSwapVF i j g.1) ![] =
      (if j = k then adjointOrbit g C i l else 0) -
        (if i = l then adjointOrbit g C k j else 0) := by
  have hfent := fderiv_matrix_entry_apply (differentiableAt_matrixAdjointOrbit g C) k l
    (matrixRowSwapVF i j g.1)
  have hlhs :
      (extDeriv (fun M' ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Matrix (Fin N) (Fin N) ℂ)
          (Fin 0) (matrixAdjointOrbit M' C k l)) g.1).curryLeft
          (matrixRowSwapVF i j g.1) ![] =
        fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' C) g.1 (matrixRowSwapVF i j g.1) k l := by
    erw [ContinuousAlternatingMap.curryLeft_apply_apply, extDeriv_constOfIsEmpty]; exact hfent
  rw [hlhs, fderiv_matrixAdjointOrbit_apply g C _]
  have hvf : matrixRowSwapVF i j g.1 * (g⁻¹).1 = Matrix.single j i (1 : ℂ) := by
    rw [matrixRowSwapVF, Matrix.mul_assoc, Units.mul_inv g, Matrix.mul_one]
  rw [hvf, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  · rw [Finset.sum_eq_single i]
    · by_cases hjk : j = k <;> simp [Matrix.single, hjk]
    · intro r _ hri; simp [Matrix.single, Ne.symm hri]
    · simp
  · rw [Finset.sum_eq_single j]
    · by_cases hil : i = l <;> simp [Matrix.single, hil]
    · intro r _ hrj; simp [Matrix.single, Ne.symm hrj]
    · simp

/-- Matrix entry $\mathcal{L}_{ij}(z)$ of the Zakharov–Shabat Lax 1-form in the gauge
$U_0 = V_0 = 0$, viewed as a horizontal 1-form (`(0, 1)`-form in the variational bicomplex). -/
def laxEntryForm {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (z : ℂ) : BicomplexForm N N₁ N₂ 0 1 :=
  fun _ u ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (VertTangent N N₁ N₂) (Fin 0)
    (laxEta 0 b (fun n ↦ vertDressedV V₀_orb u n) z i j • horizDEta +
     laxXi 0 a (fun m ↦ vertDressedU U₀_orb u m) z i j • horizDXi)

@[simp, grind =]
theorem laxEntryForm_fieldConfig_apply {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (z : ℂ) (x : Worldsheet) (cfg : FieldConfig N N₁ N₂) :
    laxEntryForm a b U₀_orb V₀_orb i j z x (fieldConfigToMatrix cfg) ![] =
      laxEta 0 b (dressedV V₀_orb cfg.2) z i j • horizDEta +
      laxXi 0 a (dressedU U₀_orb cfg.1) z i j • horizDXi := by
  simp [laxEntryForm]

/-- Hamiltonian vertical vector field $X_{ij}(z)$ associated to the $(i, j)$ entry of the
Zakharov–Shabat Lax 1-form:
$$X_{ij}(z) = \sum_{m=1}^{N_1} \sum_{\beta=1}^N \frac{\phi_{m, i\beta}}{z - a_m}
    \frac{\partial}{\partial \phi_{m, j\beta}}
  + \sum_{n=1}^{N_2} \sum_{\beta=1}^N \frac{\psi_{n, i\beta}}{z - b_n}
    \frac{\partial}{\partial \psi_{n, j\beta}}.$$ -/
def laxHamVectorField {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (i j : Fin N) (z : ℂ) (u : VertTangent N N₁ N₂) : VertTangent N N₁ N₂ :=
  (fun m ↦ (z - a m)⁻¹ • matrixRowSwapVF i j (u.1 m),
   fun n ↦ (z - b n)⁻¹ • matrixRowSwapVF i j (u.2 n))

/-- Definitional unfolding of `laxHamVectorField`. -/
theorem laxHamVectorField_def {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (i j : Fin N) (z : ℂ) (u : VertTangent N N₁ N₂) :
    laxHamVectorField a b i j z u =
      (fun m ↦ (z - a m)⁻¹ • matrixRowSwapVF i j (u.1 m),
       fun n ↦ (z - b n)⁻¹ • matrixRowSwapVF i j (u.2 n)) := rfl

@[simp, grind =]
theorem laxHamVectorField_fst {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (i j : Fin N) (z : ℂ) (u : VertTangent N N₁ N₂) (m : Fin N₁) :
    (laxHamVectorField a b i j z u).1 m = (z - a m)⁻¹ • matrixRowSwapVF i j (u.1 m) := rfl

@[simp, grind =]
theorem laxHamVectorField_snd {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (i j : Fin N) (z : ℂ) (u : VertTangent N N₁ N₂) (n : Fin N₂) :
    (laxHamVectorField a b i j z u).2 n = (z - b n)⁻¹ • matrixRowSwapVF i j (u.2 n) := rfl

/-- Every matrix entry $\mathcal{L}_{ij}(z)$ of the Zakharov–Shabat Lax 1-form is a Hamiltonian
horizontal 1-form with Hamiltonian vector field $X_{ij}(z)$:
$\delta \mathcal{L}_{ij}(z) = X_{ij}(z) \lrcorner \Omega$. -/
theorem isHamiltonianForm_laxEntry {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (z : ℂ) :
    IsHamiltonianForm U₀_orb V₀_orb
      (laxEntryForm a b U₀_orb V₀_orb i j z)
      (laxHamVectorField a b i j z) := by
  intro x cfg
  ext v w
  have hv : v = ![v 0] := by funext k; fin_cases k; rfl
  rw [hv]
  let projM (m : Fin N₁) : VertTangent N N₁ N₂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Matrix (Fin N) (Fin N) ℂ) m).comp
      (ContinuousLinearMap.fst ℝ _ _)
  let projN (n : Fin N₂) : VertTangent N N₁ N₂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Matrix (Fin N) (Fin N) ℂ) n).comp
      (ContinuousLinearMap.snd ℝ _ _)
  have hU_entry_diff (m : Fin N₁) :
      DifferentiableAt ℝ (fun u ↦ vertDressedU U₀_orb u m i j) (fieldConfigToMatrix cfg) := by
    change DifferentiableAt ℝ
      ((matrixEntryRCLM i j ∘ fun M' ↦ matrixAdjointOrbit M' (U₀_orb m)) ∘ projM m)
      (fieldConfigToMatrix cfg)
    exact ((matrixEntryRCLM i j).differentiableAt.comp (cfg.1 m).1
      (differentiableAt_matrixAdjointOrbit (cfg.1 m) (U₀_orb m))).comp
      (fieldConfigToMatrix cfg) (projM m).differentiableAt
  have hV_entry_diff (n : Fin N₂) :
      DifferentiableAt ℝ (fun u ↦ vertDressedV V₀_orb u n i j) (fieldConfigToMatrix cfg) := by
    change DifferentiableAt ℝ
      ((matrixEntryRCLM i j ∘ fun M' ↦ matrixAdjointOrbit M' (V₀_orb n)) ∘ projN n)
      (fieldConfigToMatrix cfg)
    exact ((matrixEntryRCLM i j).differentiableAt.comp (cfg.2 n).1
      (differentiableAt_matrixAdjointOrbit (cfg.2 n) (V₀_orb n))).comp
      (fieldConfigToMatrix cfg) (projN n).differentiableAt
  have hL_fn : (fun u ↦ laxEntryForm a b U₀_orb V₀_orb i j z x u ![] w) = fun u ↦
      (-∑ n : Fin N₂, (z - b n)⁻¹ * vertDressedV V₀_orb u n i j) * horizDEta w +
      (-∑ m : Fin N₁, (z - a m)⁻¹ * vertDressedU U₀_orb u m i j) * horizDXi w := by
    ext u
    have hsumV :
        (-0 - ∑ n : Fin N₂, (z - b n)⁻¹ * vertDressedV V₀_orb u n i j) =
          -∑ n : Fin N₂, (z - b n)⁻¹ * vertDressedV V₀_orb u n i j := by
      rw [neg_zero, zero_sub]
    have hsumU :
        (-0 - ∑ m : Fin N₁, (z - a m)⁻¹ * vertDressedU U₀_orb u m i j) =
          -∑ m : Fin N₁, (z - a m)⁻¹ * vertDressedU U₀_orb u m i j := by
      rw [neg_zero, zero_sub]
    simp only [laxEntryForm, laxEta_apply, laxXi_apply,
      ContinuousAlternatingMap.constOfIsEmpty_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      Matrix.zero_apply, horizDEta_apply, horizDXi_apply]
    rw [hsumV, hsumU]
  have hd_entry :
      vertDeriv (laxEntryForm a b U₀_orb V₀_orb i j z) x (fieldConfigToMatrix cfg) ![v 0] w =
        fderiv ℝ (fun u ↦ laxEntryForm a b U₀_orb V₀_orb i j z x u ![] w)
          (fieldConfigToMatrix cfg) (v 0) := by
    have hdiff_form : DifferentiableAt ℝ
        (fun u ↦ laxEta 0 b (fun n ↦ vertDressedV V₀_orb u n) z i j • horizDEta +
         laxXi 0 a (fun m ↦ vertDressedU U₀_orb u m) z i j • horizDXi)
        (fieldConfigToMatrix cfg) := by
      have heq :
          (fun u ↦ laxEta 0 b (fun n ↦ vertDressedV V₀_orb u n) z i j • horizDEta +
            laxXi 0 a (fun m ↦ vertDressedU U₀_orb u m) z i j • horizDXi) =
          fun u ↦
            (-∑ n : Fin N₂, (z - b n)⁻¹ * vertDressedV V₀_orb u n i j) • horizDEta +
            (-∑ m : Fin N₁, (z - a m)⁻¹ * vertDressedU U₀_orb u m i j) • horizDXi := by
        ext u; simp [laxEta_apply, laxXi_apply]
      rw [heq]
      exact
        ((DifferentiableAt.fun_sum fun n _ ↦ (hV_entry_diff n).const_mul _).neg.smul_const _).add
          ((DifferentiableAt.fun_sum fun m _ ↦ (hU_entry_diff m).const_mul _).neg.smul_const _)
    have hev := ((ContinuousAlternatingMap.apply ℝ Worldsheet ℂ w).hasFDerivAt.comp
      (fieldConfigToMatrix cfg) hdiff_form.hasFDerivAt).fderiv
    rw [vertDeriv_apply]
    erw [extDeriv_constOfIsEmpty]
    exact (DFunLike.congr_fun hev (v 0)).symm
  rw [hd_entry, hL_fn]
  have hsV : DifferentiableAt ℝ
      (fun u ↦ -∑ n : Fin N₂, (z - b n)⁻¹ * vertDressedV V₀_orb u n i j)
      (fieldConfigToMatrix cfg) :=
    (DifferentiableAt.fun_sum fun n _ ↦ (hV_entry_diff n).const_mul _).neg
  have hsU : DifferentiableAt ℝ
      (fun u ↦ -∑ m : Fin N₁, (z - a m)⁻¹ * vertDressedU U₀_orb u m i j)
      (fieldConfigToMatrix cfg) :=
    (DifferentiableAt.fun_sum fun m _ ↦ (hU_entry_diff m).const_mul _).neg
  have hprojU_d (m : Fin N₁) :
      fderiv ℝ (fun u ↦ vertDressedU U₀_orb u m i j) (fieldConfigToMatrix cfg) (v 0) =
        fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (U₀_orb m) i j) (cfg.1 m).1 ((v 0).1 m) := by
    have hc : (fun u ↦ vertDressedU U₀_orb u m i j) =
        (fun M' ↦ matrixAdjointOrbit M' (U₀_orb m) i j) ∘ projM m := rfl
    rw [hc]
    erw [fderiv_comp (fieldConfigToMatrix cfg)
      ((matrixEntryRCLM i j).differentiableAt.comp _
        (differentiableAt_matrixAdjointOrbit (cfg.1 m) (U₀_orb m)))
      (projM m).differentiableAt,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
    rfl
  have hprojV_d (n : Fin N₂) :
      fderiv ℝ (fun u ↦ vertDressedV V₀_orb u n i j) (fieldConfigToMatrix cfg) (v 0) =
        fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (V₀_orb n) i j) (cfg.2 n).1 ((v 0).2 n) := by
    have hc : (fun u ↦ vertDressedV V₀_orb u n i j) =
        (fun M' ↦ matrixAdjointOrbit M' (V₀_orb n) i j) ∘ projN n := rfl
    rw [hc]
    erw [fderiv_comp (fieldConfigToMatrix cfg)
      ((matrixEntryRCLM i j).differentiableAt.comp _
        (differentiableAt_matrixAdjointOrbit (cfg.2 n) (V₀_orb n)))
      (projN n).differentiableAt,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
    rfl
  have hL_eval :
      fderiv ℝ
        (fun u ↦
          (-∑ n : Fin N₂, (z - b n)⁻¹ * vertDressedV V₀_orb u n i j) * horizDEta w +
          (-∑ m : Fin N₁, (z - a m)⁻¹ * vertDressedU U₀_orb u m i j) * horizDXi w)
        (fieldConfigToMatrix cfg) (v 0) =
      (-(∑ n : Fin N₂, (z - b n)⁻¹ *
          fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (V₀_orb n) i j) (cfg.2 n).1 ((v 0).2 n))) *
        horizDEta w +
      (-(∑ m : Fin N₁, (z - a m)⁻¹ *
          fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (U₀_orb m) i j) (cfg.1 m).1 ((v 0).1 m))) *
        horizDXi w :=
    (fderiv_add_apply' (hsV.mul_const _) (hsU.mul_const _) (v 0)).trans
      (congrArg₂ (· + ·)
        ((fderiv_mul_const_apply' hsV _ (v 0)).trans
          (congrArg (· * horizDEta w)
            ((fderiv_neg_apply' (v 0)).trans
              (congrArg Neg.neg
                ((fderiv_sum_apply' Finset.univ (fun n _ ↦ (hV_entry_diff n).const_mul _)
                  (v 0)).trans
                  (Finset.sum_congr rfl fun n _ ↦
                    (fderiv_const_mul_apply' _ (hV_entry_diff n) (v 0)).trans
                      (congrArg ((z - b n)⁻¹ * ·) (hprojV_d n))))))))
        ((fderiv_mul_const_apply' hsU _ (v 0)).trans
          (congrArg (· * horizDXi w)
            ((fderiv_neg_apply' (v 0)).trans
              (congrArg Neg.neg
                ((fderiv_sum_apply' Finset.univ (fun m _ ↦ (hU_entry_diff m).const_mul _)
                  (v 0)).trans
                  (Finset.sum_congr rfl fun m _ ↦
                    (fderiv_const_mul_apply' _ (hU_entry_diff m) (v 0)).trans
                      (congrArg ((z - a m)⁻¹ * ·) (hprojU_d m)))))))))
  rw [hL_eval, vertInteriorProd_apply, multisymplecticForm_fieldConfig_apply]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [add_comm]
  congr 1
  · rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmc_eq :
        ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
          (maurerCartanPhi cfg.1 m) (maurerCartanPhi cfg.1 m)
          ![laxHamVectorField a b i j z (fieldConfigToMatrix cfg), v 0] =
        (z - a m)⁻¹ • ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
          (matrixMaurerCartan (cfg.1 m).1) (matrixMaurerCartan (cfg.1 m).1)
          ![matrixRowSwapVF i j (cfg.1 m).1, (v 0).1 m] := by
      erw [ContinuousAlternatingMap.pairedWedge_apply_one_one,
        ContinuousAlternatingMap.pairedWedge_apply_one_one]
      simp [maurerCartanPhi_apply, smul_sub]
    rw [hmc_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hid1 := DFunLike.congr_fun
      (vertInteriorProd_maurerCartanTwoForm (cfg.1 m) (U₀_orb m) i j) ![(v 0).1 m]
    have hid1_lhs :
        ((matrixMCTwoForm (U₀_orb m) (cfg.1 m).1).curryLeft (matrixRowSwapVF i j (cfg.1 m).1))
          ![(v 0).1 m] =
        Matrix.trace (ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
          (matrixMaurerCartan (cfg.1 m).1) (matrixMaurerCartan (cfg.1 m).1)
          ![matrixRowSwapVF i j (cfg.1 m).1, (v 0).1 m] * U₀_orb m) := rfl
    have hid1_rhs :
        (extDeriv (fun M' ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Matrix (Fin N) (Fin N) ℂ)
          (Fin 0) (matrixAdjointOrbit M' (U₀_orb m) i j)) (cfg.1 m).1) ![(v 0).1 m] =
        fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (U₀_orb m) i j) (cfg.1 m).1 ((v 0).1 m) := by
      erw [extDeriv_constOfIsEmpty]; rfl
    rw [hid1_lhs, hid1_rhs] at hid1
    rw [hid1]
  · rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hmc_eq :
        ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
          (maurerCartanPsi cfg.2 n) (maurerCartanPsi cfg.2 n)
          ![laxHamVectorField a b i j z (fieldConfigToMatrix cfg), v 0] =
        (z - b n)⁻¹ • ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
          (matrixMaurerCartan (cfg.2 n).1) (matrixMaurerCartan (cfg.2 n).1)
          ![matrixRowSwapVF i j (cfg.2 n).1, (v 0).2 n] := by
      erw [ContinuousAlternatingMap.pairedWedge_apply_one_one,
        ContinuousAlternatingMap.pairedWedge_apply_one_one]
      simp [maurerCartanPsi_apply, smul_sub]
    rw [hmc_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hid1 := DFunLike.congr_fun
      (vertInteriorProd_maurerCartanTwoForm (cfg.2 n) (V₀_orb n) i j) ![(v 0).2 n]
    have hid1_lhs :
        ((matrixMCTwoForm (V₀_orb n) (cfg.2 n).1).curryLeft (matrixRowSwapVF i j (cfg.2 n).1))
          ![(v 0).2 n] =
        Matrix.trace (ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
          (matrixMaurerCartan (cfg.2 n).1) (matrixMaurerCartan (cfg.2 n).1)
          ![matrixRowSwapVF i j (cfg.2 n).1, (v 0).2 n] * V₀_orb n) := rfl
    have hid1_rhs :
        (extDeriv (fun M' ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Matrix (Fin N) (Fin N) ℂ)
          (Fin 0) (matrixAdjointOrbit M' (V₀_orb n) i j)) (cfg.2 n).1) ![(v 0).2 n] =
        fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' (V₀_orb n) i j) (cfg.2 n).1 ((v 0).2 n) := by
      erw [extDeriv_constOfIsEmpty]; rfl
    rw [hid1_lhs, hid1_rhs] at hid1
    rw [hid1]

private lemma covariantPB_laxEntry_branch {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (C : Matrix (Fin N) (Fin N) ℂ) (α β : ℂ) (i j k l : Fin N) :
    Matrix.trace
      ((ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (matrixMaurerCartan g.1) (matrixMaurerCartan g.1)
        ![α • matrixRowSwapVF k l g.1, β • matrixRowSwapVF i j g.1]) * C) =
    (β * α) *
      ((if j = k then adjointOrbit g C i l else 0) -
       (if i = l then adjointOrbit g C k j else 0)) := by
  have hmc :
      ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (matrixMaurerCartan g.1) (matrixMaurerCartan g.1)
        ![α • matrixRowSwapVF k l g.1, β • matrixRowSwapVF i j g.1] =
      (β * α) •
        ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
          (matrixMaurerCartan g.1) (matrixMaurerCartan g.1)
          ![matrixRowSwapVF k l g.1, matrixRowSwapVF i j g.1] := by
    erw [ContinuousAlternatingMap.pairedWedge_apply_one_one,
      ContinuousAlternatingMap.pairedWedge_apply_one_one]
    simp only [matrixMulBL_apply, matrixMaurerCartan_apply, Ring.inverse_unit, smul_sub]
    change (g⁻¹.1 * (α • matrixRowSwapVF k l g.1)) * (g⁻¹.1 * (β • matrixRowSwapVF i j g.1)) -
        (g⁻¹.1 * (β • matrixRowSwapVF i j g.1)) * (g⁻¹.1 * (α • matrixRowSwapVF k l g.1)) =
      (β * α) • ((g⁻¹.1 * matrixRowSwapVF k l g.1) * (g⁻¹.1 * matrixRowSwapVF i j g.1)) -
        (β * α) • ((g⁻¹.1 * matrixRowSwapVF i j g.1) * (g⁻¹.1 * matrixRowSwapVF k l g.1))
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [mul_comm α β]
  rw [hmc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hid1 := DFunLike.congr_fun
    (vertInteriorProd_maurerCartanTwoForm g C k l) ![matrixRowSwapVF i j g.1]
  have hid2 := vertInteriorProd_adjointOrbit g C i j k l
  erw [ContinuousAlternatingMap.curryLeft_apply_apply, extDeriv_constOfIsEmpty] at hid1
  change Matrix.trace
      (ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (matrixMaurerCartan g.1) (matrixMaurerCartan g.1)
        ![matrixRowSwapVF k l g.1, matrixRowSwapVF i j g.1] * C) =
    fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' C k l) g.1 (matrixRowSwapVF i j g.1) at hid1
  erw [ContinuousAlternatingMap.curryLeft_apply_apply, extDeriv_constOfIsEmpty] at hid2
  change fderiv ℝ (fun M' ↦ matrixAdjointOrbit M' C k l) g.1
      (matrixRowSwapVF i j g.1) = _ at hid2
  rw [hid1, hid2]

/-- Covariant Poisson bracket $\{\mathcal{L}_{ij}(z), \mathcal{L}_{kl}(w)\}$ of two matrix entries
of the Zakharov–Shabat Lax 1-form:
$$\{\mathcal{L}_{ij}(z), \mathcal{L}_{kl}(w)\}
  = \sum_{m=1}^{N_1} \frac{\delta_{jk} (U_m)_{il} - \delta_{il} (U_m)_{kj}}{(z - a_m)(w - a_m)}
    d\xi
  + \sum_{n=1}^{N_2} \frac{\delta_{jk} (V_n)_{il} - \delta_{il} (V_n)_{kj}}{(z - b_n)(w - b_n)}
    d\eta.$$ -/
theorem covariantPoissonBracket_laxEntry {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (i j k l : Fin N) {z w : ℂ}
    (hza : ∀ m : Fin N₁, z ≠ a m) (hwa : ∀ m : Fin N₁, w ≠ a m)
    (hzb : ∀ n : Fin N₂, z ≠ b n) (hwb : ∀ n : Fin N₂, w ≠ b n)
    (x : Worldsheet) (cfg : FieldConfig N N₁ N₂) :
    covariantPoissonBracket (laxHamVectorField a b i j z)
      (laxEntryForm a b U₀_orb V₀_orb k l w) x (fieldConfigToMatrix cfg) ![] =
      (∑ m : Fin N₁, ((z - a m) * (w - a m))⁻¹ *
        ((if j = k then dressedU U₀_orb cfg.1 m i l else 0) -
         (if i = l then dressedU U₀_orb cfg.1 m k j else 0))) • horizDXi +
      (∑ n : Fin N₂, ((z - b n) * (w - b n))⁻¹ *
        ((if j = k then dressedV V₀_orb cfg.2 n i l else 0) -
         (if i = l then dressedV V₀_orb cfg.2 n k j else 0))) • horizDEta := by
  ext y
  rw [covariantPoissonBracket, ContinuousAlternatingMap.smul_apply, vertInteriorProd_apply,
    isHamiltonianForm_laxEntry a b U₀_orb V₀_orb k l w x cfg,
    vertInteriorProd_apply, multisymplecticForm_fieldConfig_apply]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    Complex.real_smul, smul_eq_mul]
  have h1 :
      ((-1 : ℂ) * ((-∑ m : Fin N₁, Matrix.trace
          (ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
            (maurerCartanPhi cfg.1 m) (maurerCartanPhi cfg.1 m)
            ![laxHamVectorField a b k l w (fieldConfigToMatrix cfg),
              laxHamVectorField a b i j z (fieldConfigToMatrix cfg)] * U₀_orb m)) * horizDXi y)) =
      (∑ m : Fin N₁, ((z - a m) * (w - a m))⁻¹ *
        ((if j = k then dressedU U₀_orb cfg.1 m i l else 0) -
         (if i = l then dressedU U₀_orb cfg.1 m k j else 0))) * horizDXi y := by
    rw [← mul_assoc, mul_neg, neg_one_mul, neg_neg]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hbr := covariantPB_laxEntry_branch (cfg.1 m) (U₀_orb m)
      (w - a m)⁻¹ (z - a m)⁻¹ i j k l
    have hpw :
        ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
          (maurerCartanPhi cfg.1 m) (maurerCartanPhi cfg.1 m)
          ![laxHamVectorField a b k l w (fieldConfigToMatrix cfg),
            laxHamVectorField a b i j z (fieldConfigToMatrix cfg)] =
        ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
          (matrixMaurerCartan (cfg.1 m).1) (matrixMaurerCartan (cfg.1 m).1)
          ![(w - a m)⁻¹ • matrixRowSwapVF k l (cfg.1 m).1,
            (z - a m)⁻¹ • matrixRowSwapVF i j (cfg.1 m).1] := by
      erw [ContinuousAlternatingMap.pairedWedge_apply_one_one,
        ContinuousAlternatingMap.pairedWedge_apply_one_one]
      simp [maurerCartanPhi_apply]
    have hmul_inv : (z - a m)⁻¹ * (w - a m)⁻¹ = ((z - a m) * (w - a m))⁻¹ := by
      have hz0 : z - a m ≠ 0 := sub_ne_zero.mpr (hza m)
      have hw0 : w - a m ≠ 0 := sub_ne_zero.mpr (hwa m)
      field_simp [hz0, hw0]
    rw [hpw, hbr, hmul_inv]; simp [dressedU_apply]
  have h2 : ((-1 : ℂ) * ((-∑ n : Fin N₂, Matrix.trace
      (ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (maurerCartanPsi cfg.2 n) (maurerCartanPsi cfg.2 n)
        ![laxHamVectorField a b k l w (fieldConfigToMatrix cfg),
          laxHamVectorField a b i j z (fieldConfigToMatrix cfg)] * V₀_orb n)) * horizDEta y)) =
      (∑ n : Fin N₂, ((z - b n) * (w - b n))⁻¹ *
        ((if j = k then dressedV V₀_orb cfg.2 n i l else 0) -
         (if i = l then dressedV V₀_orb cfg.2 n k j else 0))) * horizDEta y := by
    rw [← mul_assoc, mul_neg, neg_one_mul, neg_neg]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hbr := covariantPB_laxEntry_branch (cfg.2 n) (V₀_orb n) (w - b n)⁻¹ (z - b n)⁻¹ i j k l
    have hpw : ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
        (maurerCartanPsi cfg.2 n) (maurerCartanPsi cfg.2 n)
        ![laxHamVectorField a b k l w (fieldConfigToMatrix cfg),
          laxHamVectorField a b i j z (fieldConfigToMatrix cfg)] =
        ContinuousAlternatingMap.pairedWedge matrixMulBL matrixMulBL.continuous₂
          (matrixMaurerCartan (cfg.2 n).1) (matrixMaurerCartan (cfg.2 n).1)
          ![(w - b n)⁻¹ • matrixRowSwapVF k l (cfg.2 n).1,
            (z - b n)⁻¹ • matrixRowSwapVF i j (cfg.2 n).1] := by
      erw [ContinuousAlternatingMap.pairedWedge_apply_one_one,
        ContinuousAlternatingMap.pairedWedge_apply_one_one]
      simp [maurerCartanPsi_apply]
    have hmul_inv : (z - b n)⁻¹ * (w - b n)⁻¹ = ((z - b n) * (w - b n))⁻¹ := by
      field_simp [sub_ne_zero.mpr (hzb n), sub_ne_zero.mpr (hwb n)]
    rw [hpw, hbr, hmul_inv]; simp [dressedV_apply]
  push_cast; rw [mul_add, h1, h2]

end CovariantPoisson
end Papers.arxiv_2012_04431
end
