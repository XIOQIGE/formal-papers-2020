module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dutta, S. Singh, "On Some Fractional
   order Binomial sequence spaces with infinite Matrices", arXiv:2012.07364 (v1),
   https://arxiv.org/abs/2012.07364. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.BKSpace
public import Papers.arxiv_2012_07364.Matrices

import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Fractional-Order Binomial Sequence Spaces, BK-Structure, Isometries, and Schauder Bases

Formalizes the matrix-domain sequence spaces $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_0$,
$(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_c$,
$(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_\infty$, and $\tilde{\ell}(p)$, their Banach
BK-space norms, their linear isometric equivalences onto $c_0, c, \ell_\infty, \ell_p$, their
Schauder bases, and their separability from Sections 2 and 3 of S. Dutta and S. Singh,
*On Some Fractional order Binomial sequence spaces with infinite Matrices* (`arXiv:2012.07364v1`).

## Main declarations

* `fracBinomC0Set`, `fracBinomCSet`, `fracBinomLInftySet`, `fracBinomLpSet`, and prefix-sum
  membership characterizations `mem_fracBinomC0Set_iff`, `mem_fracBinomCSet_iff`,
  `mem_fracBinomLInftySet_iff`.
* `FracBinomC0Space`, `FracBinomCSpace`, `FracBinomLInftySpace`, `FracBinomLpSpace`, their
  sequence embeddings `fracBinomC0ToSeqLM`, `fracBinomCToSeqLM`, `fracBinomLInftyToSeqLM`,
  `fracBinomLpToSeqLM`, and exact range identifications.
* `isBKSpace_fracBinomC0`, `isBKSpace_fracBinomC`, `isBKSpace_fracBinomLInfty`,
  `isBKSpace_fracBinomLp`, and norm formulas `norm_fracBinomC0_eq_supSeqNorm`,
  `norm_fracBinomC_eq_supSeqNorm`, `norm_fracBinomLInfty_eq_supSeqNorm` (Theorem 2.5).
* `fracBinomC0LinearIsometryEquiv`, `fracBinomCLinearIsometryEquiv`,
  `fracBinomLInftyLinearIsometryEquiv`, `fracBinomLpLinearIsometryEquiv`, and inverse sequence
  formulas matching Equation (2.3) (Theorem 2.6).
* `thetaSeq`, `thetaC0Vec`, `fracBinomC0SchauderBasis`, `fracBinomC0_unique_expansion`
  (Theorem 3.1).
* `etaSeq`, `etaCVec`, `thetaCVec`, `fracBinomCSchauderBasis`, `fracBinomC_unique_expansion`
  (Theorem 3.2).
* `separableSpace_fracBinomC0`, `separableSpace_fracBinomC` (Corollary 3.3).

## Source correspondence

* `main.tex` (`arXiv:2012.07364v1`):
  - Section 2 (lines 185–207): `fracBinomC0Set`, `fracBinomCSet`,
    `fracBinomLInftySet`, `fracBinomLpSet`, `FracBinomC0Space`, `FracBinomCSpace`,
    `FracBinomLInftySpace`, `FracBinomLpSpace`.
  - Section 2: `isBKSpace_fracBinomC0`, `isBKSpace_fracBinomC`,
    `isBKSpace_fracBinomLInfty`, `norm_fracBinomC0_eq_supSeqNorm`,
    `norm_fracBinomC_eq_supSeqNorm`, `norm_fracBinomLInfty_eq_supSeqNorm`.
  - Section 2: `fracBinomC0LinearIsometryEquiv`,
    `fracBinomCLinearIsometryEquiv`, `fracBinomLInftyLinearIsometryEquiv`,
    `fracBinomC0ToSeqLM_symm_apply`, `fracBinomCToSeqLM_symm_apply`,
    `fracBinomLInftyToSeqLM_symm_apply`.
  - Section 3: `thetaSeq`, `thetaC0Vec`, `fracBinomC0SchauderBasis`,
    `fracBinomC0_unique_expansion`.
  - Section 3: `etaSeq`, `etaCVec`, `thetaCVec`, `fracBinomCSchauderBasis`,
    `fracBinomC_unique_expansion`.
  - Section 3: `separableSpace_fracBinomC0`, `separableSpace_fracBinomC`.

## Formalization Notes

* In Section 3 (`\label{th3.1}` and `\label{th3.2}`), the paper defines the basis vectors
  ${}^{(k)}\theta^{r,s}$ and $\eta$ using its erroneous Theorem 4 inverse matrix formula (and
  inverts $\lambda_k / (\lambda_k - \lambda_{k-1})$ in line 255). Here `thetaSeq` and `etaSeq`
  use the exact two-sided inverse `prodInvMatrix` so that
  `prodMatrix (thetaSeq k) = unitSeq k` and `prodMatrix etaSeq = constOneSeq`.
-/

public section

open Filter Topology Finset SequenceSpace DiscreteFractional
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2012_07364

/-! ### Section 1: Sequence Sets and Matrix-Domain Banach Spaces -/

/-- The sequence set $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_0 = (c_0)_T$. -/
noncomputable def fracBinomC0Set (lam : ℕ → ℝ) (r s α : ℝ) : Set (ℕ → ℝ) :=
  matrixDomain (prodMatrix lam r s α) {x | MemC0Seq x}

theorem fracBinomC0Set_def (lam : ℕ → ℝ) (r s α : ℝ) :
    fracBinomC0Set lam r s α = matrixDomain (prodMatrix lam r s α) {x | MemC0Seq x} := (rfl)

/-- The sequence set $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_c = c_T$. -/
noncomputable def fracBinomCSet (lam : ℕ → ℝ) (r s α : ℝ) : Set (ℕ → ℝ) :=
  matrixDomain (prodMatrix lam r s α) {x | MemConvergentSeq x}

theorem fracBinomCSet_def (lam : ℕ → ℝ) (r s α : ℝ) :
    fracBinomCSet lam r s α = matrixDomain (prodMatrix lam r s α) {x | MemConvergentSeq x} := (rfl)

/-- The sequence set $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_\infty = (\ell_\infty)_T$. -/
noncomputable def fracBinomLInftySet (lam : ℕ → ℝ) (r s α : ℝ) : Set (ℕ → ℝ) :=
  matrixDomain (prodMatrix lam r s α) {x | MemLInftySeq x}

theorem fracBinomLInftySet_def (lam : ℕ → ℝ) (r s α : ℝ) :
    fracBinomLInftySet lam r s α = matrixDomain (prodMatrix lam r s α) {x | MemLInftySeq x} := (rfl)

/-- The sequence set $\tilde{\ell}(p) = (\ell_p)_T$ for `p : ℝ≥0∞`. -/
noncomputable def fracBinomLpSet (lam : ℕ → ℝ) (r s α : ℝ) (p : ℝ≥0∞) : Set (ℕ → ℝ) :=
  matrixDomain (prodMatrix lam r s α) (Set.range (lpToSeqLM ℝ p))

theorem fracBinomLpSet_def (lam : ℕ → ℝ) (r s α : ℝ) (p : ℝ≥0∞) :
    fracBinomLpSet lam r s α p =
      matrixDomain (prodMatrix lam r s α) (Set.range (lpToSeqLM ℝ p)) := (rfl)

/-- Prefix-sum characterization of membership in `fracBinomC0Set`. -/
theorem mem_fracBinomC0Set_iff (lam : ℕ → ℝ) (r s α : ℝ) (x : ℕ → ℝ) :
    x ∈ fracBinomC0Set lam r s α ↔
      Tendsto (fun n ↦ ∑ k ∈ range (n + 1), prodMatrix lam r s α n k * x k) atTop (𝓝 0) := by
  rw [fracBinomC0Set, mem_matrixDomain_iff]
  have hlt := isLowerTriangularMatrix_prodMatrix lam r s α
  simp only [hlt.memCSSeq_mul, forall_const, true_and, Set.mem_ofPred_eq, memC0Seq_def]
  exact tendsto_congr fun n ↦ hlt.matrixTransform_apply x n

/-- Prefix-sum characterization of membership in `fracBinomCSet`. -/
theorem mem_fracBinomCSet_iff (lam : ℕ → ℝ) (r s α : ℝ) (x : ℕ → ℝ) :
    x ∈ fracBinomCSet lam r s α ↔
      ∃ l : ℝ, Tendsto (fun n ↦ ∑ k ∈ range (n + 1), prodMatrix lam r s α n k * x k)
        atTop (𝓝 l) := by
  rw [fracBinomCSet, mem_matrixDomain_iff]
  have hlt := isLowerTriangularMatrix_prodMatrix lam r s α
  simp only [hlt.memCSSeq_mul, forall_const, true_and, Set.mem_ofPred_eq, memConvergentSeq_def]
  exact exists_congr fun l ↦ tendsto_congr fun n ↦ hlt.matrixTransform_apply x n

/-- Prefix-sum characterization of membership in `fracBinomLInftySet`. -/
theorem mem_fracBinomLInftySet_iff (lam : ℕ → ℝ) (r s α : ℝ) (x : ℕ → ℝ) :
    x ∈ fracBinomLInftySet lam r s α ↔
      BddAbove (Set.range fun n ↦ ‖∑ k ∈ range (n + 1), prodMatrix lam r s α n k * x k‖) := by
  rw [fracBinomLInftySet, mem_matrixDomain_iff]
  have hlt := isLowerTriangularMatrix_prodMatrix lam r s α
  simp only [hlt.memCSSeq_mul, forall_const, true_and, Set.mem_ofPred_eq, memLInftySeq_def]
  have hfun : (fun n ↦ ‖matrixTransform (prodMatrix lam r s α) x n‖) =
      fun n ↦ ‖∑ k ∈ range (n + 1), prodMatrix lam r s α n k * x k‖ :=
    funext fun n ↦ congrArg norm (hlt.matrixTransform_apply x n)
  rw [hfun]

/-- The Banach sequence space $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_0$. -/
abbrev FracBinomC0Space {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :=
  MatrixDomain (prodMatrix lam r s α) (isTriangleMatrix_prodMatrix hlam hr hrs α) (c0ToSeqLM ℝ)

/-- The Banach sequence space $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_c$. -/
abbrev FracBinomCSpace {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :=
  MatrixDomain (prodMatrix lam r s α) (isTriangleMatrix_prodMatrix hlam hr hrs α) (cToSeqLM ℝ)

/-- The Banach sequence space $(\Lambda(B^{r,s}(\Delta^{\tilde{\alpha}})))_\infty$. -/
abbrev FracBinomLInftySpace {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :=
  MatrixDomain (prodMatrix lam r s α) (isTriangleMatrix_prodMatrix hlam hr hrs α)
    (lpToSeqLM ℝ ∞)

/-- The Banach sequence space $\tilde{\ell}(p) = (\ell_p)_T$ (`1 ≤ p ≤ ∞`). -/
abbrev FracBinomLpSpace {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
    {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) (p : ℝ≥0∞) :=
  MatrixDomain (prodMatrix lam r s α) (isTriangleMatrix_prodMatrix hlam hr hrs α)
    (lpToSeqLM ℝ p)

section SpaceProperties

variable {lam : ℕ → ℝ} (hlam : IsStrictlyIncreasingPosSeq lam)
  {r s : ℝ} (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ)

/-- Canonical linear embedding `FracBinomC0Space →ₗ[ℝ] (ℕ → ℝ)`. -/
noncomputable def fracBinomC0ToSeqLM : FracBinomC0Space hlam hr hrs α →ₗ[ℝ] (ℕ → ℝ) :=
  matrixDomainToSeqLM (prodMatrix lam r s α) (isTriangleMatrix_prodMatrix hlam hr hrs α)
    (c0ToSeqLM ℝ)

/-- Canonical linear embedding `FracBinomCSpace →ₗ[ℝ] (ℕ → ℝ)`. -/
noncomputable def fracBinomCToSeqLM : FracBinomCSpace hlam hr hrs α →ₗ[ℝ] (ℕ → ℝ) :=
  matrixDomainToSeqLM (prodMatrix lam r s α) (isTriangleMatrix_prodMatrix hlam hr hrs α)
    (cToSeqLM ℝ)

/-- Canonical linear embedding `FracBinomLInftySpace →ₗ[ℝ] (ℕ → ℝ)`. -/
noncomputable def fracBinomLInftyToSeqLM :
    FracBinomLInftySpace hlam hr hrs α →ₗ[ℝ] (ℕ → ℝ) :=
  matrixDomainToSeqLM (prodMatrix lam r s α) (isTriangleMatrix_prodMatrix hlam hr hrs α)
    (lpToSeqLM ℝ ∞)

/-- Canonical linear embedding `FracBinomLpSpace →ₗ[ℝ] (ℕ → ℝ)`. -/
noncomputable def fracBinomLpToSeqLM (p : ℝ≥0∞) :
    FracBinomLpSpace hlam hr hrs α p →ₗ[ℝ] (ℕ → ℝ) :=
  matrixDomainToSeqLM (prodMatrix lam r s α) (isTriangleMatrix_prodMatrix hlam hr hrs α)
    (lpToSeqLM ℝ p)

/-- The sequence range of `FracBinomC0Space` equals `fracBinomC0Set lam r s α`. -/
theorem range_fracBinomC0ToSeqLM :
    Set.range (fracBinomC0ToSeqLM hlam hr hrs α) = fracBinomC0Set lam r s α := by
  rw [fracBinomC0ToSeqLM, range_matrixDomainToSeqLM, range_c0ToSeqLM, fracBinomC0Set]

/-- The sequence range of `FracBinomCSpace` equals `fracBinomCSet lam r s α`. -/
theorem range_fracBinomCToSeqLM :
    Set.range (fracBinomCToSeqLM hlam hr hrs α) = fracBinomCSet lam r s α := by
  rw [fracBinomCToSeqLM, range_matrixDomainToSeqLM, range_cToSeqLM, fracBinomCSet]

/-- The sequence range of `FracBinomLInftySpace` equals `fracBinomLInftySet lam r s α`. -/
theorem range_fracBinomLInftyToSeqLM :
    Set.range (fracBinomLInftyToSeqLM hlam hr hrs α) = fracBinomLInftySet lam r s α := by
  rw [fracBinomLInftyToSeqLM, range_matrixDomainToSeqLM, range_lpToSeqLM_infty,
    fracBinomLInftySet]

/-- The sequence range of `FracBinomLpSpace` equals `fracBinomLpSet lam r s α p`. -/
theorem range_fracBinomLpToSeqLM (p : ℝ≥0∞) :
    Set.range (fracBinomLpToSeqLM hlam hr hrs α p) = fracBinomLpSet lam r s α p := by
  rw [fracBinomLpToSeqLM, range_matrixDomainToSeqLM, fracBinomLpSet]

/-! ### Section 2: Theorem 2.5 (BK-Spaces) and Theorem 2.6 (Linear Isometries) -/

/-- **Theorem 2.5(i)**: `FracBinomC0Space` is a BK-space. -/
theorem isBKSpace_fracBinomC0 : IsBKSpace (fracBinomC0ToSeqLM hlam hr hrs α) :=
  isBKSpace_matrixDomain (isTriangleMatrix_prodMatrix hlam hr hrs α) (isBKSpace_c0 ℝ)

/-- **Theorem 2.5(ii)**: `FracBinomCSpace` is a BK-space. -/
theorem isBKSpace_fracBinomC : IsBKSpace (fracBinomCToSeqLM hlam hr hrs α) :=
  isBKSpace_matrixDomain (isTriangleMatrix_prodMatrix hlam hr hrs α)
    (isBKSpace_convergentSeq ℝ)

/-- **Theorem 2.5(iii)**: `FracBinomLInftySpace` is a BK-space. -/
theorem isBKSpace_fracBinomLInfty : IsBKSpace (fracBinomLInftyToSeqLM hlam hr hrs α) :=
  isBKSpace_matrixDomain (isTriangleMatrix_prodMatrix hlam hr hrs α) (isBKSpace_lp_infty ℝ)

/-- **Theorem 2.5 (lp extension)**: `FracBinomLpSpace` (`1 ≤ p ≤ ∞`) is a BK-space. -/
theorem isBKSpace_fracBinomLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBKSpace (fracBinomLpToSeqLM hlam hr hrs α p) :=
  isBKSpace_matrixDomain (isTriangleMatrix_prodMatrix hlam hr hrs α) (isBKSpace_lp ℝ p)

/-- **Theorem 2.5 norm identity on `FracBinomC0Space`**:
`‖x‖ = sup_k |(Λ B^{r,s} Δ^{\tilde{\alpha}} x)_k|`. -/
theorem norm_fracBinomC0_eq_supSeqNorm (x : FracBinomC0Space hlam hr hrs α) :
    ‖x‖ = supSeqNorm (matrixTransform (prodMatrix lam r s α)
      (fracBinomC0ToSeqLM hlam hr hrs α x)) := by
  have hcoe : (x.toTarget : ℕ → ℝ) = c0ToSeqLM ℝ x.toTarget :=
    (funext (c0ToSeqLM_apply ℝ x.toTarget)).symm
  rw [MatrixDomain.norm_def, ← supSeqNorm_coe_zeroAtInfty, hcoe, fracBinomC0ToSeqLM,
    matrixTransform_matrixDomainToSeqLM]

/-- **Theorem 2.5 norm identity on `FracBinomCSpace`**:
`‖x‖ = sup_k |(Λ B^{r,s} Δ^{\tilde{\alpha}} x)_k|`. -/
theorem norm_fracBinomC_eq_supSeqNorm (x : FracBinomCSpace hlam hr hrs α) :
    ‖x‖ = supSeqNorm (matrixTransform (prodMatrix lam r s α)
      (fracBinomCToSeqLM hlam hr hrs α x)) := by
  have hcoe : (x.toTarget.1 : ℕ → ℝ) = cToSeqLM ℝ x.toTarget :=
    (funext (cToSeqLM_apply ℝ x.toTarget)).symm
  change ‖x.toTarget.1‖ = _
  rw [← supSeqNorm_coe_lp, hcoe, fracBinomCToSeqLM, matrixTransform_matrixDomainToSeqLM]

/-- **Theorem 2.5 norm identity on `FracBinomLInftySpace`**:
`‖x‖ = sup_k |(Λ B^{r,s} Δ^{\tilde{\alpha}} x)_k|`. -/
theorem norm_fracBinomLInfty_eq_supSeqNorm (x : FracBinomLInftySpace hlam hr hrs α) :
    ‖x‖ = supSeqNorm (matrixTransform (prodMatrix lam r s α)
      (fracBinomLInftyToSeqLM hlam hr hrs α x)) := by
  have hcoe : (x.toTarget : ℕ → ℝ) = lpToSeqLM ℝ ∞ x.toTarget :=
    (funext (lpToSeqLM_apply ℝ ∞ x.toTarget)).symm
  rw [MatrixDomain.norm_def, ← supSeqNorm_coe_lp, hcoe, fracBinomLInftyToSeqLM,
    matrixTransform_matrixDomainToSeqLM]

/-- **Theorem 2.6(i)**: `FracBinomC0Space` is linearly isometric to `C₀(ℕ, ℝ)` (`c₀`). -/
noncomputable def fracBinomC0LinearIsometryEquiv :
    FracBinomC0Space hlam hr hrs α ≃ₗᵢ[ℝ] C₀(ℕ, ℝ) :=
  matrixDomainLinearIsometryEquiv (prodMatrix lam r s α)
    (isTriangleMatrix_prodMatrix hlam hr hrs α) (c0ToSeqLM ℝ)

/-- **Theorem 2.6(ii)**: `FracBinomCSpace` is linearly isometric to `ConvergentSeq ℝ` (`c`). -/
noncomputable def fracBinomCLinearIsometryEquiv :
    FracBinomCSpace hlam hr hrs α ≃ₗᵢ[ℝ] ConvergentSeq ℝ :=
  matrixDomainLinearIsometryEquiv (prodMatrix lam r s α)
    (isTriangleMatrix_prodMatrix hlam hr hrs α) (cToSeqLM ℝ)

/-- **Theorem 2.6(iii)**: `FracBinomLInftySpace` is linearly isometric to
`lp (fun _ : ℕ ↦ ℝ) ∞` (`ℓ_∞`). -/
noncomputable def fracBinomLInftyLinearIsometryEquiv :
    FracBinomLInftySpace hlam hr hrs α ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
  matrixDomainLinearIsometryEquiv (prodMatrix lam r s α)
    (isTriangleMatrix_prodMatrix hlam hr hrs α) (lpToSeqLM ℝ ∞)

/-- **Theorem 2.6 (`ℓ_p` case)**: `FracBinomLpSpace` is linearly isometric to
`lp (fun _ : ℕ ↦ ℝ) p`. -/
noncomputable def fracBinomLpLinearIsometryEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    FracBinomLpSpace hlam hr hrs α p ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) p :=
  matrixDomainLinearIsometryEquiv (prodMatrix lam r s α)
    (isTriangleMatrix_prodMatrix hlam hr hrs α) (lpToSeqLM ℝ p)

/-- Explicit inverse-transform formula matching Equation (2.3) for `FracBinomC0Space`. -/
theorem fracBinomC0ToSeqLM_symm_apply (y : C₀(ℕ, ℝ)) :
    fracBinomC0ToSeqLM hlam hr hrs α ((fracBinomC0LinearIsometryEquiv hlam hr hrs α).symm y) =
      matrixTransform (prodInvMatrix lam r s α) (c0ToSeqLM ℝ y) := by
  rw [fracBinomC0ToSeqLM, fracBinomC0LinearIsometryEquiv,
    matrixDomainLinearIsometryEquiv_symm_apply, matrixDomainToSeqLM_apply,
    triMatrixInv_prodMatrix hlam hr hrs α]

/-- Explicit inverse-transform formula matching Equation (2.3) for `FracBinomCSpace`. -/
theorem fracBinomCToSeqLM_symm_apply (y : ConvergentSeq ℝ) :
    fracBinomCToSeqLM hlam hr hrs α ((fracBinomCLinearIsometryEquiv hlam hr hrs α).symm y) =
      matrixTransform (prodInvMatrix lam r s α) (cToSeqLM ℝ y) := by
  rw [fracBinomCToSeqLM, fracBinomCLinearIsometryEquiv,
    matrixDomainLinearIsometryEquiv_symm_apply, matrixDomainToSeqLM_apply,
    triMatrixInv_prodMatrix hlam hr hrs α]

/-- Explicit inverse-transform formula matching Equation (2.3) for `FracBinomLInftySpace`. -/
theorem fracBinomLInftyToSeqLM_symm_apply (y : lp (fun _ : ℕ ↦ ℝ) ∞) :
    fracBinomLInftyToSeqLM hlam hr hrs α
        ((fracBinomLInftyLinearIsometryEquiv hlam hr hrs α).symm y) =
      matrixTransform (prodInvMatrix lam r s α) (lpToSeqLM ℝ ∞ y) := by
  rw [fracBinomLInftyToSeqLM, fracBinomLInftyLinearIsometryEquiv,
    matrixDomainLinearIsometryEquiv_symm_apply, matrixDomainToSeqLM_apply,
    triMatrixInv_prodMatrix hlam hr hrs α]

/-! ### Section 3: Schauder Bases (Theorems 3.1, 3.2) and Separability (Corollary 3.3) -/

/-- The `k`-th basis sequence `{}^{(k)}θ^{r,s}`, equal to the `k`-th column of `prodInvMatrix`. -/
noncomputable def thetaSeq (lam : ℕ → ℝ) (r s α : ℝ) (k n : ℕ) : ℝ :=
  prodInvMatrix lam r s α n k

theorem thetaSeq_def (lam : ℕ → ℝ) (r s α : ℝ) (k n : ℕ) :
    thetaSeq lam r s α k n = prodInvMatrix lam r s α n k := (rfl)

/-- Applying `prodMatrix` to `thetaSeq lam r s α k` yields the `k`-th unit vector `e^{(k)}`. -/
theorem prodMatrix_thetaSeq (hlam : IsStrictlyIncreasingPosSeq lam)
    (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) (k : ℕ) :
    matrixTransform (prodMatrix lam r s α) (thetaSeq lam r s α k) = unitSeq k := by
  have hfn : thetaSeq lam r s α k = matrixTransform (prodInvMatrix lam r s α) (unitSeq k) := by
    ext n; rw [matrixTransform_unitSeq]; rfl
  rw [hfn, (isLowerTriangularMatrix_prodMatrix lam r s α).matrixTransform_comp
      (isLowerTriangularMatrix_prodInvMatrix lam r s α),
    triMatrixMul_prodMatrix_inv_right hlam hr hrs α, matrixTransform_idMatrix]

/-- The `k`-th canonical Schauder basis vector of `FracBinomC0Space`. -/
noncomputable def thetaC0Vec (k : ℕ) : FracBinomC0Space hlam hr hrs α :=
  ⟨ZeroAtInftyContinuousMap.single k (1 : ℝ)⟩

@[simp]
theorem thetaC0Vec_toTarget (k : ℕ) :
    (thetaC0Vec hlam hr hrs α k).toTarget = ZeroAtInftyContinuousMap.single k (1 : ℝ) := (rfl)

/-- The canonical Schauder basis `({}^{(k)}θ^{r,s})_{k ∈ ℕ}` of `FracBinomC0Space`
(Theorem 3.1). -/
noncomputable def fracBinomC0SchauderBasis :
    SchauderBasis ℝ (FracBinomC0Space hlam hr hrs α) :=
  matrixDomainSchauderBasis (isTriangleMatrix_prodMatrix hlam hr hrs α) (c0ToSeqLM ℝ)
    (c0SchauderBasis ℝ)

theorem fracBinomC0SchauderBasis_apply (k : ℕ) :
    fracBinomC0SchauderBasis hlam hr hrs α k = thetaC0Vec hlam hr hrs α k := by
  simp [fracBinomC0SchauderBasis, thetaC0Vec]

theorem fracBinomC0ToSeqLM_thetaC0Vec (k : ℕ) :
    fracBinomC0ToSeqLM hlam hr hrs α (thetaC0Vec hlam hr hrs α k) = thetaSeq lam r s α k := by
  rw [thetaC0Vec, fracBinomC0ToSeqLM, matrixDomainToSeqLM_apply,
    triMatrixInv_prodMatrix hlam hr hrs α]
  have hunit : c0ToSeqLM ℝ (ZeroAtInftyContinuousMap.single k (1 : ℝ)) = unitSeq k := by
    ext n; simp [ZeroAtInftyContinuousMap.single_apply, unitSeq_apply]
  rw [hunit, matrixTransform_unitSeq]
  rfl

theorem fracBinomC0SchauderBasis_coord (k : ℕ) (x : FracBinomC0Space hlam hr hrs α) :
    (fracBinomC0SchauderBasis hlam hr hrs α).coord k x =
      matrixTransform (prodMatrix lam r s α) (fracBinomC0ToSeqLM hlam hr hrs α x) k := by
  rw [fracBinomC0SchauderBasis, matrixDomainSchauderBasis_coord_apply, c0SchauderBasis_coord,
    ZeroAtInftyContinuousMap.evalCLM_apply, ← c0ToSeqLM_apply,
    ← matrixTransform_matrixDomainToSeqLM (prodMatrix lam r s α)
      (isTriangleMatrix_prodMatrix hlam hr hrs α) (c0ToSeqLM ℝ) x]
  rfl

/-- **Theorem 3.1**: `({}^{(k)}θ^{r,s})_{k ∈ ℕ}` is a Schauder basis of `FracBinomC0Space`, and
every `x ∈ FracBinomC0Space` has unique expansion `x = ∑_k σ_k^{r,s} {}^{(k)}θ^{r,s}` with
`σ_k^{r,s} = (Λ B^{r,s} Δ^{\tilde{\alpha}} x)_k`. -/
theorem fracBinomC0_unique_expansion :
    IsMetricBasis (𝕜 := ℝ) (thetaC0Vec hlam hr hrs α) ∧
      ∀ x : FracBinomC0Space hlam hr hrs α,
        Tendsto (fun n ↦ ∑ k ∈ range n,
          (matrixTransform (prodMatrix lam r s α) (fracBinomC0ToSeqLM hlam hr hrs α x) k) •
            thetaC0Vec hlam hr hrs α k) atTop (𝓝 x) := by
  have hb := (fracBinomC0SchauderBasis hlam hr hrs α).isMetricBasis
  have hfun : (fracBinomC0SchauderBasis hlam hr hrs α : ℕ → FracBinomC0Space hlam hr hrs α) =
      thetaC0Vec hlam hr hrs α := funext (fracBinomC0SchauderBasis_apply hlam hr hrs α)
  rw [hfun] at hb
  refine ⟨hb, fun x ↦ ?_⟩
  have hproj := (fracBinomC0SchauderBasis hlam hr hrs α).tendsto_proj x
  refine hproj.congr fun n ↦ ?_
  rw [SchauderBasis.proj_apply]
  exact sum_congr rfl fun k _ ↦ by
    rw [fracBinomC0SchauderBasis_coord, fracBinomC0SchauderBasis_apply]

/-- The sequence `η = (Λ B^{r,s} Δ^{\tilde{\alpha}})^{-1} e` (Theorem 3.2). -/
noncomputable def etaSeq (lam : ℕ → ℝ) (r s α : ℝ) : ℕ → ℝ :=
  matrixTransform (prodInvMatrix lam r s α) constOneSeq

theorem etaSeq_def (lam : ℕ → ℝ) (r s α : ℝ) :
    etaSeq lam r s α = matrixTransform (prodInvMatrix lam r s α) constOneSeq := (rfl)

/-- Applying `prodMatrix` to `etaSeq` recovers `constOneSeq`. -/
theorem prodMatrix_etaSeq (hlam : IsStrictlyIncreasingPosSeq lam)
    (hr : r ≠ 0) (hrs : r + s ≠ 0) (α : ℝ) :
    matrixTransform (prodMatrix lam r s α) (etaSeq lam r s α) = constOneSeq := by
  rw [etaSeq_def, (isLowerTriangularMatrix_prodMatrix lam r s α).matrixTransform_comp
      (isLowerTriangularMatrix_prodInvMatrix lam r s α),
    triMatrixMul_prodMatrix_inv_right hlam hr hrs α, matrixTransform_idMatrix]

/-- The inverse image `η` of `cConstOne ℝ` inside `FracBinomCSpace`. -/
noncomputable def etaCVec : FracBinomCSpace hlam hr hrs α :=
  ⟨cConstOne ℝ⟩

/-- The `k`-th basis vector `{}^{(k)}θ^{r,s}` inside `FracBinomCSpace`. -/
noncomputable def thetaCVec (k : ℕ) : FracBinomCSpace hlam hr hrs α :=
  ⟨cSingle ℝ k 1⟩

theorem fracBinomCToSeqLM_etaCVec :
    fracBinomCToSeqLM hlam hr hrs α (etaCVec hlam hr hrs α) = etaSeq lam r s α := by
  rw [etaCVec, fracBinomCToSeqLM, matrixDomainToSeqLM_apply,
    triMatrixInv_prodMatrix hlam hr hrs α]
  have hone : cToSeqLM ℝ (cConstOne ℝ) = constOneSeq := by ext n; simp
  rw [hone, etaSeq_def]

theorem fracBinomCToSeqLM_thetaCVec (k : ℕ) :
    fracBinomCToSeqLM hlam hr hrs α (thetaCVec hlam hr hrs α k) = thetaSeq lam r s α k := by
  rw [thetaCVec, fracBinomCToSeqLM, matrixDomainToSeqLM_apply,
    triMatrixInv_prodMatrix hlam hr hrs α]
  have hunit : cToSeqLM ℝ (cSingle ℝ k 1) = unitSeq k := by ext n; simp [unitSeq_apply]
  rw [hunit, matrixTransform_unitSeq]
  rfl

/-- The canonical Schauder basis `{η, {}^{(0)}θ^{r,s}, {}^{(1)}θ^{r,s}, …}` of
`FracBinomCSpace` (Theorem 3.2). -/
noncomputable def fracBinomCSchauderBasis :
    SchauderBasis ℝ (FracBinomCSpace hlam hr hrs α) :=
  matrixDomainSchauderBasis (isTriangleMatrix_prodMatrix hlam hr hrs α) (cToSeqLM ℝ)
    (cSchauderBasis ℝ)

theorem fracBinomCSchauderBasis_zero :
    fracBinomCSchauderBasis hlam hr hrs α 0 = etaCVec hlam hr hrs α := by
  simp [fracBinomCSchauderBasis, etaCVec]

theorem fracBinomCSchauderBasis_succ (k : ℕ) :
    fracBinomCSchauderBasis hlam hr hrs α (k + 1) = thetaCVec hlam hr hrs α k := by
  simp [fracBinomCSchauderBasis, thetaCVec]

/-- **Theorem 3.2**: `{η, {}^{(0)}θ^{r,s}, {}^{(1)}θ^{r,s}, …}` is a Schauder basis of
`FracBinomCSpace`, and every `x ∈ FracBinomCSpace` has unique representation
`x = l η + ∑_k (σ_k^{r,s} - l) {}^{(k)}θ^{r,s}` where `l = lim_{k → ∞} σ_k^{r,s}`. -/
theorem fracBinomC_unique_expansion :
    IsMetricBasis (𝕜 := ℝ)
        (fracBinomCSchauderBasis hlam hr hrs α : ℕ → FracBinomCSpace hlam hr hrs α) ∧
      ∀ x : FracBinomCSpace hlam hr hrs α,
        let l := cLimCLM ℝ x.toTarget
        Tendsto (fun n ↦ l • etaCVec hlam hr hrs α +
          ∑ k ∈ range n,
            (matrixTransform (prodMatrix lam r s α) (fracBinomCToSeqLM hlam hr hrs α x) k - l) •
              thetaCVec hlam hr hrs α k) atTop (𝓝 x) := by
  refine ⟨(fracBinomCSchauderBasis hlam hr hrs α).isMetricBasis, fun x ↦ ?_⟩
  dsimp only
  have hproj := ((fracBinomCSchauderBasis hlam hr hrs α).tendsto_proj x).comp
    (tendsto_add_atTop_nat 1)
  refine hproj.congr fun n ↦ ?_
  simp only [Function.comp_apply, SchauderBasis.proj_apply, sum_range_succ',
    fracBinomCSchauderBasis_zero, fracBinomCSchauderBasis_succ]
  simp only [fracBinomCSchauderBasis, matrixDomainSchauderBasis_coord_apply,
    cSchauderBasis_coord_zero, cSchauderBasis_coord_succ]
  rw [add_comm ((cLimCLM ℝ x.toTarget) • etaCVec hlam hr hrs α)]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  have hcoord : x.toTarget.1 k =
      matrixTransform (prodMatrix lam r s α) (fracBinomCToSeqLM hlam hr hrs α x) k := by
    rw [← cToSeqLM_apply, ← matrixTransform_matrixDomainToSeqLM (prodMatrix lam r s α)
      (isTriangleMatrix_prodMatrix hlam hr hrs α) (cToSeqLM ℝ) x]
    rfl
  rw [hcoord]

private lemma separableSpace_of_schauderBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : SchauderBasis ℝ E) : TopologicalSpace.SeparableSpace E := by
  let S : Set E := Set.range fun p : Σ n : ℕ, Fin n → ℚ ↦
    ∑ k : Fin p.1, (p.2 k : ℝ) • b k.1
  refine ⟨⟨S, Set.countable_range _, fun x ↦ ?_⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (b.tendsto_proj x) (ε / 2) (half_pos hε)
  have hproj_dist : dist x (b.proj n x) < ε / 2 := by
    rw [dist_comm]; exact hn n le_rfl
  have hq : ∀ k : Fin n, ∃ q : ℚ, ‖(b.coord k.1 x - (q : ℝ)) • b k.1‖ < (ε / 2) / (n + 1) := by
    intro k
    have hpos : 0 < (ε / 2) / ((n : ℝ) + 1) := by positivity
    by_cases hbk : ‖b k.1‖ = 0
    · refine ⟨0, ?_⟩
      rw [norm_smul, hbk, mul_zero]
      exact hpos
    · have hbk_pos : 0 < ‖b k.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hbk)
      obtain ⟨q, hq⟩ := Metric.denseRange_iff.1 Rat.denseRange_cast (b.coord k.1 x)
        (((ε / 2) / ((n : ℝ) + 1)) / ‖b k.1‖) (div_pos hpos hbk_pos)
      refine ⟨q, ?_⟩
      rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
      exact (mul_lt_mul_of_pos_right hq hbk_pos).trans_eq (div_mul_cancel₀ _ hbk)
  choose q hq using hq
  refine ⟨∑ k : Fin n, (q k : ℝ) • b k.1, ⟨⟨n, q⟩, rfl⟩, ?_⟩
  have hsum_dist : dist (b.proj n x) (∑ k : Fin n, (q k : ℝ) • b k.1) < ε / 2 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [half_pos hε]
    · rw [dist_eq_norm, SchauderBasis.proj_apply, ← Fin.sum_univ_eq_sum_range, ← sum_sub_distrib]
      have hle : ‖∑ k : Fin n, (b.coord k.1 x • b k.1 - (q k : ℝ) • b k.1)‖ ≤
          ∑ k : Fin n, ‖(b.coord k.1 x - (q k : ℝ)) • b k.1‖ := by
        simpa only [sub_smul] using norm_sum_le (univ : Finset (Fin n))
          fun k ↦ (b.coord k.1 x - (q k : ℝ)) • b k.1
      have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      have hlt : ∑ k : Fin n, ‖(b.coord k.1 x - (q k : ℝ)) • b k.1‖ <
          ∑ _k : Fin n, (ε / 2) / ((n : ℝ) + 1) :=
        sum_lt_sum_of_nonempty univ_nonempty fun k _ ↦ hq k
      have hbound : ∑ _k : Fin n, (ε / 2) / ((n : ℝ) + 1) ≤ ε / 2 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      exact hle.trans_lt (hlt.trans_le hbound)
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- **Corollary 3.3(i)**: `FracBinomC0Space` is a separable Banach space. -/
theorem separableSpace_fracBinomC0 :
    TopologicalSpace.SeparableSpace (FracBinomC0Space hlam hr hrs α) :=
  separableSpace_of_schauderBasis (fracBinomC0SchauderBasis hlam hr hrs α)

/-- **Corollary 3.3(ii)**: `FracBinomCSpace` is a separable Banach space. -/
theorem separableSpace_fracBinomC :
    TopologicalSpace.SeparableSpace (FracBinomCSpace hlam hr hrs α) :=
  separableSpace_of_schauderBasis (fracBinomCSchauderBasis hlam hr hrs α)

end SpaceProperties

end Papers.arxiv_2012_07364
