module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Understanding Partial
   PT symmetry as Weighted Composition Conjugation in Reproducing Kernel Hilbert Space :An
   application to non-hermitian Bose-Hubbard type Hamiltonian in Fock space", arXiv:2012.14101,
   https://arxiv.org/abs/2012.14101, DOI: https://doi.org/10.1007/s10773-021-04946-2. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14101.WeightedCompositionConjugation
public import TauCeti.Analysis.Complex.PartialDeriv

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Two-Mode Non-Hermitian Bose–Hubbard Hamiltonian and Partial $\mathcal{PT}$ Symmetry

This module formalizes Section 2 of Chakraborty's paper on the non-Hermitian two-mode
Bose–Hubbard Hamiltonian in `Complex.MultiBargmannFockSpace 1 2`:

1. **Creation, annihilation, number operators, and boson CCRs**: defines `creationOp`,
   `annihilationOp`, `numberOp`, and `totalNumberOp` via $a_j^\dagger = \zeta_j$ and
   $a_j = \partial_{\zeta_j}$, proving `[a_j, a_k†] = δ_jk`, `[a_j, a_k] = 0`, and
   `[a_j†, a_k†] = 0` on arbitrary entire functions.
2. **Model Bose–Hubbard Hamiltonian and particle conservation**: defines `modeDiffOp`,
   `generalBoseHubbardOp`, `boseHubbardOp` ($\epsilon_0 = 1, \epsilon = i\gamma$), and the formal
   adjoint `boseHubbardAdjointOp` ($\epsilon = -i\gamma$), proving `[H, N] = 0`.
3. **Derivative reproducing kernel adjointness (Proposition 1)**: proves differential formulas for
   `multiPartialDeriv m (creationOp j (annihilationOp k ψ))`, constructs explicit Fock-space kernel
   images (`numberOpKernel`, `iHoppingAdjointKernel`, `modeDiffKernel`, `modeDiffSqKernel`,
   `boseHubbardKernel`, `boseHubbardAdjointKernel`), establishes
   `⟪fockDerivKernel 2 m ζ, ofEntire ... hmem⟫_ℂ = ⟪boseHubbardAdjointKernel γ α m ζ, ψ⟫_ℂ`
   requiring only `MemLp` of `boseHubbardOp γ α ψ`, and exhibits $H^\star \neq H$ for `γ ≠ 0`.
4. **Master derivative conjugation and $\mathcal{C}_2$ / $\partial_{\mathcal{PT}}$ symmetries
   (Propositions 2 and 3)**: proves `partialDeriv_multiUnitConjFun` and
   `multiUnitConjFun_creationOp_annihilationOp`, and deduces $\mathcal{C}_2 H^\star \mathcal{C}_2 =
   H$, $\mathcal{C}_2^{(j)} H \mathcal{C}_2^{(j)} = H$ (`j : Fin 2`), and
   $\mathcal{C}_2 H \mathcal{C}_2 \neq H$ (`γ ≠ 0`).

## Main declarations

- `Papers.arxiv_2012_14101.creationOp`, `Papers.arxiv_2012_14101.annihilationOp`,
  `Papers.arxiv_2012_14101.numberOp`, `Papers.arxiv_2012_14101.totalNumberOp`,
  `Papers.arxiv_2012_14101.comm_annihilationOp_creationOp`,
  `Papers.arxiv_2012_14101.comm_annihilationOp`, `Papers.arxiv_2012_14101.comm_creationOp`
- `Papers.arxiv_2012_14101.modeDiffOp`, `Papers.arxiv_2012_14101.generalBoseHubbardOp`,
  `Papers.arxiv_2012_14101.comm_generalBoseHubbardOp_totalNumberOp`,
  `Papers.arxiv_2012_14101.boseHubbardOp`,
  `Papers.arxiv_2012_14101.comm_boseHubbardOp_totalNumberOp`,
  `Papers.arxiv_2012_14101.boseHubbardAdjointOp`,
  `Papers.arxiv_2012_14101.comm_boseHubbardAdjointOp_totalNumberOp`
- `Papers.arxiv_2012_14101.creationAnnihilationKernel`,
  `Papers.arxiv_2012_14101.numberOpKernel`, `Papers.arxiv_2012_14101.iHoppingAdjointKernel`,
  `Papers.arxiv_2012_14101.modeDiffKernel`, `Papers.arxiv_2012_14101.modeDiffSqKernel`,
  `Papers.arxiv_2012_14101.generalBoseHubbardKernel`,
  `Papers.arxiv_2012_14101.boseHubbardKernel`,
  `Papers.arxiv_2012_14101.boseHubbardAdjointKernel`,
  `Papers.arxiv_2012_14101.inner_fockDerivKernel_numberOp`,
  `Papers.arxiv_2012_14101.inner_fockDerivKernel_I_hopping`,
  `Papers.arxiv_2012_14101.inner_fockDerivKernel_boseHubbardOp`,
  `Papers.arxiv_2012_14101.inner_boseHubbardOp_fockDerivKernel`,
  `Papers.arxiv_2012_14101.integral_boseHubbardOp_mul_conj_fockDerivKernel`,
  `Papers.arxiv_2012_14101.boseHubbardAdjointKernel_ne_boseHubbardKernel`,
  `Papers.arxiv_2012_14101.boseHubbardAdjointOp_ne_boseHubbardOp`
- `Papers.arxiv_2012_14101.partialDeriv_multiUnitConjFun`,
  `Papers.arxiv_2012_14101.multiUnitConjFun_creationOp_annihilationOp`,
  `Papers.arxiv_2012_14101.globalPTConjFun_boseHubbardAdjointOp_globalPTConjFun`,
  `Papers.arxiv_2012_14101.globalPTConjugation_boseHubbardAdjointOp_fockDerivKernel`,
  `Papers.arxiv_2012_14101.globalPTConjugation_boseHubbardAdjointKernel`,
  `Papers.arxiv_2012_14101.partialPTConjFun_boseHubbardOp_partialPTConjFun`,
  `Papers.arxiv_2012_14101.partialPTConjugation_boseHubbardOp_fockDerivKernel`,
  `Papers.arxiv_2012_14101.partialPTConjugation_boseHubbardKernel`,
  `Papers.arxiv_2012_14101.globalPTConjFun_boseHubbardOp_globalPTConjFun`,
  `Papers.arxiv_2012_14101.globalPTConjugation_boseHubbardOp_fockDerivKernel`,
  `Papers.arxiv_2012_14101.globalPTConjugation_boseHubbardOp_fockDerivKernel_ne`,
  `Papers.arxiv_2012_14101.globalPTConjFun_boseHubbardOp_ne`

## Source correspondence

From Arindam Chakraborty, *Understanding Partial $\mathcal{PT}$ symmetry as Weighted Composition
Conjugation in Reproducing Kernel Hilbert Space: An application to Non-hermitian Bose-Hubbard Type
Hamiltonian in Fock space*, `arXiv:2012.14101v1`
(`hilbert_romp.tex`):
- Section 2, eqs. (9)–(10) & CCRs (lines 69–77): `creationOp`, `annihilationOp`, `numberOp`,
  `totalNumberOp`, `comm_annihilationOp_creationOp`, `comm_annihilationOp`, `comm_creationOp`,
  `modeDiffOp`, `generalBoseHubbardOp`, `comm_generalBoseHubbardOp_totalNumberOp`,
  `boseHubbardOp`, `comm_boseHubbardOp_totalNumberOp`.
- Section 2, Proposition 1 & eqs. (13)–(14) (lines 90–112): `boseHubbardAdjointOp`,
  `numberOpKernel`, `iHoppingAdjointKernel`, `boseHubbardKernel`, `boseHubbardAdjointKernel`,
  `inner_fockDerivKernel_numberOp`, `inner_fockDerivKernel_I_hopping`,
  `inner_fockDerivKernel_boseHubbardOp`, `inner_boseHubbardOp_fockDerivKernel`,
  `integral_boseHubbardOp_mul_conj_fockDerivKernel`,
  `boseHubbardAdjointKernel_ne_boseHubbardKernel`, `boseHubbardAdjointOp_ne_boseHubbardOp`.
- Section 2, Proposition 2 & eq. (15) (lines 114–129): `partialDeriv_multiUnitConjFun`,
  `multiUnitConjFun_creationOp_annihilationOp`,
  `globalPTConjFun_boseHubbardAdjointOp_globalPTConjFun`,
  `globalPTConjugation_boseHubbardAdjointOp_fockDerivKernel`,
  `globalPTConjugation_boseHubbardAdjointKernel`.
- Section 2, Proposition 3 & eqs. (16)–(17) (lines 131–151):
  `partialPTConjFun_boseHubbardOp_partialPTConjFun`,
  `partialPTConjugation_boseHubbardOp_fockDerivKernel`, `partialPTConjugation_boseHubbardKernel`,
  `globalPTConjFun_boseHubbardOp_globalPTConjFun`,
  `globalPTConjugation_boseHubbardOp_fockDerivKernel`,
  `globalPTConjugation_boseHubbardOp_fockDerivKernel_ne`, `globalPTConjFun_boseHubbardOp_ne`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2012_14101

open Complex MeasureTheory InnerProductSpace
open scoped Real ComplexConjugate Papers.arxiv_2012_14101

private local instance instFactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### 1. Creation, Annihilation, Number Operators, and Boson CCRs -/

/-- Bargmann–Fock creation operator $a_j^\dagger = \zeta_j$ acting on `(Fin n → ℂ) → ℂ`. -/
def creationOp {n : ℕ} (j : Fin n) (ψ : (Fin n → ℂ) → ℂ) (ζ : Fin n → ℂ) : ℂ := ζ j * ψ ζ

/-- Definitional unfolding of `creationOp`. -/
theorem creationOp_def {n : ℕ} (j : Fin n) (ψ : (Fin n → ℂ) → ℂ) :
    creationOp j ψ = fun ζ ↦ ζ j * ψ ζ := by rfl

/-- Pointwise evaluation of `creationOp`. -/
@[simp, grind =] theorem creationOp_apply {n : ℕ} (j : Fin n) (ψ : (Fin n → ℂ) → ℂ)
    (ζ : Fin n → ℂ) : creationOp j ψ ζ = ζ j * ψ ζ := by rfl

/-- `creationOp j` preserves entire functions on `Fin n → ℂ`. -/
theorem differentiable_creationOp {n : ℕ} (j : Fin n) {ψ : (Fin n → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) : Differentiable ℂ (creationOp j ψ) := by
  rw [creationOp_def]; exact (differentiable_apply j).mul hψ

/-- `creationOp j` is additive. -/
theorem creationOp_add {n : ℕ} (j : Fin n) (φ ψ : (Fin n → ℂ) → ℂ) :
    creationOp j (φ + ψ) = creationOp j φ + creationOp j ψ := by ext ζ; simp [mul_add]

/-- `creationOp j` preserves subtraction. -/
theorem creationOp_sub {n : ℕ} (j : Fin n) (φ ψ : (Fin n → ℂ) → ℂ) :
    creationOp j (φ - ψ) = creationOp j φ - creationOp j ψ := by ext ζ; simp [mul_sub]

/-- `creationOp j` commutes with complex scalar multiplication. -/
theorem creationOp_smul {n : ℕ} (j : Fin n) (c : ℂ) (ψ : (Fin n → ℂ) → ℂ) :
    creationOp j (c • ψ) = c • creationOp j ψ := by ext ζ; simp; ring

/-- Bargmann–Fock annihilation operator $a_j = \partial_{\zeta_j}$ acting on `(Fin n → ℂ) → ℂ`. -/
def annihilationOp {n : ℕ} (j : Fin n) (ψ : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  TauCeti.partialDeriv j ψ

/-- Definitional unfolding of `annihilationOp`. -/
theorem annihilationOp_def {n : ℕ} (j : Fin n) (ψ : (Fin n → ℂ) → ℂ) :
    annihilationOp j ψ = TauCeti.partialDeriv j ψ := by rfl

/-- Pointwise evaluation of `annihilationOp`. -/
@[simp, grind =] theorem annihilationOp_apply {n : ℕ} (j : Fin n) (ψ : (Fin n → ℂ) → ℂ)
    (ζ : Fin n → ℂ) : annihilationOp j ψ ζ = TauCeti.partialDeriv j ψ ζ := by rfl

/-- `annihilationOp j` preserves entire functions on `Fin n → ℂ`. -/
theorem differentiable_annihilationOp {n : ℕ} (j : Fin n) {ψ : (Fin n → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) : Differentiable ℂ (annihilationOp j ψ) := by
  rw [annihilationOp_def]; exact TauCeti.differentiable_partialDeriv hψ j

/-- `annihilationOp j` is additive on entire functions. -/
theorem annihilationOp_add {n : ℕ} (j : Fin n) {φ ψ : (Fin n → ℂ) → ℂ}
    (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ) :
    annihilationOp j (φ + ψ) = annihilationOp j φ + annihilationOp j ψ := by
  rw [annihilationOp_def, annihilationOp_def, annihilationOp_def]
  exact TauCeti.partialDeriv_add hφ hψ j

/-- `annihilationOp j` commutes with complex scalar multiplication. -/
theorem annihilationOp_smul {n : ℕ} (j : Fin n) (c : ℂ) (ψ : (Fin n → ℂ) → ℂ) :
    annihilationOp j (c • ψ) = c • annihilationOp j ψ := by
  rw [annihilationOp_def, annihilationOp_def]; exact TauCeti.partialDeriv_const_smul c j

private lemma annihilationOp_neg {n : ℕ} (j : Fin n) (ψ : (Fin n → ℂ) → ℂ) :
    annihilationOp j (-ψ) = -annihilationOp j ψ := by
  rw [show -ψ = (-1 : ℂ) • ψ by ext; simp, annihilationOp_smul]; ext; simp

/-- `annihilationOp j` preserves subtraction of entire functions. -/
theorem annihilationOp_sub {n : ℕ} (j : Fin n) {φ ψ : (Fin n → ℂ) → ℂ}
    (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ) :
    annihilationOp j (φ - ψ) = annihilationOp j φ - annihilationOp j ψ := by
  rw [sub_eq_add_neg, annihilationOp_add j hφ hψ.neg, annihilationOp_neg, ← sub_eq_add_neg]

/-- Mode-$j$ boson number operator $N_j = a_j^\dagger a_j = \zeta_j \partial_{\zeta_j}$ on
`(Fin n → ℂ) → ℂ`. -/
def numberOp {n : ℕ} (j : Fin n) (ψ : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  creationOp j (annihilationOp j ψ)

/-- Definitional unfolding of `numberOp`. -/
theorem numberOp_def {n : ℕ} (j : Fin n) (ψ : (Fin n → ℂ) → ℂ) :
    numberOp j ψ = creationOp j (annihilationOp j ψ) := by rfl

/-- Pointwise evaluation of `numberOp`. -/
@[simp, grind =] theorem numberOp_apply {n : ℕ} (j : Fin n) (ψ : (Fin n → ℂ) → ℂ)
    (ζ : Fin n → ℂ) : numberOp j ψ ζ = ζ j * TauCeti.partialDeriv j ψ ζ := by
  rw [numberOp_def, creationOp_apply, annihilationOp_apply]

/-- `numberOp j` preserves entire functions on `Fin n → ℂ`. -/
theorem differentiable_numberOp {n : ℕ} (j : Fin n) {ψ : (Fin n → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) : Differentiable ℂ (numberOp j ψ) := by
  rw [numberOp_def]; exact differentiable_creationOp j (differentiable_annihilationOp j hψ)

/-- `numberOp j` is additive on entire functions. -/
theorem numberOp_add {n : ℕ} (j : Fin n) {φ ψ : (Fin n → ℂ) → ℂ}
    (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ) :
    numberOp j (φ + ψ) = numberOp j φ + numberOp j ψ := by
  rw [numberOp_def, numberOp_def, numberOp_def, annihilationOp_add j hφ hψ, creationOp_add]

/-- `numberOp j` preserves subtraction of entire functions. -/
theorem numberOp_sub {n : ℕ} (j : Fin n) {φ ψ : (Fin n → ℂ) → ℂ}
    (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ) :
    numberOp j (φ - ψ) = numberOp j φ - numberOp j ψ := by
  rw [numberOp_def, numberOp_def, numberOp_def, annihilationOp_sub j hφ hψ, creationOp_sub]

/-- `numberOp j` commutes with complex scalar multiplication. -/
theorem numberOp_smul {n : ℕ} (j : Fin n) (c : ℂ) (ψ : (Fin n → ℂ) → ℂ) :
    numberOp j (c • ψ) = c • numberOp j ψ := by
  rw [numberOp_def, numberOp_def, annihilationOp_smul, creationOp_smul]

/-- Total particle number operator $N = \sum_{j=1}^n a_j^\dagger a_j$ on `(Fin n → ℂ) → ℂ`. -/
def totalNumberOp (n : ℕ) (ψ : (Fin n → ℂ) → ℂ) (ζ : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, numberOp j ψ ζ

/-- Definitional unfolding of `totalNumberOp`. -/
theorem totalNumberOp_def (n : ℕ) (ψ : (Fin n → ℂ) → ℂ) :
    totalNumberOp n ψ = fun ζ ↦ ∑ j : Fin n, numberOp j ψ ζ := by rfl

/-- Pointwise evaluation of `totalNumberOp`. -/
@[simp, grind =] theorem totalNumberOp_apply (n : ℕ) (ψ : (Fin n → ℂ) → ℂ) (ζ : Fin n → ℂ) :
    totalNumberOp n ψ ζ = ∑ j : Fin n, numberOp j ψ ζ := by rfl

/-- `totalNumberOp n` preserves entire functions on `Fin n → ℂ`. -/
theorem differentiable_totalNumberOp (n : ℕ) {ψ : (Fin n → ℂ) → ℂ} (hψ : Differentiable ℂ ψ) :
    Differentiable ℂ (totalNumberOp n ψ) := by
  rw [show totalNumberOp n ψ = ∑ j : Fin n, numberOp j ψ by ext ζ; simp]
  exact Differentiable.sum fun j _ ↦ differentiable_numberOp j hψ

/-- `totalNumberOp n` is additive on entire functions. -/
theorem totalNumberOp_add (n : ℕ) {φ ψ : (Fin n → ℂ) → ℂ}
    (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ) :
    totalNumberOp n (φ + ψ) = totalNumberOp n φ + totalNumberOp n ψ := by
  ext ζ; simp only [totalNumberOp_apply, Pi.add_apply, numberOp_add _ hφ hψ, Finset.sum_add_distrib]

/-- `totalNumberOp n` preserves subtraction of entire functions. -/
theorem totalNumberOp_sub (n : ℕ) {φ ψ : (Fin n → ℂ) → ℂ}
    (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ) :
    totalNumberOp n (φ - ψ) = totalNumberOp n φ - totalNumberOp n ψ := by
  ext ζ; simp only [totalNumberOp_apply, Pi.sub_apply, numberOp_sub _ hφ hψ, Finset.sum_sub_distrib]

/-- `totalNumberOp n` commutes with complex scalar multiplication. -/
theorem totalNumberOp_smul (n : ℕ) (c : ℂ) (ψ : (Fin n → ℂ) → ℂ) :
    totalNumberOp n (c • ψ) = c • totalNumberOp n ψ := by
  ext ζ; simp only [totalNumberOp_apply, Pi.smul_apply, numberOp_smul, smul_eq_mul, Finset.mul_sum]

private lemma differentiable_update {n : ℕ} (ζ : Fin n → ℂ) (j : Fin n) :
    Differentiable ℂ (fun s : ℂ ↦ Function.update ζ j s) :=
  differentiable_pi.mpr fun i ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, differentiable_const]

private lemma partialDeriv_coord_mul {n : ℕ} (j k : Fin n) {φ : (Fin n → ℂ) → ℂ}
    (hφ : Differentiable ℂ φ) (ζ : Fin n → ℂ) :
    TauCeti.partialDeriv j (fun u ↦ u k * φ u) ζ =
      (if j = k then φ ζ else 0) + ζ k * TauCeti.partialDeriv j φ ζ := by
  have hprod : Differentiable ℂ (fun u : Fin n → ℂ ↦ u k * φ u) :=
    (differentiable_apply k).mul hφ
  have hslice : Differentiable ℂ (fun s : ℂ ↦ φ (Function.update ζ j s)) :=
    hφ.comp (differentiable_update ζ j)
  rw [TauCeti.partialDeriv_eq_deriv_update (hprod ζ) j,
    TauCeti.partialDeriv_eq_deriv_update (hφ ζ) j]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    have hfun : (fun s : ℂ ↦ Function.update ζ j s j * φ (Function.update ζ j s)) =
        fun s : ℂ ↦ s * φ (Function.update ζ j s) := funext fun s ↦ by simp
    have hd : HasDerivAt (fun s : ℂ ↦ s * φ (Function.update ζ j s))
        (1 * φ (Function.update ζ j (ζ j)) +
          ζ j * deriv (fun s ↦ φ (Function.update ζ j s)) (ζ j)) (ζ j) :=
      (hasDerivAt_id (ζ j)).mul (hslice (ζ j)).hasDerivAt
    rw [hfun, hd.deriv, one_mul, Function.update_eq_self]
  · simp only [hjk, ↓reduceIte, zero_add]
    have hfun : (fun s : ℂ ↦ Function.update ζ j s k * φ (Function.update ζ j s)) =
        fun s : ℂ ↦ ζ k * φ (Function.update ζ j s) :=
      funext fun s ↦ by rw [Function.update_of_ne (Ne.symm hjk)]
    rw [hfun, deriv_const_mul _ (hslice (ζ j))]

/-- Leibniz expansion for `annihilationOp j (creationOp k ψ)` on entire functions. -/
theorem annihilationOp_creationOp {n : ℕ} (j k : Fin n) {ψ : (Fin n → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) :
    annihilationOp j (creationOp k ψ) =
      (if j = k then ψ else 0) + creationOp k (annihilationOp j ψ) := by
  ext ζ
  rw [annihilationOp_apply, creationOp_def, partialDeriv_coord_mul j k hψ ζ]
  split_ifs with hjk <;> simp [creationOp_apply, annihilationOp_apply]

/-- Boson canonical commutation relation $[a_j, a_k^\dagger] = \delta_{jk}$ on entire functions. -/
theorem comm_annihilationOp_creationOp {n : ℕ} (j k : Fin n) {ψ : (Fin n → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) :
    annihilationOp j (creationOp k ψ) - creationOp k (annihilationOp j ψ) =
      if j = k then ψ else 0 := by
  rw [annihilationOp_creationOp j k hψ, add_sub_cancel_right]

/-- Boson canonical commutation relation $[a_j, a_k] = 0$ on entire functions. -/
theorem comm_annihilationOp {n : ℕ} (j k : Fin n) {ψ : (Fin n → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) :
    annihilationOp j (annihilationOp k ψ) - annihilationOp k (annihilationOp j ψ) = 0 := by
  simp only [annihilationOp_def, TauCeti.partialDeriv_comm hψ j k, sub_self]

/-- Boson canonical commutation relation $[a_j^\dagger, a_k^\dagger] = 0$. -/
theorem comm_creationOp {n : ℕ} (j k : Fin n) (ψ : (Fin n → ℂ) → ℂ) :
    creationOp j (creationOp k ψ) - creationOp k (creationOp j ψ) = 0 := by
  ext ζ; simp only [Pi.sub_apply, creationOp_apply, Pi.zero_apply]; ring

/-! ### 2. Two-Mode Bose–Hubbard Hamiltonian and Particle Conservation -/

/-- Two-mode population difference operator $N_0 - N_1 = \zeta_0 \partial_{\zeta_0} -
\zeta_1 \partial_{\zeta_1}$ on `(Fin 2 → ℂ) → ℂ`. -/
def modeDiffOp (ψ : (Fin 2 → ℂ) → ℂ) : (Fin 2 → ℂ) → ℂ := numberOp 0 ψ - numberOp 1 ψ

/-- Definitional unfolding of `modeDiffOp`. -/
theorem modeDiffOp_def (ψ : (Fin 2 → ℂ) → ℂ) : modeDiffOp ψ = numberOp 0 ψ - numberOp 1 ψ := by rfl

/-- Pointwise evaluation of `modeDiffOp`. -/
@[simp, grind =] theorem modeDiffOp_apply (ψ : (Fin 2 → ℂ) → ℂ) (ζ : Fin 2 → ℂ) :
    modeDiffOp ψ ζ = numberOp 0 ψ ζ - numberOp 1 ψ ζ := by rw [modeDiffOp_def, Pi.sub_apply]

/-- `modeDiffOp` preserves entire functions on `Fin 2 → ℂ`. -/
theorem differentiable_modeDiffOp {ψ : (Fin 2 → ℂ) → ℂ} (hψ : Differentiable ℂ ψ) :
    Differentiable ℂ (modeDiffOp ψ) := by
  rw [modeDiffOp_def]; exact (differentiable_numberOp 0 hψ).sub (differentiable_numberOp 1 hψ)

/-- `modeDiffOp` is additive on entire functions. -/
theorem modeDiffOp_add {φ ψ : (Fin 2 → ℂ) → ℂ} (hφ : Differentiable ℂ φ)
    (hψ : Differentiable ℂ ψ) : modeDiffOp (φ + ψ) = modeDiffOp φ + modeDiffOp ψ := by
  ext ζ; simp only [modeDiffOp_apply, Pi.add_apply, numberOp_add _ hφ hψ]; ring

/-- `modeDiffOp` preserves subtraction of entire functions. -/
theorem modeDiffOp_sub {φ ψ : (Fin 2 → ℂ) → ℂ} (hφ : Differentiable ℂ φ)
    (hψ : Differentiable ℂ ψ) : modeDiffOp (φ - ψ) = modeDiffOp φ - modeDiffOp ψ := by
  ext ζ; simp only [modeDiffOp_apply, Pi.sub_apply, numberOp_sub _ hφ hψ]; ring

/-- `modeDiffOp` commutes with complex scalar multiplication. -/
theorem modeDiffOp_smul (c : ℂ) (ψ : (Fin 2 → ℂ) → ℂ) :
    modeDiffOp (c • ψ) = c • modeDiffOp ψ := by
  ext ζ; simp only [modeDiffOp_apply, Pi.smul_apply, numberOp_smul, smul_eq_mul]; ring

/-- General two-mode Bose–Hubbard Hamiltonian
$H(\epsilon_0, \epsilon, \alpha) = \epsilon_0(a_1^\dagger a_1 - a_2^\dagger a_2) +
\epsilon(a_1^\dagger a_2 + a_2^\dagger a_1) + \alpha(a_1^\dagger a_1 - a_2^\dagger a_2)^2$. -/
def generalBoseHubbardOp (ε₀ ε α : ℂ) (ψ : (Fin 2 → ℂ) → ℂ) : (Fin 2 → ℂ) → ℂ :=
  ε₀ • modeDiffOp ψ +
    ε • (creationOp 0 (annihilationOp 1 ψ) + creationOp 1 (annihilationOp 0 ψ)) +
    α • modeDiffOp (modeDiffOp ψ)

/-- Definitional unfolding of `generalBoseHubbardOp`. -/
theorem generalBoseHubbardOp_def (ε₀ ε α : ℂ) (ψ : (Fin 2 → ℂ) → ℂ) :
    generalBoseHubbardOp ε₀ ε α ψ =
      ε₀ • modeDiffOp ψ +
        ε • (creationOp 0 (annihilationOp 1 ψ) + creationOp 1 (annihilationOp 0 ψ)) +
        α • modeDiffOp (modeDiffOp ψ) := by rfl

/-- Pointwise evaluation of `generalBoseHubbardOp`. -/
theorem generalBoseHubbardOp_apply (ε₀ ε α : ℂ) (ψ : (Fin 2 → ℂ) → ℂ) (ζ : Fin 2 → ℂ) :
    generalBoseHubbardOp ε₀ ε α ψ ζ =
      ε₀ * modeDiffOp ψ ζ +
        ε * (creationOp 0 (annihilationOp 1 ψ) ζ + creationOp 1 (annihilationOp 0 ψ) ζ) +
        α * modeDiffOp (modeDiffOp ψ) ζ := by rw [generalBoseHubbardOp_def]; rfl

/-- `generalBoseHubbardOp ε₀ ε α` preserves entire functions on `Fin 2 → ℂ`. -/
theorem differentiable_generalBoseHubbardOp (ε₀ ε α : ℂ) {ψ : (Fin 2 → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) : Differentiable ℂ (generalBoseHubbardOp ε₀ ε α ψ) := by
  rw [generalBoseHubbardOp_def]
  exact (((differentiable_modeDiffOp hψ).const_smul ε₀).add
    (((differentiable_creationOp 0 (differentiable_annihilationOp 1 hψ)).add
      (differentiable_creationOp 1 (differentiable_annihilationOp 0 hψ))).const_smul ε)).add
    ((differentiable_modeDiffOp (differentiable_modeDiffOp hψ)).const_smul α)

/-- `generalBoseHubbardOp ε₀ ε α` is additive on entire functions. -/
theorem generalBoseHubbardOp_add (ε₀ ε α : ℂ) {φ ψ : (Fin 2 → ℂ) → ℂ}
    (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ) :
    generalBoseHubbardOp ε₀ ε α (φ + ψ) =
      generalBoseHubbardOp ε₀ ε α φ + generalBoseHubbardOp ε₀ ε α ψ := by
  rw [generalBoseHubbardOp_def, modeDiffOp_add hφ hψ, annihilationOp_add 1 hφ hψ,
    annihilationOp_add 0 hφ hψ, creationOp_add, creationOp_add,
    modeDiffOp_add (differentiable_modeDiffOp hφ) (differentiable_modeDiffOp hψ)]
  ext ζ; simp [generalBoseHubbardOp_apply]; ring

/-- `generalBoseHubbardOp ε₀ ε α` commutes with complex scalar multiplication. -/
theorem generalBoseHubbardOp_smul (ε₀ ε α c : ℂ) (ψ : (Fin 2 → ℂ) → ℂ) :
    generalBoseHubbardOp ε₀ ε α (c • ψ) = c • generalBoseHubbardOp ε₀ ε α ψ := by
  simp only [generalBoseHubbardOp_def, modeDiffOp_smul, annihilationOp_smul, creationOp_smul]
  ext ζ; simp; ring

private lemma creationOp_annihilationOp_totalNumberOp {n : ℕ} (j k : Fin n)
    {ψ : (Fin n → ℂ) → ℂ} (hψ : Differentiable ℂ ψ) :
    creationOp j (annihilationOp k (totalNumberOp n ψ)) =
      totalNumberOp n (creationOp j (annihilationOp k ψ)) := by
  classical
  have hsingle : ∀ r : Fin n,
      creationOp j (annihilationOp k (numberOp r ψ)) -
        numberOp r (creationOp j (annihilationOp k ψ)) =
      (if k = r then creationOp j (annihilationOp r ψ) else 0) -
        (if r = j then creationOp r (annihilationOp k ψ) else 0) := fun r ↦ by
    have hL : creationOp j (annihilationOp k (numberOp r ψ)) =
        (if k = r then creationOp j (annihilationOp r ψ) else 0) +
          creationOp j (creationOp r (annihilationOp k (annihilationOp r ψ))) := by
      rw [numberOp_def, annihilationOp_creationOp k r (differentiable_annihilationOp r hψ),
        creationOp_add]
      split_ifs with hkr <;> [subst hkr; simp [creationOp_def]] <;> rfl
    have hR : numberOp r (creationOp j (annihilationOp k ψ)) =
        (if r = j then creationOp r (annihilationOp k ψ) else 0) +
          creationOp r (creationOp j (annihilationOp r (annihilationOp k ψ))) := by
      rw [numberOp_def, annihilationOp_creationOp r j (differentiable_annihilationOp k hψ),
        creationOp_add]
      split_ifs with hrj <;> [subst hrj; simp [creationOp_def]] <;> rfl
    rw [hL, hR, sub_eq_zero.mp (comm_annihilationOp k r hψ), sub_eq_zero.mp (comm_creationOp j r _)]
    abel
  have hsum_ann : ∀ (s : Finset (Fin n)) (F : Fin n → (Fin n → ℂ) → ℂ),
      (∀ r ∈ s, Differentiable ℂ (F r)) →
      annihilationOp k (fun ζ ↦ ∑ r ∈ s, F r ζ) = fun ζ ↦ ∑ r ∈ s, annihilationOp k (F r) ζ := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, annihilationOp_def]; exact TauCeti.partialDeriv_zero_fun k
    | insert a s ha ih =>
      have heq : (fun ζ ↦ ∑ r ∈ s, F r ζ) = ∑ r ∈ s, F r := by ext ζ; simp
      have hdiff_rest : Differentiable ℂ (fun ζ ↦ ∑ r ∈ s, F r ζ) := by
        rw [heq]; exact Differentiable.sum fun r hr ↦ hF r (Finset.mem_insert_of_mem hr)
      have hsum_fun : (fun ζ ↦ ∑ r ∈ insert a s, F r ζ) = F a + fun ζ ↦ ∑ r ∈ s, F r ζ := by
        ext ζ; simp [Finset.sum_insert ha]
      rw [hsum_fun, annihilationOp_add k (hF a (Finset.mem_insert_self a s)) hdiff_rest,
        ih fun r hr ↦ hF r (Finset.mem_insert_of_mem hr)]
      ext ζ; simp [Finset.sum_insert ha]
  ext ζ
  have hL_sum : creationOp j (annihilationOp k (totalNumberOp n ψ)) ζ =
      ∑ r : Fin n, creationOp j (annihilationOp k (numberOp r ψ)) ζ := by
    rw [creationOp_apply, totalNumberOp_def, hsum_ann _ _ fun r _ ↦ differentiable_numberOp r hψ]
    simp only [Finset.mul_sum, creationOp_apply]
  have hsub : ∑ r : Fin n,
      (creationOp j (annihilationOp k (numberOp r ψ)) ζ -
        numberOp r (creationOp j (annihilationOp k ψ)) ζ) = 0 := by
    have hpt : ∀ r : Fin n,
        creationOp j (annihilationOp k (numberOp r ψ)) ζ -
          numberOp r (creationOp j (annihilationOp k ψ)) ζ =
        (if k = r then creationOp j (annihilationOp r ψ) ζ else 0) -
          (if r = j then creationOp r (annihilationOp k ψ) ζ else 0) := fun r ↦ by
      have hr := congrFun (hsingle r) ζ
      simpa only [Pi.sub_apply, apply_ite (fun f : (Fin n → ℂ) → ℂ ↦ f ζ),
        Pi.zero_apply] using hr
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, sub_self]
  rw [hL_sum, totalNumberOp_apply]
  rw [Finset.sum_sub_distrib] at hsub
  exact sub_eq_zero.mp hsub

private lemma modeDiffOp_totalNumberOp {ψ : (Fin 2 → ℂ) → ℂ} (hψ : Differentiable ℂ ψ) :
    modeDiffOp (totalNumberOp 2 ψ) = totalNumberOp 2 (modeDiffOp ψ) := by
  have hsub := totalNumberOp_sub 2 (differentiable_numberOp 0 hψ) (differentiable_numberOp 1 hψ)
  rw [modeDiffOp_def, numberOp_def, numberOp_def,
    creationOp_annihilationOp_totalNumberOp 0 0 hψ,
    creationOp_annihilationOp_totalNumberOp 1 1 hψ]
  exact hsub.symm

/-- Particle number conservation $[H(\epsilon_0, \epsilon, \alpha), N] = 0$ on entire functions. -/
theorem comm_generalBoseHubbardOp_totalNumberOp (ε₀ ε α : ℂ) {ψ : (Fin 2 → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) :
    generalBoseHubbardOp ε₀ ε α (totalNumberOp 2 ψ) -
      totalNumberOp 2 (generalBoseHubbardOp ε₀ ε α ψ) = 0 := by
  have hmd := modeDiffOp_totalNumberOp hψ
  have hhop : creationOp 0 (annihilationOp 1 (totalNumberOp 2 ψ)) +
      creationOp 1 (annihilationOp 0 (totalNumberOp 2 ψ)) =
      totalNumberOp 2 (creationOp 0 (annihilationOp 1 ψ) + creationOp 1 (annihilationOp 0 ψ)) := by
    rw [creationOp_annihilationOp_totalNumberOp 0 1 hψ,
      creationOp_annihilationOp_totalNumberOp 1 0 hψ,
      totalNumberOp_add 2 (differentiable_creationOp 0 (differentiable_annihilationOp 1 hψ))
        (differentiable_creationOp 1 (differentiable_annihilationOp 0 hψ))]
  have hsq : modeDiffOp (modeDiffOp (totalNumberOp 2 ψ)) =
      totalNumberOp 2 (modeDiffOp (modeDiffOp ψ)) := by
    rw [hmd, modeDiffOp_totalNumberOp (differentiable_modeDiffOp hψ)]
  have hdiff₁ : Differentiable ℂ (ε₀ • modeDiffOp ψ) := (differentiable_modeDiffOp hψ).const_smul ε₀
  have hdiff₂ : Differentiable ℂ
      (ε • (creationOp 0 (annihilationOp 1 ψ) + creationOp 1 (annihilationOp 0 ψ))) :=
    ((differentiable_creationOp 0 (differentiable_annihilationOp 1 hψ)).add
      (differentiable_creationOp 1 (differentiable_annihilationOp 0 hψ))).const_smul ε
  have hdiff₃ : Differentiable ℂ (α • modeDiffOp (modeDiffOp ψ)) :=
    (differentiable_modeDiffOp (differentiable_modeDiffOp hψ)).const_smul α
  rw [generalBoseHubbardOp_def, hsq, hhop, hmd,
    ← totalNumberOp_smul 2 ε₀, ← totalNumberOp_smul 2 ε, ← totalNumberOp_smul 2 α,
    ← totalNumberOp_add 2 hdiff₁ hdiff₂, ← totalNumberOp_add 2 (hdiff₁.add hdiff₂) hdiff₃]
  exact sub_self _

/-- The non-Hermitian two-mode Bose–Hubbard Hamiltonian ($\epsilon_0 = 1$, $\epsilon = i\gamma$,
$\alpha \in \mathbb{R}$) acting on `(Fin 2 → ℂ) → ℂ`. -/
def boseHubbardOp (γ α : ℝ) (ψ : (Fin 2 → ℂ) → ℂ) : (Fin 2 → ℂ) → ℂ :=
  generalBoseHubbardOp 1 (I * γ) α ψ

/-- Definitional unfolding of `boseHubbardOp`. -/
theorem boseHubbardOp_def (γ α : ℝ) (ψ : (Fin 2 → ℂ) → ℂ) :
    boseHubbardOp γ α ψ = generalBoseHubbardOp 1 (I * γ) α ψ := by rfl

/-- Pointwise evaluation of `boseHubbardOp`. -/
@[simp, grind =] theorem boseHubbardOp_apply (γ α : ℝ) (ψ : (Fin 2 → ℂ) → ℂ) (ζ : Fin 2 → ℂ) :
    boseHubbardOp γ α ψ ζ =
      modeDiffOp ψ ζ + (I * (γ : ℂ)) *
          (creationOp 0 (annihilationOp 1 ψ) ζ + creationOp 1 (annihilationOp 0 ψ) ζ) +
        (α : ℂ) * modeDiffOp (modeDiffOp ψ) ζ := by
  simp [boseHubbardOp_def, generalBoseHubbardOp_apply]

/-- `boseHubbardOp γ α` preserves entire functions on `Fin 2 → ℂ`. -/
theorem differentiable_boseHubbardOp (γ α : ℝ) {ψ : (Fin 2 → ℂ) → ℂ} (hψ : Differentiable ℂ ψ) :
    Differentiable ℂ (boseHubbardOp γ α ψ) :=
  differentiable_generalBoseHubbardOp 1 (I * γ) α hψ

/-- `boseHubbardOp γ α` is additive on entire functions. -/
theorem boseHubbardOp_add (γ α : ℝ) {φ ψ : (Fin 2 → ℂ) → ℂ}
    (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ) :
    boseHubbardOp γ α (φ + ψ) = boseHubbardOp γ α φ + boseHubbardOp γ α ψ :=
  generalBoseHubbardOp_add 1 (I * γ) α hφ hψ

/-- `boseHubbardOp γ α` commutes with complex scalar multiplication. -/
theorem boseHubbardOp_smul (γ α : ℝ) (c : ℂ) (ψ : (Fin 2 → ℂ) → ℂ) :
    boseHubbardOp γ α (c • ψ) = c • boseHubbardOp γ α ψ :=
  generalBoseHubbardOp_smul 1 (I * γ) α c ψ

/-- Particle number conservation $[H, N] = 0$ for `boseHubbardOp γ α` on entire functions. -/
theorem comm_boseHubbardOp_totalNumberOp (γ α : ℝ) {ψ : (Fin 2 → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) :
    boseHubbardOp γ α (totalNumberOp 2 ψ) - totalNumberOp 2 (boseHubbardOp γ α ψ) = 0 :=
  comm_generalBoseHubbardOp_totalNumberOp 1 (I * γ) α hψ

/-- The formal adjoint Bose–Hubbard Hamiltonian $H^\star$ ($\epsilon_0 = 1$, $\epsilon = -i\gamma$,
$\alpha \in \mathbb{R}$) acting on `(Fin 2 → ℂ) → ℂ`. -/
def boseHubbardAdjointOp (γ α : ℝ) (ψ : (Fin 2 → ℂ) → ℂ) : (Fin 2 → ℂ) → ℂ :=
  generalBoseHubbardOp 1 (-I * γ) α ψ

/-- Definitional unfolding of `boseHubbardAdjointOp`. -/
theorem boseHubbardAdjointOp_def (γ α : ℝ) (ψ : (Fin 2 → ℂ) → ℂ) :
    boseHubbardAdjointOp γ α ψ = generalBoseHubbardOp 1 (-I * γ) α ψ := by rfl

/-- Pointwise evaluation of `boseHubbardAdjointOp`. -/
@[simp, grind =] theorem boseHubbardAdjointOp_apply (γ α : ℝ) (ψ : (Fin 2 → ℂ) → ℂ)
    (ζ : Fin 2 → ℂ) :
    boseHubbardAdjointOp γ α ψ ζ =
      modeDiffOp ψ ζ + (-I * (γ : ℂ)) *
          (creationOp 0 (annihilationOp 1 ψ) ζ + creationOp 1 (annihilationOp 0 ψ) ζ) +
        (α : ℂ) * modeDiffOp (modeDiffOp ψ) ζ := by
  simp [boseHubbardAdjointOp_def, generalBoseHubbardOp_apply]

/-- `boseHubbardAdjointOp γ α` preserves entire functions on `Fin 2 → ℂ`. -/
theorem differentiable_boseHubbardAdjointOp (γ α : ℝ) {ψ : (Fin 2 → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) : Differentiable ℂ (boseHubbardAdjointOp γ α ψ) :=
  differentiable_generalBoseHubbardOp 1 (-I * γ) α hψ

/-- `boseHubbardAdjointOp γ α` is additive on entire functions. -/
theorem boseHubbardAdjointOp_add (γ α : ℝ) {φ ψ : (Fin 2 → ℂ) → ℂ}
    (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ) :
    boseHubbardAdjointOp γ α (φ + ψ) =
      boseHubbardAdjointOp γ α φ + boseHubbardAdjointOp γ α ψ :=
  generalBoseHubbardOp_add 1 (-I * γ) α hφ hψ

/-- `boseHubbardAdjointOp γ α` commutes with complex scalar multiplication. -/
theorem boseHubbardAdjointOp_smul (γ α : ℝ) (c : ℂ) (ψ : (Fin 2 → ℂ) → ℂ) :
    boseHubbardAdjointOp γ α (c • ψ) = c • boseHubbardAdjointOp γ α ψ :=
  generalBoseHubbardOp_smul 1 (-I * γ) α c ψ

/-- Particle number conservation $[H^\star, N] = 0$ for `boseHubbardAdjointOp γ α`. -/
theorem comm_boseHubbardAdjointOp_totalNumberOp (γ α : ℝ) {ψ : (Fin 2 → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) :
    boseHubbardAdjointOp γ α (totalNumberOp 2 ψ) -
      totalNumberOp 2 (boseHubbardAdjointOp γ α ψ) = 0 :=
  comm_generalBoseHubbardOp_totalNumberOp 1 (-I * γ) α hψ

/-! ### 3. Action on Derivative Reproducing Kernels and Proposition 1 -/

private lemma iteratedDeriv_const_succ (c : ℂ) (k : ℕ) (x : ℂ) :
    iteratedDeriv (k + 1) (fun _ : ℂ ↦ c) x = 0 := by
  induction k generalizing x with
  | zero => rw [Nat.zero_add, iteratedDeriv_one, deriv_const']
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv (k + 1) (fun _ : ℂ ↦ c) = fun _ ↦ 0 from funext ih,
      deriv_const']

private lemma multiPartialDeriv_coord {n : ℕ} (β : Fin n → ℕ) (j : Fin n) (u : Fin n → ℂ) :
    multiPartialDeriv β (fun v : Fin n → ℂ ↦ v j) u =
      if β = 0 then u j else if β = Pi.single j 1 then 1 else 0 := by
  classical
  let g : Fin n → ℂ → ℂ := fun i ↦ if i = j then id else fun _ ↦ 1
  have hg : ∀ i, Differentiable ℂ (g i) := fun i ↦ by
    dsimp [g]; split_ifs; exacts [differentiable_id, differentiable_const 1]
  have hfun : (fun v : Fin n → ℂ ↦ v j) = fun v ↦ ∏ i : Fin n, g i (v i) := by
    ext v; rw [Finset.prod_eq_single j]
    · simp [g]
    · intro i _ hij; simp [g, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hfun, congrFun (multiPartialDeriv_prod β hg) u]
  by_cases h0 : β = 0
  · subst h0; simp only [↓reduceIte, Pi.zero_apply, iteratedDeriv_zero]
    rw [Finset.prod_eq_single j]
    · simp [g]
    · intro i _ hij; simp [g, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    by_cases h1 : β = Pi.single j 1
    · subst h1; simp only [↓reduceIte]
      rw [Finset.prod_eq_single j]
      · simp [g]
      · intro i _ hij; simp [g, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      by_cases hother : ∃ i : Fin n, i ≠ j ∧ β i ≠ 0
      · obtain ⟨i, hij, hβi⟩ := hother
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hβi
        have hgi : g i = fun _ ↦ 1 := by simp [g, hij]
        rw [hgi, hk, iteratedDeriv_const_succ]
      · push Not at hother
        have hge : 2 ≤ β j := by
          by_contra hlt
          have hle1 : β j ≤ 1 := by omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hzj | hoj
          · exact h0 (funext fun i ↦ by
              by_cases hij : i = j
              · subst hij; exact hzj
              · exact hother i hij)
          · exact h1 (funext fun i ↦ by
              by_cases hij : i = j
              · subst hij; simp [hoj]
              · simp [hother i hij, Pi.single_eq_of_ne hij])
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge
        have hgj : g j = id := by simp [g]
        have hd1 : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
        rw [hgj, hk, iteratedDeriv_succ', hd1, iteratedDeriv_const_succ]

/-- Differential product identity for `multiPartialDeriv m (fun u ↦ u j * φ u)` on entire
functions. -/
theorem multiPartialDeriv_coord_mul {n : ℕ} (j : Fin n) (m : Fin n → ℕ)
    {φ : (Fin n → ℂ) → ℂ} (hφ : Differentiable ℂ φ) (ζ : Fin n → ℂ) :
    multiPartialDeriv m (fun u ↦ u j * φ u) ζ =
      (m j : ℂ) * multiPartialDeriv (m - Pi.single j 1) φ ζ +
        ζ j * multiPartialDeriv m φ ζ := by
  classical
  rw [show (fun u : Fin n → ℂ ↦ u j * φ u) = (fun u ↦ u j) * φ from rfl,
    multiPartialDeriv_mul m (differentiable_apply j) hφ]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, multiPartialDeriv_coord]
  have hterm : ∀ β ∈ multiIndexIic m,
      ((∏ i, (m i).choose (β i) : ℕ) : ℂ) *
        ((if β = 0 then ζ j else if β = Pi.single j 1 then 1 else 0) *
          multiPartialDeriv (m - β) φ ζ) =
      if β = 0 then ζ j * multiPartialDeriv m φ ζ
      else if β = Pi.single j 1 then (m j : ℂ) * multiPartialDeriv (m - Pi.single j 1) φ ζ
      else 0 := fun β _ ↦ by
    by_cases h0 : β = 0
    · subst h0
      have hm0 : m - (0 : Fin n → ℕ) = m := funext fun _ ↦ Nat.sub_zero _
      simp only [↓reduceIte, Pi.zero_apply, Nat.choose_zero_right, Finset.prod_const_one,
        Nat.cast_one, one_mul, hm0]
    · by_cases h1 : β = Pi.single j 1
      · subst h1
        have hne : (Pi.single j 1 : Fin n → ℕ) ≠ 0 := fun h ↦ by
          have := congrFun h j; simp at this
        have hch : (∏ i, (m i).choose ((Pi.single j 1 : Fin n → ℕ) i) : ℕ) = m j := by
          rw [Finset.prod_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ↓reduceIte, hch, one_mul]
      · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
          ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have hmem0 : (0 : Fin n → ℕ) ∈ multiIndexIic m := mem_multiIndexIic.mpr (fun _ ↦ Nat.zero_le _)
  rw [← Finset.add_sum_erase _ _ hmem0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  by_cases hmj : m j = 0
  · have hrest : ∑ x ∈ (multiIndexIic m).erase 0,
        (if x = 0 then ζ j * multiPartialDeriv m φ ζ
          else if x = Pi.single j 1 then
            (m j : ℂ) * multiPartialDeriv (m - Pi.single j 1) φ ζ else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        have hxm : x ≤ m := mem_multiIndexIic.mp (Finset.mem_erase.mp hx).2
        have hx1 : x ≠ Pi.single j 1 := fun heq ↦ by
          have hle := hxm j; rw [heq, Pi.single_eq_same, hmj] at hle
          exact Nat.not_succ_le_zero 0 hle
        simp [hx0, hx1]
    rw [hrest, add_zero, hmj]; simp
  · have hmem1 : (Pi.single j 1 : Fin n → ℕ) ∈ (multiIndexIic m).erase 0 := by
      refine Finset.mem_erase.mpr ⟨fun h ↦ by have := congrFun h j; simp at this,
        mem_multiIndexIic.mpr fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; simp only [Pi.single_eq_same]; exact Nat.pos_of_ne_zero hmj
      · simp [Pi.single_eq_of_ne hij]
    rw [← Finset.add_sum_erase _ _ hmem1]
    have hne : (Pi.single j 1 : Fin n → ℕ) ≠ 0 := fun h ↦ by
      have := congrFun h j; simp at this
    have hrest : ∑ x ∈ ((multiIndexIic m).erase 0).erase (Pi.single j 1),
        (if x = 0 then ζ j * multiPartialDeriv m φ ζ
          else if x = Pi.single j 1 then
            (m j : ℂ) * multiPartialDeriv (m - Pi.single j 1) φ ζ else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx1 : x ≠ Pi.single j 1 := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hx0, hx1]
    rw [hrest, add_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_comm]

/-- Differential action of `multiPartialDeriv m` on $a_j^\dagger a_k \psi$. -/
theorem multiPartialDeriv_creationOp_annihilationOp {n : ℕ} (j k : Fin n) (m : Fin n → ℕ)
    {ψ : (Fin n → ℂ) → ℂ} (hψ : Differentiable ℂ ψ) (ζ : Fin n → ℂ) :
    multiPartialDeriv m (creationOp j (annihilationOp k ψ)) ζ =
      (m j : ℂ) * multiPartialDeriv (m - Pi.single j 1 + Pi.single k 1) ψ ζ +
        ζ j * multiPartialDeriv (m + Pi.single k 1) ψ ζ := by
  rw [creationOp_def, annihilationOp_def,
    multiPartialDeriv_coord_mul j m (TauCeti.differentiable_partialDeriv hψ k) ζ]
  have h1 : TauCeti.partialDeriv k ψ = multiPartialDeriv (Pi.single k 1) ψ := by
    rw [multiPartialDeriv_single, Function.iterate_one]
  rw [h1, ← multiPartialDeriv_add_index (m - Pi.single j 1) (Pi.single k 1) hψ,
    ← multiPartialDeriv_add_index m (Pi.single k 1) hψ]

/-- Differential action of `multiPartialDeriv m` on $N_j \psi = a_j^\dagger a_j \psi$. -/
theorem multiPartialDeriv_numberOp {n : ℕ} (j : Fin n) (m : Fin n → ℕ)
    {ψ : (Fin n → ℂ) → ℂ} (hψ : Differentiable ℂ ψ) (ζ : Fin n → ℂ) :
    multiPartialDeriv m (numberOp j ψ) ζ =
      (m j : ℂ) * multiPartialDeriv m ψ ζ +
        ζ j * multiPartialDeriv (m + Pi.single j 1) ψ ζ := by
  rw [numberOp_def, multiPartialDeriv_creationOp_annihilationOp j j m hψ ζ]
  by_cases hmj : m j = 0
  · simp [hmj]
  · have hm_eq : m - Pi.single j 1 + Pi.single j 1 = m := funext fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne hij]
    rw [hm_eq]

/-- Differential action of `multiPartialDeriv m` on `modeDiffOp ψ`. -/
theorem multiPartialDeriv_modeDiffOp (m : Fin 2 → ℕ) {ψ : (Fin 2 → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) (ζ : Fin 2 → ℂ) :
    multiPartialDeriv m (modeDiffOp ψ) ζ =
      ((m 0 : ℂ) * multiPartialDeriv m ψ ζ + ζ 0 * multiPartialDeriv (m + Pi.single 0 1) ψ ζ) -
        ((m 1 : ℂ) * multiPartialDeriv m ψ ζ +
          ζ 1 * multiPartialDeriv (m + Pi.single 1 1) ψ ζ) := by
  rw [modeDiffOp_def, multiPartialDeriv_sub m (differentiable_numberOp 0 hψ)
    (differentiable_numberOp 1 hψ)]
  simp only [Pi.sub_apply, multiPartialDeriv_numberOp _ m hψ ζ]

private lemma mul_prod_fockDerivKernelFun {n : ℕ} (k : Fin n) (α : Fin n → ℕ) (ζ u : Fin n → ℂ) :
    u k * (∏ i : Fin n, u i ^ α i * Complex.exp (u i * conj (ζ i))) =
      ∏ i : Fin n, u i ^ ((α + Pi.single k 1 : Fin n → ℕ) i) *
        Complex.exp (u i * conj (ζ i)) := by
  have hk_mem : k ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ k
  have hL : (∏ i : Fin n, u i ^ α i * Complex.exp (u i * conj (ζ i))) =
      (u k ^ α k * Complex.exp (u k * conj (ζ k))) *
        ∏ i ∈ Finset.univ.erase k, u i ^ α i * Complex.exp (u i * conj (ζ i)) :=
    (Finset.mul_prod_erase Finset.univ _ hk_mem).symm
  have hR : (∏ i : Fin n, u i ^ ((α + Pi.single k 1 : Fin n → ℕ) i) *
        Complex.exp (u i * conj (ζ i))) =
      (u k ^ ((α + Pi.single k 1 : Fin n → ℕ) k) * Complex.exp (u k * conj (ζ k))) *
        ∏ i ∈ Finset.univ.erase k,
          u i ^ ((α + Pi.single k 1 : Fin n → ℕ) i) * Complex.exp (u i * conj (ζ i)) :=
    (Finset.mul_prod_erase Finset.univ _ hk_mem).symm
  rw [hL, hR, ← mul_assoc]
  congr 1
  · simp only [Pi.add_apply, Pi.single_eq_same, pow_add, pow_one]; ring
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Pi.add_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]

/-- Explicit image of $a_k^\dagger a_j K_\zeta^{[m]}$ in `MultiBargmannFockSpace 1 n`. -/
def creationAnnihilationKernel {n : ℕ} (k j : Fin n) (m : Fin n → ℕ) (ζ : Fin n → ℂ) :
    MultiBargmannFockSpace 1 n :=
  (m j : ℂ) • fockDerivKernel n (m - Pi.single j 1 + Pi.single k 1) ζ +
    conj (ζ j) • fockDerivKernel n (m + Pi.single k 1) ζ

/-- Definitional unfolding of `creationAnnihilationKernel`. -/
theorem creationAnnihilationKernel_def {n : ℕ} (k j : Fin n) (m : Fin n → ℕ) (ζ : Fin n → ℂ) :
    creationAnnihilationKernel k j m ζ =
      (m j : ℂ) • fockDerivKernel n (m - Pi.single j 1 + Pi.single k 1) ζ +
        conj (ζ j) • fockDerivKernel n (m + Pi.single k 1) ζ := by rw [creationAnnihilationKernel]

/-- Function coercion of `creationAnnihilationKernel k j m ζ` equals
$a_k^\dagger a_j K_\zeta^{[m]}$. -/
theorem coe_creationAnnihilationKernel {n : ℕ} (k j : Fin n) (m : Fin n → ℕ) (ζ : Fin n → ℂ) :
    (creationAnnihilationKernel k j m ζ : (Fin n → ℂ) → ℂ) =
      creationOp k (annihilationOp j (fockDerivKernel n m ζ)) := by
  classical
  ext u
  rw [creationAnnihilationKernel_def, MultiBargmannFockSpace.add_apply,
    MultiBargmannFockSpace.smul_apply, MultiBargmannFockSpace.smul_apply,
    fockDerivKernel_apply, fockDerivKernel_apply, creationOp_apply, annihilationOp_apply,
    fockDerivKernel_def]
  let g : Fin n → ℂ → ℂ := fun i w ↦ w ^ m i * Complex.exp (w * conj (ζ i))
  have hg : ∀ i, Differentiable ℂ (g i) := fun i ↦ by dsimp [g]; fun_prop
  rw [show (fun u : Fin n → ℂ ↦ ∏ i : Fin n, u i ^ m i * Complex.exp (u i * conj (ζ i))) =
      fun u ↦ ∏ i : Fin n, g i (u i) from rfl, TauCeti.partialDeriv_prod hg j]
  dsimp only
  have hp : HasDerivAt (fun w : ℂ ↦ w ^ m j) ((m j : ℂ) * u j ^ (m j - 1)) (u j) :=
    hasDerivAt_pow (m j) (u j)
  have he : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * conj (ζ j)))
      (Complex.exp (u j * conj (ζ j)) * conj (ζ j)) (u j) := by
    simpa using ((hasDerivAt_id (u j)).mul_const (conj (ζ j))).cexp
  have hdg : HasDerivAt (g j) (((m j : ℂ) * u j ^ (m j - 1)) *
      Complex.exp (u j * conj (ζ j)) +
      u j ^ m j * (Complex.exp (u j * conj (ζ j)) * conj (ζ j))) (u j) := hp.mul he
  have hj_mem : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i ↦ Function.update g j (deriv (g j)) i (u i)) hj_mem, Function.update_self, hdg.deriv]
  have hprod_erase : ∏ i ∈ Finset.univ.erase j, Function.update g j (deriv (g j)) i (u i) =
      ∏ i ∈ Finset.univ.erase j, g i (u i) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hprod_erase, add_mul, mul_add]
  have hterm2 : u k * (u j ^ m j * (Complex.exp (u j * conj (ζ j)) * conj (ζ j)) *
      ∏ i ∈ Finset.univ.erase j, g i (u i)) =
      conj (ζ j) * ∏ i : Fin n, u i ^ ((m + Pi.single k 1 : Fin n → ℕ) i) *
        Complex.exp (u i * conj (ζ i)) := by
    have hjoin : g j (u j) * ∏ i ∈ Finset.univ.erase j, g i (u i) =
        ∏ i : Fin n, u i ^ m i * Complex.exp (u i * conj (ζ i)) :=
      Finset.mul_prod_erase Finset.univ (fun i ↦ g i (u i)) hj_mem
    calc u k * (u j ^ m j * (Complex.exp (u j * conj (ζ j)) * conj (ζ j)) *
            ∏ i ∈ Finset.univ.erase j, g i (u i))
        = conj (ζ j) * (u k * (g j (u j) * ∏ i ∈ Finset.univ.erase j, g i (u i))) := by
            dsimp [g]; ring
      _ = conj (ζ j) * ∏ i : Fin n, u i ^ ((m + Pi.single k 1 : Fin n → ℕ) i) *
            Complex.exp (u i * conj (ζ i)) := by rw [hjoin, mul_prod_fockDerivKernelFun]
  have hterm1 : u k * ((m j : ℂ) * u j ^ (m j - 1) * Complex.exp (u j * conj (ζ j)) *
      ∏ i ∈ Finset.univ.erase j, g i (u i)) =
      (m j : ℂ) * ∏ i : Fin n, u i ^ ((m - Pi.single j 1 + Pi.single k 1 : Fin n → ℕ) i) *
        Complex.exp (u i * conj (ζ i)) := by
    by_cases hmj : m j = 0
    · simp [hmj]
    · have hjoin : (u j ^ (m j - 1) * Complex.exp (u j * conj (ζ j))) *
          ∏ i ∈ Finset.univ.erase j, g i (u i) =
          ∏ i : Fin n, u i ^ ((m - Pi.single j 1 : Fin n → ℕ) i) *
            Complex.exp (u i * conj (ζ i)) := by
        have hR : (∏ i : Fin n, u i ^ ((m - Pi.single j 1 : Fin n → ℕ) i) *
              Complex.exp (u i * conj (ζ i))) =
            (u j ^ ((m - Pi.single j 1 : Fin n → ℕ) j) * Complex.exp (u j * conj (ζ j))) *
              ∏ i ∈ Finset.univ.erase j,
                u i ^ ((m - Pi.single j 1 : Fin n → ℕ) i) * Complex.exp (u i * conj (ζ i)) :=
          (Finset.mul_prod_erase Finset.univ _ hj_mem).symm
        rw [hR]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          simp [g, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
      calc u k * ((m j : ℂ) * u j ^ (m j - 1) * Complex.exp (u j * conj (ζ j)) *
              ∏ i ∈ Finset.univ.erase j, g i (u i))
          = (m j : ℂ) * (u k * ((u j ^ (m j - 1) * Complex.exp (u j * conj (ζ j))) *
              ∏ i ∈ Finset.univ.erase j, g i (u i))) := by ring
        _ = (m j : ℂ) * ∏ i : Fin n,
              u i ^ ((m - Pi.single j 1 + Pi.single k 1 : Fin n → ℕ) i) *
                Complex.exp (u i * conj (ζ i)) := by rw [hjoin, mul_prod_fockDerivKernelFun]
  rw [hterm1, hterm2]

/-- Inner product of `creationAnnihilationKernel k j m ζ` with any
`ψ : MultiBargmannFockSpace 1 n`. -/
theorem inner_creationAnnihilationKernel_left {n : ℕ} (k j : Fin n) (m : Fin n → ℕ)
    (ζ : Fin n → ℂ) (ψ : MultiBargmannFockSpace 1 n) :
    ⟪creationAnnihilationKernel k j m ζ, ψ⟫_ℂ =
      multiPartialDeriv m (creationOp j (annihilationOp k ψ)) ζ := by
  rw [creationAnnihilationKernel_def, inner_add_left, inner_smul_left, inner_smul_left,
    inner_fockDerivKernel_left, inner_fockDerivKernel_left,
    multiPartialDeriv_creationOp_annihilationOp j k m ψ.differentiable ζ]
  simp

/-- Explicit image of $N_j K_\zeta^{[m]}$ in `MultiBargmannFockSpace 1 n`. -/
def numberOpKernel {n : ℕ} (j : Fin n) (m : Fin n → ℕ) (ζ : Fin n → ℂ) :
    MultiBargmannFockSpace 1 n :=
  (m j : ℂ) • fockDerivKernel n m ζ + conj (ζ j) • fockDerivKernel n (m + Pi.single j 1) ζ

/-- Definitional unfolding of `numberOpKernel`. -/
theorem numberOpKernel_def {n : ℕ} (j : Fin n) (m : Fin n → ℕ) (ζ : Fin n → ℂ) :
    numberOpKernel j m ζ = (m j : ℂ) • fockDerivKernel n m ζ +
      conj (ζ j) • fockDerivKernel n (m + Pi.single j 1) ζ := by rw [numberOpKernel]

/-- `creationAnnihilationKernel j j m ζ` coincides with `numberOpKernel j m ζ`. -/
theorem creationAnnihilationKernel_self {n : ℕ} (j : Fin n) (m : Fin n → ℕ) (ζ : Fin n → ℂ) :
    creationAnnihilationKernel j j m ζ = numberOpKernel j m ζ := by
  rw [creationAnnihilationKernel_def, numberOpKernel_def]
  by_cases hmj : m j = 0
  · simp [hmj]
  · have hm_eq : m - Pi.single j 1 + Pi.single j 1 = m := funext fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne hij]
    rw [hm_eq]

/-- Function coercion of `numberOpKernel j m ζ` equals `numberOp j (fockDerivKernel n m ζ)`. -/
theorem coe_numberOpKernel {n : ℕ} (j : Fin n) (m : Fin n → ℕ) (ζ : Fin n → ℂ) :
    (numberOpKernel j m ζ : (Fin n → ℂ) → ℂ) = numberOp j (fockDerivKernel n m ζ) := by
  rw [← creationAnnihilationKernel_self, coe_creationAnnihilationKernel, numberOp_def]

/-- Inner product of `numberOpKernel j m ζ` with any `ψ : MultiBargmannFockSpace 1 n`. -/
theorem inner_numberOpKernel_left {n : ℕ} (j : Fin n) (m : Fin n → ℕ) (ζ : Fin n → ℂ)
    (ψ : MultiBargmannFockSpace 1 n) :
    ⟪numberOpKernel j m ζ, ψ⟫_ℂ = multiPartialDeriv m (numberOp j ψ) ζ := by
  rw [← creationAnnihilationKernel_self, inner_creationAnnihilationKernel_left, numberOp_def]

/-- Componentwise kernel adjoint identity for `numberOp j` on `MultiBargmannFockSpace 1 n`. -/
theorem inner_fockDerivKernel_numberOp {n : ℕ} (j : Fin n) (m : Fin n → ℕ) (ζ : Fin n → ℂ)
    {ψ : MultiBargmannFockSpace 1 n}
    (hmem : MemLp (numberOp j ψ) 2 (gaussianPiMeasure 1 n)) :
    ⟪fockDerivKernel n m ζ,
        MultiBargmannFockSpace.ofEntire (differentiable_numberOp j ψ.differentiable) hmem⟫_ℂ =
      ⟪numberOpKernel j m ζ, ψ⟫_ℂ := by
  rw [inner_fockDerivKernel_left, MultiBargmannFockSpace.coe_ofEntire, inner_numberOpKernel_left]

/-- Explicit image of $(-i u_1 \partial_{u_0}) K_\zeta^{[m]}$ in `MultiBargmannFockSpace 1 2`. -/
def iHoppingAdjointKernel (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) : MultiBargmannFockSpace 1 2 :=
  (-I) • creationAnnihilationKernel 1 0 m ζ

/-- Definitional unfolding of `iHoppingAdjointKernel`. -/
theorem iHoppingAdjointKernel_def (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    iHoppingAdjointKernel m ζ = (-I) • creationAnnihilationKernel 1 0 m ζ := by
  rw [iHoppingAdjointKernel]

/-- Function coercion of `iHoppingAdjointKernel m ζ` equals
`(-I) • creationOp 1 (annihilationOp 0 (fockDerivKernel 2 m ζ))`. -/
theorem coe_iHoppingAdjointKernel (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    (iHoppingAdjointKernel m ζ : (Fin 2 → ℂ) → ℂ) =
      (-I) • creationOp 1 (annihilationOp 0 (fockDerivKernel 2 m ζ)) := by
  ext u
  rw [iHoppingAdjointKernel_def, MultiBargmannFockSpace.smul_apply,
    coe_creationAnnihilationKernel, Pi.smul_apply, smul_eq_mul]

/-- Componentwise kernel adjoint identity for $i u_0 \partial_{u_1}$ vs $-i u_1 \partial_{u_0}$. -/
theorem inner_fockDerivKernel_I_hopping (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ)
    {ψ : MultiBargmannFockSpace 1 2}
    (hmem : MemLp (I • creationOp 0 (annihilationOp 1 ψ)) 2 (gaussianPiMeasure 1 2)) :
    ⟪fockDerivKernel 2 m ζ,
        MultiBargmannFockSpace.ofEntire
          ((differentiable_creationOp 0
            (differentiable_annihilationOp 1 ψ.differentiable)).const_smul I) hmem⟫_ℂ =
      ⟪iHoppingAdjointKernel m ζ, ψ⟫_ℂ := by
  rw [inner_fockDerivKernel_left, MultiBargmannFockSpace.coe_ofEntire,
    multiPartialDeriv_const_smul, Pi.smul_apply, smul_eq_mul, iHoppingAdjointKernel_def,
    inner_smul_left, inner_creationAnnihilationKernel_left]
  simp

/-- Explicit image of `modeDiffOp (fockDerivKernel 2 m ζ)` in `MultiBargmannFockSpace 1 2`. -/
def modeDiffKernel (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) : MultiBargmannFockSpace 1 2 :=
  numberOpKernel 0 m ζ - numberOpKernel 1 m ζ

/-- Definitional unfolding of `modeDiffKernel`. -/
theorem modeDiffKernel_def (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    modeDiffKernel m ζ = numberOpKernel 0 m ζ - numberOpKernel 1 m ζ := by rw [modeDiffKernel]

/-- Function coercion of `modeDiffKernel m ζ` equals `modeDiffOp (fockDerivKernel 2 m ζ)`. -/
theorem coe_modeDiffKernel (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    (modeDiffKernel m ζ : (Fin 2 → ℂ) → ℂ) = modeDiffOp (fockDerivKernel 2 m ζ) := by
  ext u; simp [modeDiffKernel_def, coe_numberOpKernel, MultiBargmannFockSpace.sub_apply]

/-- Inner product of `modeDiffKernel m ζ` with any `ψ : MultiBargmannFockSpace 1 2`. -/
theorem inner_modeDiffKernel_left (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ)
    (ψ : MultiBargmannFockSpace 1 2) :
    ⟪modeDiffKernel m ζ, ψ⟫_ℂ = multiPartialDeriv m (modeDiffOp ψ) ζ := by
  rw [modeDiffKernel_def, inner_sub_left, inner_numberOpKernel_left, inner_numberOpKernel_left,
    modeDiffOp_def, multiPartialDeriv_sub m (differentiable_numberOp 0 ψ.differentiable)
      (differentiable_numberOp 1 ψ.differentiable), Pi.sub_apply]

/-- Explicit image of `modeDiffOp (modeDiffOp (fockDerivKernel 2 m ζ))` in
`MultiBargmannFockSpace 1 2`. -/
def modeDiffSqKernel (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) : MultiBargmannFockSpace 1 2 :=
  ((m 0 : ℂ) • modeDiffKernel m ζ + conj (ζ 0) • modeDiffKernel (m + Pi.single 0 1) ζ) -
    ((m 1 : ℂ) • modeDiffKernel m ζ + conj (ζ 1) • modeDiffKernel (m + Pi.single 1 1) ζ)

/-- Definitional unfolding of `modeDiffSqKernel`. -/
theorem modeDiffSqKernel_def (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    modeDiffSqKernel m ζ =
      ((m 0 : ℂ) • modeDiffKernel m ζ + conj (ζ 0) • modeDiffKernel (m + Pi.single 0 1) ζ) -
        ((m 1 : ℂ) • modeDiffKernel m ζ + conj (ζ 1) • modeDiffKernel (m + Pi.single 1 1) ζ) := by
  rw [modeDiffSqKernel]

/-- Function coercion of `modeDiffSqKernel m ζ` equals
`modeDiffOp (modeDiffOp (fockDerivKernel 2 m ζ))`. -/
theorem coe_modeDiffSqKernel (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    (modeDiffSqKernel m ζ : (Fin 2 → ℂ) → ℂ) =
      modeDiffOp (modeDiffOp (fockDerivKernel 2 m ζ)) := by
  have hK : (modeDiffKernel m ζ : (Fin 2 → ℂ) → ℂ) =
      ((m 0 : ℂ) • (fockDerivKernel 2 m ζ : (Fin 2 → ℂ) → ℂ) +
        conj (ζ 0) • (fockDerivKernel 2 (m + Pi.single 0 1) ζ : (Fin 2 → ℂ) → ℂ)) -
      ((m 1 : ℂ) • (fockDerivKernel 2 m ζ : (Fin 2 → ℂ) → ℂ) +
        conj (ζ 1) • (fockDerivKernel 2 (m + Pi.single 1 1) ζ : (Fin 2 → ℂ) → ℂ)) := by
    ext u; simp [modeDiffKernel_def, numberOpKernel_def]
  have hd0 := (fockDerivKernel 2 m ζ).differentiable.const_smul (m 0 : ℂ)
  have hd1 := (fockDerivKernel 2 (m + Pi.single 0 1) ζ).differentiable.const_smul (conj (ζ 0))
  have hd2 := (fockDerivKernel 2 m ζ).differentiable.const_smul (m 1 : ℂ)
  have hd3 := (fockDerivKernel 2 (m + Pi.single 1 1) ζ).differentiable.const_smul (conj (ζ 1))
  rw [← coe_modeDiffKernel m ζ, hK, modeDiffOp_sub (hd0.add hd1) (hd2.add hd3),
    modeDiffOp_add hd0 hd1, modeDiffOp_add hd2 hd3, modeDiffOp_smul, modeDiffOp_smul,
    modeDiffOp_smul, modeDiffOp_smul, ← coe_modeDiffKernel m ζ,
    ← coe_modeDiffKernel (m + Pi.single 0 1) ζ, ← coe_modeDiffKernel (m + Pi.single 1 1) ζ]
  ext u; simp [modeDiffSqKernel_def]

/-- Inner product of `modeDiffSqKernel m ζ` with any `ψ : MultiBargmannFockSpace 1 2`. -/
theorem inner_modeDiffSqKernel_left (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ)
    (ψ : MultiBargmannFockSpace 1 2) :
    ⟪modeDiffSqKernel m ζ, ψ⟫_ℂ = multiPartialDeriv m (modeDiffOp (modeDiffOp ψ)) ζ := by
  rw [modeDiffSqKernel_def, inner_sub_left, inner_add_left, inner_add_left,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_modeDiffKernel_left, inner_modeDiffKernel_left, inner_modeDiffKernel_left,
    multiPartialDeriv_modeDiffOp m (differentiable_modeDiffOp ψ.differentiable) ζ]
  simp

/-- Explicit image of `generalBoseHubbardOp ε₀ ε α (fockDerivKernel 2 m ζ)` in
`MultiBargmannFockSpace 1 2`. -/
def generalBoseHubbardKernel (ε₀ ε α : ℂ) (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    MultiBargmannFockSpace 1 2 :=
  ε₀ • modeDiffKernel m ζ +
    ε • (creationAnnihilationKernel 0 1 m ζ + creationAnnihilationKernel 1 0 m ζ) +
    α • modeDiffSqKernel m ζ

/-- Definitional unfolding of `generalBoseHubbardKernel`. -/
theorem generalBoseHubbardKernel_def (ε₀ ε α : ℂ) (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    generalBoseHubbardKernel ε₀ ε α m ζ = ε₀ • modeDiffKernel m ζ +
      ε • (creationAnnihilationKernel 0 1 m ζ + creationAnnihilationKernel 1 0 m ζ) +
      α • modeDiffSqKernel m ζ := by rw [generalBoseHubbardKernel]

/-- Function coercion of `generalBoseHubbardKernel ε₀ ε α m ζ` equals
`generalBoseHubbardOp ε₀ ε α (fockDerivKernel 2 m ζ)`. -/
theorem coe_generalBoseHubbardKernel (ε₀ ε α : ℂ) (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    (generalBoseHubbardKernel ε₀ ε α m ζ : (Fin 2 → ℂ) → ℂ) =
      generalBoseHubbardOp ε₀ ε α (fockDerivKernel 2 m ζ) := by
  ext u
  simp [generalBoseHubbardKernel_def, coe_modeDiffKernel, coe_creationAnnihilationKernel,
    coe_modeDiffSqKernel, generalBoseHubbardOp_apply]
  ring

/-- Inner product identity for `generalBoseHubbardKernel` on `MultiBargmannFockSpace 1 2`. -/
theorem inner_fockDerivKernel_generalBoseHubbardOp (ε₀ ε α : ℂ) (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ)
    {ψ : MultiBargmannFockSpace 1 2}
    (hmem : MemLp (generalBoseHubbardOp ε₀ ε α ψ) 2 (gaussianPiMeasure 1 2)) :
    ⟪fockDerivKernel 2 m ζ,
        MultiBargmannFockSpace.ofEntire
          (differentiable_generalBoseHubbardOp ε₀ ε α ψ.differentiable) hmem⟫_ℂ =
      ⟪generalBoseHubbardKernel (conj ε₀) (conj ε) (conj α) m ζ, ψ⟫_ℂ := by
  have hψ := ψ.differentiable
  have hdiff_md := differentiable_modeDiffOp hψ
  have hdiff_h01 := differentiable_creationOp 0 (differentiable_annihilationOp 1 hψ)
  have hdiff_h10 := differentiable_creationOp 1 (differentiable_annihilationOp 0 hψ)
  have hdiff_sq := differentiable_modeDiffOp hdiff_md
  rw [inner_fockDerivKernel_left, MultiBargmannFockSpace.coe_ofEntire, generalBoseHubbardOp_def,
    multiPartialDeriv_add m ((hdiff_md.const_smul ε₀).add ((hdiff_h01.add hdiff_h10).const_smul ε))
      (hdiff_sq.const_smul α), Pi.add_apply,
    multiPartialDeriv_add m (hdiff_md.const_smul ε₀) ((hdiff_h01.add hdiff_h10).const_smul ε),
    Pi.add_apply, multiPartialDeriv_const_smul, multiPartialDeriv_const_smul,
    multiPartialDeriv_const_smul, multiPartialDeriv_add m hdiff_h01 hdiff_h10,
    generalBoseHubbardKernel_def, inner_add_left, inner_add_left, inner_smul_left,
    inner_smul_left, inner_smul_left, inner_add_left, inner_modeDiffKernel_left,
    inner_creationAnnihilationKernel_left, inner_creationAnnihilationKernel_left,
    inner_modeDiffSqKernel_left]
  simp [add_comm]

/-- Explicit image of $H K_\zeta^{[m]}$ in `MultiBargmannFockSpace 1 2`. -/
def boseHubbardKernel (γ α : ℝ) (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) : MultiBargmannFockSpace 1 2 :=
  generalBoseHubbardKernel 1 (I * γ) α m ζ

/-- Definitional unfolding of `boseHubbardKernel`. -/
theorem boseHubbardKernel_def (γ α : ℝ) (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    boseHubbardKernel γ α m ζ = generalBoseHubbardKernel 1 (I * γ) α m ζ := by
  rw [boseHubbardKernel]

/-- Function coercion of `boseHubbardKernel γ α m ζ` equals
`boseHubbardOp γ α (fockDerivKernel 2 m ζ)`. -/
theorem coe_boseHubbardKernel (γ α : ℝ) (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    (boseHubbardKernel γ α m ζ : (Fin 2 → ℂ) → ℂ) =
      boseHubbardOp γ α (fockDerivKernel 2 m ζ) := by
  rw [boseHubbardKernel_def, boseHubbardOp_def]; exact coe_generalBoseHubbardKernel 1 (I * γ) α m ζ

/-- Explicit image of $H^\star K_\zeta^{[m]}$ in `MultiBargmannFockSpace 1 2`. -/
def boseHubbardAdjointKernel (γ α : ℝ) (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    MultiBargmannFockSpace 1 2 :=
  generalBoseHubbardKernel 1 (-I * γ) α m ζ

/-- Definitional unfolding of `boseHubbardAdjointKernel`. -/
theorem boseHubbardAdjointKernel_def (γ α : ℝ) (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    boseHubbardAdjointKernel γ α m ζ = generalBoseHubbardKernel 1 (-I * γ) α m ζ := by
  rw [boseHubbardAdjointKernel]

/-- Function coercion of `boseHubbardAdjointKernel γ α m ζ` equals
`boseHubbardAdjointOp γ α (fockDerivKernel 2 m ζ)`. -/
theorem coe_boseHubbardAdjointKernel (γ α : ℝ) (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    (boseHubbardAdjointKernel γ α m ζ : (Fin 2 → ℂ) → ℂ) =
      boseHubbardAdjointOp γ α (fockDerivKernel 2 m ζ) := by
  rw [boseHubbardAdjointKernel_def, boseHubbardAdjointOp_def]
  exact coe_generalBoseHubbardKernel 1 (-I * γ) α m ζ

/-- RKHS kernel adjointness for $H$: for any $\gamma, \alpha \in \mathbb{R}$ and
$\psi \in \mathcal{F}^2(\mathbb{C}^2)$ such that $H\psi \in L^2(\mu_{1,2})$,
`⟪K_ζ^[m], Hψ⟫_ℂ = ⟪H^\star K_ζ^[m], ψ⟫_ℂ`. -/
theorem inner_fockDerivKernel_boseHubbardOp (γ α : ℝ) (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ)
    {ψ : MultiBargmannFockSpace 1 2}
    (hmem : MemLp (boseHubbardOp γ α ψ) 2 (gaussianPiMeasure 1 2)) :
    ⟪fockDerivKernel 2 m ζ,
        MultiBargmannFockSpace.ofEntire (differentiable_boseHubbardOp γ α ψ.differentiable)
          hmem⟫_ℂ =
      ⟪boseHubbardAdjointKernel γ α m ζ, ψ⟫_ℂ := by
  have hmem' : MemLp (generalBoseHubbardOp 1 (I * γ) α ψ) 2 (gaussianPiMeasure 1 2) := by
    simpa only [boseHubbardOp_def] using hmem
  have hid := inner_fockDerivKernel_generalBoseHubbardOp 1 (I * (γ : ℂ)) (α : ℂ) m ζ hmem'
  have hk : generalBoseHubbardKernel (conj (1 : ℂ)) (conj (I * (γ : ℂ))) (conj (α : ℂ)) m ζ =
      boseHubbardAdjointKernel γ α m ζ := by
    rw [boseHubbardAdjointKernel_def]; simp
  rw [hk] at hid
  simpa only [boseHubbardOp_def] using hid

/-- Physics inner-product order for RKHS kernel adjointness:
`⟪Hψ, K_ζ^[m]⟫_ℂ = ⟪ψ, H^\star K_ζ^[m]⟫_ℂ`. -/
theorem inner_boseHubbardOp_fockDerivKernel (γ α : ℝ) (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ)
    {ψ : MultiBargmannFockSpace 1 2}
    (hmem : MemLp (boseHubbardOp γ α ψ) 2 (gaussianPiMeasure 1 2)) :
    ⟪MultiBargmannFockSpace.ofEntire (differentiable_boseHubbardOp γ α ψ.differentiable) hmem,
        fockDerivKernel 2 m ζ⟫_ℂ =
      ⟪ψ, boseHubbardAdjointKernel γ α m ζ⟫_ℂ := by
  rw [← inner_conj_symm _ (fockDerivKernel 2 m ζ),
    inner_fockDerivKernel_boseHubbardOp γ α m ζ hmem, inner_conj_symm]

/-- Gaussian integral form of RKHS kernel adjointness:
$\int H\psi(u) \overline{K_\zeta^{[m]}(u)}\, d\mu_{1,2}(u) =
\int \psi(u) \overline{H^\star K_\zeta^{[m]}(u)}\, d\mu_{1,2}(u)$. -/
theorem integral_boseHubbardOp_mul_conj_fockDerivKernel (γ α : ℝ) (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ)
    {ψ : MultiBargmannFockSpace 1 2}
    (hmem : MemLp (boseHubbardOp γ α ψ) 2 (gaussianPiMeasure 1 2)) :
    (∫ u : Fin 2 → ℂ, boseHubbardOp γ α ψ u * conj (fockDerivKernel 2 m ζ u)
        ∂gaussianPiMeasure 1 2) =
      ∫ u : Fin 2 → ℂ, ψ u * conj (boseHubbardAdjointOp γ α (fockDerivKernel 2 m ζ) u)
        ∂gaussianPiMeasure 1 2 := by
  let Hψ : MultiBargmannFockSpace 1 2 :=
    MultiBargmannFockSpace.ofEntire (differentiable_boseHubbardOp γ α ψ.differentiable) hmem
  have hL : (∫ u : Fin 2 → ℂ, boseHubbardOp γ α ψ u * conj (fockDerivKernel 2 m ζ u)
      ∂gaussianPiMeasure 1 2) = ⟪fockDerivKernel 2 m ζ, Hψ⟫_ℂ := by
    rw [inner_multiBargmannFock_eq_integral_mul_conj_one]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only; rw [MultiBargmannFockSpace.ofEntire_apply]
  have hR : (∫ u : Fin 2 → ℂ, ψ u * conj (boseHubbardAdjointOp γ α (fockDerivKernel 2 m ζ) u)
      ∂gaussianPiMeasure 1 2) = ⟪boseHubbardAdjointKernel γ α m ζ, ψ⟫_ℂ := by
    rw [inner_multiBargmannFock_eq_integral_mul_conj_one]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only; rw [coe_boseHubbardAdjointKernel]
  rw [hL, hR, inner_fockDerivKernel_boseHubbardOp γ α m ζ hmem]

private lemma generalBoseHubbardOp_coordZero_eval (ε₀ ε α : ℂ) (u : Fin 2 → ℂ) :
    generalBoseHubbardOp ε₀ ε α (fun v : Fin 2 → ℂ ↦ v 0) u =
      ε₀ * u 0 + ε * u 1 + α * u 0 := by
  have hd0 : ∀ w : Fin 2 → ℂ, TauCeti.partialDeriv (0 : Fin 2) (fun v ↦ v 0) w = 1 := fun w ↦ by
    rw [TauCeti.partialDeriv_eq_deriv_update ((differentiable_apply 0) w) 0]
    have hfun : (fun s : ℂ ↦ Function.update w 0 s 0) = id := funext fun s ↦ by simp
    rw [hfun, deriv_id]
  have hd1 : ∀ w : Fin 2 → ℂ, TauCeti.partialDeriv (1 : Fin 2) (fun v ↦ v 0) w = 0 := fun w ↦ by
    rw [TauCeti.partialDeriv_eq_deriv_update ((differentiable_apply 0) w) 1]
    have hfun : (fun s : ℂ ↦ Function.update w 1 s 0) = fun _ ↦ w 0 :=
      funext fun s ↦ by simp
    rw [hfun, deriv_const']
  have hmd : modeDiffOp (fun v : Fin 2 → ℂ ↦ v 0) = fun v ↦ v 0 := by
    ext w; rw [modeDiffOp_apply, numberOp_apply, numberOp_apply, hd0 w, hd1 w]; ring
  rw [generalBoseHubbardOp_apply, hmd, hmd, creationOp_apply, creationOp_apply,
    annihilationOp_apply, annihilationOp_apply, hd0 u, hd1 u]
  ring

private lemma fockDerivKernel_unitZero_coe :
    (fockDerivKernel 2 ![1, 0] 0 : (Fin 2 → ℂ) → ℂ) = fun u ↦ u 0 := by
  ext u; rw [fockDerivKernel_apply, Fin.prod_univ_two]; simp

/-- Non-self-adjointness of $H$ on derivative reproducing kernels: whenever `γ ≠ 0`,
`boseHubbardAdjointKernel γ α ![1, 0] 0 ≠ boseHubbardKernel γ α ![1, 0] 0`. -/
theorem boseHubbardAdjointKernel_ne_boseHubbardKernel {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ) :
    boseHubbardAdjointKernel γ α ![1, 0] 0 ≠ boseHubbardKernel γ α ![1, 0] 0 := by
  intro heq
  have hev := congrArg (fun φ : MultiBargmannFockSpace 1 2 ↦ φ ![0, 1]) heq
  rw [coe_boseHubbardAdjointKernel, coe_boseHubbardKernel, boseHubbardAdjointOp_def,
    boseHubbardOp_def, fockDerivKernel_unitZero_coe,
    generalBoseHubbardOp_coordZero_eval, generalBoseHubbardOp_coordZero_eval] at hev
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
    mul_one, zero_add, add_zero] at hev
  have h0 : 2 * I * (γ : ℂ) = 0 := by linear_combination -hev
  rcases mul_eq_zero.mp h0 with h2I | hγ0
  · rcases mul_eq_zero.mp h2I with h2 | hI
    · norm_num at h2
    · exact Complex.I_ne_zero hI
  · exact Complex.ofReal_ne_zero.mpr hγ hγ0

/-- Strict operator inequality $H^\star \neq H$: whenever `γ ≠ 0`, there exists
`ψ : MultiBargmannFockSpace 1 2` with `boseHubbardAdjointOp γ α ψ ≠ boseHubbardOp γ α ψ`. -/
theorem boseHubbardAdjointOp_ne_boseHubbardOp {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ) :
    ∃ ψ : MultiBargmannFockSpace 1 2, boseHubbardAdjointOp γ α ψ ≠ boseHubbardOp γ α ψ := by
  refine ⟨fockDerivKernel 2 ![1, 0] 0, fun heq ↦ ?_⟩
  apply boseHubbardAdjointKernel_ne_boseHubbardKernel hγ α
  ext u
  rw [coe_boseHubbardAdjointKernel, coe_boseHubbardKernel]
  exact congrFun heq u

/-! ### 4. Master Derivative Conjugation Identity and Propositions 2 and 3 -/

/-- Master derivative conjugation identity: for any entire `ψ : (Fin n → ℂ) → ℂ` and weights
`ϑ : Fin n → ℂ`,
`∂_j (multiUnitConjFun ϑ ψ) ζ = ϑ j * conj (∂_j ψ (fun k ↦ conj (ϑ k * ζ k)))`. -/
theorem partialDeriv_multiUnitConjFun {n : ℕ} (ϑ : Fin n → ℂ) (j : Fin n)
    {ψ : (Fin n → ℂ) → ℂ} (hψ : Differentiable ℂ ψ) (ζ : Fin n → ℂ) :
    TauCeti.partialDeriv j (multiUnitConjFun ϑ ψ) ζ =
      ϑ j * conj (TauCeti.partialDeriv j ψ (fun k ↦ conj (ϑ k * ζ k))) := by
  let w : Fin n → ℂ := fun k ↦ conj (ϑ k * ζ k)
  let g : ℂ → ℂ := fun z ↦ ψ (Function.update w j z)
  have hg : Differentiable ℂ g := hψ.comp (differentiable_update w j)
  have hdiff_c : Differentiable ℂ (multiUnitConjFun ϑ ψ) :=
    differentiable_multiUnitConjFun ϑ hψ
  rw [TauCeti.partialDeriv_eq_deriv_update (hdiff_c ζ) j,
    TauCeti.partialDeriv_eq_deriv_update (hψ w) j]
  have hslice_eq : (fun s : ℂ ↦ multiUnitConjFun ϑ ψ (Function.update ζ j s)) =
      fun s : ℂ ↦ (conj ∘ g ∘ conj) (ϑ j * s) := by
    ext s; rw [multiUnitConjFun_apply]; dsimp [g, Function.comp_def]; congr 2; ext k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [w, Function.update_of_ne hkj]
  have h_conj : HasDerivAt (conj ∘ g ∘ conj) (conj (deriv g (conj (ϑ j * ζ j)))) (ϑ j * ζ j) := by
    simpa only [RCLike.conj_conj] using ((hg (conj (ϑ j * ζ j))).hasDerivAt).conj_conj
  have h_comp : HasDerivAt (fun s : ℂ ↦ (conj ∘ g ∘ conj) (ϑ j * s))
      (conj (deriv g (conj (ϑ j * ζ j))) * ϑ j) (ζ j) :=
    h_conj.comp (ζ j) (by simpa using (hasDerivAt_id (ζ j)).const_mul (ϑ j))
  rw [hslice_eq, h_comp.deriv, show conj (ϑ j * ζ j) = w j from rfl, mul_comm]

private lemma conj_mul_conj_mul_self {ϑ : ℂ} (hϑ : ‖ϑ‖ = 1) (z : ℂ) :
    conj (ϑ * conj (ϑ * z)) = z := by
  have hc : conj ϑ * ϑ = 1 := by
    rw [Complex.conj_mul', hϑ, Complex.ofReal_one, one_pow]
  calc conj (ϑ * conj (ϑ * z)) = conj ϑ * (ϑ * z) := by simp [map_mul]
    _ = (conj ϑ * ϑ) * z := by ring
    _ = z := by rw [hc, one_mul]

/-- Master conjugation identity for quadratic boson operators $a_j^\dagger a_k$:
`multiUnitConjFun ϑ (a_j† a_k (multiUnitConjFun ϑ ψ)) = (ϑ j * conj (ϑ k)) • a_j† a_k ψ`. -/
theorem multiUnitConjFun_creationOp_annihilationOp {n : ℕ} {ϑ : Fin n → ℂ}
    (hϑ : ∀ r, ‖ϑ r‖ = 1) (j k : Fin n) {ψ : (Fin n → ℂ) → ℂ} (hψ : Differentiable ℂ ψ) :
    multiUnitConjFun ϑ (creationOp j (annihilationOp k (multiUnitConjFun ϑ ψ))) =
      (ϑ j * conj (ϑ k)) • creationOp j (annihilationOp k ψ) := by
  ext ζ
  rw [multiUnitConjFun_apply, creationOp_apply, annihilationOp_apply,
    partialDeriv_multiUnitConjFun ϑ k hψ, Pi.smul_apply, smul_eq_mul, creationOp_apply,
    annihilationOp_apply]
  have harg : (fun r : Fin n ↦ conj (ϑ r * conj (ϑ r * ζ r))) = ζ :=
    funext fun r ↦ conj_mul_conj_mul_self (hϑ r) (ζ r)
  rw [harg]
  simp only [map_mul, RCLike.conj_conj]
  ring

private lemma multiUnitConjFun_smul {n : ℕ} (ϑ : Fin n → ℂ) (c : ℂ) (ψ : (Fin n → ℂ) → ℂ) :
    multiUnitConjFun ϑ (c • ψ) = conj c • multiUnitConjFun ϑ ψ := by
  ext ζ; simp [multiUnitConjFun_apply, map_mul]

private lemma multiUnitConjFun_add {n : ℕ} (ϑ : Fin n → ℂ) (φ ψ : (Fin n → ℂ) → ℂ) :
    multiUnitConjFun ϑ (φ + ψ) = multiUnitConjFun ϑ φ + multiUnitConjFun ϑ ψ := by
  ext ζ; simp [multiUnitConjFun_apply, map_add]

private lemma multiUnitConjFun_sub {n : ℕ} (ϑ : Fin n → ℂ) (φ ψ : (Fin n → ℂ) → ℂ) :
    multiUnitConjFun ϑ (φ - ψ) = multiUnitConjFun ϑ φ - multiUnitConjFun ϑ ψ := by
  ext ζ; simp [multiUnitConjFun_apply, map_sub]

private lemma multiUnitConjFun_modeDiffOp {ϑ : Fin 2 → ℂ} (hϑ : ∀ r, ‖ϑ r‖ = 1)
    {ψ : (Fin 2 → ℂ) → ℂ} (hψ : Differentiable ℂ ψ) :
    multiUnitConjFun ϑ (modeDiffOp (multiUnitConjFun ϑ ψ)) = modeDiffOp ψ := by
  have h0 : ϑ 0 * conj (ϑ 0) = 1 := by rw [Complex.mul_conj', hϑ 0, Complex.ofReal_one, one_pow]
  have h1 : ϑ 1 * conj (ϑ 1) = 1 := by rw [Complex.mul_conj', hϑ 1, Complex.ofReal_one, one_pow]
  rw [modeDiffOp_def, numberOp_def, numberOp_def, multiUnitConjFun_sub,
    multiUnitConjFun_creationOp_annihilationOp hϑ 0 0 hψ,
    multiUnitConjFun_creationOp_annihilationOp hϑ 1 1 hψ, h0, h1, one_smul, one_smul]
  rfl

private lemma multiUnitConjFun_generalBoseHubbardOp {ϑ : Fin 2 → ℂ} (hϑ : ∀ r, ‖ϑ r‖ = 1)
    (hsym : ϑ 0 * conj (ϑ 1) = ϑ 1 * conj (ϑ 0)) (ε₀ ε α : ℂ) {ψ : (Fin 2 → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) :
    multiUnitConjFun ϑ (generalBoseHubbardOp ε₀ ε α (multiUnitConjFun ϑ ψ)) =
      generalBoseHubbardOp (conj ε₀) (conj ε * (ϑ 0 * conj (ϑ 1))) (conj α) ψ := by
  have hcomm : modeDiffOp (multiUnitConjFun ϑ ψ) = multiUnitConjFun ϑ (modeDiffOp ψ) := by
    have hinv := congrArg (multiUnitConjFun ϑ) (multiUnitConjFun_modeDiffOp hϑ hψ)
    rwa [multiUnitConjFun_involutive hϑ] at hinv
  have hsq : multiUnitConjFun ϑ (modeDiffOp (modeDiffOp (multiUnitConjFun ϑ ψ))) =
      modeDiffOp (modeDiffOp ψ) := by
    rw [hcomm]; exact multiUnitConjFun_modeDiffOp hϑ (differentiable_modeDiffOp hψ)
  rw [generalBoseHubbardOp_def, multiUnitConjFun_add, multiUnitConjFun_add,
    multiUnitConjFun_smul, multiUnitConjFun_smul, multiUnitConjFun_smul,
    multiUnitConjFun_add, multiUnitConjFun_modeDiffOp hϑ hψ,
    multiUnitConjFun_creationOp_annihilationOp hϑ 0 1 hψ,
    multiUnitConjFun_creationOp_annihilationOp hϑ 1 0 hψ, ← hsym, ← smul_add, smul_smul, hsq]
  rfl

private lemma coe_smul_fock (c : ℂ) (φ : MultiBargmannFockSpace 1 2) :
    ((c • φ : MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ) = c • (φ : (Fin 2 → ℂ) → ℂ) := by
  ext v; exact MultiBargmannFockSpace.smul_apply c φ v

private lemma memLp_generalBoseHubbardOp_smul_fockDerivKernel (ε₀ ε α c : ℂ) (m : Fin 2 → ℕ)
    (ζ : Fin 2 → ℂ) :
    MemLp (generalBoseHubbardOp ε₀ ε α
        ((c • fockDerivKernel 2 m ζ : MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ))
      2 (gaussianPiMeasure 1 2) := by
  have heq : generalBoseHubbardOp ε₀ ε α
        ((c • fockDerivKernel 2 m ζ : MultiBargmannFockSpace 1 2) : (Fin 2 → ℂ) → ℂ) =
      ((c • generalBoseHubbardKernel ε₀ ε α m ζ : MultiBargmannFockSpace 1 2) :
        (Fin 2 → ℂ) → ℂ) := by
    rw [coe_smul_fock, generalBoseHubbardOp_smul, coe_smul_fock, coe_generalBoseHubbardKernel]
  rw [heq]; exact MultiBargmannFockSpace.memLp _

/-- Function-level $\mathcal{C}_2$ self-adjointness:
`globalPTConjFun 2 (boseHubbardAdjointOp γ α (globalPTConjFun 2 ψ)) = boseHubbardOp γ α ψ`
for every entire function `ψ`. -/
theorem globalPTConjFun_boseHubbardAdjointOp_globalPTConjFun (γ α : ℝ) {ψ : (Fin 2 → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) :
    globalPTConjFun 2 (boseHubbardAdjointOp γ α (globalPTConjFun 2 ψ)) =
      boseHubbardOp γ α ψ := by
  rw [globalPTConjFun_def, globalPTConjFun_def, boseHubbardAdjointOp_def, boseHubbardOp_def,
    multiUnitConjFun_generalBoseHubbardOp (fun _ ↦ by simp) rfl 1 (-I * γ) α hψ]
  simp

/-- Square-integrability of $H^\star (\mathcal{C}_2 K_\zeta^{[m]})$ against
`gaussianPiMeasure 1 2`. -/
theorem memLp_boseHubbardAdjointOp_globalPTConjugation_fockDerivKernel (γ α : ℝ) (m : Fin 2 → ℕ)
    (ζ : Fin 2 → ℂ) :
    MemLp (boseHubbardAdjointOp γ α (globalPTConjugation 2 (fockDerivKernel 2 m ζ)))
      2 (gaussianPiMeasure 1 2) := by
  rw [globalPTConjugation_fockDerivKernel, boseHubbardAdjointOp_def]
  exact memLp_generalBoseHubbardOp_smul_fockDerivKernel 1 (-I * γ) α _ m _

/-- Hilbert-space $\mathcal{C}_2$ self-adjointness on kernels:
$\mathcal{C}_2 H^\star \mathcal{C}_2 K_\zeta^{[m]} = H K_\zeta^{[m]}$ in
`MultiBargmannFockSpace 1 2`. -/
theorem globalPTConjugation_boseHubbardAdjointOp_fockDerivKernel (γ α : ℝ) (m : Fin 2 → ℕ)
    (ζ : Fin 2 → ℂ) :
    globalPTConjugation 2
        (MultiBargmannFockSpace.ofEntire
          (differentiable_boseHubbardAdjointOp γ α
            (globalPTConjugation 2 (fockDerivKernel 2 m ζ)).differentiable)
          (memLp_boseHubbardAdjointOp_globalPTConjugation_fockDerivKernel γ α m ζ)) =
      boseHubbardKernel γ α m ζ := by
  ext u
  rw [globalPTConjugation_apply, ← globalPTConjFun_apply, MultiBargmannFockSpace.coe_ofEntire,
    coe_globalPTConjugation, globalPTConjFun_boseHubbardAdjointOp_globalPTConjFun γ α
      (fockDerivKernel 2 m ζ).differentiable, coe_boseHubbardKernel]

/-- Action of `globalPTConjugation 2` on `boseHubbardAdjointKernel γ α m ζ` in
`MultiBargmannFockSpace 1 2`. -/
theorem globalPTConjugation_boseHubbardAdjointKernel (γ α : ℝ) (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    globalPTConjugation 2 (boseHubbardAdjointKernel γ α m ζ) =
      ((-1 : ℂ) ^ (∑ j : Fin 2, m j)) • boseHubbardKernel γ α m (fun k ↦ conj (-ζ k)) := by
  ext u
  have hK : (fockDerivKernel 2 m ζ : (Fin 2 → ℂ) → ℂ) =
      globalPTConjFun 2 (globalPTConjFun 2 (fockDerivKernel 2 m ζ)) :=
    (globalPTConjFun_involutive 2 _).symm
  rw [globalPTConjugation_apply, ← globalPTConjFun_apply, coe_boseHubbardAdjointKernel,
    hK, globalPTConjFun_boseHubbardAdjointOp_globalPTConjFun γ α
      (differentiable_globalPTConjFun 2 (fockDerivKernel 2 m ζ).differentiable),
    ← coe_globalPTConjugation, globalPTConjugation_fockDerivKernel, coe_smul_fock,
    boseHubbardOp_smul, MultiBargmannFockSpace.smul_apply, coe_boseHubbardKernel,
    Pi.smul_apply, smul_eq_mul]

/-- Function-level $\partial_{\mathcal{PT}}$ symmetry: for every `j : Fin 2` and entire `ψ`,
`partialPTConjFun 2 j (boseHubbardOp γ α (partialPTConjFun 2 j ψ)) = boseHubbardOp γ α ψ`. -/
theorem partialPTConjFun_boseHubbardOp_partialPTConjFun (γ α : ℝ) (j : Fin 2)
    {ψ : (Fin 2 → ℂ) → ℂ} (hψ : Differentiable ℂ ψ) :
    partialPTConjFun 2 j (boseHubbardOp γ α (partialPTConjFun 2 j ψ)) = boseHubbardOp γ α ψ := by
  have hϑ : ∀ r : Fin 2, ‖Function.update (1 : Fin 2 → ℂ) j (-1) r‖ = 1 := fun r ↦ by
    by_cases hrj : r = j
    · subst hrj; simp
    · simp [Function.update_of_ne hrj]
  have hsym : Function.update (1 : Fin 2 → ℂ) j (-1) 0 *
      conj (Function.update (1 : Fin 2 → ℂ) j (-1) 1) =
      Function.update (1 : Fin 2 → ℂ) j (-1) 1 *
      conj (Function.update (1 : Fin 2 → ℂ) j (-1) 0) := by fin_cases j <;> simp
  have hprod : Function.update (1 : Fin 2 → ℂ) j (-1) 0 *
      conj (Function.update (1 : Fin 2 → ℂ) j (-1) 1) = -1 := by fin_cases j <;> simp
  rw [partialPTConjFun_def, partialPTConjFun_def, boseHubbardOp_def, boseHubbardOp_def,
    multiUnitConjFun_generalBoseHubbardOp hϑ hsym 1 (I * γ) α hψ, hprod]
  simp

/-- Square-integrability of $H (\mathcal{C}_2^{(j)} K_\zeta^{[m]})$ against
`gaussianPiMeasure 1 2`. -/
theorem memLp_boseHubbardOp_partialPTConjugation_fockDerivKernel (γ α : ℝ) (j : Fin 2)
    (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    MemLp (boseHubbardOp γ α (partialPTConjugation 2 j (fockDerivKernel 2 m ζ))) 2
      (gaussianPiMeasure 1 2) := by
  rw [partialPTConjugation_fockDerivKernel, boseHubbardOp_def]
  exact memLp_generalBoseHubbardOp_smul_fockDerivKernel 1 (I * γ) α _ m _

/-- Hilbert-space $\partial_{\mathcal{PT}}$ symmetry on kernels:
$\mathcal{C}_2^{(j)} H \mathcal{C}_2^{(j)} K_\zeta^{[m]} = H K_\zeta^{[m]}$ in
`MultiBargmannFockSpace 1 2`. -/
theorem partialPTConjugation_boseHubbardOp_fockDerivKernel (γ α : ℝ) (j : Fin 2)
    (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    partialPTConjugation 2 j
        (MultiBargmannFockSpace.ofEntire
          (differentiable_boseHubbardOp γ α
            (partialPTConjugation 2 j (fockDerivKernel 2 m ζ)).differentiable)
          (memLp_boseHubbardOp_partialPTConjugation_fockDerivKernel γ α j m ζ)) =
      boseHubbardKernel γ α m ζ := by
  ext u
  rw [partialPTConjugation_apply, ← partialPTConjFun_apply, MultiBargmannFockSpace.coe_ofEntire,
    coe_partialPTConjugation, partialPTConjFun_boseHubbardOp_partialPTConjFun γ α j
      (fockDerivKernel 2 m ζ).differentiable, coe_boseHubbardKernel]

/-- Action of `partialPTConjugation 2 j` on `boseHubbardKernel γ α m ζ` in
`MultiBargmannFockSpace 1 2`. -/
theorem partialPTConjugation_boseHubbardKernel (γ α : ℝ) (j : Fin 2) (m : Fin 2 → ℕ)
    (ζ : Fin 2 → ℂ) :
    partialPTConjugation 2 j (boseHubbardKernel γ α m ζ) =
      ((-1 : ℂ) ^ m j) •
        boseHubbardKernel γ α m (Function.update (fun k ↦ conj (ζ k)) j (conj (-ζ j))) := by
  ext u
  have hK : (fockDerivKernel 2 m ζ : (Fin 2 → ℂ) → ℂ) =
      partialPTConjFun 2 j (partialPTConjFun 2 j (fockDerivKernel 2 m ζ)) :=
    (partialPTConjFun_involutive 2 j _).symm
  rw [partialPTConjugation_apply, ← partialPTConjFun_apply, coe_boseHubbardKernel,
    hK, partialPTConjFun_boseHubbardOp_partialPTConjFun γ α j
      (differentiable_partialPTConjFun 2 j (fockDerivKernel 2 m ζ).differentiable),
    ← coe_partialPTConjugation, partialPTConjugation_fockDerivKernel, coe_smul_fock,
    boseHubbardOp_smul, MultiBargmannFockSpace.smul_apply, coe_boseHubbardKernel,
    Pi.smul_apply, smul_eq_mul]

/-- Global $\mathcal{PT}$ conjugation of $H$ gives $H^\star$:
`globalPTConjFun 2 (boseHubbardOp γ α (globalPTConjFun 2 ψ)) = boseHubbardAdjointOp γ α ψ`
for every entire `ψ`. -/
theorem globalPTConjFun_boseHubbardOp_globalPTConjFun (γ α : ℝ) {ψ : (Fin 2 → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) :
    globalPTConjFun 2 (boseHubbardOp γ α (globalPTConjFun 2 ψ)) = boseHubbardAdjointOp γ α ψ := by
  rw [globalPTConjFun_def, globalPTConjFun_def, boseHubbardOp_def, boseHubbardAdjointOp_def,
    multiUnitConjFun_generalBoseHubbardOp (fun _ ↦ by simp) rfl 1 (I * γ) α hψ]
  simp

/-- Square-integrability of $H (\mathcal{C}_2 K_\zeta^{[m]})$ against `gaussianPiMeasure 1 2`. -/
theorem memLp_boseHubbardOp_globalPTConjugation_fockDerivKernel (γ α : ℝ) (m : Fin 2 → ℕ)
    (ζ : Fin 2 → ℂ) :
    MemLp (boseHubbardOp γ α (globalPTConjugation 2 (fockDerivKernel 2 m ζ))) 2
      (gaussianPiMeasure 1 2) := by
  rw [globalPTConjugation_fockDerivKernel, boseHubbardOp_def]
  exact memLp_generalBoseHubbardOp_smul_fockDerivKernel 1 (I * γ) α _ m _

/-- Hilbert-space identity $\mathcal{C}_2 H \mathcal{C}_2 K_\zeta^{[m]} = H^\star K_\zeta^{[m]}$
in `MultiBargmannFockSpace 1 2`. -/
theorem globalPTConjugation_boseHubbardOp_fockDerivKernel (γ α : ℝ) (m : Fin 2 → ℕ)
    (ζ : Fin 2 → ℂ) :
    globalPTConjugation 2
        (MultiBargmannFockSpace.ofEntire
          (differentiable_boseHubbardOp γ α
            (globalPTConjugation 2 (fockDerivKernel 2 m ζ)).differentiable)
          (memLp_boseHubbardOp_globalPTConjugation_fockDerivKernel γ α m ζ)) =
      boseHubbardAdjointKernel γ α m ζ := by
  ext u
  rw [globalPTConjugation_apply, ← globalPTConjFun_apply, MultiBargmannFockSpace.coe_ofEntire,
    coe_globalPTConjugation, globalPTConjFun_boseHubbardOp_globalPTConjFun γ α
      (fockDerivKernel 2 m ζ).differentiable, coe_boseHubbardAdjointKernel]

/-- Hilbert-space failure of global $\mathcal{PT}$ symmetry on kernels: whenever `γ ≠ 0`,
$\mathcal{C}_2 H \mathcal{C}_2 K_0^{[1, 0]} \neq H K_0^{[1, 0]}$ in `MultiBargmannFockSpace 1 2`. -/
theorem globalPTConjugation_boseHubbardOp_fockDerivKernel_ne {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ) :
    globalPTConjugation 2
        (MultiBargmannFockSpace.ofEntire
          (differentiable_boseHubbardOp γ α
            (globalPTConjugation 2 (fockDerivKernel 2 ![1, 0] 0)).differentiable)
          (memLp_boseHubbardOp_globalPTConjugation_fockDerivKernel γ α ![1, 0] 0)) ≠
      boseHubbardKernel γ α ![1, 0] 0 := by
  rw [globalPTConjugation_boseHubbardOp_fockDerivKernel]
  exact boseHubbardAdjointKernel_ne_boseHubbardKernel hγ α

/-- Lack of global $\mathcal{PT}$ symmetry $\mathcal{C}_2 H \mathcal{C}_2 \neq H$: whenever
`γ ≠ 0`, there exists `ψ : MultiBargmannFockSpace 1 2` with
`globalPTConjFun 2 (boseHubbardOp γ α (globalPTConjFun 2 ψ)) ≠ boseHubbardOp γ α ψ`. -/
theorem globalPTConjFun_boseHubbardOp_ne {γ : ℝ} (hγ : γ ≠ 0) (α : ℝ) :
    ∃ ψ : MultiBargmannFockSpace 1 2,
      globalPTConjFun 2 (boseHubbardOp γ α (globalPTConjFun 2 ψ)) ≠ boseHubbardOp γ α ψ := by
  refine ⟨fockDerivKernel 2 ![1, 0] 0, fun heq ↦ ?_⟩
  rw [globalPTConjFun_boseHubbardOp_globalPTConjFun γ α
    (fockDerivKernel 2 ![1, 0] 0).differentiable] at heq
  apply boseHubbardAdjointKernel_ne_boseHubbardKernel hγ α
  ext u
  rw [coe_boseHubbardAdjointKernel, coe_boseHubbardKernel]
  exact congrFun heq u

end Papers.arxiv_2012_14101
