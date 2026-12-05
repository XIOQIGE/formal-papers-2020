module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Stilck França, Raul Garcia-Patron,
   "A game of quantum advantage: linking verification and simulation", arXiv:2011.12173,
   https://arxiv.org/abs/2011.12173, DOI: https://doi.org/10.22331/q-2022-06-30-753. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12173.DepolarizingChannel
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2011_12173.MatrixEntropy
import Papers.arxiv_2011_12173.MatrixLogDeriv

/-!
# Strong Data Processing Inequality for the n-Qubit Local Depolarizing Channel

This module provides a complete, unconditional proof (under standard Lean axioms) of the
Müller-Hermes–Stilck França–Wolf (2016) strong data processing inequality for the `n`-qubit local
depolarizing channel `Φ_p^{⊗ n}` cited in Section 6 of `arXiv:2011.12173` (`main.tex` L925–932):

`S(Φ_p^{⊗ n}(ρ) ‖ I / 2^n) ≤ (1 - p)^2 · S(ρ ‖ I / 2^n)`.

## Main results

* `matrixEntropy2_le_two_mul_dirichletForm`: `n`-qubit matrix 2-log-Sobolev inequality
  `Ent₂(X) ≤ 2 ℰ_n(X, X)` (proved by induction on `n` via `matrixEntropy2_fromBlocks_add_sub_le`
  and single-qubit rotation balancing).
* `four_mul_dirichletForm_sqrt_le_log`: Stroock–Varopoulos inequality
  `4 ℰ_n(√M, √M) ≤ ℰ_n(M, log M)` for `M > 0`.
* `localDepolarizing_sdpi`: unconditional strong data processing inequality
  `relativeEntropyReal (localDepolarizing n p ρ) (maxMixed n) ≤
    (1 - p) ^ 2 * relativeEntropyReal ρ (maxMixed n)` for all `n`-qubit density matrices `ρ` and
  `p ∈ [0, 1]`.
-/

public section

namespace Papers.arxiv_2011_12173

open Matrix Set Cslib.BitString Cslib.Quantum
open scoped BigOperators ComplexOrder

/-! ### Step 4: Matrix 2-Log-Sobolev Inequality by Induction on `n` -/

/-- Reindexing equivalence `matrixEntropy2 (M.submatrix e e) = matrixEntropy2 M`. -/
private theorem matrixEntropy2_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix κ κ ℂ) :
    matrixEntropy2 (M.submatrix e e) = matrixEntropy2 M := by
  have hprod : (M.submatrix e e)ᴴ * M.submatrix e e = (Mᴴ * M).submatrix e e := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
    exact Fintype.sum_equiv e _ _ fun k ↦ rfl
  have hl2 : l2NormSq (M.submatrix e e) = l2NormSq M := by
    simp only [l2NormSq_eq_normTrace, normTrace_eq_card_inv_mul_trace_re, hprod, Matrix.trace,
      Matrix.diag_apply, Matrix.submatrix_apply, Fintype.card_congr e]
    congr 1
    exact congrArg Complex.re (Fintype.sum_equiv e _ _ fun k ↦ rfl)
  have hH : (Mᴴ * M).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian
  let U := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  let U' : Matrix ι ι ℂ := (U : Matrix κ κ ℂ).submatrix e e
  have hU' : U' ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    have h1 : (U' * U'ᴴ) i j = ((U : Matrix κ κ ℂ) * (U : Matrix κ κ ℂ)ᴴ) (e i) (e j) := by
      simp only [U', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
      exact Fintype.sum_equiv e _ _ fun k ↦ rfl
    rw [h1, unitary_mul_conjTranspose U, Matrix.one_apply, Matrix.one_apply]
    simp [e.injective.eq_iff]
  let Uu : Matrix.unitaryGroup ι ℂ := ⟨U', hU'⟩
  have hspec' : (Mᴴ * M).submatrix e e = (Uu : Matrix ι ι ℂ) *
      Matrix.diagonal (fun k ↦ (d (e k) : ℂ)) * (Uu : Matrix ι ι ℂ)ᴴ := by
    have hs : Mᴴ * M = (U : Matrix κ κ ℂ) * Matrix.diagonal (fun k ↦ (d k : ℂ)) *
        (U : Matrix κ κ ℂ)ᴴ := hH.spectral_theorem
    ext i j
    have hval := congrFun (congrFun hs (e i)) (e j)
    rw [Matrix.submatrix_apply, hval, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Uu, U', Matrix.submatrix_apply, Matrix.conjTranspose_apply, Matrix.mul_diagonal]
    exact (Fintype.sum_equiv e (fun k ↦ (U : Matrix κ κ ℂ) (e i) (e k) * (d (e k) : ℂ) *
        star ((U : Matrix κ κ ℂ) (e j) (e k)))
      (fun k ↦ (U : Matrix κ κ ℂ) (e i) k * (d k : ℂ) * star ((U : Matrix κ κ ℂ) (e j) k))
      fun _ ↦ rfl).symm
  have hDh : (Matrix.diagonal fun k : ι ↦ (d (e k) : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ Complex.conj_ofReal _)
  have htr_sub : ((Mᴴ * M).submatrix e e * cfc Real.log ((Mᴴ * M).submatrix e e)).trace.re =
      ∑ k : ι, d (e k) * Real.log (d (e k)) := by
    rw [hspec', cfc_conj_unitary hDh Uu Real.log, cfc_diagonal_ofReal _ Real.log]
    have hmul : (Uu : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (d (e k) : ℂ)) *
        (Uu : Matrix ι ι ℂ)ᴴ *
        ((Uu : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (Real.log (d (e k)) : ℂ)) *
          (Uu : Matrix ι ι ℂ)ᴴ) =
        (Uu : Matrix ι ι ℂ) *
          Matrix.diagonal (fun k ↦ (d (e k) : ℂ) * (Real.log (d (e k)) : ℂ)) *
          (Uu : Matrix ι ι ℂ)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Uu : Matrix ι ι ℂ)ᴴ (Uu : Matrix ι ι ℂ),
        unitary_conjTranspose_mul Uu, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have htr : ((Uu : Matrix ι ι ℂ) *
        Matrix.diagonal (fun k ↦ (d (e k) : ℂ) * (Real.log (d (e k)) : ℂ)) *
        (Uu : Matrix ι ι ℂ)ᴴ).trace =
        (Matrix.diagonal fun k ↦ (d (e k) : ℂ) * (Real.log (d (e k)) : ℂ)).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul Uu, Matrix.one_mul]
    rw [hmul, htr, Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have htr_orig : (Mᴴ * M * cfc Real.log (Mᴴ * M)).trace.re = ∑ k : κ, d k * Real.log (d k) := by
    have hs : Mᴴ * M = (U : Matrix κ κ ℂ) * Matrix.diagonal (fun k ↦ (d k : ℂ)) *
        (U : Matrix κ κ ℂ)ᴴ := hH.spectral_theorem
    have hcfc : cfc Real.log (Mᴴ * M) = (U : Matrix κ κ ℂ) *
        Matrix.diagonal (fun k ↦ (Real.log (d k) : ℂ)) * (U : Matrix κ κ ℂ)ᴴ := hH.cfc_eq Real.log
    rw [hcfc]
    conv_lhs => rw [hs]
    have hmul : (U : Matrix κ κ ℂ) * Matrix.diagonal (fun k ↦ (d k : ℂ)) * (U : Matrix κ κ ℂ)ᴴ *
        ((U : Matrix κ κ ℂ) * Matrix.diagonal (fun k ↦ (Real.log (d k) : ℂ)) *
          (U : Matrix κ κ ℂ)ᴴ) =
        (U : Matrix κ κ ℂ) * Matrix.diagonal (fun k ↦ (d k : ℂ) * (Real.log (d k) : ℂ)) *
          (U : Matrix κ κ ℂ)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix κ κ ℂ)ᴴ (U : Matrix κ κ ℂ),
        unitary_conjTranspose_mul U, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have htr : ((U : Matrix κ κ ℂ) *
        Matrix.diagonal (fun k ↦ (d k : ℂ) * (Real.log (d k) : ℂ)) *
        (U : Matrix κ κ ℂ)ᴴ).trace =
        (Matrix.diagonal fun k ↦ (d k : ℂ) * (Real.log (d k) : ℂ)).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.one_mul]
    rw [hmul, htr, Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [matrixEntropy2_eq_sub, matrixEntropy2_eq_sub, hl2, normTrace_eq_card_inv_mul_trace_re,
    normTrace_eq_card_inv_mul_trace_re, hprod, htr_sub, htr_orig, Fintype.card_congr e,
    Fintype.sum_equiv e (fun k ↦ d (e k) * Real.log (d (e k))) (fun k ↦ d k * Real.log (d k))
      fun _ ↦ rfl]

/-- Splitting equivalence `BitString n ⊕ BitString n ≃ BitString (n + 1)` by qubit `0`. -/
private def splitQubit0 (n : ℕ) : BitString n ⊕ BitString n ≃ BitString (n + 1) where
  toFun := Sum.elim (Fin.cons (α := fun _ ↦ Bool) false) (Fin.cons (α := fun _ ↦ Bool) true)
  invFun y := if y 0 = false then Sum.inl (Fin.tail y) else Sum.inr (Fin.tail y)
  left_inv x := by rcases x with x | x <;> simp
  right_inv y := by
    by_cases h : y 0 = false
    · simp only [h, ↓reduceIte, Sum.elim_inl]
      ext i; refine Fin.cases ?_ ?_ i
      · simp [h]
      · intro k; rfl
    · have ht : y 0 = true := by cases h0 : y 0 <;> simp_all
      simp only [h]
      ext i; refine Fin.cases ?_ ?_ i
      · exact ht.symm
      · intro k; rfl

/-- `n`-qubit **matrix 2-logarithmic Sobolev inequality**:
`Ent₂(X) ≤ 2 ℰ_n(X, X)` for every `X ∈ M_{2^n}(ℂ)`. -/
theorem matrixEntropy2_le_two_mul_dirichletForm :
    ∀ (n : ℕ) (X : Matrix (BitString n) (BitString n) ℂ),
      matrixEntropy2 X ≤ 2 * dirichletForm n X X
  | 0, X => by
    -- On 0 qubits, `BitString 0` is a singleton, so `Ent₂(X) = 0 = 2 ℰ_0(X, X)`.
    let x0 : BitString 0 := fun i ↦ Fin.elim0 i
    have huniq : ∀ y : BitString 0, y = x0 := fun y ↦ funext fun i ↦ Fin.elim0 i
    have hcard : Fintype.card (BitString 0) = 1 := by simp
    have hXX : Xᴴ * X = Matrix.diagonal (fun _ : BitString 0 ↦ ((‖X x0 x0‖ ^ 2 : ℝ) : ℂ)) := by
      ext i j
      rw [huniq i, huniq j, Matrix.diagonal_apply_eq, Matrix.mul_apply,
        Finset.sum_eq_single x0 (fun k _ hk ↦ absurd (huniq k) hk)
          (fun h ↦ absurd (Finset.mem_univ x0) h),
        Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    have hl2 : l2NormSq X = ‖X x0 x0‖ ^ 2 := by
      rw [l2NormSq_eq_normTrace, normTrace_eq_card_inv_mul_trace_re, hXX, Matrix.trace_diagonal,
        hcard, Finset.sum_eq_single x0 (fun k _ hk ↦ absurd (huniq k) hk)
          (fun h ↦ absurd (Finset.mem_univ x0) h),
        Complex.ofReal_re]
      simp
    have hcfc : cfc Real.log (Xᴴ * X) =
        Matrix.diagonal (fun _ : BitString 0 ↦ (Real.log (‖X x0 x0‖ ^ 2) : ℂ)) := by
      rw [hXX, cfc_diagonal_ofReal]
    have hEnt : matrixEntropy2 X = 0 := by
      rw [matrixEntropy2_eq_sub, hl2, normTrace_eq_card_inv_mul_trace_re, hcfc, hXX,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, hcard,
        Finset.sum_eq_single x0 (fun k _ hk ↦ absurd (huniq k) hk)
          (fun h ↦ absurd (Finset.mem_univ x0) h),
        ← Complex.ofReal_mul, Complex.ofReal_re]
      simp
    rw [hEnt, dirichletForm_zero_qubits, mul_zero]
  | n + 1, X => by
    let e := splitQubit0 n
    let Xb : Matrix (BitString n ⊕ BitString n) (BitString n ⊕ BitString n) ℂ := X.submatrix e e
    let A : Matrix (BitString n) (BitString n) ℂ := Matrix.toBlocks₁₁ Xb
    let B : Matrix (BitString n) (BitString n) ℂ := Matrix.toBlocks₁₂ Xb
    let C : Matrix (BitString n) (BitString n) ℂ := Matrix.toBlocks₂₁ Xb
    let D : Matrix (BitString n) (BitString n) ℂ := Matrix.toBlocks₂₂ Xb
    have hXb_eq : Xb = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks Xb).symm
    -- Express `dirichletForm (n + 1) X X` in terms of blocks of `Xb`
    have hdir_blk (M : Matrix (BitString (n + 1)) (BitString (n + 1)) ℂ) :
        let Mb := M.submatrix e e
        let Ma := Matrix.toBlocks₁₁ Mb
        let Mb12 := Matrix.toBlocks₁₂ Mb
        let Mc := Matrix.toBlocks₂₁ Mb
        let Md := Matrix.toBlocks₂₂ Mb
        dirichletForm (n + 1) M M =
          l2NormSq ((1 / 2 : ℝ) • (Ma - Md)) + (l2NormSq Mb12 + l2NormSq Mc) / 2 +
          (dirichletForm n Ma Ma + dirichletForm n Mb12 Mb12 +
            dirichletForm n Mc Mc + dirichletForm n Md Md) / 2 := by
      intro Mb Ma Mb12 Mc Md
      rw [dirichletForm_self_eq_sum_l2NormSq, Fin.sum_univ_succ]
      have hl2_sub (Y : Matrix (BitString (n + 1)) (BitString (n + 1)) ℂ) :
          l2NormSq Y = l2NormSq (Y.submatrix e e) := by
        simp only [l2NormSq_eq_normTrace, normTrace_eq_card_inv_mul_trace_re, Fintype.card_congr e]
        congr 1
        have hprod : (Y.submatrix e e)ᴴ * Y.submatrix e e = (Yᴴ * Y).submatrix e e := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
          exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
        rw [hprod, Matrix.trace, Matrix.trace]
        exact congrArg Complex.re (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
      have h0 : l2NormSq (M - condExpQubit 0 M) =
          l2NormSq ((1 / 2 : ℝ) • (Ma - Md)) + (l2NormSq Mb12 + l2NormSq Mc) / 2 := by
        rw [hl2_sub]
        have hblk0 : (M - condExpQubit 0 M).submatrix e e =
            Matrix.fromBlocks ((1 / 2 : ℝ) • (Ma - Md)) Mb12 Mc (-((1 / 2 : ℝ) • (Ma - Md))) := by
          ext (x | x) (y | y)
          · have hflip (z : BitString n) :
                Fin.cons (α := fun _ ↦ Bool) false z + basisBit (0 : Fin (n + 1)) =
                  Fin.cons (α := fun _ ↦ Bool) true z := by
              ext i
              rw [add_basisBit_apply]
              refine Fin.cases ?_ ?_ i
              · simp
              · intro k; simp [Fin.succ_ne_zero]
            simp only [Matrix.submatrix_apply, Matrix.sub_apply, condExpQubit_apply, e,
              splitQubit0, Equiv.coe_fn_mk, Sum.elim_inl, Fin.cons_zero, ↓reduceIte, hflip,
              Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Ma, Md, Mb, Matrix.toBlocks₁₁,
              Matrix.toBlocks₂₂, Matrix.of_apply, Complex.real_smul, Sum.elim_inr]
            push_cast; ring
          · simp only [Matrix.submatrix_apply, Matrix.sub_apply, condExpQubit_apply, e,
              splitQubit0, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero,
              Bool.false_eq_true, ↓reduceIte, sub_zero, Matrix.fromBlocks_apply₁₂, Mb12, Mb,
              Matrix.toBlocks₁₂, Matrix.of_apply]
          · simp only [Matrix.submatrix_apply, Matrix.sub_apply, condExpQubit_apply, e,
              splitQubit0, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero,
              Bool.true_eq_false, ↓reduceIte, sub_zero, Matrix.fromBlocks_apply₂₁, Mc, Mb,
              Matrix.toBlocks₂₁, Matrix.of_apply]
          · have hflip (z : BitString n) :
                Fin.cons (α := fun _ ↦ Bool) true z + basisBit (0 : Fin (n + 1)) =
                  Fin.cons (α := fun _ ↦ Bool) false z := by
              ext i
              rw [add_basisBit_apply]
              refine Fin.cases ?_ ?_ i
              · simp
              · intro k; simp [Fin.succ_ne_zero]
            simp only [Matrix.submatrix_apply, Matrix.sub_apply, condExpQubit_apply, e,
              splitQubit0, Equiv.coe_fn_mk, Sum.elim_inr, Fin.cons_zero, ↓reduceIte, hflip,
              Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.smul_apply, Ma, Md, Mb,
              Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply, Complex.real_smul,
              Sum.elim_inl]
            push_cast; ring
        rw [hblk0, l2NormSq_fromBlocks, l2NormSq_neg]
        ring
      have hsucc (j : Fin n) : l2NormSq (M - condExpQubit j.succ M) =
          (l2NormSq (Ma - condExpQubit j Ma) + l2NormSq (Mb12 - condExpQubit j Mb12) +
            l2NormSq (Mc - condExpQubit j Mc) + l2NormSq (Md - condExpQubit j Md)) / 2 := by
        rw [hl2_sub]
        have hflip (b : Bool) (z : BitString n) :
            Fin.cons (α := fun _ ↦ Bool) b z + basisBit j.succ =
              Fin.cons (α := fun _ ↦ Bool) b (z + basisBit j) := by
          ext i
          rw [add_basisBit_apply]
          refine Fin.cases ?_ ?_ i
          · simp [(Fin.succ_ne_zero j).symm]
          · intro k
            simp only [Fin.cons_succ, Fin.succ_inj, add_basisBit_apply]
        have hblkj : (M - condExpQubit j.succ M).submatrix e e =
            Matrix.fromBlocks (Ma - condExpQubit j Ma) (Mb12 - condExpQubit j Mb12)
              (Mc - condExpQubit j Mc) (Md - condExpQubit j Md) := by
          ext (x | x) (y | y) <;>
            simp [Matrix.submatrix_apply, Matrix.sub_apply, condExpQubit_apply, e, splitQubit0,
              hflip, Ma, Mb12, Mc, Md, Mb, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
              Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
        rw [hblkj, l2NormSq_fromBlocks]
      rw [h0]
      simp_rw [hsucc, dirichletForm_self_eq_sum_l2NormSq]
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    -- Single-qubit rotation `R θ` on qubit 0 in block coordinates
    let R (θ : ℝ) : Matrix (BitString n ⊕ BitString n) (BitString n ⊕ BitString n) ℂ :=
      Matrix.fromBlocks ((Real.cos θ : ℂ) • 1) ((Real.sin θ : ℂ) • 1)
        ((-(Real.sin θ) : ℂ) • 1) ((Real.cos θ : ℂ) • 1)
    have hR_unit (θ : ℝ) : R θ ∈ Matrix.unitaryGroup (BitString n ⊕ BitString n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      have hcs : ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) =
        1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
          Real.cos_sq_add_sin_sq, Complex.ofReal_one]
      have hcs' : ((Real.sin θ : ℂ) * (Real.sin θ : ℂ) + (Real.cos θ : ℂ) * (Real.cos θ : ℂ)) =
        1 := by
        rw [add_comm, hcs]
      simp only [R, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, Complex.star_def, map_neg, Complex.conj_ofReal, ← add_smul,
        mul_neg, neg_mul, neg_neg, hcs, hcs', one_smul]
      have h0 : -((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) + (Real.sin θ : ℂ) * (Real.cos θ : ℂ) =
        0 := by
        ring
      have h0' : -((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) + (Real.cos θ : ℂ) * (Real.sin θ : ℂ) =
        0 := by
        ring
      rw [h0, h0', zero_smul, Matrix.fromBlocks_one]
    let Yb (θ : ℝ) : Matrix (BitString n ⊕ BitString n) (BitString n ⊕ BitString n) ℂ :=
      R θ * Xb * (R θ)ᴴ
    let Y (θ : ℝ) : Matrix (BitString (n + 1)) (BitString (n + 1)) ℂ :=
      (Yb θ).submatrix e.symm e.symm
    have hY_sub (θ : ℝ) : (Y θ).submatrix e e = Yb θ := by
      ext i j; simp [Y]
    -- Find `θ ∈ [0, π/2]` where `l2NormSq B_θ = l2NormSq C_θ` by IVT
    let diffBC (θ : ℝ) : ℝ :=
      l2NormSq (Matrix.toBlocks₁₂ (Yb θ)) - l2NormSq (Matrix.toBlocks₂₁ (Yb θ))
    have hdiff_cont : Continuous diffBC := by
      have hR_cont (i j : BitString n ⊕ BitString n) : Continuous (fun θ : ℝ ↦ R θ i j) := by
        rcases i with i | i <;> rcases j with j | j <;>
          simp only [R, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
        · exact (Complex.continuous_ofReal.comp Real.continuous_cos).mul continuous_const
        · exact (Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const
        · exact ((Complex.continuous_ofReal.comp Real.continuous_sin).neg).mul continuous_const
        · exact (Complex.continuous_ofReal.comp Real.continuous_cos).mul continuous_const
      have hYb_cont (i j : BitString n ⊕ BitString n) : Continuous (fun θ : ℝ ↦ Yb θ i j) := by
        simp only [Yb, Matrix.mul_apply, Matrix.conjTranspose_apply]
        exact continuous_finsetSum _ fun k _ ↦
          (continuous_finsetSum _ fun l _ ↦ (hR_cont i l).mul continuous_const).mul
            (continuous_star.comp (hR_cont j k))
      have hl2_c (f : ℝ → Matrix (BitString n) (BitString n) ℂ)
          (hf : ∀ i j, Continuous (fun θ ↦ f θ i j)) : Continuous (fun θ ↦ l2NormSq (f θ)) := by
        simp_rw [l2NormSq_eq_sum]
        exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
          continuous_finsetSum _ fun j _ ↦ (continuous_norm.comp (hf i j)).pow 2)
      exact (hl2_c _ fun i j ↦ hYb_cont (Sum.inl i) (Sum.inr j)).sub
        (hl2_c _ fun i j ↦ hYb_cont (Sum.inr i) (Sum.inl j))
    have hdiff_0 : diffBC 0 = l2NormSq B - l2NormSq C := by
      have hR0 : R 0 = 1 := by
        simp [R, Matrix.fromBlocks_one]
      simp [diffBC, Yb, hR0, B, C]
    have hdiff_pi2 : diffBC (Real.pi / 2) = -(l2NormSq B - l2NormSq C) := by
      have hRpi : R (Real.pi / 2) = Matrix.fromBlocks 0 1 (-1) 0 := by
        simp [R]
      have hYb_pi : Yb (Real.pi / 2) = Matrix.fromBlocks D (-C) (-B) A := by
        simp only [Yb, hRpi, hXb_eq, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
          Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.conjTranspose_neg,
          Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
          Matrix.mul_neg, add_zero, zero_add, neg_neg]
      have ht12 : Matrix.toBlocks₁₂ (Yb (Real.pi / 2)) = -C := by
        rw [hYb_pi]; ext x y; rfl
      have ht21 : Matrix.toBlocks₂₁ (Yb (Real.pi / 2)) = -B := by
        rw [hYb_pi]; ext x y; rfl
      rw [show diffBC (Real.pi / 2) = l2NormSq (Matrix.toBlocks₁₂ (Yb (Real.pi / 2))) -
        l2NormSq (Matrix.toBlocks₂₁ (Yb (Real.pi / 2))) from rfl, ht12, ht21,
        l2NormSq_neg, l2NormSq_neg]
      ring
    obtain ⟨θ, _, hθ_eq⟩ : ∃ θ ∈ Icc (0 : ℝ) (Real.pi / 2), diffBC θ = 0 := by
      have hpi_nn : (0 : ℝ) ≤ Real.pi / 2 := by positivity
      by_cases hle : diffBC 0 ≤ 0
      · have hge : 0 ≤ diffBC (Real.pi / 2) := by linarith
        exact intermediate_value_Icc hpi_nn hdiff_cont.continuousOn ⟨hle, hge⟩
      · push Not at hle
        have hle' : diffBC (Real.pi / 2) ≤ 0 := by linarith
        exact intermediate_value_Icc' hpi_nn hdiff_cont.continuousOn ⟨hle', hle.le⟩
    -- Unitary invariance of `matrixEntropy2` and `dirichletForm` under `R θ`
    have hEnt_eq : matrixEntropy2 X = matrixEntropy2 (Yb θ) := by
      rw [← matrixEntropy2_submatrix_equiv e X]
      change matrixEntropy2 Xb = matrixEntropy2 (R θ * Xb * (R θ)ᴴ)
      rw [matrixEntropy2_mul_unitary _ (conjTranspose_mem_unitaryGroup (hR_unit θ)),
        matrixEntropy2_unitary_mul (hR_unit θ)]
    have hDir_eq : dirichletForm (n + 1) (Y θ) (Y θ) = dirichletForm (n + 1) X X := by
      have hM_plus : Matrix.toBlocks₁₁ (Yb θ) + Matrix.toBlocks₂₂ (Yb θ) = A + D := by
        have hcs : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
            (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
            Real.cos_sq_add_sin_sq, Complex.ofReal_one]
        have hYb_eq : Yb θ = R θ * Matrix.fromBlocks A B C D * (R θ)ᴴ := by rw [← hXb_eq]
        ext i j
        simp only [Matrix.add_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply,
          hYb_eq, R, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
          Complex.star_def, map_neg, Complex.conj_ofReal]
        linear_combination (A i j + D i j) * hcs
      let Mp : Matrix (BitString n) (BitString n) ℂ := (1 / 2 : ℝ) • (A + D)
      have hcomm_Mp : R θ * Matrix.fromBlocks Mp 0 0 Mp * (R θ)ᴴ = Matrix.fromBlocks Mp 0 0 Mp := by
        have hcomm : R θ * Matrix.fromBlocks Mp 0 0 Mp = Matrix.fromBlocks Mp 0 0 Mp * R θ := by
          simp [R, Matrix.fromBlocks_multiply]
        rw [hcomm, Matrix.mul_assoc,
          show R θ * (R θ)ᴴ = 1 by
            simpa only [Matrix.star_eq_conjTranspose] using
              Matrix.mem_unitaryGroup_iff.mp (hR_unit θ),
          Matrix.mul_one]
      have hpart0 : l2NormSq ((1 / 2 : ℝ) • (Matrix.toBlocks₁₁ (Yb θ) - Matrix.toBlocks₂₂ (Yb θ))) +
          (l2NormSq (Matrix.toBlocks₁₂ (Yb θ)) + l2NormSq (Matrix.toBlocks₂₁ (Yb θ))) / 2 =
          l2NormSq ((1 / 2 : ℝ) • (A - D)) + (l2NormSq B + l2NormSq C) / 2 := by
        have h1 : Yb θ - Matrix.fromBlocks Mp 0 0 Mp =
            R θ * (Xb - Matrix.fromBlocks Mp 0 0 Mp) * (R θ)ᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, hcomm_Mp]
        have h2 : l2NormSq (Yb θ - Matrix.fromBlocks Mp 0 0 Mp) =
            l2NormSq (Xb - Matrix.fromBlocks Mp 0 0 Mp) := by
          rw [h1, l2NormSq_mul_unitary _ (conjTranspose_mem_unitaryGroup (hR_unit θ)),
            l2NormSq_unitary_mul (hR_unit θ)]
        have hlhs : Yb θ - Matrix.fromBlocks Mp 0 0 Mp =
            Matrix.fromBlocks
              ((1 / 2 : ℝ) • (Matrix.toBlocks₁₁ (Yb θ) - Matrix.toBlocks₂₂ (Yb θ)))
              (Matrix.toBlocks₁₂ (Yb θ)) (Matrix.toBlocks₂₁ (Yb θ))
              (-((1 / 2 : ℝ) • (Matrix.toBlocks₁₁ (Yb θ) - Matrix.toBlocks₂₂ (Yb θ)))) := by
          have hYb_f := (Matrix.fromBlocks_toBlocks (Yb θ)).symm
          ext (x | x) (y | y)
          · have hsum := congrFun (congrFun hM_plus x) y
            simp only [Matrix.add_apply] at hsum
            simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
              Complex.real_smul, Mp, Matrix.add_apply]
            have h11 : Yb θ (Sum.inl x) (Sum.inl y) = Matrix.toBlocks₁₁ (Yb θ) x y := rfl
            rw [h11, ← hsum]; push_cast; ring
          · simp [Matrix.toBlocks₁₂]
          · simp [Matrix.toBlocks₂₁]
          · have hsum := congrFun (congrFun hM_plus x) y
            simp only [Matrix.add_apply] at hsum
            simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
              Matrix.smul_apply, Complex.real_smul, Mp, Matrix.add_apply]
            have h22 : Yb θ (Sum.inr x) (Sum.inr y) = Matrix.toBlocks₂₂ (Yb θ) x y := rfl
            rw [h22, ← hsum]; push_cast; ring
        have hrhs : Xb - Matrix.fromBlocks Mp 0 0 Mp =
            Matrix.fromBlocks ((1 / 2 : ℝ) • (A - D)) B C (-((1 / 2 : ℝ) • (A - D))) := by
          ext (x | x) (y | y)
          · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
              Complex.real_smul, Mp, Matrix.add_apply]
            have h11 : Xb (Sum.inl x) (Sum.inl y) = A x y := rfl
            rw [h11]; push_cast; ring
          · simp [B, Matrix.toBlocks₁₂]
          · simp [C, Matrix.toBlocks₂₁]
          · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
              Matrix.smul_apply, Complex.real_smul, Mp, Matrix.add_apply]
            have h22 : Xb (Sum.inr x) (Sum.inr y) = D x y := rfl
            rw [h22]; push_cast; ring
        rw [hlhs, hrhs, l2NormSq_fromBlocks, l2NormSq_fromBlocks, l2NormSq_neg, l2NormSq_neg] at h2
        linarith
      have hpart_tail :
          (dirichletForm n (Matrix.toBlocks₁₁ (Yb θ)) (Matrix.toBlocks₁₁ (Yb θ)) +
            dirichletForm n (Matrix.toBlocks₁₂ (Yb θ)) (Matrix.toBlocks₁₂ (Yb θ)) +
            dirichletForm n (Matrix.toBlocks₂₁ (Yb θ)) (Matrix.toBlocks₂₁ (Yb θ)) +
            dirichletForm n (Matrix.toBlocks₂₂ (Yb θ)) (Matrix.toBlocks₂₂ (Yb θ))) / 2 =
          (dirichletForm n A A + dirichletForm n B B +
            dirichletForm n C C + dirichletForm n D D) / 2 := by
        simp_rw [dirichletForm_self_eq_sum_l2NormSq]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        let Q (M : Matrix (BitString n ⊕ BitString n) (BitString n ⊕ BitString n) ℂ) :
            Matrix (BitString n ⊕ BitString n) (BitString n ⊕ BitString n) ℂ :=
          Matrix.fromBlocks
            (Matrix.toBlocks₁₁ M - condExpQubit j (Matrix.toBlocks₁₁ M))
            (Matrix.toBlocks₁₂ M - condExpQubit j (Matrix.toBlocks₁₂ M))
            (Matrix.toBlocks₂₁ M - condExpQubit j (Matrix.toBlocks₂₁ M))
            (Matrix.toBlocks₂₂ M - condExpQubit j (Matrix.toBlocks₂₂ M))
        have hQ_comm : Q (Yb θ) = R θ * Q Xb * (R θ)ᴴ := by
          have hlin (c : ℂ) (M : Matrix (BitString n) (BitString n) ℂ) :
              condExpQubit j (c • M) = c • condExpQubit j M := by
            ext x y; simp only [condExpQubit_apply, Matrix.smul_apply, smul_eq_mul]
            split_ifs <;> ring
          have hsub_lin (P₁ P₂ : Matrix (BitString n) (BitString n) ℂ) (c₁ c₂ : ℂ) :
              (c₁ • P₁ + c₂ • P₂) - condExpQubit j (c₁ • P₁ + c₂ • P₂) =
              c₁ • (P₁ - condExpQubit j P₁) + c₂ • (P₂ - condExpQubit j P₂) := by
            rw [condExpQubit_add, hlin, hlin]; ext x y; simp; ring
          have hcomm_left (M : Matrix (BitString n ⊕ BitString n) (BitString n ⊕ BitString n) ℂ) :
              Q (R θ * M) = R θ * Q M := by
            rw [← Matrix.fromBlocks_toBlocks M]
            have hQ11 : Matrix.toBlocks₁₁ (Matrix.fromBlocks (Matrix.toBlocks₁₁ M)
                (Matrix.toBlocks₁₂ M) (Matrix.toBlocks₂₁ M) (Matrix.toBlocks₂₂ M)) =
                Matrix.toBlocks₁₁ M := rfl
            have hQ12 : Matrix.toBlocks₁₂ (Matrix.fromBlocks (Matrix.toBlocks₁₁ M)
                (Matrix.toBlocks₁₂ M) (Matrix.toBlocks₂₁ M) (Matrix.toBlocks₂₂ M)) =
                Matrix.toBlocks₁₂ M := rfl
            have hQ21 : Matrix.toBlocks₂₁ (Matrix.fromBlocks (Matrix.toBlocks₁₁ M)
                (Matrix.toBlocks₁₂ M) (Matrix.toBlocks₂₁ M) (Matrix.toBlocks₂₂ M)) =
                Matrix.toBlocks₂₁ M := rfl
            have hQ22 : Matrix.toBlocks₂₂ (Matrix.fromBlocks (Matrix.toBlocks₁₁ M)
                (Matrix.toBlocks₁₂ M) (Matrix.toBlocks₂₁ M) (Matrix.toBlocks₂₂ M)) =
                Matrix.toBlocks₂₂ M := rfl
            simp only [Q, hQ11, hQ12, hQ21, hQ22, R,
              Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.one_mul]
            congr 1 <;> exact hsub_lin _ _ _ _
          have hcomm_right (M : Matrix (BitString n ⊕ BitString n) (BitString n ⊕ BitString n) ℂ) :
              Q (M * (R θ)ᴴ) = Q M * (R θ)ᴴ := by
            rw [← Matrix.fromBlocks_toBlocks M]
            have hQ11 : Matrix.toBlocks₁₁ (Matrix.fromBlocks (Matrix.toBlocks₁₁ M)
                (Matrix.toBlocks₁₂ M) (Matrix.toBlocks₂₁ M) (Matrix.toBlocks₂₂ M)) =
                Matrix.toBlocks₁₁ M := rfl
            have hQ12 : Matrix.toBlocks₁₂ (Matrix.fromBlocks (Matrix.toBlocks₁₁ M)
                (Matrix.toBlocks₁₂ M) (Matrix.toBlocks₂₁ M) (Matrix.toBlocks₂₂ M)) =
                Matrix.toBlocks₁₂ M := rfl
            have hQ21 : Matrix.toBlocks₂₁ (Matrix.fromBlocks (Matrix.toBlocks₁₁ M)
                (Matrix.toBlocks₁₂ M) (Matrix.toBlocks₂₁ M) (Matrix.toBlocks₂₂ M)) =
                Matrix.toBlocks₂₁ M := rfl
            have hQ22 : Matrix.toBlocks₂₂ (Matrix.fromBlocks (Matrix.toBlocks₁₁ M)
                (Matrix.toBlocks₁₂ M) (Matrix.toBlocks₂₁ M) (Matrix.toBlocks₂₂ M)) =
                Matrix.toBlocks₂₂ M := rfl
            simp only [Q, hQ11, hQ12, hQ21, hQ22, R,
              Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
              Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.mul_one]
            congr 1 <;> exact hsub_lin _ _ _ _
          simp only [Yb]
          rw [hcomm_right, hcomm_left]
        have hl2_Q : l2NormSq (Q (Yb θ)) = l2NormSq (Q Xb) := by
          rw [hQ_comm, l2NormSq_mul_unitary _ (conjTranspose_mem_unitaryGroup (hR_unit θ)),
            l2NormSq_unitary_mul (hR_unit θ)]
        simpa only [Q, l2NormSq_fromBlocks] using hl2_Q
      rw [hdir_blk (Y θ), hdir_blk X, hY_sub θ]
      change l2NormSq ((1 / 2 : ℝ) • (Matrix.toBlocks₁₁ (Yb θ) - Matrix.toBlocks₂₂ (Yb θ))) +
          (l2NormSq (Matrix.toBlocks₁₂ (Yb θ)) + l2NormSq (Matrix.toBlocks₂₁ (Yb θ))) / 2 +
          (dirichletForm n (Matrix.toBlocks₁₁ (Yb θ)) (Matrix.toBlocks₁₁ (Yb θ)) +
            dirichletForm n (Matrix.toBlocks₁₂ (Yb θ)) (Matrix.toBlocks₁₂ (Yb θ)) +
            dirichletForm n (Matrix.toBlocks₂₁ (Yb θ)) (Matrix.toBlocks₂₁ (Yb θ)) +
            dirichletForm n (Matrix.toBlocks₂₂ (Yb θ)) (Matrix.toBlocks₂₂ (Yb θ))) / 2 =
          l2NormSq ((1 / 2 : ℝ) • (A - D)) + (l2NormSq B + l2NormSq C) / 2 +
          (dirichletForm n A A + dirichletForm n B B +
            dirichletForm n C C + dirichletForm n D D) / 2
      rw [hpart0, hpart_tail]
    -- Apply two-point matrix entropy inequality to balanced `Yb θ`
    let A' := Matrix.toBlocks₁₁ (Yb θ)
    let B' := Matrix.toBlocks₁₂ (Yb θ)
    let C' := Matrix.toBlocks₂₁ (Yb θ)
    let D' := Matrix.toBlocks₂₂ (Yb θ)
    have hBC' : l2NormSq B' = l2NormSq C' := sub_eq_zero.mp hθ_eq
    let U : Matrix (BitString n ⊕ BitString n) (BitString n ⊕ BitString n) ℂ :=
      Matrix.fromBlocks A' 0 0 D'
    let V : Matrix (BitString n ⊕ BitString n) (BitString n ⊕ BitString n) ℂ :=
      Matrix.fromBlocks 0 B' C' 0
    have hUV_add : U + V = Yb θ := by
      ext (x | x) (y | y) <;> simp [U, V, A', B', C', D', Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    let Z0 : Matrix (BitString n ⊕ BitString n) (BitString n ⊕ BitString n) ℂ :=
      Matrix.fromBlocks 1 0 0 (-1)
    have hZ0_unit : Z0 ∈ Matrix.unitaryGroup (BitString n ⊕ BitString n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      simp [Z0, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    have hUV_sub : U - V = Z0 * Yb θ * Z0ᴴ := by
      rw [← Matrix.fromBlocks_toBlocks (Yb θ)]
      ext (x | x) (y | y) <;> simp [U, V, Z0, A', B', C', D', Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply]
    have hEnt_step1 : matrixEntropy2 (Yb θ) ≤
        matrixEntropy2 U + matrixEntropy2 V + 2 * l2NormSq V := by
      have h2pt := matrixEntropy2_fromBlocks_add_sub_le U V
      have hLHS_eq : matrixEntropy2 (Matrix.fromBlocks (U + V) 0 0 (U - V)) =
          matrixEntropy2 (Yb θ) := by
        rw [hUV_add, hUV_sub, matrixEntropy2_fromBlocks_diag]
        have hl2_Z : l2NormSq (Z0 * Yb θ * Z0ᴴ) = l2NormSq (Yb θ) := by
          rw [l2NormSq_mul_unitary _ (conjTranspose_mem_unitaryGroup hZ0_unit),
            l2NormSq_unitary_mul hZ0_unit]
        have hme_Z : matrixEntropy2 (Z0 * Yb θ * Z0ᴴ) = matrixEntropy2 (Yb θ) := by
          rw [matrixEntropy2_mul_unitary _ (conjTranspose_mem_unitaryGroup hZ0_unit),
            matrixEntropy2_unitary_mul hZ0_unit]
        have htr_Z : normTrace ((Z0 * Yb θ * Z0ᴴ)ᴴ * (Z0 * Yb θ * Z0ᴴ) *
              cfc Real.log ((Z0 * Yb θ * Z0ᴴ)ᴴ * (Z0 * Yb θ * Z0ᴴ))) =
            normTrace ((Yb θ)ᴴ * Yb θ * cfc Real.log ((Yb θ)ᴴ * Yb θ)) := by
          rw [matrixEntropy2_eq_sub, matrixEntropy2_eq_sub, hl2_Z] at hme_Z; linarith
        rw [htr_Z, hl2_Z, matrixEntropy2_eq_sub,
          show (l2NormSq (Yb θ) + l2NormSq (Yb θ)) / 2 = l2NormSq (Yb θ) by ring]
        ring
      rwa [hLHS_eq] at h2pt
    have hEnt_V : matrixEntropy2 V = (matrixEntropy2 B' + matrixEntropy2 C') / 2 :=
      matrixEntropy2_fromBlocks_offDiag_of_eq hBC'
    have hl2_V : l2NormSq V = (l2NormSq B' + l2NormSq C') / 2 := by
      rw [show V = Matrix.fromBlocks 0 B' C' 0 from rfl, l2NormSq_fromBlocks]
      simp [l2NormSq_zero]
    let Mp' : Matrix (BitString n) (BitString n) ℂ := (1 / 2 : ℝ) • (A' + D')
    let Mm' : Matrix (BitString n) (BitString n) ℂ := (1 / 2 : ℝ) • (A' - D')
    have hU_eq : U = Matrix.fromBlocks (Mp' + Mm') 0 0 (Mp' - Mm') := by
      have hA' : Mp' + Mm' = A' := by
        ext x y; simp only [Mp', Mm', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Complex.real_smul]; push_cast; ring
      have hD' : Mp' - Mm' = D' := by
        ext x y; simp only [Mp', Mm', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Complex.real_smul]; push_cast; ring
      rw [hA', hD']
    have hEnt_U : matrixEntropy2 U ≤
        matrixEntropy2 Mp' + matrixEntropy2 Mm' + 2 * l2NormSq Mm' := by
      rw [hU_eq]; exact matrixEntropy2_fromBlocks_add_sub_le Mp' Mm'
    -- Apply induction hypothesis to `Mp'`, `Mm'`, `B'`, `C'`
    have ih_Mp := matrixEntropy2_le_two_mul_dirichletForm n Mp'
    have ih_Mm := matrixEntropy2_le_two_mul_dirichletForm n Mm'
    have ih_B' := matrixEntropy2_le_two_mul_dirichletForm n B'
    have ih_C' := matrixEntropy2_le_two_mul_dirichletForm n C'
    -- Parallelogram law for `dirichletForm n`: `(ℰ_n(A') + ℰ_n(D')) / 2 = ℰ_n(Mp') + ℰ_n(Mm')`
    have hpara : dirichletForm n Mp' Mp' + dirichletForm n Mm' Mm' =
        (dirichletForm n A' A' + dirichletForm n D' D') / 2 := by
      simp_rw [dirichletForm_self_eq_sum_l2NormSq]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hA_j : A' - condExpQubit j A' =
          (Mp' - condExpQubit j Mp') + (Mm' - condExpQubit j Mm') := by
        have hA' : Mp' + Mm' = A' := by
          ext x y; simp only [Mp', Mm', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            Complex.real_smul]; push_cast; ring
        rw [← hA', condExpQubit_add]; abel
      have hD_j : D' - condExpQubit j D' =
          (Mp' - condExpQubit j Mp') - (Mm' - condExpQubit j Mm') := by
        have hD' : Mp' - Mm' = D' := by
          ext x y; simp only [Mp', Mm', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            Complex.real_smul]; push_cast; ring
        rw [← hD', condExpQubit_sub]; abel
      rw [hA_j, hD_j, l2NormSq_parallelogram]
    have hDir_Y : dirichletForm (n + 1) (Y θ) (Y θ) =
        l2NormSq Mm' + (l2NormSq B' + l2NormSq C') / 2 +
        (dirichletForm n A' A' + dirichletForm n B' B' +
          dirichletForm n C' C' + dirichletForm n D' D') / 2 := by
      simpa only [hY_sub θ] using hdir_blk (Y θ)
    linarith

/-! ### Step 5: Stroock–Varopoulos Inequality -/

/-- Elementary scalar inequality: `4 (√x - √y)² ≤ (x - y) (log x - log y)` for `x, y > 0`. -/
private theorem four_mul_sq_sqrt_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    4 * (Real.sqrt x - Real.sqrt y) ^ 2 ≤ (x - y) * (Real.log x - Real.log y) := by
  have hbasic (r : ℝ) (hr : 1 ≤ r) : 2 * (r - 1) ≤ (r + 1) * Real.log r := by
    let φ (s : ℝ) : ℝ := (s + 1) * Real.log s - 2 * (s - 1)
    have hderiv (s : ℝ) (hs : 0 < s) : HasDerivAt φ (Real.log s + s⁻¹ - 1) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 s := (hasDerivAt_id' s).add_const 1
      have h2 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs.ne'
      have hprod : HasDerivAt (fun t : ℝ ↦ (t + 1) * Real.log t)
          (1 * Real.log s + (s + 1) * s⁻¹) s := h1.fun_mul h2
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1)) 2 s := by
        simpa using ((hasDerivAt_id' s).sub_const 1).const_mul 2
      convert hprod.fun_sub hlin using 1
      field_simp [hs.ne']; ring
    have hnn (s : ℝ) (hs : s ∈ Ioi (1 : ℝ)) : 0 ≤ deriv φ s := by
      have hs0 : 0 < s := lt_trans zero_lt_one hs
      rw [(hderiv s hs0).deriv]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)
      rw [Real.log_inv] at hinv
      linarith
    have hmono : MonotoneOn φ (Ici (1 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun s hs ↦ (hderiv s (lt_of_lt_of_le zero_lt_one hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦
          (hderiv s (lt_trans zero_lt_one (by rwa [interior_Ici] at hs))).differentiableAt
            |>.differentiableWithinAt)
        (fun s hs ↦ hnn s (by rwa [interior_Ici] at hs))
    have h01 := hmono (le_rfl : (1 : ℝ) ∈ Ici 1) hr hr
    simp only [φ, Real.log_one, mul_zero, sub_self] at h01
    linarith
  suffices hle : ∀ a b : ℝ, 0 < b → b ≤ a →
      4 * (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (a - b) * (Real.log a - Real.log b) by
    rcases le_total y x with h | h
    · exact hle x y hy h
    · have := hle y x hx h
      have hsq : (Real.sqrt x - Real.sqrt y) ^ 2 = (Real.sqrt y - Real.sqrt x) ^ 2 := by ring
      have hmul : (x - y) * (Real.log x - Real.log y) = (y - x) * (Real.log y - Real.log x) := by
        ring
      rw [hsq, hmul]; exact this
  intro a b hb hba
  have ha : 0 < a := lt_of_lt_of_le hb hba
  let u := Real.sqrt a
  let v := Real.sqrt b
  have hu : 0 < u := Real.sqrt_pos.mpr ha
  have hv : 0 < v := Real.sqrt_pos.mpr hb
  have huv : v ≤ u := Real.sqrt_le_sqrt hba
  have hr : 1 ≤ u / v := (one_le_div hv).mpr huv
  have h1 := hbasic (u / v) hr
  have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity : (0 : ℝ) ≤
    2 * v) (sub_nonneg.mpr huv))
  have ha_eq : a = u ^ 2 := (Real.sq_sqrt ha.le).symm
  have hb_eq : b = v ^ 2 := (Real.sq_sqrt hb.le).symm
  have hlog_eq : Real.log a - Real.log b = 2 * Real.log (u / v) := by
    rw [ha_eq, hb_eq, Real.log_pow, Real.log_pow, Real.log_div hu.ne' hv.ne']
    push_cast; ring
  have hLHS : 2 * v * (u - v) * (2 * (u / v - 1)) = 4 * (u - v) ^ 2 := by
    field_simp [hv.ne']; ring
  have hRHS : 2 * v * (u - v) * ((u / v + 1) * Real.log (u / v)) =
      (a - b) * (Real.log a - Real.log b) := by
    rw [hlog_eq, ha_eq, hb_eq]
    field_simp [hv.ne']; ring
  rw [hLHS, hRHS] at hmul
  exact hmul

/-- Spectral Dirichlet-form identity for `f(M)` and `g(M)` under a single-qubit Pauli twirl. -/
private theorem normTrace_cfc_sub_condExpQubit {n : ℕ} (j : Fin n)
    {M : Matrix (BitString n) (BitString n) ℂ} (hM : M.IsHermitian) (f g : ℝ → ℝ) :
    normTrace ((cfc f M)ᴴ * (cfc g M - condExpQubit j (cfc g M))) =
      ((2 : ℝ) ^ n)⁻¹ * (1 / 8) * ∑ a : Bool, ∑ b : Bool, ∑ k : BitString n, ∑ l : BitString n,
        ‖((hM.eigenvectorUnitary : Matrix (BitString n) (BitString n) ℂ)ᴴ *
          singleQubitPauli j a b *
          (hM.eigenvectorUnitary : Matrix (BitString n) (BitString n) ℂ)) k l‖ ^ 2 *
          (f (hM.eigenvalues k) - f (hM.eigenvalues l)) *
          (g (hM.eigenvalues k) - g (hM.eigenvalues l)) := by
  let U := hM.eigenvectorUnitary
  let d := hM.eigenvalues
  have hcfc_spec (φ : ℝ → ℝ) : cfc φ M = (U : Matrix (BitString n) (BitString n) ℂ) *
      Matrix.diagonal (fun k ↦ (φ (d k) : ℂ)) *
      (U : Matrix (BitString n) (BitString n) ℂ)ᴴ := by
    have hs : M = (U : Matrix (BitString n) (BitString n) ℂ) *
        Matrix.diagonal (fun k ↦ (d k : ℂ)) *
        (U : Matrix (BitString n) (BitString n) ℂ)ᴴ := hM.spectral_theorem
    have hDh : (Matrix.diagonal fun k : BitString n ↦ (d k : ℂ)).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ Complex.conj_ofReal _)
    conv_lhs => rw [hs]
    rw [cfc_conj_unitary hDh U φ, cfc_diagonal_ofReal]
  have hf_herm : (cfc f M).IsHermitian := by
    rw [Matrix.IsHermitian, hcfc_spec f, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext x y
    simp only [Matrix.diagonal_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [hf_herm.eq, normTrace_eq_card_inv_mul_trace_re]
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hcard]
  have hterm (a b : Bool) :
      (cfc f M * (cfc g M -
        singleQubitPauli j a b * cfc g M * (singleQubitPauli j a b)ᴴ)).trace.re =
        (1 / 2) * ∑ k : BitString n, ∑ l : BitString n,
          ‖((U : Matrix (BitString n) (BitString n) ℂ)ᴴ * singleQubitPauli j a b *
            (U : Matrix (BitString n) (BitString n) ℂ)) k l‖ ^ 2 *
            (f (d k) - f (d l)) * (g (d k) - g (d l)) := by
    let Q : Matrix (BitString n) (BitString n) ℂ :=
      (U : Matrix (BitString n) (BitString n) ℂ)ᴴ * singleQubitPauli j a b *
        (U : Matrix (BitString n) (BitString n) ℂ)
    have hQ_unit : Q ∈ Matrix.unitaryGroup (BitString n) ℂ := by
      have h1 : (U : Matrix _ _ ℂ)ᴴ ∈ Matrix.unitaryGroup (BitString n) ℂ :=
        conjTranspose_mem_unitaryGroup U.2
      exact Submonoid.mul_mem _
        (Submonoid.mul_mem _ h1 (singleQubitPauli_mem_unitaryGroup j a b)) U.2
    have hQ_row (k : BitString n) : ∑ l : BitString n, ‖Q k l‖ ^ 2 = 1 := by
      have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hQ_unit) k) k
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq] at h
      have hre := congrArg Complex.re h
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hQ_sym (k l : BitString n) : ‖Q l k‖ ^ 2 = ‖Q k l‖ ^ 2 := by
      have hQh : Qᴴ = (signVal (a && b) : ℂ) • Q := by
        simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          singleQubitPauli_conjTranspose j a b, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      have hlk := congrFun (congrFun hQh k) l
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul] at hlk
      have hn := congrArg norm hlk
      rw [norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul] at hn
      rw [hn]
    have htr1 : (cfc f M * cfc g M).trace.re = ∑ k : BitString n, f (d k) * g (d k) := by
      rw [hcfc_spec f, hcfc_spec g]
      have hmul : (U : Matrix (BitString n) (BitString n) ℂ) *
          Matrix.diagonal (fun k ↦ (f (d k) : ℂ)) *
          (U : Matrix (BitString n) (BitString n) ℂ)ᴴ *
          ((U : Matrix (BitString n) (BitString n) ℂ) *
            Matrix.diagonal (fun k ↦ (g (d k) : ℂ)) *
            (U : Matrix (BitString n) (BitString n) ℂ)ᴴ) =
          (U : Matrix (BitString n) (BitString n) ℂ) *
            Matrix.diagonal (fun k ↦ (f (d k) : ℂ) * (g (d k) : ℂ)) *
            (U : Matrix (BitString n) (BitString n) ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U : Matrix (BitString n) (BitString n) ℂ)ᴴ
            (U : Matrix (BitString n) (BitString n) ℂ),
          unitary_conjTranspose_mul U, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      have htr : ((U : Matrix (BitString n) (BitString n) ℂ) *
          Matrix.diagonal (fun k ↦ (f (d k) : ℂ) * (g (d k) : ℂ)) *
          (U : Matrix (BitString n) (BitString n) ℂ)ᴴ).trace =
          (Matrix.diagonal fun k ↦ (f (d k) : ℂ) * (g (d k) : ℂ)).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.one_mul]
      rw [hmul, htr, Matrix.trace_diagonal, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have htr2 : (cfc f M *
        (singleQubitPauli j a b * cfc g M * (singleQubitPauli j a b)ᴴ)).trace.re =
        ∑ k : BitString n, ∑ l : BitString n, ‖Q k l‖ ^ 2 * (f (d k) * g (d l)) := by
      let Df := Matrix.diagonal (fun k ↦ (f (d k) : ℂ))
      let Dg := Matrix.diagonal (fun k ↦ (g (d k) : ℂ))
      have htr : (cfc f M * (singleQubitPauli j a b * cfc g M * (singleQubitPauli j a b)ᴴ)).trace =
          (Df * (Q * Dg * Qᴴ)).trace := by
        rw [hcfc_spec f, hcfc_spec g]
        calc ((U : Matrix (BitString n) (BitString n) ℂ) * Df *
                (U : Matrix (BitString n) (BitString n) ℂ)ᴴ *
                (singleQubitPauli j a b * ((U : Matrix (BitString n) (BitString n) ℂ) * Dg *
                  (U : Matrix (BitString n) (BitString n) ℂ)ᴴ) *
                  (singleQubitPauli j a b)ᴴ)).trace
            = (((U : Matrix (BitString n) (BitString n) ℂ) * Df *
                (U : Matrix (BitString n) (BitString n) ℂ)ᴴ *
                (singleQubitPauli j a b * ((U : Matrix (BitString n) (BitString n) ℂ) * Dg *
                  (U : Matrix (BitString n) (BitString n) ℂ)ᴴ) *
                  (singleQubitPauli j a b)ᴴ)) *
                ((U : Matrix (BitString n) (BitString n) ℂ) *
                  (U : Matrix (BitString n) (BitString n) ℂ)ᴴ)).trace := by
              rw [unitary_mul_conjTranspose U, Matrix.mul_one]
          _ = (((U : Matrix (BitString n) (BitString n) ℂ) * Df *
                (U : Matrix (BitString n) (BitString n) ℂ)ᴴ *
                (singleQubitPauli j a b * ((U : Matrix (BitString n) (BitString n) ℂ) * Dg *
                  (U : Matrix (BitString n) (BitString n) ℂ)ᴴ) *
                  (singleQubitPauli j a b)ᴴ) *
                (U : Matrix (BitString n) (BitString n) ℂ)) *
                (U : Matrix (BitString n) (BitString n) ℂ)ᴴ).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((U : Matrix (BitString n) (BitString n) ℂ)ᴴ *
                ((U : Matrix (BitString n) (BitString n) ℂ) * Df *
                  (U : Matrix (BitString n) (BitString n) ℂ)ᴴ *
                  (singleQubitPauli j a b * ((U : Matrix (BitString n) (BitString n) ℂ) * Dg *
                    (U : Matrix (BitString n) (BitString n) ℂ)ᴴ) *
                    (singleQubitPauli j a b)ᴴ) *
                  (U : Matrix (BitString n) (BitString n) ℂ))).trace :=
              Matrix.trace_mul_comm _ _
          _ = (Df * (Q * Dg * Qᴴ)).trace := by
              have hQh : Qᴴ = (U : Matrix (BitString n) (BitString n) ℂ)ᴴ *
                  (singleQubitPauli j a b)ᴴ *
                  (U : Matrix (BitString n) (BitString n) ℂ) := by
                simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                  Matrix.mul_assoc]
              rw [hQh]
              simp only [Q, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (U : Matrix (BitString n) (BitString n) ℂ)ᴴ
                  (U : Matrix (BitString n) (BitString n) ℂ),
                unitary_conjTranspose_mul U, Matrix.one_mul]
      rw [htr, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_apply]
      simp only [Dg, Matrix.mul_diagonal, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.conjTranspose_apply]
      have hre : ((f (d k) : ℂ) * (Q k l * (g (d l) : ℂ) * star (Q k l))).re =
          ‖Q k l‖ ^ 2 * (f (d k) * g (d l)) := by
        have h1 : Q k l * star (Q k l) = ((‖Q k l‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : (f (d k) : ℂ) * (Q k l * (g (d l) : ℂ) * star (Q k l)) =
            ((‖Q k l‖ ^ 2 * (f (d k) * g (d l)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_mul, ← h1]; ring
        rw [h2, Complex.ofReal_re]
      exact hre
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, htr1, htr2]
    have h1_expand : ∑ k : BitString n, f (d k) * g (d k) =
        ∑ k : BitString n, ∑ l : BitString n, ‖Q k l‖ ^ 2 * (f (d k) * g (d k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_mul, hQ_row k, one_mul]
    rw [h1_expand, ← Finset.sum_sub_distrib]
    have hdiff_sum : ∑ k : BitString n,
        ((∑ l : BitString n, ‖Q k l‖ ^ 2 * (f (d k) * g (d k))) -
          ∑ l : BitString n, ‖Q k l‖ ^ 2 * (f (d k) * g (d l))) =
        ∑ k : BitString n, ∑ l : BitString n, ‖Q k l‖ ^ 2 * f (d k) * (g (d k) - g (d l)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hdiff_sum]
    have hsym_sum : ∑ k : BitString n, ∑ l : BitString n,
        ‖Q k l‖ ^ 2 * f (d k) * (g (d k) - g (d l)) =
        ∑ k : BitString n, ∑ l : BitString n,
          ‖Q k l‖ ^ 2 * (-f (d l)) * (g (d k) - g (d l)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hQ_sym k l]; ring
    have h2 : 2 * (∑ k : BitString n, ∑ l : BitString n,
        ‖Q k l‖ ^ 2 * f (d k) * (g (d k) - g (d l))) =
        ∑ k : BitString n, ∑ l : BitString n,
          ‖Q k l‖ ^ 2 * (f (d k) - f (d l)) * (g (d k) - g (d l)) := by
      calc 2 * (∑ k : BitString n, ∑ l : BitString n,
              ‖Q k l‖ ^ 2 * f (d k) * (g (d k) - g (d l)))
          = (∑ k : BitString n, ∑ l : BitString n,
              ‖Q k l‖ ^ 2 * f (d k) * (g (d k) - g (d l))) +
            (∑ k : BitString n, ∑ l : BitString n,
              ‖Q k l‖ ^ 2 * (-f (d l)) * (g (d k) - g (d l))) := by rw [← hsym_sum]; ring
        _ = ∑ k : BitString n, ∑ l : BitString n,
              ‖Q k l‖ ^ 2 * (f (d k) - f (d l)) * (g (d k) - g (d l)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
    linarith
  have hdecomp : cfc g M - condExpQubit j (cfc g M) =
      (1 / 4 : ℝ) • ∑ a : Bool, ∑ b : Bool,
        (cfc g M - singleQubitPauli j a b * cfc g M * (singleQubitPauli j a b)ᴴ) := by
    ext x y
    simp only [condExpQubit_eq_sum_pauli, Matrix.sub_apply, Matrix.smul_apply,
      Complex.real_smul, Fintype.sum_bool, Matrix.add_apply]
    push_cast; ring
  rw [hdecomp, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp_rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, hterm, ← Finset.mul_sum]
  ring

/-- **Stroock–Varopoulos inequality** for the `n`-qubit depolarizing Dirichlet form:
`4 ℰ_n(√M, √M) ≤ ℰ_n(M, log M)` for every positive definite matrix `M`. -/
theorem four_mul_dirichletForm_sqrt_le_log {n : ℕ}
    {M : Matrix (BitString n) (BitString n) ℂ} (hM : M.PosDef) :
    4 * dirichletForm n (cfc Real.sqrt M) (cfc Real.sqrt M) ≤
      dirichletForm n M (cfc Real.log M) := by
  have hid : M = cfc (id : ℝ → ℝ) M := (cfc_id' ℝ M (ha := hM.isHermitian)).symm
  simp only [dirichletForm_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hrhs : normTrace (Mᴴ * (cfc Real.log M - condExpQubit j (cfc Real.log M))) =
      normTrace ((cfc (id : ℝ → ℝ) M)ᴴ * (cfc Real.log M - condExpQubit j (cfc Real.log M))) := by
    rw [← hid]
  rw [hrhs, normTrace_cfc_sub_condExpQubit j hM.isHermitian Real.sqrt Real.sqrt,
    normTrace_cfc_sub_condExpQubit j hM.isHermitian id Real.log]
  have hc : 0 ≤ ((2 : ℝ) ^ n)⁻¹ * (1 / 8) := by positivity
  rw [show 4 * (((2 : ℝ) ^ n)⁻¹ * (1 / 8) * ∑ a : Bool, ∑ b : Bool,
      ∑ k : BitString n, ∑ l : BitString n,
        ‖((hM.isHermitian.eigenvectorUnitary : Matrix (BitString n) (BitString n) ℂ)ᴴ *
          singleQubitPauli j a b *
          (hM.isHermitian.eigenvectorUnitary : Matrix (BitString n) (BitString n) ℂ)) k l‖ ^ 2 *
          (Real.sqrt (hM.isHermitian.eigenvalues k) - Real.sqrt (hM.isHermitian.eigenvalues l)) *
          (Real.sqrt (hM.isHermitian.eigenvalues k) - Real.sqrt (hM.isHermitian.eigenvalues l))) =
    ((2 : ℝ) ^ n)⁻¹ * (1 / 8) * ∑ a : Bool, ∑ b : Bool,
      ∑ k : BitString n, ∑ l : BitString n,
        ‖((hM.isHermitian.eigenvectorUnitary : Matrix (BitString n) (BitString n) ℂ)ᴴ *
          singleQubitPauli j a b *
          (hM.isHermitian.eigenvectorUnitary : Matrix (BitString n) (BitString n) ℂ)) k l‖ ^ 2 *
          (4 * (Real.sqrt (hM.isHermitian.eigenvalues k) -
            Real.sqrt (hM.isHermitian.eigenvalues l)) ^ 2) by
    rw [mul_left_comm]; congr 1
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_) hc
  simp only [id_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (four_mul_sq_sqrt_sub_le (hM.eigenvalues_pos k) (hM.eigenvalues_pos l)) (sq_nonneg _)

/-! ### Step 6: Depolarizing Semigroup ODE, Grönwall Decay, and Full SDPI -/

/-- Entrywise derivative of the depolarizing prefix semigroup
`t ↦ depolPrefix k hk (1 - exp (-t)) M`: `d/dt P_k(t) = -∑_{j < k} (P_k(t) - E_j(P_k(t)))`. -/
private theorem hasDerivAt_depolPrefix_semigroup {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (M : Matrix (BitString n) (BitString n) ℂ) (t : ℝ) (x y : BitString n) :
    HasDerivAt (fun s : ℝ ↦ depolPrefix k hk (1 - Real.exp (-s)) M x y)
      ((-∑ j : Fin k,
        (depolPrefix k hk (1 - Real.exp (-t)) M -
          condExpQubit ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (depolPrefix k hk (1 - Real.exp (-t)) M))) x y)
      t := by
  induction k generalizing x y with
  | zero =>
    simp [depolPrefix_zero, hasDerivAt_const]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    let A (s : ℝ) : Matrix (BitString n) (BitString n) ℂ := depolPrefix k hk' (1 - Real.exp (-s)) M
    let A' (s : ℝ) : Matrix (BitString n) (BitString n) ℂ :=
      -∑ j : Fin k, (A s - condExpQubit ⟨j.1, lt_of_lt_of_le j.2 hk'⟩ (A s))
    have hA_d (u v : BitString n) : HasDerivAt (fun s ↦ A s u v) (A' t u v) t := ih hk' u v
    have hEA_d (u v : BitString n) :
        HasDerivAt (fun s ↦ condExpQubit ⟨k, hk⟩ (A s) u v)
          (condExpQubit ⟨k, hk⟩ (A' t) u v) t := by
      simp only [condExpQubit_apply]
      by_cases huv : u ⟨k, hk⟩ = v ⟨k, hk⟩
      · simp only [huv, ↓reduceIte]
        exact ((hA_d u v).fun_add (hA_d (u + basisBit ⟨k, hk⟩) (v + basisBit ⟨k, hk⟩))).div_const 2
      · simp only [huv, ↓reduceIte]; exact hasDerivAt_const t 0
    have hexp_d : HasDerivAt (fun s : ℝ ↦ (Real.exp (-s) : ℂ)) (-(Real.exp (-t) : ℂ)) t := by
      have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := hasDerivAt_neg t
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa only [mul_neg_one] using hneg.exp
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using h2
    have h1exp_d : HasDerivAt (fun s : ℝ ↦ ((1 -
      Real.exp (-s) : ℝ) : ℂ)) (Real.exp (-t) : ℂ) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
        have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := hasDerivAt_neg t
        have h0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa only [mul_neg_one] using hneg.exp
        simpa using h0.const_sub 1
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h2
    have hcomb := (hexp_d.fun_mul (hA_d x y)).fun_add (h1exp_d.fun_mul (hEA_d x y))
    have hfn : (fun s : ℝ ↦ depolPrefix (k + 1) hk (1 - Real.exp (-s)) M x y) =
        fun s ↦ (Real.exp (-s) : ℂ) * A s x y +
          ((1 - Real.exp (-s) : ℝ) : ℂ) * condExpQubit ⟨k, hk⟩ (A s) x y := by
      ext s
      simp only [depolPrefix_succ, singleQubitDepol_eq_add, A, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul, sub_sub_cancel]
    have hval : (-(Real.exp (-t) : ℂ) * A t x y + (Real.exp (-t) : ℂ) * A' t x y) +
        ((Real.exp (-t) : ℂ) * condExpQubit ⟨k, hk⟩ (A t) x y +
          ((1 - Real.exp (-t) : ℝ) : ℂ) * condExpQubit ⟨k, hk⟩ (A' t) x y) =
        (-∑ j : Fin (k + 1),
          (depolPrefix (k + 1) hk (1 - Real.exp (-t)) M -
            condExpQubit ⟨j.1, lt_of_lt_of_le j.2 hk⟩
              (depolPrefix (k + 1) hk (1 - Real.exp (-t)) M))) x y := by
      have hstep_k : depolPrefix (k + 1) hk (1 - Real.exp (-t)) M -
          condExpQubit ⟨k, hk⟩ (depolPrefix (k + 1) hk (1 - Real.exp (-t)) M) =
          Real.exp (-t) • (A t - condExpQubit ⟨k, hk⟩ (A t)) := by
        simp only [depolPrefix_succ, singleQubitDepol_eq_add, A, sub_sub_cancel, condExpQubit_add,
          condExpQubit_smul, condExpQubit_idem, smul_sub]
        abel
      have hstep_tail : singleQubitDepol ⟨k, hk⟩ (1 - Real.exp (-t)) (A' t) =
          -∑ j : Fin k,
            (depolPrefix (k + 1) hk (1 - Real.exp (-t)) M -
              condExpQubit ⟨j.1, lt_of_lt_of_le j.2 hk'⟩
                (depolPrefix (k + 1) hk (1 - Real.exp (-t)) M)) := by
        have hlin_neg (P : Matrix (BitString n) (BitString n) ℂ) :
            singleQubitDepol ⟨k, hk⟩ (1 - Real.exp (-t)) (-P) =
              -singleQubitDepol ⟨k, hk⟩ (1 - Real.exp (-t)) P := by
          have := singleQubitDepol_smul ⟨k, hk⟩ (1 - Real.exp (-t)) (-1) P
          simpa using this
        have hlin_sum (f : Fin k → Matrix (BitString n) (BitString n) ℂ) :
            singleQubitDepol ⟨k, hk⟩ (1 - Real.exp (-t)) (∑ j : Fin k, f j) =
              ∑ j : Fin k, singleQubitDepol ⟨k, hk⟩ (1 - Real.exp (-t)) (f j) := by
          induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
          | empty => simp [singleQubitDepol_zero]
          | cons a s ha ihs => rw [Finset.sum_cons, Finset.sum_cons, singleQubitDepol_add, ihs]
        simp only [A', hlin_neg, hlin_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sub_eq_add_neg (A t), singleQubitDepol_add, hlin_neg,
          singleQubitDepol_comp_condExpQubit,
          ← sub_eq_add_neg]
        rfl
      have hmat : -(Real.exp (-t) • (A t - condExpQubit ⟨k, hk⟩ (A t))) +
          singleQubitDepol ⟨k, hk⟩ (1 - Real.exp (-t)) (A' t) =
          -∑ j : Fin (k + 1),
            (depolPrefix (k + 1) hk (1 - Real.exp (-t)) M -
              condExpQubit ⟨j.1, lt_of_lt_of_le j.2 hk⟩
                (depolPrefix (k + 1) hk (1 - Real.exp (-t)) M)) := by
        simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, neg_add]
        rw [hstep_k, ← hstep_tail, add_comm]
      have hxy := congrFun (congrFun hmat x) y
      rw [← hxy]
      simp only [singleQubitDepol_eq_add, sub_sub_cancel, Matrix.add_apply, Matrix.neg_apply,
        Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      ring
    rw [hfn, ← hval]
    exact hcomb

/-- **Strong data processing inequality** for `localDepolarizing n p` on positive definite density
matrices (`0 ≤ p < 1`). -/
private theorem localDepolarizing_sdpi_posDef {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {ρ : Matrix (BitString n) (BitString n) ℂ} (hρ : IsDensityMatrix ρ) (hρ_pd : ρ.PosDef) :
    relativeEntropyReal (localDepolarizing n p ρ) (maxMixed n) ≤
      (1 - p) ^ 2 * relativeEntropyReal ρ (maxMixed n) := by
  by_cases hpzero : p = 0
  · subst hpzero
    have h0 : localDepolarizing n 0 ρ = ρ := by
      rw [← depolPrefix_eq_localDepolarizing]
      suffices ∀ (k : ℕ) (hk : k ≤ n), depolPrefix k hk 0 ρ = ρ from this n le_rfl
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => rw [depolPrefix_succ, ih (Nat.le_of_succ_le hk), singleQubitDepol_zero_param]
    simp [h0]
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpzero)
  let T : ℝ := -Real.log (1 - p)
  have hT_pos : 0 < T := by
    have : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  have h1p : 1 - Real.exp (-T) = p := by
    simp only [T, neg_neg, Real.exp_log (by linarith : 0 < 1 - p)]; ring
  let Z (t : ℝ) : Matrix (BitString n) (BitString n) ℂ :=
    (2 : ℝ) ^ n • localDepolarizing n (1 - Real.exp (-t)) ρ
  let Z' (t : ℝ) : Matrix (BitString n) (BitString n) ℂ :=
    -∑ j : Fin n, (Z t - condExpQubit j (Z t))
  have hZ_pd (t : ℝ) (ht : 0 ≤ t) : (Z t).PosDef := by
    have hq0 : 0 ≤ 1 - Real.exp (-t) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
    have hq1 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
    exact (posDef_localDepolarizing hq0 hq1 hρ_pd).smul (by positivity)
  have hZ_deriv (t : ℝ) (x y : BitString n) : HasDerivAt (fun s ↦ Z s x y) (Z' t x y) t := by
    have h1 := hasDerivAt_depolPrefix_semigroup n le_rfl ρ t x y
    simp_rw [depolPrefix_eq_localDepolarizing] at h1
    have h2 := h1.const_mul (((2 : ℝ) ^ n : ℝ) : ℂ)
    have hfn : (fun s ↦ Z s x y) = fun s ↦
        (((2 : ℝ) ^ n : ℝ) : ℂ) * localDepolarizing n (1 - Real.exp (-s)) ρ x y :=
      funext fun s ↦ by simp [Z, Complex.real_smul]
    rw [hfn]
    convert h2 using 1
    simp only [Z', Z, Matrix.neg_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply,
      condExpQubit_smul, Complex.real_smul, Finset.mul_sum, mul_neg]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- Reparametrize by `s ↦ Real.exp s` so `W(s) = Z(exp s)` is `PosDef` for ALL `s ∈ ℝ`
  let W (s : ℝ) : Matrix (BitString n) (BitString n) ℂ := Z (Real.exp s)
  let W' (s : ℝ) : Matrix (BitString n) (BitString n) ℂ := Real.exp s • Z' (Real.exp s)
  have hW_pd (s : ℝ) : (W s).PosDef := hZ_pd (Real.exp s) (Real.exp_pos s).le
  have hW_deriv (s : ℝ) (x y : BitString n) : HasDerivAt (fun r ↦ W r x y) (W' s x y) s :=
    (hZ_deriv (Real.exp s) x y).scomp s (Real.hasDerivAt_exp s)
  have hW'_cont (x y : BitString n) : Continuous (fun s ↦ W' s x y) := by
    have hZ_cont (u v : BitString n) : Continuous (fun t ↦ Z t u v) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hZ_deriv t u v).continuousAt
    have hZ'_cont (u v : BitString n) : Continuous (fun t ↦ Z' t u v) := by
      simp only [Z', Matrix.neg_apply, Matrix.sum_apply, Matrix.sub_apply]
      refine (continuous_finsetSum _ fun j _ ↦ (hZ_cont u v).sub ?_).neg
      simp only [condExpQubit_apply]
      by_cases huv : u j = v j
      · simp only [huv, ↓reduceIte]
        exact ((hZ_cont u v).add (hZ_cont (u + basisBit j) (v + basisBit j))).div_const 2
      · simp only [huv, ↓reduceIte]; exact continuous_const
    simp only [W', Matrix.smul_apply, Complex.real_smul]
    exact (Complex.continuous_ofReal.comp Real.continuous_exp).mul
      ((hZ'_cont x y).comp Real.continuous_exp)
  let h (t : ℝ) : ℝ := normTrace (Z t * cfc Real.log (Z t))
  have hh_deriv (t : ℝ) (ht : 0 < t) :
      HasDerivAt h (-dirichletForm n (Z t) (cfc Real.log (Z t))) t := by
    have hW_tr := hasDerivAt_trace_mul_log W W' (Real.log t) hW_pd hW_deriv hW'_cont
    have hcomp := (hW_tr.const_mul (Fintype.card (BitString n) : ℝ)⁻¹).comp t
      (Real.hasDerivAt_log ht.ne')
    have hloc : (fun r ↦ (Fintype.card (BitString n) : ℝ)⁻¹ *
        (W (Real.log r) * cfc Real.log (W (Real.log r))).trace.re) =ᶠ[nhds t] h := by
      filter_upwards [eventually_gt_nhds ht] with r hr
      simp only [W, h, normTrace_eq_card_inv_mul_trace_re, Real.exp_log hr]
    have hhd : HasDerivAt h
        (((Fintype.card (BitString n) : ℝ)⁻¹ *
          (W' (Real.log t) * (cfc Real.log (W (Real.log t)) + 1)).trace.re) * t⁻¹) t :=
      hcomp.congr_of_eventuallyEq hloc.symm
    have hval : ((Fintype.card (BitString n) : ℝ)⁻¹ *
        (W' (Real.log t) * (cfc Real.log (W (Real.log t)) + 1)).trace.re) * t⁻¹ =
        -dirichletForm n (Z t) (cfc Real.log (Z t)) := by
      simp only [W, W', Real.exp_log ht, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
        Complex.re_ofReal_mul]
      have htr_Z' : (Z' t).trace = 0 := by
        simp only [Z', Matrix.trace_neg, Matrix.trace_sum, Matrix.trace_sub, trace_condExpQubit,
          sub_self, Finset.sum_const_zero, neg_zero]
      have hdrop : (Z' t * (cfc Real.log (Z t) + 1)).trace.re =
          (Z' t * cfc Real.log (Z t)).trace.re := by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, htr_Z', add_zero]
      rw [hdrop]
      have hdir_eq : (Fintype.card (BitString n) : ℝ)⁻¹ * (Z' t * cfc Real.log (Z t)).trace.re =
          -dirichletForm n (Z t) (cfc Real.log (Z t)) := by
        have hZ_herm : (Z t).IsHermitian := (hZ_pd t ht.le).isHermitian
        simp only [dirichletForm_eq_sum, normTrace_eq_card_inv_mul_trace_re, Z', Matrix.neg_mul,
          Matrix.sum_mul, Matrix.trace_neg, Matrix.trace_sum, Complex.neg_re, Complex.re_sum,
          mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 3
        rw [hZ_herm.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
          trace_mul_condExpQubit j (Z t) (cfc Real.log (Z t))]
      rw [show (Fintype.card (BitString n) : ℝ)⁻¹ *
            (t * (Z' t * cfc Real.log (Z t)).trace.re) * t⁻¹ =
          (t * t⁻¹) * ((Fintype.card (BitString n) : ℝ)⁻¹ *
            (Z' t * cfc Real.log (Z t)).trace.re) by ring,
        mul_inv_cancel₀ ht.ne', one_mul, hdir_eq]
    rwa [hval] at hhd
  -- Apply Stroock–Varopoulos + 2-LSI to get `h'(t) ≤ -2 h(t)` for all `t > 0`
  have hh_ineq (t : ℝ) (ht : 0 < t) : 2 * h t ≤ dirichletForm n (Z t) (cfc Real.log (Z t)) := by
    have hpd := hZ_pd t ht.le
    have hsv := four_mul_dirichletForm_sqrt_le_log hpd
    have hlsi := matrixEntropy2_le_two_mul_dirichletForm n (cfc Real.sqrt (Z t))
    have hsqrt_sq : (cfc Real.sqrt (Z t))ᴴ * cfc Real.sqrt (Z t) = Z t := by
      have hH := hpd.isHermitian
      let U := hH.eigenvectorUnitary
      have hs : Z t = (U : Matrix (BitString n) (BitString n) ℂ) *
          Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) *
          (U : Matrix (BitString n) (BitString n) ℂ)ᴴ := hH.spectral_theorem
      have hDh : (Matrix.diagonal fun k : BitString n ↦ (hH.eigenvalues k : ℂ)).IsHermitian :=
        Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ Complex.conj_ofReal _)
      have hcfc_sqrt : cfc Real.sqrt (Z t) = (U : Matrix (BitString n) (BitString n) ℂ) *
          Matrix.diagonal (fun k ↦ (Real.sqrt (hH.eigenvalues k) : ℂ)) *
          (U : Matrix (BitString n) (BitString n) ℂ)ᴴ := by
        conv_lhs => rw [hs]
        rw [cfc_conj_unitary hDh U Real.sqrt, cfc_diagonal_ofReal]
      have hsh : (cfc Real.sqrt (Z t)).IsHermitian := by
        rw [Matrix.IsHermitian, hcfc_sqrt, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
        congr 2; ext x y
        simp only [Matrix.diagonal_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      rw [hsh.eq, hcfc_sqrt]
      have hmul : (U : Matrix (BitString n) (BitString n) ℂ) *
          Matrix.diagonal (fun k ↦ (Real.sqrt (hH.eigenvalues k) : ℂ)) *
          (U : Matrix (BitString n) (BitString n) ℂ)ᴴ *
          ((U : Matrix (BitString n) (BitString n) ℂ) *
            Matrix.diagonal (fun k ↦ (Real.sqrt (hH.eigenvalues k) : ℂ)) *
            (U : Matrix (BitString n) (BitString n) ℂ)ᴴ) =
          (U : Matrix (BitString n) (BitString n) ℂ) *
            Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) *
            (U : Matrix (BitString n) (BitString n) ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U : Matrix (BitString n) (BitString n) ℂ)ᴴ
            (U : Matrix (BitString n) (BitString n) ℂ),
          unitary_conjTranspose_mul U, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
        congr 2; ext x y
        simp only [Matrix.diagonal_apply]
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (hpd.eigenvalues_pos x).le]
        · simp [hxy]
      rw [hmul, ← hs]
    have hl2_one : l2NormSq (cfc Real.sqrt (Z t)) = 1 := by
      rw [l2NormSq_eq_normTrace, hsqrt_sq, normTrace_eq_card_inv_mul_trace_re]
      have hq0 : 0 ≤ 1 - Real.exp (-t) := by
        linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
      have hq1 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
      have hd := isDensityMatrix_localDepolarizing hq0 hq1 hρ
      have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [hcard, show Z t = (2 : ℝ) ^ n • localDepolarizing n (1 - Real.exp (-t)) ρ from rfl,
        Matrix.trace_smul, hd.trace_eq_one, Complex.real_smul, mul_one, Complex.ofReal_re,
        inv_mul_cancel₀ (by positivity)]
    have hEnt_eq : matrixEntropy2 (cfc Real.sqrt (Z t)) = h t := by
      rw [matrixEntropy2_eq_sub, hsqrt_sq, hl2_one, Real.log_one, mul_zero, sub_zero]
    linarith
  -- Grönwall decay: `t ↦ exp (2 * t) * h t` is antitone on `(0, ∞)`
  let ψ (t : ℝ) : ℝ := Real.exp (2 * t) * h t
  have hψ_deriv (t : ℝ) (ht : 0 < t) :
      HasDerivAt ψ (Real.exp (2 * t) * (2 * h t -
        dirichletForm n (Z t) (cfc Real.log (Z t)))) t := by
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      simpa only [mul_comm] using h1.exp
    convert he.fun_mul (hh_deriv t ht) using 1
    ring
  have hψ_anti : AntitoneOn ψ (Ioi (0 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hψ_deriv t (by rwa [interior_Ioi] at ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht
        rw [(hψ_deriv t ht).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hh_ineq t ht]))
  have hbound_t0 (t₀ : ℝ) (ht₀ : 0 < t₀) (hle : t₀ ≤ T) :
      Real.exp (2 * T) * h T ≤ Real.exp (2 * t₀) * relativeEntropyReal ρ (maxMixed n) := by
    have h1 : ψ T ≤ ψ t₀ := hψ_anti ht₀ hT_pos hle
    have hq0 : 0 ≤ 1 - Real.exp (-t₀) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -t₀ ≤ 0)]
    have hq1 : 1 - Real.exp (-t₀) ≤ 1 := by linarith [Real.exp_pos (-t₀)]
    have hht0 : h t₀ =
      relativeEntropyReal (localDepolarizing n (1 - Real.exp (-t₀)) ρ) (maxMixed n) :=
      (relativeEntropyReal_maxMixed_eq_normTrace
        (isDensityMatrix_localDepolarizing hq0 hq1 hρ)).symm
    have hdpi := relativeEntropyReal_localDepolarizing_le hq0 hq1 hρ
    exact h1.trans (mul_le_mul_of_nonneg_left (hht0.trans_le hdpi) (Real.exp_pos _).le)
  have htend : Filter.Tendsto (fun t₀ : ℝ ↦ Real.exp (2 * t₀) * relativeEntropyReal ρ (maxMixed n))
      (nhdsWithin 0 (Ioi 0)) (nhds (relativeEntropyReal ρ (maxMixed n))) := by
    have hc : Continuous (fun t₀ : ℝ ↦ Real.exp (2 * t₀) * relativeEntropyReal ρ (maxMixed n)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hdecay : Real.exp (2 * T) * h T ≤ relativeEntropyReal ρ (maxMixed n) := by
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hT_pos] with t₀ ht₀
    exact hbound_t0 t₀ ht₀.1 ht₀.2.le
  have hhT : h T = relativeEntropyReal (localDepolarizing n p ρ) (maxMixed n) := by
    have h1 := (relativeEntropyReal_maxMixed_eq_normTrace
      (isDensityMatrix_localDepolarizing hp0 hp1.le hρ)).symm
    simpa only [h, Z, h1p] using h1
  have hexp2T : Real.exp (2 * T) = ((1 - p) ^ 2)⁻¹ := by
    have hpos : 0 < 1 - p := by linarith
    rw [show 2 * T = -(2 * Real.log (1 - p)) by simp [T], Real.exp_neg,
      show 2 * Real.log (1 - p) = Real.log ((1 - p) ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (pow_pos hpos 2)]
  rw [hhT, hexp2T] at hdecay
  have h1p_sq : 0 < (1 - p) ^ 2 := pow_pos (by linarith) 2
  have hmul := mul_le_mul_of_nonneg_left hdecay h1p_sq.le
  rwa [← mul_assoc, mul_inv_cancel₀ h1p_sq.ne', one_mul] at hmul

/-- **Müller-Hermes–Stilck França–Wolf (2016) Strong Data Processing Inequality**
(`main.tex` L929–932): for every `n`-qubit density matrix `ρ` (possibly singular) and noise rate
`p ∈ [0, 1]`,
`S(Φ_p^{⊗ n}(ρ) ‖ I / 2^n) ≤ (1 - p)² S(ρ ‖ I / 2^n)`. -/
theorem localDepolarizing_sdpi {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (BitString n) (BitString n) ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyReal (localDepolarizing n p ρ) (maxMixed n) ≤
      (1 - p) ^ 2 * relativeEntropyReal ρ (maxMixed n) := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · rw [localDepolarizing_one_param hρ]
    have hself : relativeEntropyReal (maxMixed n) (maxMixed n) = 0 := by
      have h := relativeEntropy_self (maxMixed n)
      rw [relativeEntropy_of_supportLE (supportLE_maxMixed _)] at h
      exact_mod_cast h
    simp [hself]
  -- Regularize `ρ_ε = (1 - ε) ρ + ε maxMixed n` (positive definite for `ε ∈ (0, 1)`) and let `ε →
  -- 0⁺`
  let ρ_eps (ε : ℝ) : Matrix (BitString n) (BitString n) ℂ :=
    (1 - ε) • ρ + ε • maxMixed n
  have hρ_eps_dm (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : IsDensityMatrix (ρ_eps ε) := by
    refine ⟨(hρ.posSemidef.smul (by linarith)).add ((maxMixed_posDef n).posSemidef.smul hε0.le), ?_⟩
    simp only [ρ_eps, Matrix.trace_add, Matrix.trace_smul, hρ.trace_eq_one,
      (isDensityMatrix_maxMixed n).trace_eq_one, Complex.real_smul, mul_one,
      ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one]
  have hρ_eps_pd (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : (ρ_eps ε).PosDef :=
    Matrix.PosDef.posSemidef_add (hρ.posSemidef.smul (by linarith)) ((maxMixed_posDef n).smul hε0)
  have hbound_eps (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
      relativeEntropyReal (localDepolarizing n p (ρ_eps ε)) (maxMixed n) ≤
        (1 - p) ^ 2 * relativeEntropyReal ρ (maxMixed n) := by
    have h1 := localDepolarizing_sdpi_posDef hp0 hp1' (hρ_eps_dm ε hε0 hε1) (hρ_eps_pd ε hε0 hε1)
    have hconv : relativeEntropyReal (ρ_eps ε) (maxMixed n) ≤
        relativeEntropyReal ρ (maxMixed n) := by
      let w : Bool → ℝ := fun b ↦ if b then 1 - ε else ε
      let A : Bool → Matrix (BitString n) (BitString n) ℂ := fun b ↦ if b then ρ else maxMixed n
      let B : Bool → Matrix (BitString n) (BitString n) ℂ := fun _ ↦ maxMixed n
      have hjc := relativeEntropy_sum_smul_le w
        (fun b ↦ by cases b <;> simp [w] <;> linarith) A B
        (fun b ↦ by cases b <;> simp [A, hρ.posSemidef, (maxMixed_posDef n).posSemidef])
        (fun _ ↦ (maxMixed_posDef n).posSemidef)
      have hsumA : ∑ b : Bool, w b • A b = ρ_eps ε := by
        simp [w, A, ρ_eps]
      have hsumB : ∑ b : Bool, w b • B b = maxMixed n := by
        simp only [Fintype.sum_bool, w, B, ↓reduceIte, Bool.false_eq_true, ← add_smul,
          sub_add_cancel, one_smul]
      rw [hsumA, hsumB, relativeEntropy_of_supportLE (supportLE_maxMixed _),
        Fintype.sum_bool] at hjc
      simp only [w, A, B, ↓reduceIte, Bool.false_eq_true, relativeEntropy_self, mul_zero,
        add_zero, relativeEntropy_of_supportLE (supportLE_maxMixed _)] at hjc
      have hreal : relativeEntropyReal (ρ_eps ε) (maxMixed n) ≤
          (1 - ε) * relativeEntropyReal ρ (maxMixed n) := by
        exact_mod_cast hjc
      have hnn : 0 ≤ relativeEntropyReal ρ (maxMixed n) :=
        relativeEntropyReal_nonneg hρ (isDensityMatrix_maxMixed n) (supportLE_maxMixed ρ)
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hconv (sq_nonneg _))
  -- Evaluate `relativeEntropyReal (localDepolarizing n p (ρ_eps ε)) (maxMixed n)` in eigenbasis of
  -- `Φ_p(ρ)`
  let σ := localDepolarizing n p ρ
  have hσ_dm : IsDensityMatrix σ := isDensityMatrix_localDepolarizing hp0 hp1 hρ
  have hσH : σ.IsHermitian := hσ_dm.posSemidef.isHermitian
  let Uσ := hσH.eigenvectorUnitary
  let lam := hσH.eigenvalues
  have hΦ_lin (ε : ℝ) : localDepolarizing n p (ρ_eps ε) = (1 - ε) • σ + ε • maxMixed n := by
    rw [localDepolarizing_add, localDepolarizing_smul, localDepolarizing_smul,
      localDepolarizing_maxMixed]
  have heval_eps (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
      relativeEntropyReal (localDepolarizing n p (ρ_eps ε)) (maxMixed n) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ k : BitString n,
          ((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε) *
            Real.log ((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε) := by
    rw [relativeEntropyReal_maxMixed_eq_normTrace
      (isDensityMatrix_localDepolarizing hp0 hp1 (hρ_eps_dm ε hε0 hε1)), hΦ_lin,
      normTrace_eq_card_inv_mul_trace_re]
    have hZ_eq : (2 : ℝ) ^ n • ((1 - ε) • σ + ε • maxMixed n) =
        (Uσ : Matrix _ _ ℂ) *
          Matrix.diagonal (fun k ↦ (((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε : ℝ) : ℂ)) *
          (Uσ : Matrix _ _ ℂ)ᴴ := by
      have hs : σ = (Uσ : Matrix _ _ ℂ) * Matrix.diagonal (fun k ↦ (lam k : ℂ)) *
          (Uσ : Matrix _ _ ℂ)ᴴ := hσH.spectral_theorem
      have h1 : (1 : Matrix (BitString n) (BitString n) ℂ) =
          (Uσ : Matrix _ _ ℂ) * 1 * (Uσ : Matrix _ _ ℂ)ᴴ := by
        rw [Matrix.mul_one, unitary_mul_conjTranspose Uσ]
      have hsm : (2 : ℝ) ^ n • ((1 - ε) • σ + ε • maxMixed n) =
          ((1 - ε) * (2 : ℝ) ^ n) • σ + ε • (1 : Matrix (BitString n) (BitString n) ℂ) := by
        simp only [maxMixed_eq_smul_one, smul_add, smul_smul]
        rw [mul_comm ((2 : ℝ) ^ n) (1 - ε),
          show (2 : ℝ) ^ n * (ε * ((2 : ℝ) ^ n)⁻¹) = ε by
            field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]]
      rw [hsm]
      conv_lhs => rw [hs, h1]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
        ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
      by_cases hij : i = j
      · simp [hij]; ring
      · simp [hij]
    have hDh : (Matrix.diagonal fun k ↦
        (((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε : ℝ) : ℂ)).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ Complex.conj_ofReal _)
    rw [hZ_eq, cfc_conj_unitary hDh Uσ Real.log, cfc_diagonal_ofReal _ Real.log]
    have hmul : (Uσ : Matrix (BitString n) (BitString n) ℂ) *
        Matrix.diagonal (fun k ↦ (((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε : ℝ) : ℂ)) *
        (Uσ : Matrix (BitString n) (BitString n) ℂ)ᴴ *
        ((Uσ : Matrix (BitString n) (BitString n) ℂ) *
          Matrix.diagonal (fun k ↦ (Real.log ((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε) : ℂ)) *
          (Uσ : Matrix (BitString n) (BitString n) ℂ)ᴴ) =
        (Uσ : Matrix (BitString n) (BitString n) ℂ) *
          Matrix.diagonal (fun k ↦ (((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε : ℝ) : ℂ) *
            (Real.log ((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε) : ℂ)) *
          (Uσ : Matrix (BitString n) (BitString n) ℂ)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Uσ : Matrix (BitString n) (BitString n) ℂ)ᴴ
          (Uσ : Matrix (BitString n) (BitString n) ℂ),
        unitary_conjTranspose_mul Uσ, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have htr : ((Uσ : Matrix (BitString n) (BitString n) ℂ) *
        Matrix.diagonal (fun k ↦ (((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε : ℝ) : ℂ) *
          (Real.log ((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε) : ℂ)) *
        (Uσ : Matrix (BitString n) (BitString n) ℂ)ᴴ).trace =
        (Matrix.diagonal fun k ↦ (((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε : ℝ) : ℂ) *
          (Real.log ((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε) : ℂ)).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul Uσ, Matrix.one_mul]
    have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [hmul, htr, Matrix.trace_diagonal, Complex.re_sum, hcard]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have heval0 : relativeEntropyReal σ (maxMixed n) =
      ((2 : ℝ) ^ n)⁻¹ * ∑ k : BitString n,
        ((2 : ℝ) ^ n * lam k) * Real.log ((2 : ℝ) ^ n * lam k) := by
    rw [relativeEntropyReal_maxMixed_eq_normTrace hσ_dm, normTrace_eq_card_inv_mul_trace_re]
    have hZ_eq : (2 : ℝ) ^ n • σ = (Uσ : Matrix (BitString n) (BitString n) ℂ) *
        Matrix.diagonal (fun k ↦ (((2 : ℝ) ^ n * lam k : ℝ) : ℂ)) *
        (Uσ : Matrix (BitString n) (BitString n) ℂ)ᴴ := by
      have hs : σ = (Uσ : Matrix (BitString n) (BitString n) ℂ) *
          Matrix.diagonal (fun k ↦ (lam k : ℂ)) *
          (Uσ : Matrix (BitString n) (BitString n) ℂ)ᴴ := hσH.spectral_theorem
      conv_lhs => rw [hs]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, Complex.real_smul, Complex.ofReal_mul]
      by_cases hij : i = j <;> simp [hij]
    have hDh : (Matrix.diagonal fun k ↦ (((2 : ℝ) ^ n * lam k : ℝ) : ℂ)).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ Complex.conj_ofReal _)
    rw [hZ_eq, cfc_conj_unitary hDh Uσ Real.log, cfc_diagonal_ofReal _ Real.log]
    have hmul : (Uσ : Matrix (BitString n) (BitString n) ℂ) *
        Matrix.diagonal (fun k ↦ (((2 : ℝ) ^ n * lam k : ℝ) : ℂ)) *
        (Uσ : Matrix (BitString n) (BitString n) ℂ)ᴴ *
        ((Uσ : Matrix (BitString n) (BitString n) ℂ) *
          Matrix.diagonal (fun k ↦ (Real.log ((2 : ℝ) ^ n * lam k) : ℂ)) *
          (Uσ : Matrix (BitString n) (BitString n) ℂ)ᴴ) =
        (Uσ : Matrix (BitString n) (BitString n) ℂ) *
          Matrix.diagonal (fun k ↦ (((2 : ℝ) ^ n * lam k : ℝ) : ℂ) *
            (Real.log ((2 : ℝ) ^ n * lam k) : ℂ)) *
          (Uσ : Matrix (BitString n) (BitString n) ℂ)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Uσ : Matrix (BitString n) (BitString n) ℂ)ᴴ
          (Uσ : Matrix (BitString n) (BitString n) ℂ),
        unitary_conjTranspose_mul Uσ, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have htr : ((Uσ : Matrix (BitString n) (BitString n) ℂ) *
        Matrix.diagonal (fun k ↦ (((2 : ℝ) ^ n * lam k : ℝ) : ℂ) *
          (Real.log ((2 : ℝ) ^ n * lam k) : ℂ)) *
        (Uσ : Matrix (BitString n) (BitString n) ℂ)ᴴ).trace =
        (Matrix.diagonal fun k ↦ (((2 : ℝ) ^ n * lam k : ℝ) : ℂ) *
          (Real.log ((2 : ℝ) ^ n * lam k) : ℂ)).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul Uσ, Matrix.one_mul]
    have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [hmul, htr, Matrix.trace_diagonal, Complex.re_sum, hcard]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have htend : Filter.Tendsto
      (fun ε : ℝ ↦ ((2 : ℝ) ^ n)⁻¹ * ∑ k : BitString n,
        ((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε) * Real.log ((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε))
      (nhdsWithin 0 (Ioi 0)) (nhds (relativeEntropyReal σ (maxMixed n))) := by
    rw [heval0]
    refine Filter.Tendsto.const_mul _ (tendsto_finsetSum _ fun k _ ↦ ?_)
    have hc : Continuous (fun ε : ℝ ↦ ((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε) *
        Real.log ((1 - ε) * ((2 : ℝ) ^ n * lam k) + ε)) :=
      Real.continuous_mul_log.comp (((continuous_const.sub continuous_id).mul continuous_const).add
        continuous_id)
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  rw [← heval_eps ε hε.1 hε.2]
  exact hbound_eps ε hε.1 hε.2

end Papers.arxiv_2011_12173
