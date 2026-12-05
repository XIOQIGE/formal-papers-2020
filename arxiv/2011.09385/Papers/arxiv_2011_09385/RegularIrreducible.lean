module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Glover and Mark Kempton,
   "Spectral properties of the non-backtracking matrix of a graph", arXiv:2011.09385 (v1),
   https://arxiv.org/abs/2011.09385. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Semisimple
public import Papers.arxiv_2011_09385.Defs

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Spectrum of Regular Graphs, Irreducibility of `B`, and Diagonalizability of `K`

Formalization of Theorem 2.2, Proposition 2.3, and Remark 7 (`draft.tex:648-682`) from Cory Glover
and Mark Kempton, *Spectral properties of the non-backtracking matrix of a graph*
(`arXiv:2011.09385v1`), placed strictly inside `namespace Papers.arxiv_2011_09385`. All proofs rely
only on standard Lean axioms.

## Main declarations

- **Theorem 2.2 (Spectrum of `d`-regular graphs)**:
  `Papers.arxiv_2011_09385.degMatrix_sub_one_of_isRegularOfDegree`,
  `Papers.arxiv_2011_09385.charpoly_iharaMatrix_of_isRegularOfDegree`,
  `Papers.arxiv_2011_09385.charpoly_iharaMatrix_complex_of_isRegularOfDegree`,
  `Papers.arxiv_2011_09385.pow_X_sq_sub_one_mul_charpoly_nonBacktrackingMatrix_of_isRegular`,
  `Papers.arxiv_2011_09385.card_le_card_edgeFinset_of_isRegularOfDegree`,
  `Papers.arxiv_2011_09385.charpoly_nonBacktrackingMatrix_of_isRegularOfDegree`,
  `Papers.arxiv_2011_09385.charpoly_nonBacktrackingMatrix_complex_of_isRegularOfDegree`,
  `Papers.arxiv_2011_09385.mem_spectrum_nonBacktrackingMatrix_complex_iff_quadratic`,
  `Papers.arxiv_2011_09385.mem_spectrum_nonBacktrackingMatrix_complex_iff_sqrt`,
  `Papers.arxiv_2011_09385.rootMultiplicity_pm_one_charpoly_nonBacktrackingMatrix`,
  `Papers.arxiv_2011_09385.rootMultiplicity_pm_one_charpoly_nonBacktrackingMatrix_eq_sub`,
  `Papers.arxiv_2011_09385.erratum_regular_spectrum_completeGraph_two`.
- **Proposition 2.3 (Cycle characterization and irreducibility of `B`)**:
  `Papers.arxiv_2011_09385.isRegularOfDegree_two_iff_exists_iso_cycleGraph`,
  `Papers.arxiv_2011_09385.pow_nonBacktrackingMatrix_symm`,
  `Papers.arxiv_2011_09385.hasAccess_nonBacktrackingMatrix_symm`,
  `Papers.arxiv_2011_09385.hasAccess_nonBacktrackingMatrix_iff`,
  `Papers.arxiv_2011_09385.nonBacktrackingMatrix_isIrreducible`,
  `Papers.arxiv_2011_09385.nonBacktrackingMatrix_isIrreducible_of_minDegree`,
  `Papers.arxiv_2011_09385.nonBacktrackingMatrix_isIrreducible_of_not_iso_cycleGraph`.
- **Remark 7 (Diagonalizability and spectrum correspondence for `K`)**:
  `Papers.arxiv_2011_09385.iharaMatrix_mulVec_sumElim_eigenvector`,
  `Papers.arxiv_2011_09385.iharaMatrix_mulVec_sumElim_eq_smul_iff`,
  `Papers.arxiv_2011_09385.exists_eigenvectorBasis_iharaMatrix_complex`,
  `Papers.arxiv_2011_09385.isSemisimple_iharaMatrix_complex`,
  `Papers.arxiv_2011_09385.image_iharaMatrix_spectrum_complex`,
  `Papers.arxiv_2011_09385.erratum_not_isSemisimple_iharaMatrix_cycleGraph_three`,
  `Papers.arxiv_2011_09385.erratum_not_exists_eigenvectorBasis_iharaMatrix_cycleGraph_three`.

## Source correspondence

`arXiv:2011.09385v1` — `draft.tex:141-204, 648-682`:
- Theorem 2.2 (`draft.tex:145-151`): `charpoly_iharaMatrix_of_isRegularOfDegree`,
  `pow_X_sq_sub_one_mul_charpoly_nonBacktrackingMatrix_of_isRegular`,
  `charpoly_nonBacktrackingMatrix_of_isRegularOfDegree`,
  `mem_spectrum_nonBacktrackingMatrix_complex_iff_quadratic`,
  `mem_spectrum_nonBacktrackingMatrix_complex_iff_sqrt`,
  `rootMultiplicity_pm_one_charpoly_nonBacktrackingMatrix`,
  `erratum_regular_spectrum_completeGraph_two`.
- Proposition 2.3 (`draft.tex:175-178`): `isRegularOfDegree_two_iff_exists_iso_cycleGraph`,
  `hasAccess_nonBacktrackingMatrix_iff`, `nonBacktrackingMatrix_isIrreducible`,
  `nonBacktrackingMatrix_isIrreducible_of_minDegree`,
  `nonBacktrackingMatrix_isIrreducible_of_not_iso_cycleGraph`.
- Remark 7 (`draft.tex:648-682`): `charpoly_iharaMatrix_complex_of_isRegularOfDegree`,
  `iharaMatrix_mulVec_sumElim_eigenvector`, `exists_eigenvectorBasis_iharaMatrix_complex`,
  `isSemisimple_iharaMatrix_complex`, `image_iharaMatrix_spectrum_complex`,
  `erratum_not_isSemisimple_iharaMatrix_cycleGraph_three`,
  `erratum_not_exists_eigenvectorBasis_iharaMatrix_cycleGraph_three`.

## Formalization notes

- **Theorem 2.2 (`draft.tex:145-151`)**: The stated theorem omits `2 ≤ d`; for `1`-regular
  `completeGraph (Fin 2)`, `m = 1 < 2 = n`, `charpoly B = X ^ 2`, and `±1 ∉ σ(B)`
  (`erratum_regular_spectrum_completeGraph_two`). The polynomial identity
  `pow_X_sq_sub_one_mul_charpoly_nonBacktrackingMatrix_of_isRegular` holds for all `d`, while
  the `charpoly`, `spectrum`, and `m - n` multiplicity forms require `2 ≤ d`.
- **Remark 7 (`draft.tex:648-660`)**: Remark 7 states that `K` is diagonalizable for any
  `d`-regular graph with `d ≥ 2`, omitting the condition `λ_i ^ 2 ≠ 4 * (d - 1)`. On
  `cycleGraph 3` (`d = 2`), `K` is not semisimple and has no eigenvector basis
  (`erratum_not_isSemisimple_iharaMatrix_cycleGraph_three`,
  `erratum_not_exists_eigenvectorBasis_iharaMatrix_cycleGraph_three`).
-/

public section

namespace Papers.arxiv_2011_09385

open Finset Matrix SimpleGraph
open scoped Polynomial

/-! ### 1. Theorem 2.2: Non-Backtracking Spectrum of Regular Graphs -/

section RegularSpectrum

private lemma map_ofRealHom_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).map Complex.ofRealHom = G.adjMatrix ℂ := by
  ext i j; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp

/-- For a `d`-regular finite graph `G`, `G.degMatrix R - 1 = ((d : R) - 1) • 1`. -/
theorem degMatrix_sub_one_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Ring R] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    G.degMatrix R - 1 = ((d : R) - 1) • (1 : Matrix V V R) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [degMatrix, hreg.degree_eq]
  · simp [degMatrix, hij]

/-- Characteristic polynomial of `iharaMatrix G ℝ` for a `d`-regular finite graph `G`, factored over
the adjacency eigenvalues `G.adjEigenvalues`. -/
theorem charpoly_iharaMatrix_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (iharaMatrix G ℝ).charpoly =
      ∏ i : Fin (Fintype.card V),
        ((Polynomial.X : ℝ[X]) ^ 2 - Polynomial.C (G.adjEigenvalues i) * Polynomial.X +
          Polynomial.C ((d : ℝ) - 1)) := by
  rw [charpoly_iharaMatrix]
  have hdegC : (G.degMatrix ℝ).map Polynomial.C - 1 =
      Polynomial.C ((d : ℝ) - 1) • (1 : Matrix V V ℝ[X]) := by
    ext i j; by_cases hij : i = j <;> simp [degMatrix, hreg.degree_eq, hij]
  rw [hdegC]
  set hA := G.isHermitian_adjMatrix_real
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  set Us : Matrix V V ℝ := (star hA.eigenvectorUnitary : Matrix V V ℝ)
  have hU1 : U * Us = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : G.adjMatrix ℝ = U * diagonal hA.eigenvalues * Us := by
    simpa [U, Us, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.mul_assoc] using
      hA.spectral_theorem
  set Up : Matrix V V ℝ[X] := U.map Polynomial.C
  set Usp : Matrix V V ℝ[X] := Us.map Polynomial.C
  have hUp1 : Up * Usp = 1 := by
    simpa [Up, Usp, RingHom.mapMatrix_apply, ← map_mul] using
      congrArg (Matrix.map · Polynomial.C) hU1
  have hspecp : (G.adjMatrix ℝ).map Polynomial.C =
      Up * diagonal (Polynomial.C ∘ hA.eigenvalues) * Usp := by
    conv_lhs => rw [hspec]
    ext i j
    simp only [Up, Usp, Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_apply, map_sum, map_mul, apply_ite, map_zero]
  have hconj : (Polynomial.X : ℝ[X]) ^ 2 • (1 : Matrix V V ℝ[X]) -
        (Polynomial.X : ℝ[X]) • (G.adjMatrix ℝ).map Polynomial.C +
        Polynomial.C ((d : ℝ) - 1) • (1 : Matrix V V ℝ[X]) =
      Up * ((Polynomial.X : ℝ[X]) ^ 2 • (1 : Matrix V V ℝ[X]) -
        (Polynomial.X : ℝ[X]) • diagonal (Polynomial.C ∘ hA.eigenvalues) +
        Polynomial.C ((d : ℝ) - 1) • (1 : Matrix V V ℝ[X])) * Usp := by
    rw [hspecp]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc, hUp1]
  have hdiag : (Polynomial.X : ℝ[X]) ^ 2 • (1 : Matrix V V ℝ[X]) -
        (Polynomial.X : ℝ[X]) • diagonal (Polynomial.C ∘ hA.eigenvalues) +
        Polynomial.C ((d : ℝ) - 1) • (1 : Matrix V V ℝ[X]) =
      diagonal fun v : V ↦
        (Polynomial.X : ℝ[X]) ^ 2 - Polynomial.C (hA.eigenvalues v) * Polynomial.X +
          Polynomial.C ((d : ℝ) - 1) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_comm Polynomial.X]
    · simp [hij]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUp1,
    Matrix.det_one, one_mul, hdiag, Matrix.det_diagonal]
  refine Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun v ↦ ?_
  rw [SimpleGraph.adjEigenvalues_def]
  rfl

/-- Complex characteristic polynomial of `iharaMatrix G ℂ` for a `d`-regular finite graph `G`. -/
theorem charpoly_iharaMatrix_complex_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (iharaMatrix G ℂ).charpoly =
      ∏ i : Fin (Fintype.card V),
        ((Polynomial.X : ℂ[X]) ^ 2 - Polynomial.C (G.adjEigenvalues i : ℂ) * Polynomial.X +
          Polynomial.C ((d : ℂ) - 1)) := by
  have hmap : iharaMatrix G ℂ = (iharaMatrix G ℝ).map Complex.ofRealHom :=
    (map_iharaMatrix Complex.ofRealHom G).symm
  rw [hmap, Matrix.charpoly_map, charpoly_iharaMatrix_of_isRegularOfDegree G hreg,
    Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- **Theorem 2.2 (universal polynomial form)**: for any `d`-regular finite graph `G`,
`(X ^ 2 - 1) ^ n * charpoly B = (X ^ 2 - 1) ^ m * ∏ i, (X ^ 2 - λ_i X + d - 1)`. -/
theorem pow_X_sq_sub_one_mul_charpoly_nonBacktrackingMatrix_of_isRegular {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    ((Polynomial.X : ℝ[X]) ^ 2 - 1) ^ Fintype.card V * (nonBacktrackingMatrix G ℝ).charpoly =
      ((Polynomial.X : ℝ[X]) ^ 2 - 1) ^ #G.edgeFinset *
        ∏ i : Fin (Fintype.card V),
          ((Polynomial.X : ℝ[X]) ^ 2 - Polynomial.C (G.adjEigenvalues i) * Polynomial.X +
            Polynomial.C ((d : ℝ) - 1)) := by
  rw [pow_X_sq_sub_one_mul_charpoly_nonBacktrackingMatrix,
    charpoly_iharaMatrix_of_isRegularOfDegree G hreg]

/-- Any `d`-regular finite graph with `2 ≤ d` satisfies `Fintype.card V ≤ #G.edgeFinset`. -/
theorem card_le_card_edgeFinset_of_isRegularOfDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    Fintype.card V ≤ #G.edgeFinset := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hregsum : ∑ v : V, G.degree v = Fintype.card V * d := by simp [hreg.degree_eq]
  rw [hregsum] at hsum; nlinarith

/-- **Theorem 2.2 (real characteristic polynomial)**: for `d`-regular `G` with `2 ≤ d`,
`(nonBacktrackingMatrix G ℝ).charpoly = (X ^ 2 - 1) ^ (m - n) * ∏ i, (X ^ 2 - λ_i X + d - 1)`. -/
theorem charpoly_nonBacktrackingMatrix_of_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    (nonBacktrackingMatrix G ℝ).charpoly =
      ((Polynomial.X : ℝ[X]) ^ 2 - 1) ^ (#G.edgeFinset - Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          ((Polynomial.X : ℝ[X]) ^ 2 - Polynomial.C (G.adjEigenvalues i) * Polynomial.X +
            Polynomial.C ((d : ℝ) - 1)) := by
  rw [charpoly_nonBacktrackingMatrix_of_card_le G ℝ
      (card_le_card_edgeFinset_of_isRegularOfDegree G hreg hd),
    charpoly_iharaMatrix_of_isRegularOfDegree G hreg]

/-- **Theorem 2.2 (complex characteristic polynomial)** for `d`-regular `G` with `2 ≤ d`. -/
theorem charpoly_nonBacktrackingMatrix_complex_of_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    (nonBacktrackingMatrix G ℂ).charpoly =
      ((Polynomial.X : ℂ[X]) ^ 2 - 1) ^ (#G.edgeFinset - Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          ((Polynomial.X : ℂ[X]) ^ 2 - Polynomial.C (G.adjEigenvalues i : ℂ) * Polynomial.X +
            Polynomial.C ((d : ℂ) - 1)) := by
  rw [charpoly_nonBacktrackingMatrix_of_card_le G ℂ
      (card_le_card_edgeFinset_of_isRegularOfDegree G hreg hd),
    charpoly_iharaMatrix_complex_of_isRegularOfDegree G hreg]

/-- **Theorem 2.2 (complex spectrum, quadratic form)** for `d`-regular `G` with `2 ≤ d`. -/
theorem mem_spectrum_nonBacktrackingMatrix_complex_iff_quadratic {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) (μ : ℂ) :
    μ ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ) ↔
      (Fintype.card V < #G.edgeFinset ∧ (μ = 1 ∨ μ = -1)) ∨
        ∃ i : Fin (Fintype.card V),
          μ ^ 2 - (G.adjEigenvalues i : ℂ) * μ + ((d : ℂ) - 1) = 0 := by
  have hle := card_le_card_edgeFinset_of_isRegularOfDegree G hreg hd
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_nonBacktrackingMatrix_complex_of_isRegularOfDegree G hreg hd,
    Polynomial.eval_mul, mul_eq_zero, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  refine or_congr ?_ (by simp)
  constructor
  · intro hpow
    have hne : #G.edgeFinset - Fintype.card V ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero] at hpow; exact one_ne_zero hpow
    have hsq : μ ^ 2 - 1 = 0 := eq_zero_of_pow_eq_zero hpow
    exact ⟨by omega, by rwa [sub_eq_zero, sq_eq_one_iff] at hsq⟩
  · rintro ⟨hlt, hpm⟩
    have hsq : μ ^ 2 - 1 = 0 := by rw [sub_eq_zero, sq_eq_one_iff]; exact hpm
    rw [hsq, zero_pow (by omega)]

private lemma complex_quadratic_eq_zero_iff (lam c μ : ℂ) :
    μ ^ 2 - lam * μ + c = 0 ↔
      μ = (lam + Complex.sqrt (lam ^ 2 - 4 * c)) / 2 ∨
      μ = (lam - Complex.sqrt (lam ^ 2 - 4 * c)) / 2 := by
  have hfac : μ ^ 2 - lam * μ + c =
      (μ - (lam + Complex.sqrt (lam ^ 2 - 4 * c)) / 2) *
        (μ - (lam - Complex.sqrt (lam ^ 2 - 4 * c)) / 2) := by
    have hs : Complex.sqrt (lam ^ 2 - 4 * c) ^ 2 = lam ^ 2 - 4 * c := Complex.sq_sqrt _
    calc μ ^ 2 - lam * μ + c
        = μ ^ 2 - lam * μ + (lam ^ 2 - Complex.sqrt (lam ^ 2 - 4 * c) ^ 2) / 4 := by
          rw [hs]; ring
      _ = (μ - (lam + Complex.sqrt (lam ^ 2 - 4 * c)) / 2) *
            (μ - (lam - Complex.sqrt (lam ^ 2 - 4 * c)) / 2) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Theorem 2.2 (complex spectrum, explicit square-root form)** for `d`-regular `G` with
`2 ≤ d`. -/
theorem mem_spectrum_nonBacktrackingMatrix_complex_iff_sqrt {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) (μ : ℂ) :
    μ ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ) ↔
      (Fintype.card V < #G.edgeFinset ∧ (μ = 1 ∨ μ = -1)) ∨
        ∃ i : Fin (Fintype.card V),
          μ = ((G.adjEigenvalues i : ℂ) +
                Complex.sqrt ((G.adjEigenvalues i : ℂ) ^ 2 - 4 * ((d : ℂ) - 1))) / 2 ∨
          μ = ((G.adjEigenvalues i : ℂ) -
                Complex.sqrt ((G.adjEigenvalues i : ℂ) ^ 2 - 4 * ((d : ℂ) - 1))) / 2 := by
  rw [mem_spectrum_nonBacktrackingMatrix_complex_iff_quadratic G hreg hd μ]
  exact or_congr_right (exists_congr fun i ↦ complex_quadratic_eq_zero_iff _ _ μ)

/-- Multiplicity of `1` and `-1` in `(nonBacktrackingMatrix G ℂ).charpoly` equals
`(#G.edgeFinset - Fintype.card V)` plus their multiplicity in `(iharaMatrix G ℂ).charpoly`. -/
theorem rootMultiplicity_pm_one_charpoly_nonBacktrackingMatrix {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    (nonBacktrackingMatrix G ℂ).charpoly.rootMultiplicity s =
      (#G.edgeFinset - Fintype.card V) + (iharaMatrix G ℂ).charpoly.rootMultiplicity s := by
  set k := #G.edgeFinset - Fintype.card V
  have hle := card_le_card_edgeFinset_of_isRegularOfDegree G hreg hd
  have hchar := charpoly_nonBacktrackingMatrix_of_card_le G ℂ hle
  have hKne : (iharaMatrix G ℂ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hXsq : ((Polynomial.X : ℂ[X]) ^ 2 - 1) ^ k ≠ 0 := pow_ne_zero _ fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; norm_num at this
  rw [hchar, Polynomial.rootMultiplicity_mul (mul_ne_zero hXsq hKne)]
  congr 1
  have hfac : ((Polynomial.X : ℂ[X]) ^ 2 - 1) ^ k =
      (Polynomial.X - Polynomial.C 1) ^ k * (Polynomial.X - Polynomial.C (-1)) ^ k := by
    rw [← mul_pow]; congr 1; simp; ring
  rw [hfac, Polynomial.rootMultiplicity_mul (hfac ▸ hXsq)]
  rcases hs with rfl | rfl
  · have h0 : ((Polynomial.X - Polynomial.C (-1 : ℂ)) ^ k).rootMultiplicity 1 = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot.def])
    rw [h0, add_zero, Polynomial.rootMultiplicity_X_sub_C_pow]
  · have h0 : ((Polynomial.X - Polynomial.C (1 : ℂ)) ^ k).rootMultiplicity (-1) = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot.def]; norm_num)
    rw [h0, zero_add, Polynomial.rootMultiplicity_X_sub_C_pow]

/-- When `s ∈ {1, -1}` is not a quadratic root of `∏ i, (X ^ 2 - λ_i X + d - 1)`, its
multiplicity in `(nonBacktrackingMatrix G ℂ).charpoly` equals `#G.edgeFinset - Fintype.card V`. -/
theorem rootMultiplicity_pm_one_charpoly_nonBacktrackingMatrix_eq_sub {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (hnot : ∀ i : Fin (Fintype.card V),
      s ^ 2 - (G.adjEigenvalues i : ℂ) * s + ((d : ℂ) - 1) ≠ 0) :
    (nonBacktrackingMatrix G ℂ).charpoly.rootMultiplicity s =
      #G.edgeFinset - Fintype.card V := by
  rw [rootMultiplicity_pm_one_charpoly_nonBacktrackingMatrix G hreg hd hs]
  have h0 : (iharaMatrix G ℂ).charpoly.rootMultiplicity s = 0 := by
    refine Polynomial.rootMultiplicity_eq_zero ?_
    rw [Polynomial.IsRoot.def, charpoly_iharaMatrix_complex_of_isRegularOfDegree G hreg,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    rintro ⟨i, _, hi⟩
    exact hnot i (by simpa using hi)
  rw [h0, add_zero]

/-- **Erratum 6 disproof (`\label{kemp-reg-spectrum}`, `draft.tex:145-151`)**: Theorem 2.2 omits
the hypothesis `2 ≤ d`. On the connected `1`-regular graph `completeGraph (Fin 2)` (`n = 2`,
`m = 1`), `m < n`, `charpoly B = X ^ 2`, and `1, -1 ∉ spectrum ℂ B`. -/
theorem erratum_regular_spectrum_completeGraph_two :
    (completeGraph (Fin 2)).Connected ∧ (completeGraph (Fin 2)).IsRegularOfDegree 1 ∧
      #((completeGraph (Fin 2)).edgeFinset) < Fintype.card (Fin 2) ∧
      (nonBacktrackingMatrix (completeGraph (Fin 2)) ℂ).charpoly = Polynomial.X ^ 2 ∧
      (1 : ℂ) ∉ spectrum ℂ (nonBacktrackingMatrix (completeGraph (Fin 2)) ℂ) ∧
      (-1 : ℂ) ∉ spectrum ℂ (nonBacktrackingMatrix (completeGraph (Fin 2)) ℂ) := by
  have hconn : (completeGraph (Fin 2)).Connected := SimpleGraph.connected_top
  have hreg : (completeGraph (Fin 2)).IsRegularOfDegree 1 := by
    intro v; fin_cases v <;> decide
  have hedge : #((completeGraph (Fin 2)).edgeFinset) < Fintype.card (Fin 2) := by decide
  have hB0 : nonBacktrackingMatrix (completeGraph (Fin 2)) ℂ = 0 := by
    ext d₁ d₂
    simp only [nonBacktrackingMatrix_apply_eq_ite_ne_symm, Matrix.zero_apply, ite_eq_right_iff]
    rintro ⟨hd, hne⟩
    have hsnd : d₂.snd = d₁.fst := by
      rcases d₁ with ⟨⟨u₁, v₁⟩, hadj₁⟩
      rcases d₂ with ⟨⟨u₂, v₂⟩, hadj₂⟩
      have h1 : u₁ ≠ v₁ := (completeGraph (Fin 2)).ne_of_adj hadj₁
      have h2 : u₂ ≠ v₂ := (completeGraph (Fin 2)).ne_of_adj hadj₂
      dsimp at hd h1 h2 ⊢
      fin_cases u₁ <;> fin_cases v₁ <;> fin_cases v₂ <;> simp_all
    exact absurd (SimpleGraph.Dart.ext _ _ (Prod.ext hd.symm hsnd)) hne
  have hcardD : Fintype.card (completeGraph (Fin 2)).Dart = 2 := by
    rw [SimpleGraph.dart_card_eq_twice_card_edges]
    have h1 : #((completeGraph (Fin 2)).edgeFinset) = 1 := by decide
    rw [h1]
  have hchar : (nonBacktrackingMatrix (completeGraph (Fin 2)) ℂ).charpoly = Polynomial.X ^ 2 := by
    rw [hB0, Matrix.charpoly_zero, hcardD]
  have h1 : (1 : ℂ) ∉ spectrum ℂ (nonBacktrackingMatrix (completeGraph (Fin 2)) ℂ) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def]
    norm_num
  have hn1 : (-1 : ℂ) ∉ spectrum ℂ (nonBacktrackingMatrix (completeGraph (Fin 2)) ℂ) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def]
    norm_num
  exact ⟨hconn, hreg, hedge, hchar, h1, hn1⟩

end RegularSpectrum

/-! ### 2. Proposition 2.3: Cycle Characterization and Irreducibility of `B` -/

section CycleCharacterization

private lemma cycleGraph_adj_iff_eq_sub_or_add {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ j = i - 1 ∨ j = i + 1 := by
  rw [cycleGraph_adj']
  have h1val : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  constructor
  · rintro (h | h)
    · left
      have hfin : i - j = 1 := Fin.ext (h.trans h1val.symm)
      rw [← hfin]; abel
    · right
      have hfin : j - i = 1 := Fin.ext (h.trans h1val.symm)
      rw [← hfin]; abel
  · rintro (rfl | rfl)
    · left; rw [sub_sub_cancel]; exact h1val
    · right; rw [add_sub_cancel_left]; exact h1val

/-- A finite connected graph is `2`-regular if and only if it is isomorphic to `cycleGraph n` for
some `n ≥ 3`. -/
theorem isRegularOfDegree_two_iff_exists_iso_cycleGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    G.IsRegularOfDegree 2 ↔ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃g cycleGraph n) := by
  classical
  constructor
  · intro hreg
    have : Nonempty V := hconn.nonempty
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hdeg2 : ∑ v : V, G.degree v = 2 * Fintype.card V := by simp [hreg.degree_eq, mul_comm]
    have hcard_le : Nat.card V ≤ G.edgeSet.ncard := by
      rw [Nat.card_eq_fintype_card, ← G.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    obtain ⟨v₀, c, hc⟩ := G.exists_isCycle_of_card_le hcard_le
    set n := c.length
    have hn : 3 ≤ n := hc.three_le_length
    have : NeZero n := ⟨by omega⟩
    let f : Fin n → V := fun i ↦ c.getVert i.val
    have hf_inj : Function.Injective f := fun i j hij ↦
      Fin.ext (hc.getVert_injOn' (show i.val ≤ c.length - 1 by omega)
        (show j.val ≤ c.length - 1 by omega) hij)
    have hf_adj_succ : ∀ i : Fin n, G.Adj (f i) (f (i + 1)) := fun i ↦ by
      by_cases hi : i.val + 1 < n
      · have hval : (i + 1).val = i.val + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hi]
        simpa [f, hval] using c.adj_getVert_succ (by omega : i.val < c.length)
      · have hilast : i.val = n - 1 := by omega
        have hnext : (i + 1).val = 0 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), hilast,
            Nat.sub_add_cancel (by omega : 1 ≤ n)]
        simpa [f, hilast, hnext] using c.adj_penultimate hc.not_nil
    have hf_adj_pred : ∀ i : Fin n, G.Adj (f i) (f (i - 1)) := fun i ↦ by
      simpa [sub_add_cancel] using (hf_adj_succ (i - 1)).symm
    have hne_pred_succ : ∀ i : Fin n, i - 1 ≠ i + 1 := fun i heq ↦ by
      have h2 : (1 : Fin n) + 1 = 0 := by
        calc (1 : Fin n) + 1 = (i + 1) - (i - 1) := by abel
          _ = 0 := by rw [heq, sub_self]
      have hval := congrArg Fin.val h2
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : 2 < n)] at hval
    have hneigh : ∀ i : Fin n, G.neighborFinset (f i) = {f (i - 1), f (i + 1)} := fun i ↦ by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr (hf_adj_pred i)
        · exact (G.mem_neighborFinset _ _).mpr (hf_adj_succ i)
      · rw [Finset.card_pair (hf_inj.ne (hne_pred_succ i)), G.card_neighborFinset_eq_degree,
          hreg.degree_eq]
    have hreach_range : ∀ {u v : V}, G.Walk u v → u ∈ Set.range f → v ∈ Set.range f := by
      intro u v p
      induction p with
      | nil => exact id
      | @cons u w v hadj q ih =>
        rintro ⟨i, rfl⟩
        have hw : w ∈ G.neighborFinset (f i) := (G.mem_neighborFinset _ _).mpr hadj
        rw [hneigh i, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact ih ⟨i - 1, rfl⟩
        · exact ih ⟨i + 1, rfl⟩
    have hf_surj : Function.Surjective f := fun v ↦ by
      obtain ⟨p⟩ := hconn v₀ v
      exact hreach_range p ⟨0, by simp [f]⟩
    let e : Fin n ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have he_adj : ∀ i j : Fin n, G.Adj (e i) (e j) ↔ (cycleGraph n).Adj i j := fun i j ↦ by
      rw [cycleGraph_adj_iff_eq_sub_or_add hn i j, ← G.mem_neighborFinset (e i) (e j)]
      change f j ∈ G.neighborFinset (f i) ↔ _
      rw [hneigh i, Finset.mem_insert, Finset.mem_singleton, hf_inj.eq_iff, hf_inj.eq_iff]
    exact ⟨n, hn, ⟨(⟨e, fun {i j} ↦ he_adj i j⟩ : cycleGraph n ≃g G).symm⟩⟩
  · rintro ⟨n, hn, ⟨e⟩⟩ v
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [← e.degree_eq v, cycleGraph_degree_three_le]

end CycleCharacterization

section Irreducibility

private def NBStep {V : Type*} (G : SimpleGraph V) (d₁ d₂ : G.Dart) : Prop :=
  d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd

private lemma nbStep_symm_iff {V : Type*} {G : SimpleGraph V} (d₁ d₂ : G.Dart) :
    NBStep G d₂.symm d₁.symm ↔ NBStep G d₁ d₂ := by
  simp only [NBStep, Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap]; tauto

private lemma nbStep_iff_pos {V : Type*} [DecidableEq V] {G : SimpleGraph V} (d₁ d₂ : G.Dart) :
    NBStep G d₁ d₂ ↔ 0 < nonBacktrackingMatrix G ℝ d₁ d₂ := by
  rw [nonBacktrackingMatrix_apply]
  by_cases h : d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd <;> simp [NBStep, h]

private lemma nbStep_unique_prev {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {d₁ d₂ d : G.Dart} (h₁ : NBStep G d₁ d) (h₂ : NBStep G d₂ d) (hdeg : G.degree d.fst = 2) :
    d₁ = d₂ := by
  classical
  have hmem1 : d₁.fst ∈ (G.neighborFinset d.fst).erase d.snd :=
    Finset.mem_erase.mpr ⟨h₁.2, (G.mem_neighborFinset _ _).mpr (h₁.1 ▸ d₁.adj.symm)⟩
  have hmem2 : d₂.fst ∈ (G.neighborFinset d.fst).erase d.snd :=
    Finset.mem_erase.mpr ⟨h₂.2, (G.mem_neighborFinset _ _).mpr (h₂.1 ▸ d₂.adj.symm)⟩
  have hcard : #((G.neighborFinset d.fst).erase d.snd) = 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr d.adj),
      G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  rw [hx, Finset.mem_singleton] at hmem1 hmem2
  exact Dart.ext _ _ (Prod.ext (hmem1.trans hmem2.symm) (h₁.1.trans h₂.1.symm))

private lemma firstDart_eq_lastDart_of_length_eq_one {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp1 : p.length = 1) (hnil : ¬p.Nil) :
    p.firstDart hnil = p.lastDart hnil := by
  cases p with
  | nil => exact False.elim (hnil .nil)
  | cons _ q =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at hp1

/-- Reversing indices commutes with taking powers of `nonBacktrackingMatrix G ℝ`. -/
theorem pow_nonBacktrackingMatrix_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (d₁ d₂ : G.Dart) :
    (nonBacktrackingMatrix G ℝ ^ m) d₁ d₂ =
      (nonBacktrackingMatrix G ℝ ^ m) d₂.symm d₁.symm := by
  induction m generalizing d₁ d₂ with
  | zero =>
    by_cases h : d₁ = d₂
    · subst h; simp
    · have h' : d₂.symm ≠ d₁.symm := fun heq ↦ h (by simpa using (congrArg Dart.symm heq).symm)
      simp [h, h']
  | succ m ih =>
    conv_lhs => rw [pow_succ, Matrix.mul_apply]
    conv_rhs => rw [pow_succ', Matrix.mul_apply]
    let e : G.Dart ≃ G.Dart := ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩
    refine Fintype.sum_equiv e _ _ fun d ↦ ?_
    have h1 : nonBacktrackingMatrix G ℝ d d₂ = nonBacktrackingMatrix G ℝ d₂.symm d.symm := by
      simp only [nonBacktrackingMatrix_apply, Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap]
      by_cases h : d.snd = d₂.fst ∧ d.fst ≠ d₂.snd
      · have h' : d₂.fst = d.snd ∧ d₂.snd ≠ d.fst := ⟨h.1.symm, h.2.symm⟩
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd h nh),
          ite_eq_left_iff.mpr (fun nh ↦ absurd h' nh)]
      · have h' : ¬(d₂.fst = d.snd ∧ d₂.snd ≠ d.fst) := fun h' ↦ h ⟨h'.1.symm, h'.2.symm⟩
        rw [ite_eq_right_iff.mpr (fun ph ↦ absurd ph h),
          ite_eq_right_iff.mpr (fun ph ↦ absurd ph h')]
    rw [ih d₁ d, h1, mul_comm]; rfl

/-- Positive-length access in `nonBacktrackingMatrix G ℝ` is preserved under dart reversal. -/
theorem hasAccess_nonBacktrackingMatrix_symm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d₁ d₂ : G.Dart}
    (h : Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d₁ d₂) :
    Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d₂.symm d₁.symm := by
  obtain ⟨m, hm1, hm⟩ := h
  exact ⟨m, hm1, by rwa [← pow_nonBacktrackingMatrix_symm]⟩

/-- Characterization of positive-length access in `nonBacktrackingMatrix G ℝ` via non-backtracking
dart sequences. -/
theorem hasAccess_nonBacktrackingMatrix_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d₁ d₂ : G.Dart) :
    Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d₁ d₂ ↔
      ∃ (k : ℕ) (w : Fin (k + 1) → G.Dart),
        1 ≤ k ∧ w 0 = d₁ ∧ w ⟨k, Nat.lt_succ_self k⟩ = d₂ ∧
          ∀ i : Fin k, (w i.castSucc).snd = (w i.succ).fst ∧
            (w i.castSucc).fst ≠ (w i.succ).snd := by
  let B := nonBacktrackingMatrix G ℝ
  have hpow : ∀ k : ℕ, 1 ≤ k → ∀ a b : G.Dart,
      0 < (B ^ k) a b ↔ ∃ w : Fin (k + 1) → G.Dart,
        w 0 = a ∧ w ⟨k, Nat.lt_succ_self k⟩ = b ∧
          ∀ i : Fin k, NBStep G (w i.castSucc) (w i.succ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro a b
      rw [pow_one, ← nbStep_iff_pos]
      constructor
      · intro hab
        refine ⟨![a, b], rfl, rfl, fun i ↦ ?_⟩; fin_cases i; exact hab
      · rintro ⟨w, h0, h1, hstep⟩
        have h1' : w 1 = b := h1
        simpa [h0, h1'] using hstep 0
    | succ k hk ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      constructor
      · intro hsum
        obtain ⟨c, _, hc⟩ := (Finset.sum_pos_iff_of_nonneg fun c _ ↦
          mul_nonneg (pow_apply_nonneg (nonBacktrackingMatrix_nonneg G ℝ) k a c)
            (nonBacktrackingMatrix_nonneg G ℝ c b)).mp hsum
        have hkc : 0 < (B ^ k) a c :=
          pos_of_mul_pos_left hc (nonBacktrackingMatrix_nonneg G ℝ c b)
        have hcb : 0 < B c b :=
          pos_of_mul_pos_right hc (pow_apply_nonneg (nonBacktrackingMatrix_nonneg G ℝ) k a c)
        obtain ⟨w, hw0, hwk, hwstep⟩ := (ih a c).mp hkc
        refine ⟨Fin.snoc w b, by simp [hw0], by simp [Fin.snoc], fun i ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have hlast : w (Fin.last k) = c := hwk
          rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hlast]
          exact (nbStep_iff_pos c b).mpr hcb
        · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hwstep j
      · rintro ⟨w, hw0, hwk, hwstep⟩
        let w' : Fin (k + 1) → G.Dart := fun i ↦ w i.castSucc
        have hkc : 0 < (B ^ k) a (w ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩) :=
          (ih a _).mpr ⟨w', hw0, rfl, fun i ↦ hwstep i.castSucc⟩
        have hcb : 0 < B (w ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩) b := by
          rw [← nbStep_iff_pos, ← hwk]; exact hwstep ⟨k, Nat.lt_succ_self k⟩
        refine Finset.sum_pos' (fun c _ ↦
          mul_nonneg (pow_apply_nonneg (nonBacktrackingMatrix_nonneg G ℝ) k a c)
            (nonBacktrackingMatrix_nonneg G ℝ c b))
          ⟨w ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩, Finset.mem_univ _, mul_pos hkc hcb⟩
  constructor
  · rintro ⟨k, hk, hpos⟩; obtain ⟨w, h0, hk', hstep⟩ := (hpow k hk d₁ d₂).mp hpos
    exact ⟨k, w, hk, h0, hk', hstep⟩
  · rintro ⟨k, w, hk, h0, hk', hstep⟩; exact ⟨k, hk, (hpow k hk d₁ d₂).mpr ⟨w, h0, hk', hstep⟩⟩

private lemma hasAccess_of_nbStep {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d₁ d₂ : G.Dart} (h : NBStep G d₁ d₂) :
    Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d₁ d₂ :=
  Matrix.hasAccess_of_pos ((nbStep_iff_pos d₁ d₂).mp h)

private lemma hasAccess_of_isChain_nbStep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ (d : G.Dart) (l : List G.Dart), l ≠ [] → List.IsChain (NBStep G) (d :: l) →
      ∀ hne : l ≠ [], Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d (l.getLast hne)
  | _, [d'], _, hch, _ => by
    simp only [List.getLast_singleton]
    exact hasAccess_of_nbStep (List.isChain_cons_cons.mp hch).1
  | _, d' :: d'' :: l, _, hch, _ =>
    (hasAccess_of_nbStep (List.isChain_cons_cons.mp hch).1).trans (nonBacktrackingMatrix_nonneg G ℝ)
      (hasAccess_of_isChain_nbStep d' (d'' :: l) (List.cons_ne_nil _ _)
        (List.isChain_cons_cons.mp hch).2 (List.cons_ne_nil _ _))

private lemma isChain_nbStep_darts_of_isPath {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.IsPath → List.IsChain (NBStep G) p.darts
  | _, _, .nil, _ => .nil
  | _, _, .cons _ .nil, _ => .singleton _
  | u, _, .cons h₁ (.cons (v := w) h₂ q), hp => by
    have hq : (Walk.cons h₂ q).IsPath := hp.of_cons
    have hne := ((Walk.cons_isPath_iff h₁ (Walk.cons h₂ q)).mp hp).2
    have hne' : u ≠ w := fun heq ↦ hne (by simp [heq])
    exact .cons_cons ⟨rfl, hne'⟩ (isChain_nbStep_darts_of_isPath (Walk.cons h₂ q) hq)

private lemma isChain_nbStep_darts_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : List.IsChain (NBStep G) c.darts := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ _ _ h₁ q =>
    cases q with
    | nil => exact absurd (Walk.length_cons h₁ Walk.nil ▸ hc.three_le_length) (by norm_num)
    | @cons _ w _ h₂ q' =>
      have hlen : 3 ≤ (Walk.cons h₁ (Walk.cons h₂ q')).length := hc.three_le_length
      have htail : (Walk.cons h₂ q').IsPath := hc.isPath_tail
      have hne : u ≠ w := fun heq ↦ by
        have hget : (Walk.cons h₁ (Walk.cons h₂ q')).getVert 2 = u := by simpa using heq.symm
        have h0 := (hc.getVert_endpoint_iff (by omega)).mp hget
        simp only [OfNat.ofNat_ne_zero, Walk.length_cons, false_or] at h0
        simp only [Walk.length_cons] at hlen; omega
      exact .cons_cons ⟨rfl, hne⟩ (isChain_nbStep_darts_of_isPath (Walk.cons h₂ q') htail)

private lemma isChain_nbStep_append {V : Type*} {G : SimpleGraph V} :
    ∀ {l₁ l₂ : List G.Dart}, List.IsChain (NBStep G) l₁ → List.IsChain (NBStep G) l₂ →
      ∀ (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []),
      NBStep G (l₁.getLast hl₁) (l₂.head hl₂) → List.IsChain (NBStep G) (l₁ ++ l₂)
  | [_], _ :: _, _, h₂, _, _, hmid => .cons_cons hmid h₂
  | _ :: _b :: _l₁, _, h₁, h₂, _, hl₂, hmid =>
    .cons_cons (List.isChain_cons_cons.mp h₁).1
      (isChain_nbStep_append (List.isChain_cons_cons.mp h₁).2 h₂ (List.cons_ne_nil _ _) hl₂ hmid)

private lemma isChain_nbStep_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) (hinj : Function.Injective φ) :
    ∀ {l : List G.Dart}, List.IsChain (NBStep G) l →
      List.IsChain (NBStep H) (l.map fun d ↦ ⟨(φ d.fst, φ d.snd), φ.map_rel d.adj⟩)
  | [], _ => .nil
  | [_], _ => .singleton _
  | _d₁ :: _d₂ :: _, h =>
    have h12 := (List.isChain_cons_cons.mp h).1
    .cons_cons ⟨congrArg φ h12.1, hinj.ne h12.2⟩
      (isChain_nbStep_map φ hinj (List.isChain_cons_cons.mp h).2)

private lemma hasAccess_of_isPath_darts {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (p : G.Walk u v) (hp : p.IsPath) (h2 : 2 ≤ p.length) :
    Matrix.HasAccess (nonBacktrackingMatrix G ℝ)
      (p.firstDart (Walk.not_nil_iff_lt_length.mpr (by omega)))
      (p.lastDart (Walk.not_nil_iff_lt_length.mpr (by omega))) := by
  have hnil : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hdnil : p.darts ≠ [] := Walk.darts_eq_nil.not.mpr hnil
  have hch := isChain_nbStep_darts_of_isPath p hp
  cases hd : p.darts with
  | nil => exact absurd hd hdnil
  | cons d₀ ds =>
    have hdslen : ds ≠ [] := fun hds ↦ by
      have hlen := Walk.length_darts p; rw [hd, hds] at hlen; simp at hlen; omega
    have hfirst : d₀ = p.firstDart hnil := by rw [← Walk.head_darts_eq_firstDart hdnil]; simp [hd]
    have hlast : ds.getLast hdslen = p.lastDart hnil := by
      rw [← Walk.getLast_darts_eq_lastDart hdnil]; simp [hd, List.getLast_cons hdslen]
    rw [← hfirst, ← hlast]
    exact hasAccess_of_isChain_nbStep d₀ ds hdslen (hd ▸ hch) hdslen

private lemma hasAccess_of_forall_rev {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hrev : ∀ d : G.Dart, Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d d.symm)
    (d₁ d₂ : G.Dart) : Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d₁ d₂ := by
  let B := nonBacktrackingMatrix G ℝ
  obtain ⟨p, hp⟩ := hconn.exists_isPath d₁.snd d₂.fst
  by_cases hnil : p.Nil
  · have hsnd : d₁.snd = d₂.fst := hnil.eq
    by_cases hne : d₁.fst ≠ d₂.snd
    · exact hasAccess_of_nbStep ⟨hsnd, hne⟩
    · have hd2 : d₂ = d₁.symm := Dart.ext _ _ (Prod.ext hsnd.symm (not_not.mp hne).symm)
      rw [hd2]; exact hrev d₁
  · set df := p.firstDart hnil
    set dl := p.lastDart hnil
    have h1l : Matrix.HasAccess B d₁ dl := by
      by_cases hne : d₁.fst ≠ p.snd
      · have hstep1 : Matrix.HasAccess B d₁ df := hasAccess_of_nbStep ⟨rfl, hne⟩
        by_cases hlen : 2 ≤ p.length
        · exact hstep1.trans (nonBacktrackingMatrix_nonneg G ℝ)
            (hasAccess_of_isPath_darts p hp hlen)
        · have hp1 : p.length = 1 := by have := Walk.not_nil_iff_lt_length.mp hnil; omega
          have hdl : df = dl := firstDart_eq_lastDart_of_length_eq_one p hp1 hnil
          rw [← hdl]; exact hstep1
      · have hdf : df = d₁.symm := Dart.ext _ _ (Prod.ext rfl (not_not.mp hne).symm)
        by_cases hlen : 2 ≤ p.length
        · exact (hdf ▸ hrev d₁).trans (nonBacktrackingMatrix_nonneg G ℝ)
            (hasAccess_of_isPath_darts p hp hlen)
        · have hp1 : p.length = 1 := by have := Walk.not_nil_iff_lt_length.mp hnil; omega
          have hdl : df = dl := firstDart_eq_lastDart_of_length_eq_one p hp1 hnil
          rw [← hdl, hdf]; exact hrev d₁
    have hl2 : Matrix.HasAccess B dl d₂ := by
      by_cases hne : dl.fst ≠ d₂.snd
      · exact hasAccess_of_nbStep ⟨rfl, hne⟩
      · have hd2 : d₂ = dl.symm := Dart.ext _ _ (Prod.ext rfl (not_not.mp hne).symm)
        rw [hd2]; exact hrev dl
    exact h1l.trans (nonBacktrackingMatrix_nonneg G ℝ) hl2

private lemma first_hit_path_cycle {V : Type*} {K : SimpleGraph V}
    {c₀ : V} (cyc : K.Walk c₀ c₀) :
    ∀ {x : V} (q : K.Walk x c₀), q.IsPath →
      ∃ (y : V) (_hy : y ∈ cyc.support) (p₁ : K.Walk x y),
        p₁.IsPath ∧ p₁.support ⊆ q.support ∧ ∀ z ∈ p₁.support.dropLast, z ∉ cyc.support
  | x, q, hq => by
    classical
    by_cases hx : x ∈ cyc.support
    · exact ⟨x, hx, .nil, Walk.IsPath.nil, fun z hz ↦ by simp_all, by simp⟩
    · cases q with
      | nil => exact absurd (Walk.start_mem_support cyc) hx
      | @cons _ w _ hadj q' =>
        obtain ⟨y, hy, p₁, hp₁, hsub, hdrop⟩ := first_hit_path_cycle cyc q' hq.of_cons
        have hxnot : x ∉ p₁.support := fun hmem ↦
          ((Walk.cons_isPath_iff hadj q').mp hq).2 (hsub hmem)
        refine ⟨y, hy, .cons hadj p₁, hp₁.cons hxnot, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hmem
          · exact Walk.start_mem_support _
          · exact List.mem_cons_of_mem _ (hsub hmem)
        · rw [Walk.support_cons, List.dropLast_cons_of_ne_nil p₁.support_ne_nil,
            List.mem_cons] at hz
          rcases hz with rfl | hmem
          · exact hx
          · exact hdrop z hmem

private lemma hasAccess_rev_at_high_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (d : G.Dart) (ha : 3 ≤ G.degree d.snd) :
    Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d d.symm := by
  classical
  set a := d.snd
  set u := d.fst
  let G' := G.induce ({a}ᶜ : Set V)
  have hua : u ≠ a := d.fst_ne_snd
  have hcard_er : 2 ≤ #((G.neighborFinset a).erase u) := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a u).mpr d.adj.symm),
      G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < #((G.neighborFinset a).erase u))
  have hv1u : v₁ ≠ u := (Finset.mem_erase.mp hv₁).1
  have hv2u : v₂ ≠ u := (Finset.mem_erase.mp hv₂).1
  have hav1 : G.Adj a v₁ := (G.mem_neighborFinset a v₁).mp (Finset.mem_erase.mp hv₁).2
  have hav2 : G.Adj a v₂ := (G.mem_neighborFinset a v₂).mp (Finset.mem_erase.mp hv₂).2
  let u' : ({a}ᶜ : Set V) := ⟨u, hua⟩
  let v₁' : ({a}ᶜ : Set V) := ⟨v₁, hav1.ne'⟩
  let v₂' : ({a}ᶜ : Set V) := ⟨v₂, hav2.ne'⟩
  have hbridge : ∀ (v w : V) (hv : v ∈ ({a}ᶜ : Set V)) (hw : w ∈ ({a}ᶜ : Set V)),
      G.Adj a v → G.Adj a w → v ≠ u → w ≠ u → v ≠ w →
      G'.Reachable ⟨v, hv⟩ ⟨w, hw⟩ →
      Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d d.symm := by
    intro v w hv hw hav haw hvu hwu hvw hreach
    obtain ⟨p', hp'⟩ := hreach.exists_isPath
    let φ : G' →g G := (SimpleGraph.Embedding.induce ({a}ᶜ : Set V)).toHom
    let p : G.Walk v w := p'.map φ
    have hp : p.IsPath := hp'.map Subtype.val_injective
    have hpnil : ¬p.Nil := Walk.not_nil_of_ne hvw
    have ha_notMem : a ∉ p.support := fun hmem ↦ by
      change a ∈ (p'.map φ).support at hmem
      rw [Walk.support_map, List.mem_map] at hmem
      obtain ⟨z, _, hz⟩ := hmem; exact z.prop hz
    let d_out : G.Dart := ⟨(a, v), hav⟩
    let d_in : G.Dart := ⟨(w, a), haw.symm⟩
    have h1 : Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d d_out :=
      hasAccess_of_nbStep ⟨rfl, hvu.symm⟩
    have h2 : Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d_out (p.firstDart hpnil) :=
      hasAccess_of_nbStep ⟨rfl, fun heq ↦ ha_notMem (by
        simp only [d_out, Walk.firstDart_toProd] at heq
        have := p.snd_mem_tail_support hpnil; rw [← heq] at this
        exact List.mem_of_mem_tail this)⟩
    have h4 : Matrix.HasAccess (nonBacktrackingMatrix G ℝ) (p.lastDart hpnil) d_in :=
      hasAccess_of_nbStep ⟨rfl, fun heq ↦ ha_notMem (by
        simp only [d_in, Walk.lastDart_toProd] at heq
        have := p.penultimate_mem_dropLast_support hpnil; rw [heq] at this
        exact List.mem_of_mem_dropLast this)⟩
    have h5 : Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d_in d.symm :=
      hasAccess_of_nbStep ⟨rfl, hwu⟩
    have h3 : Matrix.HasAccess (nonBacktrackingMatrix G ℝ) (p.firstDart hpnil) d_in := by
      have hlen := Walk.not_nil_iff_lt_length.mp hpnil
      by_cases hlen2 : 2 ≤ p.length
      · exact (hasAccess_of_isPath_darts p hp hlen2).trans (nonBacktrackingMatrix_nonneg G ℝ) h4
      · rw [firstDart_eq_lastDart_of_length_eq_one p (by omega) hpnil]; exact h4
    exact h1.trans (nonBacktrackingMatrix_nonneg G ℝ)
      ((h2.trans (nonBacktrackingMatrix_nonneg G ℝ) h3).trans
        (nonBacktrackingMatrix_nonneg G ℝ) h5)
  by_cases h1 : ∃ w' : ({a}ᶜ : Set V),
      G'.Reachable v₁' w' ∧ G.Adj a w'.1 ∧ w' ≠ v₁' ∧ w' ≠ u'
  · obtain ⟨w', hwreach, haw, hw1, hwu⟩ := h1
    exact hbridge v₁ w'.1 hav1.ne' w'.2 hav1 haw hv1u (fun h ↦ hwu (Subtype.ext h))
      (fun h ↦ hw1 (Subtype.ext h.symm)) hwreach
  · by_cases h2 : ∃ w' : ({a}ᶜ : Set V),
        G'.Reachable v₂' w' ∧ G.Adj a w'.1 ∧ w' ≠ v₂' ∧ w' ≠ u'
    · obtain ⟨w', hwreach, haw, hw2, hwu⟩ := h2
      exact hbridge v₂ w'.1 hav2.ne' w'.2 hav2 haw hv2u (fun h ↦ hwu (Subtype.ext h))
        (fun h ↦ hw2 (Subtype.ext h.symm)) hwreach
    · have hchosen : ∃ (v : V) (hv : v ∈ ({a}ᶜ : Set V)),
          G.Adj a v ∧ v ≠ u ∧ ¬ G'.Reachable ⟨v, hv⟩ u' ∧
            ∀ w' : ({a}ᶜ : Set V), G'.Reachable ⟨v, hv⟩ w' → w' ≠ ⟨v, hv⟩ → ¬ G.Adj a w'.1 := by
        by_cases hu1 : G'.Reachable v₁' u'
        · refine ⟨v₂, hav2.ne', hav2, hv2u, ?_, ?_⟩
          · intro hu2; apply h1
            exact ⟨v₂', hu1.trans hu2.symm, hav2, fun h ↦ hv12 (congrArg Subtype.val h).symm,
              fun h ↦ hv2u (congrArg Subtype.val h)⟩
          · intro w' hreach hw2 haw; apply h2
            refine ⟨w', hreach, haw, hw2, fun h ↦ ?_⟩
            apply h1; rw [h] at hreach
            exact ⟨v₂', hu1.trans hreach.symm, hav2, fun h' ↦ hv12 (congrArg Subtype.val h').symm,
              fun h' ↦ hv2u (congrArg Subtype.val h')⟩
        · refine ⟨v₁, hav1.ne', hav1, hv1u, hu1, ?_⟩
          intro w' hreach hw1 haw; apply h1
          exact ⟨w', hreach, haw, hw1, fun h ↦ hu1 (h ▸ hreach)⟩
      obtain ⟨v, hv, hav, hvu, _, hno_other⟩ := hchosen
      let v' : ({a}ᶜ : Set V) := ⟨v, hv⟩
      let C := G'.connectedComponentMk v'
      let K := C.toSimpleGraph
      let z₀ : C := ⟨v', rfl⟩
      have hK_deg_z₀ : 1 ≤ K.degree z₀ := by
        have hpos : 2 ≤ G.degree v := hdeg v
        have hcard_er_a : 1 ≤ #((G.neighborFinset v).erase a) := by
          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v a).mpr hav.symm),
            G.card_neighborFinset_eq_degree]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < #((G.neighborFinset v).erase a))
        have hwa : w ≠ a := (Finset.mem_erase.mp hw).1
        have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_erase.mp hw).2
        have hG'adj : G'.Adj v' ⟨w, hwa⟩ := hvw
        have hwC : ⟨w, hwa⟩ ∈ C := C.mem_supp_of_adj_mem_supp rfl hG'adj
        have hKadj : K.Adj z₀ ⟨⟨w, hwa⟩, hwC⟩ := hG'adj
        exact hKadj.degree_pos_left
      have hK_deg_ne : ∀ z : C, z ≠ z₀ → 2 ≤ K.degree z := fun z hz ↦ by
        have hzn : ¬ G.Adj a z.1.1 :=
          hno_other z.1 (C.reachable_of_mem_supp rfl z.2) (fun h ↦ hz (Subtype.ext h))
        let inj : G.neighborSet z.1.1 → K.neighborSet z := fun ⟨w, hw⟩ ↦
          ⟨⟨⟨w, fun heq ↦ hzn (heq ▸ hw.symm)⟩, C.mem_supp_of_adj_mem_supp z.2 hw⟩, hw⟩
        have hinj : Function.Injective inj := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
          Subtype.ext (congrArg (fun t ↦ t.1.1.1) h)
        have hcard : G.degree z.1.1 ≤ K.degree z := by
          rw [← G.card_neighborSet_eq_degree, ← K.card_neighborSet_eq_degree]
          exact Fintype.card_le_of_injective inj hinj
        exact (hdeg z.1.1).trans hcard
      have hK_nontriv : Nontrivial C := K.nontrivial_of_degree_ne_zero (v := z₀) (by omega)
      have hK_not_tree : ¬ K.IsTree := fun htree ↦ by
        obtain ⟨y₁, y₂, hy12, hy1, hy2⟩ := htree.exists_ne_and_degree_eq_one
        by_cases hy1z : y₁ = z₀
        · have := hK_deg_ne y₂ (hy1z ▸ hy12.symm); omega
        · have := hK_deg_ne y₁ hy1z; omega
      have hK_conn : K.Connected := C.connected_toSimpleGraph
      have hK_not_acyc : ¬ K.IsAcyclic := fun hacyc ↦ hK_not_tree ⟨hK_conn, hacyc⟩
      obtain ⟨c₀, cyc, hcyc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hK_not_acyc
      obtain ⟨q₀, hq₀⟩ := hK_conn.exists_isPath z₀ c₀
      obtain ⟨y, hy_cyc, p₁, hp₁, _, hdrop⟩ := first_hit_path_cycle cyc q₀ hq₀
      set cyc' := cyc.rotate y hy_cyc
      have hcyc' : cyc'.IsCycle := hcyc.rotate hy_cyc
      let wK : K.Walk z₀ z₀ := (p₁.append cyc').append p₁.reverse
      have hwK_chain : List.IsChain (NBStep K) wK.darts := by
        have hcc := isChain_nbStep_darts_of_isCycle hcyc'
        by_cases hp1nil : p₁.Nil
        · cases hp1nil; simpa [wK] using hcc
        · have hpc := isChain_nbStep_darts_of_isPath p₁ hp₁
          have hprc := isChain_nbStep_darts_of_isPath p₁.reverse hp₁.reverse
          have hpdnil : p₁.darts ≠ [] := Walk.darts_eq_nil.not.mpr hp1nil
          have hprdnil : p₁.reverse.darts ≠ [] :=
            Walk.darts_eq_nil.not.mpr (by simpa using hp1nil)
          have hcdnil : cyc'.darts ≠ [] := Walk.darts_eq_nil.not.mpr hcyc'.not_nil
          have hsupp : ∀ z, z ∈ cyc'.support ↔ z ∈ cyc.support :=
            fun z ↦ Walk.mem_support_rotate_iff cyc y hy_cyc
          have hmid1 : NBStep K (p₁.darts.getLast hpdnil) (cyc'.darts.head hcdnil) := by
            rw [Walk.getLast_darts_eq_lastDart, Walk.head_darts_eq_firstDart]
            refine ⟨rfl, fun heq ↦ ?_⟩
            simp only [Walk.lastDart_toProd, Walk.firstDart_toProd] at heq
            have hmem1 := Walk.penultimate_mem_dropLast_support hp1nil
            have hmem2 := List.mem_of_mem_tail (Walk.snd_mem_tail_support hcyc'.not_nil)
            rw [← heq] at hmem2
            exact hdrop _ hmem1 ((hsupp _).mp hmem2)
          have hpc_app := isChain_nbStep_append hpc hcc hpdnil hcdnil hmid1
          have hmid2 : NBStep K ((p₁.darts ++ cyc'.darts).getLast
              (List.append_ne_nil_of_right_ne_nil _ hcdnil))
              (p₁.reverse.darts.head hprdnil) := by
            rw [List.getLast_append_right hcdnil, Walk.getLast_darts_eq_lastDart,
              Walk.head_darts_eq_firstDart]
            refine ⟨rfl, fun heq ↦ ?_⟩
            simp only [Walk.lastDart_toProd, Walk.firstDart_toProd] at heq
            have hmem1 := Walk.penultimate_mem_dropLast_support hp1nil
            have hmem2 :=
              List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support hcyc'.not_nil)
            rw [heq, Walk.snd_reverse p₁] at hmem2
            exact hdrop _ hmem1 ((hsupp _).mp hmem2)
          simpa [wK, Walk.darts_append] using
            isChain_nbStep_append hpc_app hprc
              (List.append_ne_nil_of_right_ne_nil _ hcdnil) hprdnil hmid2
      let φ : K →g G :=
        ((SimpleGraph.Embedding.induce ({a}ᶜ : Set V)).toHom).comp C.toSimpleGraph_hom
      have hφ_inj : Function.Injective φ := Subtype.val_injective.comp Subtype.val_injective
      let mapD : K.Dart → G.Dart := fun dk ↦ ⟨(φ dk.fst, φ dk.snd), φ.map_rel dk.adj⟩
      have hG_chain : List.IsChain (NBStep G) (wK.darts.map mapD) :=
        isChain_nbStep_map φ hφ_inj hwK_chain
      have hwK_nil : ¬wK.Nil := fun hnil ↦ by
        have h0 := hnil.length_eq_zero
        have := hcyc'.three_le_length
        simp only [wK, Walk.length_append] at h0; omega
      have hwK_dnil : wK.darts ≠ [] := Walk.darts_eq_nil.not.mpr hwK_nil
      have h2wK : 2 ≤ wK.darts.length := by
        rw [Walk.length_darts]; have := hcyc'.three_le_length
        simp only [wK, Walk.length_append]; omega
      cases hwd : wK.darts with
      | nil => exact absurd hwd hwK_dnil
      | cons dk_first dks =>
        have hdks_ne : dks ≠ [] := fun h ↦ by
          have hlen := congrArg List.length hwd
          rw [h, List.length_singleton] at hlen
          omega
        let d_first := mapD dk_first
        let ds := dks.map mapD
        have hds_ne : ds ≠ [] := mt List.map_eq_nil_iff.mp hdks_ne
        have hd_first_eq : d_first = mapD (wK.firstDart hwK_nil) := by
          have hfirst : dk_first = wK.firstDart hwK_nil := by
            rw [← Walk.head_darts_eq_firstDart hwK_dnil]; simp [hwd]
          dsimp only [d_first]; rw [hfirst]
        have hd_last_eq : ds.getLast hds_ne = mapD (wK.lastDart hwK_nil) := by
          have hlast : dks.getLast hdks_ne = wK.lastDart hwK_nil := by
            rw [← Walk.getLast_darts_eq_lastDart hwK_dnil]; simp [hwd, List.getLast_cons hdks_ne]
          rw [← hlast]; exact List.getLast_map _
        have hG_chain' : List.IsChain (NBStep G) (d_first :: ds) := by
          simpa [d_first, ds, hwd] using hG_chain
        let d_out : G.Dart := ⟨(a, v), hav⟩
        let d_in : G.Dart := ⟨(v, a), hav.symm⟩
        have h1 : Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d d_out :=
          hasAccess_of_nbStep ⟨rfl, hvu.symm⟩
        have h2 : Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d_out d_first := by
          rw [hd_first_eq]
          exact hasAccess_of_nbStep ⟨rfl, fun heq ↦ (wK.firstDart hwK_nil).snd.1.prop heq.symm⟩
        have h3 : Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d_first (ds.getLast hds_ne) :=
          hasAccess_of_isChain_nbStep d_first ds hds_ne hG_chain' hds_ne
        have h4 : Matrix.HasAccess (nonBacktrackingMatrix G ℝ) (ds.getLast hds_ne) d_in := by
          rw [hd_last_eq]
          exact hasAccess_of_nbStep ⟨rfl, fun heq ↦ (wK.lastDart hwK_nil).fst.1.prop heq⟩
        have h5 : Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d_in d.symm :=
          hasAccess_of_nbStep ⟨rfl, hvu⟩
        exact h1.trans (nonBacktrackingMatrix_nonneg G ℝ)
          ((h2.trans (nonBacktrackingMatrix_nonneg G ℝ) h3).trans
            (nonBacktrackingMatrix_nonneg G ℝ)
            (h4.trans (nonBacktrackingMatrix_nonneg G ℝ) h5))

private noncomputable def nextDartAtDegTwo {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : G.Dart) (hd : G.degree d.snd = 2) : G.Dart := by
  classical
  have hex : ((G.neighborFinset d.snd).erase d.fst).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr d.adj.symm),
      G.card_neighborFinset_eq_degree, hd]; omega)
  exact ⟨(d.snd, Classical.choose hex),
    (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (Classical.choose_spec hex)).2⟩

private lemma nbStep_nextDartAtDegTwo {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : G.Dart) (hd : G.degree d.snd = 2) :
    NBStep G d (nextDartAtDegTwo G d hd) := by
  classical
  dsimp only [nextDartAtDegTwo]
  set hex := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr d.adj.symm),
      G.card_neighborFinset_eq_degree, hd]; omega : 0 < #((G.neighborFinset d.snd).erase d.fst))
  exact ⟨rfl, (Finset.mem_erase.mp (Classical.choose_spec hex)).1.symm⟩

private noncomputable def nbDegTwoIter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d₀ : G.Dart) : ℕ → G.Dart
  | 0 => d₀
  | k + 1 =>
    let dk := nbDegTwoIter G d₀ k
    if h : G.degree dk.snd = 2 then nextDartAtDegTwo G dk h else dk

/-- **Proposition 2.3 (`thm:irreducible`)**: if `G` is finite, connected, not `2`-regular (not a
cycle), and every vertex has degree at least `2`, then `nonBacktrackingMatrix G ℝ` is
irreducible. -/
theorem nonBacktrackingMatrix_isIrreducible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hnotcyc : ¬ G.IsRegularOfDegree 2) (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    (nonBacktrackingMatrix G ℝ).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess (nonBacktrackingMatrix_nonneg G ℝ)]
  refine hasAccess_of_forall_rev G hconn fun d₀ ↦ ?_
  by_cases h3 : 3 ≤ G.degree d₀.snd
  · exact hasAccess_rev_at_high_degree G hdeg d₀ h3
  · have h2 : G.degree d₀.snd = 2 := by have := hdeg d₀.snd; omega
    have hex_ge3 : ∃ k : ℕ, 3 ≤ G.degree (nbDegTwoIter G d₀ k).snd := by
      by_contra hno
      push Not at hno
      have hall2 : ∀ k : ℕ, G.degree (nbDegTwoIter G d₀ k).snd = 2 := fun k ↦ by
        have := hdeg (nbDegTwoIter G d₀ k).snd; have := hno k; omega
      have hstep : ∀ k : ℕ, NBStep G (nbDegTwoIter G d₀ k) (nbDegTwoIter G d₀ (k + 1)) := fun k ↦ by
        simp only [nbDegTwoIter, hall2 k, ↓reduceDIte]
        exact nbStep_nextDartAtDegTwo G (nbDegTwoIter G d₀ k) (hall2 k)
      obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (nbDegTwoIter G d₀)
      wlog hlt : i < j generalizing i j
      · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
      clear hij
      have hper_aux : ∀ i j, i < j → nbDegTwoIter G d₀ i = nbDegTwoIter G d₀ j →
          ∃ m : ℕ, 0 < m ∧ nbDegTwoIter G d₀ 0 = nbDegTwoIter G d₀ m := by
        intro i
        induction i with
        | zero => intro j hlt' heq'; exact ⟨j, hlt', heq'⟩
        | succ i ih =>
          intro j hlt' heq'
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          have heq'' : nbDegTwoIter G d₀ i = nbDegTwoIter G d₀ j' := by
            refine nbStep_unique_prev (hstep i) (heq' ▸ hstep j') ?_
            rw [(hstep i).1.symm]; exact hall2 i
          exact ih j' (by omega) heq''
      obtain ⟨m, hmpos, hm⟩ := hper_aux i j hlt heq
      let T : Set V := {v : V | ∃ k : ℕ, (nbDegTwoIter G d₀ k).snd = v}
      have hclosed : ∀ v ∈ T, ∀ w : V, G.Adj v w → w ∈ T := by
        rintro v ⟨k, rfl⟩ w hadj
        have hv2 : G.degree (nbDegTwoIter G d₀ k).snd = 2 := hall2 k
        have hstepk := hstep k
        have hpair : G.neighborFinset (nbDegTwoIter G d₀ k).snd =
            {(nbDegTwoIter G d₀ k).fst, (nbDegTwoIter G d₀ (k + 1)).snd} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (G.mem_neighborFinset _ _).mpr (nbDegTwoIter G d₀ k).adj.symm
            · exact (G.mem_neighborFinset _ _).mpr (hstepk.1 ▸ (nbDegTwoIter G d₀ (k + 1)).adj)
          · rw [Finset.card_pair hstepk.2, G.card_neighborFinset_eq_degree, hv2]
        have hwmem := (G.mem_neighborFinset _ _).mpr hadj
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hwmem
        rcases hwmem with rfl | rfl
        · cases k with
          | zero =>
            refine ⟨m - 1, ?_⟩
            have hstepm := hstep (m - 1)
            rw [Nat.sub_add_cancel hmpos] at hstepm
            exact hstepm.1.trans (congrArg (fun d : G.Dart ↦ d.fst) hm.symm)
          | succ k' => exact ⟨k', (hstep k').1⟩
        · exact ⟨k + 1, rfl⟩
      have hwalk_T : ∀ {u v : V} (p : G.Walk u v), u ∈ T → v ∈ T := fun p hu ↦ by
        induction p with
        | nil => exact hu
        | cons hadj _ ih => exact ih (hclosed _ hu _ hadj)
      apply hnotcyc; intro v
      obtain ⟨p⟩ := hconn d₀.snd v
      obtain ⟨k, rfl⟩ := hwalk_T p ⟨0, rfl⟩
      exact hall2 k
    let k := Nat.find hex_ge3
    have hk_ge3 : 3 ≤ G.degree (nbDegTwoIter G d₀ k).snd := Nat.find_spec hex_ge3
    have hk_pos : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      rw [hk0] at hk_ge3; change 3 ≤ G.degree d₀.snd at hk_ge3; omega
    have hlt2 : ∀ t < k, G.degree (nbDegTwoIter G d₀ t).snd = 2 := fun t ht ↦ by
      have h1 : G.degree (nbDegTwoIter G d₀ t).snd < 3 := by simpa using Nat.find_min hex_ge3 ht
      have := hdeg (nbDegTwoIter G d₀ t).snd; omega
    have hstep_lt : ∀ t < k, NBStep G (nbDegTwoIter G d₀ t) (nbDegTwoIter G d₀ (t + 1)) :=
      fun t ht ↦ by
        simp only [nbDegTwoIter, hlt2 t ht, ↓reduceDIte]
        exact nbStep_nextDartAtDegTwo G (nbDegTwoIter G d₀ t) (hlt2 t ht)
    have hacc_k : ∀ t ≤ k, 1 ≤ t →
        Matrix.HasAccess (nonBacktrackingMatrix G ℝ) d₀ (nbDegTwoIter G d₀ t) := by
      intro t ht h1
      induction t, h1 using Nat.le_induction with
      | base => exact hasAccess_of_nbStep (hstep_lt 0 (by omega))
      | succ t ht1 ih =>
        exact (ih (by omega)).trans (nonBacktrackingMatrix_nonneg G ℝ)
          (hasAccess_of_nbStep (hstep_lt t (by omega)))
    have h1 := hacc_k k le_rfl hk_pos
    have h2 := hasAccess_rev_at_high_degree G hdeg (nbDegTwoIter G d₀ k) hk_ge3
    have h3 := hasAccess_nonBacktrackingMatrix_symm h1
    exact h1.trans (nonBacktrackingMatrix_nonneg G ℝ)
      (h2.trans (nonBacktrackingMatrix_nonneg G ℝ) h3)

/-- **Proposition 2.3** stated using `2 ≤ G.minDegree`. -/
theorem nonBacktrackingMatrix_isIrreducible_of_minDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hnotcyc : ¬ G.IsRegularOfDegree 2) (hmin : 2 ≤ G.minDegree) :
    (nonBacktrackingMatrix G ℝ).IsIrreducible :=
  nonBacktrackingMatrix_isIrreducible G hconn hnotcyc fun v ↦ hmin.trans (G.minDegree_le_degree v)

/-- **Proposition 2.3** stated using `∀ n, IsEmpty (G ≃g cycleGraph n)`. -/
theorem nonBacktrackingMatrix_isIrreducible_of_not_iso_cycleGraph {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hnotcyc : ∀ n : ℕ, IsEmpty (G ≃g cycleGraph n)) (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    (nonBacktrackingMatrix G ℝ).IsIrreducible := by
  refine nonBacktrackingMatrix_isIrreducible G hconn ?_ hdeg
  rw [isRegularOfDegree_two_iff_exists_iso_cycleGraph G hconn]
  rintro ⟨n, _, ⟨e⟩⟩
  exact (hnotcyc n).false e

end Irreducibility

/-! ### 3. Remark 7: Diagonalizability and Spectrum Correspondence for `K` -/

section Remark7

/-- Eigenvector action for `iharaMatrix G ℂ` on `Sum.elim (-μ • x) x` when `G` is `d`-regular,
`G.adjMatrix ℂ *ᵥ x = lam • x`, and `μ ^ 2 - lam * μ + (d - 1) = 0`. -/
theorem iharaMatrix_mulVec_sumElim_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {lam μ : ℂ} {x : V → ℂ} (hx : G.adjMatrix ℂ *ᵥ x = lam • x)
    (hμ : μ ^ 2 - lam * μ + ((d : ℂ) - 1) = 0) :
    iharaMatrix G ℂ *ᵥ Sum.elim (-μ • x) x = μ • Sum.elim (-μ • x) x := by
  rw [iharaMatrix_mulVec_sumElim, Matrix.mulVec_smul, hx,
    degMatrix_sub_one_of_isRegularOfDegree G ℂ hreg, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext (v | v)
  · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination x v * hμ
  · simp [neg_neg]

/-- Equivalence `iharaMatrix G ℂ *ᵥ Sum.elim (-μ • y) y = μ • Sum.elim (-μ • y) y` iff
`G.adjMatrix ℂ *ᵥ y = (μ + (d - 1) / μ) • y` for `μ ≠ 0` and `d`-regular `G`. -/
theorem iharaMatrix_mulVec_sumElim_eq_smul_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {μ : ℂ} (hμ : μ ≠ 0) (y : V → ℂ) :
    iharaMatrix G ℂ *ᵥ Sum.elim (-μ • y) y = μ • Sum.elim (-μ • y) y ↔
      G.adjMatrix ℂ *ᵥ y = (μ + ((d : ℂ) - 1) / μ) • y := by
  rw [iharaMatrix_mulVec_sumElim, Matrix.mulVec_smul,
    degMatrix_sub_one_of_isRegularOfDegree G ℂ hreg, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · intro heq; ext v
    have hv := congrFun heq (Sum.inl v)
    simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv ⊢
    field_simp [hμ]; linear_combination -hv
  · intro hy; ext (v | v)
    · have hv := congrFun hy v
      simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv ⊢
      have hmul := congrArg (μ * ·) hv; field_simp [hμ] at hmul; linear_combination -hmul
    · simp

/-- When `G` is `d`-regular and no adjacency eigenvalue satisfies `λ_i ^ 2 = 4 * (d - 1)`,
`iharaMatrix G ℂ` admits a basis of eigenvectors of the form `Sum.elim (-μ_j • x_j) x_j`. -/
theorem exists_eigenvectorBasis_iharaMatrix_complex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hsep : ∀ i : Fin (Fintype.card V), (G.adjEigenvalues i : ℂ) ^ 2 ≠ 4 * ((d : ℂ) - 1)) :
    ∃ (b : Module.Basis (V ⊕ V) ℂ (V ⊕ V → ℂ)) (μ : V ⊕ V → ℂ) (x : V ⊕ V → V → ℂ),
      (∀ j, b j = Sum.elim (-(μ j) • x j) (x j)) ∧
      (∀ j, iharaMatrix G ℂ *ᵥ b j = μ j • b j) := by
  classical
  set hA := G.isHermitian_adjMatrix_real
  let σ : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let lam : V → ℂ := fun v ↦ (hA.eigenvalues v : ℂ)
  let disc : V → ℂ := fun v ↦ Complex.sqrt (lam v ^ 2 - 4 * ((d : ℂ) - 1))
  let μp : V → ℂ := fun v ↦ (lam v + disc v) / 2
  let μm : V → ℂ := fun v ↦ (lam v - disc v) / 2
  let xv : V → (V → ℂ) := fun v w ↦ ((hA.eigenvectorBasis v) w : ℂ)
  let μ : V ⊕ V → ℂ := Sum.elim μp μm
  let x : V ⊕ V → (V → ℂ) := Sum.elim xv xv
  let vecs : V ⊕ V → (V ⊕ V → ℂ) := fun j ↦ Sum.elim (-(μ j) • x j) (x j)
  have hAx : ∀ v : V, G.adjMatrix ℂ *ᵥ xv v = lam v • xv v := fun v ↦ by
    ext w
    have hv := congrFun (hA.mulVec_eigenvectorBasis v) w
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, adjMatrix_apply,
      ite_mul, one_mul, zero_mul] at hv ⊢
    have hvC := congrArg Complex.ofRealHom hv
    simp only [map_sum, apply_ite Complex.ofRealHom, map_mul, map_zero,
      Complex.ofRealHom_eq_coe] at hvC
    simpa [xv, lam, mul_comm] using hvC
  have hquad_p : ∀ v : V, μp v ^ 2 - lam v * μp v + ((d : ℂ) - 1) = 0 := fun v ↦
    (complex_quadratic_eq_zero_iff (lam v) ((d : ℂ) - 1) (μp v)).mpr (Or.inl rfl)
  have hquad_m : ∀ v : V, μm v ^ 2 - lam v * μm v + ((d : ℂ) - 1) = 0 := fun v ↦
    (complex_quadratic_eq_zero_iff (lam v) ((d : ℂ) - 1) (μm v)).mpr (Or.inr rfl)
  have heig : ∀ j, iharaMatrix G ℂ *ᵥ vecs j = μ j • vecs j := by
    rintro (v | v)
    · exact iharaMatrix_mulVec_sumElim_eigenvector G hreg (hAx v) (hquad_p v)
    · exact iharaMatrix_mulVec_sumElim_eigenvector G hreg (hAx v) (hquad_m v)
  have hdisc_ne : ∀ v : V, disc v ≠ 0 := fun v h0 ↦ by
    have hsq : lam v ^ 2 - 4 * ((d : ℂ) - 1) = 0 := by
      rw [← Complex.sq_sqrt (lam v ^ 2 - 4 * ((d : ℂ) - 1))]
      change disc v ^ 2 = 0
      simp [h0]
    have hlam : lam v = (G.adjEigenvalues (σ v) : ℂ) := by
      simp only [lam, SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, σ]
    rw [hlam] at hsq
    exact hsep (σ v) (sub_eq_zero.mp hsq)
  have hx_span : ∀ y : V → ℂ, y ∈ Submodule.span ℂ (Set.range xv) := by
    have hsingle : ∀ u : V, (Pi.single u (1 : ℂ) : V → ℂ) ∈ Submodule.span ℂ (Set.range xv) := by
      intro u
      let e_u : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single u (1 : ℝ))
      have hrepr := hA.eigenvectorBasis.sum_repr e_u
      have hsum : (Pi.single u (1 : ℂ) : V → ℂ) =
          ∑ v : V, ((hA.eigenvectorBasis.repr e_u v : ℝ) : ℂ) • xv v := by
        ext w
        have hw := congrArg (fun z : EuclideanSpace ℝ V ↦ (z w : ℂ)) hrepr
        simp only [e_u, Finset.sum_apply] at hw ⊢
        by_cases huw : u = w
        · subst huw; simpa [xv] using hw.symm
        · simpa [xv, Pi.single_apply, huw] using hw.symm
      rw [hsum]
      exact Submodule.sum_mem _ fun v _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
    intro y
    have hy : y = ∑ u : V, y u • (Pi.single u (1 : ℂ) : V → ℂ) := by
      ext w; simp [Finset.sum_apply, Pi.single_apply]
    rw [hy]
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (hsingle u)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range vecs) := by
    intro w _
    have h_inl : ∀ v : V, Sum.elim (xv v) (0 : V → ℂ) ∈ Submodule.span ℂ (Set.range vecs) := by
      intro v
      have hdiff : vecs (Sum.inl v) - vecs (Sum.inr v) =
          (μm v - μp v) • Sum.elim (xv v) (0 : V → ℂ) := by
        ext (a | a) <;> simp [vecs, μ, x, sub_eq_add_neg]; ring
      have hne : μm v - μp v ≠ 0 := by
        have : μm v - μp v = -disc v := by dsimp [μm, μp]; ring
        rw [this]; exact neg_ne_zero.mpr (hdisc_ne v)
      have hmem :
          (μm v - μp v) • Sum.elim (xv v) (0 : V → ℂ) ∈ Submodule.span ℂ (Set.range vecs) := by
        rw [← hdiff]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨Sum.inl v, rfl⟩)
          (Submodule.subset_span ⟨Sum.inr v, rfl⟩)
      simpa [hne] using Submodule.smul_mem _ (μm v - μp v)⁻¹ hmem
    have h_inr : ∀ v : V, Sum.elim (0 : V → ℂ) (xv v) ∈ Submodule.span ℂ (Set.range vecs) := by
      intro v
      have heq : vecs (Sum.inl v) + μp v • Sum.elim (xv v) (0 : V → ℂ) =
          Sum.elim (0 : V → ℂ) (xv v) := by
        ext (a | a) <;> simp [vecs, μ, x]
      rw [← heq]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨Sum.inl v, rfl⟩)
        (Submodule.smul_mem _ _ (h_inl v))
    let fL : (V → ℂ) →ₗ[ℂ] (V ⊕ V → ℂ) :=
      { toFun := fun z ↦ Sum.elim z 0
        map_add' := fun z₁ z₂ ↦ by ext (a | a) <;> simp
        map_smul' := fun c z ↦ by ext (a | a) <;> simp }
    let fR : (V → ℂ) →ₗ[ℂ] (V ⊕ V → ℂ) :=
      { toFun := fun z ↦ Sum.elim 0 z
        map_add' := fun z₁ z₂ ↦ by ext (a | a) <;> simp
        map_smul' := fun c z ↦ by ext (a | a) <;> simp }
    have hw_split : w = fL (w ∘ Sum.inl) + fR (w ∘ Sum.inr) := by
      ext (a | a) <;> simp [fL, fR]
    have hL : fL (w ∘ Sum.inl) ∈ Submodule.span ℂ (Set.range vecs) := by
      have hmem := Submodule.apply_mem_span_image_of_mem_span fL (hx_span (w ∘ Sum.inl))
      refine Submodule.span_le.mpr ?_ hmem
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact h_inl v
    have hR : fR (w ∘ Sum.inr) ∈ Submodule.span ℂ (Set.range vecs) := by
      have hmem := Submodule.apply_mem_span_image_of_mem_span fR (hx_span (w ∘ Sum.inr))
      refine Submodule.span_le.mpr ?_ hmem
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact h_inr v
    rw [hw_split]; exact Submodule.add_mem _ hL hR
  have hcard : Fintype.card (V ⊕ V) = Module.finrank ℂ (V ⊕ V → ℂ) := by simp
  let b := basisOfTopLeSpanOfCardEqFinrank vecs hspan hcard
  exact ⟨b, μ, x, fun j ↦ coe_basisOfTopLeSpanOfCardEqFinrank vecs hspan hcard ▸ rfl, fun j ↦ by
    rw [coe_basisOfTopLeSpanOfCardEqFinrank vecs hspan hcard]; exact heig j⟩

/-- **Remark 7**: when `G` is `d`-regular and `∀ i, (G.adjEigenvalues i : ℂ) ^ 2 ≠ 4 * (d - 1)`,
`(iharaMatrix G ℂ).toLin'` is semisimple (diagonalizable). -/
theorem isSemisimple_iharaMatrix_complex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hsep : ∀ i : Fin (Fintype.card V), (G.adjEigenvalues i : ℂ) ^ 2 ≠ 4 * ((d : ℂ) - 1)) :
    Module.End.IsSemisimple (iharaMatrix G ℂ).toLin' := by
  obtain ⟨b, μ, _, _, heig⟩ := exists_eigenvectorBasis_iharaMatrix_complex G hreg hsep
  refine TauCeti.isSemisimple_of_iSup_eigenspace_eq_top ?_
  refine top_le_iff.mp ?_
  rw [← b.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine SetLike.mem_coe.mpr (Submodule.mem_iSup_of_mem (μ j) ?_)
  rw [Module.End.mem_eigenspace_iff]
  simpa [Matrix.toLin'_apply] using heig j

/-- **Remark 7**: for any `d`-regular finite graph `G` with `2 ≤ d`, the map
`μ ↦ μ + ((d : ℂ) - 1) / μ` sends `spectrum ℂ (iharaMatrix G ℂ)` onto
`spectrum ℂ (G.adjMatrix ℂ)` (and `0 ∉ spectrum ℂ (iharaMatrix G ℂ)`). -/
theorem image_iharaMatrix_spectrum_complex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) :
    (∀ μ ∈ spectrum ℂ (iharaMatrix G ℂ), μ ≠ 0) ∧
      (fun μ : ℂ ↦ μ + ((d : ℂ) - 1) / μ) '' spectrum ℂ (iharaMatrix G ℂ) =
        spectrum ℂ (G.adjMatrix ℂ) := by
  have hd1 : (d : ℂ) - 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcharA : (G.adjMatrix ℂ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (G.adjEigenvalues i : ℂ)) := by
    rw [← map_ofRealHom_adjMatrix, Matrix.charpoly_map, G.charpoly_adjMatrix_real_eq_prod,
      Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; simp
  have hspecA : ∀ lam : ℂ, lam ∈ spectrum ℂ (G.adjMatrix ℂ) ↔
      ∃ i : Fin (Fintype.card V), lam = (G.adjEigenvalues i : ℂ) := fun lam ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hcharA,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have hspecK : ∀ μ : ℂ, μ ∈ spectrum ℂ (iharaMatrix G ℂ) ↔
      ∃ i : Fin (Fintype.card V), μ ^ 2 - (G.adjEigenvalues i : ℂ) * μ + ((d : ℂ) - 1) = 0 :=
    fun μ ↦ by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
        charpoly_iharaMatrix_complex_of_isRegularOfDegree G hreg, Polynomial.eval_prod,
        Finset.prod_eq_zero_iff]
      simp
  have hnonzero : ∀ μ ∈ spectrum ℂ (iharaMatrix G ℂ), μ ≠ 0 := by
    intro μ hμ h0
    obtain ⟨i, hi⟩ := (hspecK μ).mp hμ
    rw [h0] at hi
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self,
      zero_add] at hi
    exact hd1 hi
  refine ⟨hnonzero, Set.ext fun lam ↦ ?_⟩
  rw [Set.mem_image, hspecA]
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    obtain ⟨i, hi⟩ := (hspecK μ).mp hμ
    have hμ0 := hnonzero μ hμ
    refine ⟨i, ?_⟩
    field_simp [hμ0]; linear_combination hi
  · rintro ⟨i, rfl⟩
    set l : ℂ := (G.adjEigenvalues i : ℂ)
    set μ : ℂ := (l + Complex.sqrt (l ^ 2 - 4 * ((d : ℂ) - 1))) / 2
    have hμK : μ ∈ spectrum ℂ (iharaMatrix G ℂ) :=
      (hspecK μ).mpr ⟨i, (complex_quadratic_eq_zero_iff l ((d : ℂ) - 1) μ).mpr (Or.inl rfl)⟩
    have hμ0 : μ ≠ 0 := hnonzero μ hμK
    have hquad : μ ^ 2 - l * μ + ((d : ℂ) - 1) = 0 :=
      (complex_quadratic_eq_zero_iff l ((d : ℂ) - 1) μ).mpr (Or.inl rfl)
    refine ⟨μ, hμK, ?_⟩
    field_simp [hμ0]; linear_combination hquad

/-- **Remark 7 counterexample (`draft.tex:648-660`)**: Remark 7 states that `iharaMatrix G ℂ` is
diagonalizable for every `d`-regular graph with `d ≥ 2`, omitting `λ_i ^ 2 ≠ 4 * (d - 1)`.
On `cycleGraph 3` (`2`-regular and connected), `iharaMatrix (cycleGraph 3) ℂ` has a `2 × 2`
Jordan block at `μ = 1` and is not semisimple. -/
theorem erratum_not_isSemisimple_iharaMatrix_cycleGraph_three :
    (cycleGraph 3).Connected ∧ (cycleGraph 3).IsRegularOfDegree 2 ∧
      ¬ Module.End.IsSemisimple (iharaMatrix (cycleGraph 3) ℂ).toLin' := by
  have hconn : (cycleGraph 3).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
  have hreg : (cycleGraph 3).IsRegularOfDegree 2 := by
    intro v; fin_cases v <;> decide
  refine ⟨hconn, hreg, fun hs ↦ ?_⟩
  let K : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := iharaMatrix (cycleGraph 3) ℂ
  let T : Module.End ℂ (Fin 3 ⊕ Fin 3 → ℂ) := K.toLin'
  let v : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim 0 (fun _ ↦ 1)
  let w : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hA1 : (cycleGraph 3).adjMatrix ℂ *ᵥ (fun _ : Fin 3 ↦ (1 : ℂ)) =
      (2 : ℂ) • (fun _ : Fin 3 ↦ (1 : ℂ)) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_three]
    have hC3 : ∀ a b : Fin 3, (cycleGraph 3).Adj a b ↔ b = a - 1 ∨ b = a + 1 :=
      cycleGraph_adj_iff_eq_sub_or_add (n := 3) (by decide)
    fin_cases i <;> simp [hC3, Fin.ext_iff] <;> norm_num
  have hKv : (K - 1) *ᵥ v = w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have hKmul := iharaMatrix_mulVec_sumElim (cycleGraph 3) (0 : Fin 3 → ℂ) (fun _ ↦ (1 : ℂ))
    rw [Matrix.mulVec_zero, zero_add, degMatrix_sub_one_of_isRegularOfDegree _ ℂ hreg] at hKmul
    change K *ᵥ v - v = w
    rw [hKmul]
    ext (i | i)
    · simp [v, w, Matrix.smul_mulVec, Matrix.one_mulVec]; norm_num
    · simp [v, w]
  have hKw : (K - 1) *ᵥ w = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have hKmul := iharaMatrix_mulVec_sumElim (cycleGraph 3)
      (fun _ : Fin 3 ↦ (1 : ℂ)) (fun _ : Fin 3 ↦ (-1 : ℂ))
    rw [hA1, degMatrix_sub_one_of_isRegularOfDegree _ ℂ hreg] at hKmul
    change K *ᵥ w - w = 0
    rw [hKmul]
    ext (i | i)
    · simp [w, Matrix.smul_mulVec, Matrix.one_mulVec]
    · simp [w]
  let p : Submodule ℂ (Fin 3 ⊕ Fin 3 → ℂ) := LinearMap.ker (T - 1)
  have hp_inv : p ∈ T.invtSubmodule := by
    intro x hx
    change T x ∈ p
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self] at hx ⊢
    have hTx : T x = x := sub_eq_zero.mp hx
    rw [hTx]
    exact sub_eq_zero.mpr hTx
  obtain ⟨q, hq_inv, hcompl⟩ := Module.End.isSemisimple_iff.mp hs p hp_inv
  have hv_mem : v ∈ p ⊔ q := hcompl.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hv_mem
  have hTv_in_q : (T - 1) v ∈ q := by
    have hTx : (T - 1) x = 0 := LinearMap.mem_ker.mp hx
    rw [← hxy, map_add, hTx, zero_add, LinearMap.sub_apply, one_apply_eq_self]
    exact q.sub_mem (hq_inv hy) hy
  have hT_eq : ∀ z : Fin 3 ⊕ Fin 3 → ℂ, (T - 1) z = (K - 1) *ᵥ z := fun z ↦ by
    simp [T, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hTv_in_p : (T - 1) v ∈ p := by
    rw [LinearMap.mem_ker, hT_eq, hT_eq, hKv, hKw]
  have hTv_zero : (T - 1) v = 0 := by
    have hmem : (T - 1) v ∈ p ⊓ q := ⟨hTv_in_p, hTv_in_q⟩
    rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
  rw [hT_eq, hKv] at hTv_zero
  have h0 := congrFun hTv_zero (Sum.inl 0)
  simp [w] at h0

/-- **Remark 7 counterexample (no eigenvector basis on `C₃`)**: `iharaMatrix (cycleGraph 3) ℂ`
does not admit an eigenvector basis over `ℂ`. -/
theorem erratum_not_exists_eigenvectorBasis_iharaMatrix_cycleGraph_three :
    ¬ ∃ (b : Module.Basis (Fin 3 ⊕ Fin 3) ℂ (Fin 3 ⊕ Fin 3 → ℂ)) (μ : Fin 3 ⊕ Fin 3 → ℂ),
        ∀ j, iharaMatrix (cycleGraph 3) ℂ *ᵥ b j = μ j • b j := by
  rintro ⟨b, μ, heig⟩
  refine erratum_not_isSemisimple_iharaMatrix_cycleGraph_three.2.2 ?_
  refine TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (top_le_iff.mp ?_)
  rw [← b.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine SetLike.mem_coe.mpr (Submodule.mem_iSup_of_mem (μ j) ?_)
  rw [Module.End.mem_eigenspace_iff]
  simpa [Matrix.toLin'_apply] using heig j

end Remark7

end Papers.arxiv_2011_09385
