module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Komatsu, Norio Konno, Iwao Sato, "A
   Characteristic Polynomial for The Transition Probability Matrix of A Correlated Random Walk
   on A Graph", arXiv:2012.09619, https://arxiv.org/abs/2012.09619v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.GroverSpectrum
public import PaperLib.Combinatorics.SpectralGraph.GroverWalk
public import Papers.arxiv_2012_09619.WeightedZeta

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The Grover Walk and Grover-Induced Correlated Random Walk on a Graph

Formalizes Sections 3 and 4 of Komatsu, Konno, and Sato (`arXiv:2012.09619`), building on the
canonical Grover matrix `SimpleGraph.groverMatrix` and symmetric normalized adjacency matrix
`SimpleGraph.symNormAdjMatrix` together with the weighted zeta determinant formula from
`Papers.arxiv_2012_09619.WeightedZeta`:

1. The simple random walk transition matrix `srwMatrix` (`T(G)`), its row-stochasticity, similarity
   to `G.symNormAdjMatrix`, equality of characteristic polynomials over `ℝ` and `ℂ`, and reality
   and `[-1, 1]` spectral bounds for its complex eigenvalues.
2. Konno–Sato's characteristic polynomial formula for the Grover matrix (`thm_konno_sato_cleared`,
   `thm_konno_sato`, and the tree-inclusive `thm_konno_sato_zpow`).
3. Emms–Hancock–Severini–Wilson's spectral correspondence between the Grover matrix and the simple
   random walk matrix (`cor_emms_hancock_severini_wilson_roots` and
   `cor_emms_hancock_severini_wilson_spec`).
4. The Grover-induced correlated random walk (CRW) transition matrix `groverCRWMatrix` (`P`), its
   entrywise identity `P_{ef} = |U_{ef}|^2`, nonnegativity, column-stochasticity, reflection matrix
   `groverCRWReflectMatrix` (`R`) with corrected factorization `P = R * J₀`, weighted-zeta
   representation `P = M(θ)ᵀ`, vertex matrices `crwAdjMatrix` (`A_CRW`) and `crwDegMatrix`
   (`D_CRW`), and the CRW determinant formula (`thm_groverCRW_det` and `thm_groverCRW_det_cleared`).

## Main declarations

- `Papers.arxiv_2012_09619.srwMatrix`,
  `Papers.arxiv_2012_09619.sum_srwMatrix_row`,
  `Papers.arxiv_2012_09619.srwMatrix_similar_symNormAdjMatrix`,
  `Papers.arxiv_2012_09619.charpoly_srwMatrix_real`,
  `Papers.arxiv_2012_09619.charpoly_srwMatrix_complex`,
  `Papers.arxiv_2012_09619.srwMatrix_complex_eigenvalue_real_and_abs_le_one`.
- `Papers.arxiv_2012_09619.thm_konno_sato_cleared`,
  `Papers.arxiv_2012_09619.thm_konno_sato`,
  `Papers.arxiv_2012_09619.thm_konno_sato_zpow`.
- `Papers.arxiv_2012_09619.cor_emms_hancock_severini_wilson_roots`,
  `Papers.arxiv_2012_09619.cor_emms_hancock_severini_wilson_spec`.
- `Papers.arxiv_2012_09619.groverCRWMatrix`,
  `Papers.arxiv_2012_09619.groverCRWMatrix_eq_normSq_groverMatrix`,
  `Papers.arxiv_2012_09619.sum_groverCRWMatrix_col`,
  `Papers.arxiv_2012_09619.groverCRWReflectMatrix`,
  `Papers.arxiv_2012_09619.groverCRWMatrix_eq_reflect_mul_dartReversal`,
  `Papers.arxiv_2012_09619.groverCRWTau`, `Papers.arxiv_2012_09619.groverCRWMu`,
  `Papers.arxiv_2012_09619.groverCRWMatrix_eq_transpose_weightedZetaMatrix`,
  `Papers.arxiv_2012_09619.crwAdjMatrix`, `Papers.arxiv_2012_09619.crwDegMatrix`,
  `Papers.arxiv_2012_09619.thm_groverCRW_det`,
  `Papers.arxiv_2012_09619.thm_groverCRW_det_cleared`.

## Source correspondence

Corresponds to Sections 3 and 4 of `main.tex` (`arXiv:2012.09619`):
- Section 3 (`\section{The Grover walk on a graph}`): `srwMatrix`, Theorem 3 (`thm_konno_sato`,
  `thm_konno_sato_cleared`, `thm_konno_sato_zpow`), and Corollary 1
  (`cor_emms_hancock_severini_wilson_roots`, `cor_emms_hancock_severini_wilson_spec`).
- Section 4 (`\section{A correlated random walk on a graph}`): `groverCRWMatrix`,
  `groverCRWReflectMatrix`, `groverCRWMatrix_eq_reflect_mul_dartReversal`, `groverCRWTau`,
  `groverCRWMu`, `crwAdjMatrix`, `crwDegMatrix`, and Theorem 4 (`thm_groverCRW_det`,
  `thm_groverCRW_det_cleared`).

## Formalization Notes

In Section 4 of `arXiv:2012.09619`, the matrix factorization is printed as `P = J₀ R`, which has
reversed factor order (`J₀ R = Pᵀ`); the correct identity proved here is `P = R J₀`
(`groverCRWMatrix_eq_reflect_mul_dartReversal`). Theorem 3 and Corollary 1 require `|V| ≤ |E(G)|`
for nonnegative integer exponents `|E(G)| - |V|` (trees satisfy `|E(G)| = |V| - 1` and are covered
by `thm_konno_sato_cleared` and `thm_konno_sato_zpow`).

All results use only standard Lean axioms.
-/

public section

open Finset Matrix Polynomial SimpleGraph

namespace Papers.arxiv_2012_09619

/-! ### 1. Simple Random Walk Matrix and Spectral Correspondence with `symNormAdjMatrix` -/

section SimpleRandomWalk

variable {V : Type*} (G : SimpleGraph V)

/-- The simple random walk transition matrix `T(G)` over a field `K`, with `(u, v)` entry
`(G.degree u : K)⁻¹` when `G.Adj u v` and `0` otherwise. -/
def srwMatrix [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K] : Matrix V V K :=
  Matrix.of fun u v ↦ if G.Adj u v then (G.degree u : K)⁻¹ else 0

/-- Definitional expansion of `srwMatrix`. -/
theorem srwMatrix_def [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K] :
    srwMatrix G K = Matrix.of fun u v ↦ if G.Adj u v then (G.degree u : K)⁻¹ else 0 := by
  rfl

/-- Entrywise formula for `srwMatrix`. -/
@[simp, grind =]
theorem srwMatrix_apply [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K] (u v : V) :
    srwMatrix G K u v = if G.Adj u v then (G.degree u : K)⁻¹ else 0 := by
  rfl

/-- Entrywise cast of `srwMatrix G ℝ` to `ℂ` yields `srwMatrix G ℂ`. -/
theorem srwMatrix_map_ofReal [Fintype V] [DecidableRel G.Adj] :
    (srwMatrix G ℝ).map Complex.ofRealHom = srwMatrix G ℂ := by
  ext u v
  simp only [Matrix.map_apply, srwMatrix_apply]
  split_ifs <;> simp

/-- Row-stochasticity of `srwMatrix G K` at a vertex `v` whose degree is nonzero in `K`. -/
theorem sum_srwMatrix_row_of_ne_zero [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K]
    (v : V) (hdeg : (G.degree v : K) ≠ 0) :
    ∑ w : V, srwMatrix G K v w = 1 := by
  have hsum :
      (∑ w : V, srwMatrix G K v w) =
        ∑ _w ∈ G.neighborFinset v, (G.degree v : K)⁻¹ := by
    simp only [srwMatrix_apply]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext w
    simp [G.mem_neighborFinset]
  rw [hsum, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
    mul_inv_cancel₀ hdeg]

/-- Row-stochasticity of `srwMatrix G K` in characteristic zero when every vertex has positive
degree. -/
theorem sum_srwMatrix_row [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K] [CharZero K]
    (hdeg : ∀ v : V, 0 < G.degree v) (v : V) :
    ∑ w : V, srwMatrix G K v w = 1 :=
  sum_srwMatrix_row_of_ne_zero G K v (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg v)))

/-- Left-multiplication by the degree matrix clears the denominators of `srwMatrix`:
`D_G * T(G) = A(G)` whenever every vertex degree is nonzero in `K`. -/
theorem degMatrix_mul_srwMatrix [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (K : Type*)
    [Field K] (hdeg : ∀ v : V, (G.degree v : K) ≠ 0) :
    degMatrix G K * srwMatrix G K = G.adjMatrix K := by
  ext u v
  rw [degMatrix_def, Matrix.diagonal_mul, srwMatrix_apply, SimpleGraph.adjMatrix_apply]
  split_ifs with huv
  · exact mul_inv_cancel₀ (hdeg u)
  · simp

private lemma degree_eq_of_eq {V : Type*} (G : SimpleGraph V) {u v : V}
    (i₁ : Fintype (G.neighborSet u)) (i₂ : Fintype (G.neighborSet v)) (h : u = v) :
    @SimpleGraph.degree V G u i₁ = @SimpleGraph.degree V G v i₂ := by
  subst h
  congr 1
  exact Subsingleton.elim _ _

/-- Similarity between `srwMatrix G ℝ` and `G.symNormAdjMatrix` via the diagonal matrix of
square roots of vertex degrees when all vertex degrees are positive. -/
theorem srwMatrix_similar_symNormAdjMatrix [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    Matrix.diagonal (fun v ↦ Real.sqrt (G.degree v)) * srwMatrix G ℝ *
        Matrix.diagonal (fun v ↦ (Real.sqrt (G.degree v))⁻¹) =
      G.symNormAdjMatrix := by
  ext u v
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, srwMatrix_apply, G.symNormAdjMatrix_apply]
  split_ifs with huv
  · have hdu_pos : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr (hdeg u)
    have hsq_u : Real.sqrt (G.degree u) * Real.sqrt (G.degree u) = (G.degree u : ℝ) :=
      Real.mul_self_sqrt hdu_pos.le
    have hsqrt_ne : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr hdu_pos).ne'
    have hmul :
        Real.sqrt (G.degree u) * (G.degree u : ℝ)⁻¹ * (Real.sqrt (G.degree v))⁻¹ =
          (Real.sqrt (G.degree u) * Real.sqrt (G.degree v))⁻¹ := by
      calc Real.sqrt (G.degree u) * (G.degree u : ℝ)⁻¹ * (Real.sqrt (G.degree v))⁻¹
          = Real.sqrt (G.degree u) * (Real.sqrt (G.degree u) * Real.sqrt (G.degree u))⁻¹ *
              (Real.sqrt (G.degree v))⁻¹ := by rw [hsq_u]
        _ = (Real.sqrt (G.degree u) * Real.sqrt (G.degree v))⁻¹ := by
              rw [mul_inv]
              field_simp [hsqrt_ne]
    convert hmul
  · simp

private theorem ringHom_map_charpoly {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix n n R) :
    (M.map φ).charpoly = M.charpoly.map φ := by
  rw [Matrix.charpoly, Matrix.charpoly, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
    Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_C]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- When every vertex has positive degree, `srwMatrix G ℝ` and `G.symNormAdjMatrix` have the same
characteristic polynomial. -/
theorem charpoly_srwMatrix_real [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    (srwMatrix G ℝ).charpoly = G.symNormAdjMatrix.charpoly := by
  let S : Matrix V V ℝ := Matrix.diagonal fun v ↦ Real.sqrt (G.degree v)
  let Sinv : Matrix V V ℝ := Matrix.diagonal fun v ↦ (Real.sqrt (G.degree v))⁻¹
  have hSinvS : Sinv * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with v
    have hne : Real.sqrt (G.degree v) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
    exact inv_mul_cancel₀ hne
  have hsim : S * srwMatrix G ℝ * Sinv = G.symNormAdjMatrix :=
    srwMatrix_similar_symNormAdjMatrix G hdeg
  calc (srwMatrix G ℝ).charpoly = (1 * srwMatrix G ℝ).charpoly := by rw [Matrix.one_mul]
    _ = ((Sinv * S) * srwMatrix G ℝ).charpoly := by rw [hSinvS]
    _ = (Sinv * (S * srwMatrix G ℝ)).charpoly := by rw [Matrix.mul_assoc]
    _ = ((S * srwMatrix G ℝ) * Sinv).charpoly := Matrix.charpoly_mul_comm Sinv (S * srwMatrix G ℝ)
    _ = G.symNormAdjMatrix.charpoly := by rw [hsim]

/-- When every vertex has positive degree, `(srwMatrix G ℂ).charpoly` equals the characteristic
polynomial of `G.symNormAdjMatrix.map Complex.ofRealHom`. -/
theorem charpoly_srwMatrix_complex [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    (srwMatrix G ℂ).charpoly = (G.symNormAdjMatrix.map Complex.ofRealHom).charpoly := by
  rw [← srwMatrix_map_ofReal, ringHom_map_charpoly, charpoly_srwMatrix_real G hdeg,
    ← ringHom_map_charpoly]

/-- Every real eigenvalue of `srwMatrix G ℝ` lies in `[-1, 1]` when every vertex has positive
degree. -/
theorem abs_le_one_of_mem_roots_charpoly_srwMatrix_real [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) {t : ℝ}
    (ht : t ∈ (srwMatrix G ℝ).charpoly.roots) :
    |t| ≤ 1 := by
  rw [charpoly_srwMatrix_real G hdeg] at ht
  exact G.abs_le_one_of_mem_roots_charpoly_symNormAdjMatrix ht

private theorem charpoly_srwMatrix_real_eq_prod [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    (srwMatrix G ℝ).charpoly =
      ((srwMatrix G ℝ).charpoly.roots.map fun t : ℝ ↦ Polynomial.X - Polynomial.C t).prod := by
  rw [charpoly_srwMatrix_real G hdeg]
  have hcp := G.isHermitian_symNormAdjMatrix.charpoly_eq
  have hroots : G.symNormAdjMatrix.charpoly.roots =
      Finset.univ.val.map G.isHermitian_symNormAdjMatrix.eigenvalues := by
    rw [hcp, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  rw [hroots, Multiset.map_map, Function.comp_def, hcp]
  rfl

private theorem charpoly_srwMatrix_complex_eq_prod [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    (srwMatrix G ℂ).charpoly =
      ((srwMatrix G ℝ).charpoly.roots.map fun t : ℝ ↦
        Polynomial.X - Polynomial.C (t : ℂ)).prod := by
  conv_lhs =>
    rw [← srwMatrix_map_ofReal, ringHom_map_charpoly, charpoly_srwMatrix_real_eq_prod G hdeg,
      Polynomial.map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun t _ ↦ ?_
  simp

/-- The complex root multiset of `(srwMatrix G ℂ).charpoly` is the image under `Complex.ofReal`
of the real root multiset of `(srwMatrix G ℝ).charpoly`. -/
theorem roots_charpoly_srwMatrix_complex [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    (srwMatrix G ℂ).charpoly.roots = (srwMatrix G ℝ).charpoly.roots.map Complex.ofReal := by
  have hcp := charpoly_srwMatrix_complex_eq_prod G hdeg
  rw [hcp]
  have hne : (0 : Polynomial ℂ) ∉ ((srwMatrix G ℝ).charpoly.roots.map fun t : ℝ ↦
      Polynomial.X - Polynomial.C (t : ℂ)) := by
    intro hp
    rcases Multiset.mem_map.mp hp with ⟨t, _, ht⟩
    exact Polynomial.X_sub_C_ne_zero (t : ℂ) ht
  rw [Polynomial.roots_multiset_prod _ hne, Multiset.bind_map]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

/-- Every complex eigenvalue of `srwMatrix G ℂ` is real and lies in `[-1, 1]` when every vertex
has positive degree. -/
theorem srwMatrix_complex_eigenvalue_real_and_abs_le_one [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) {z : ℂ}
    (hz : z ∈ (srwMatrix G ℂ).charpoly.roots) :
    z.im = 0 ∧ |z.re| ≤ 1 := by
  rw [roots_charpoly_srwMatrix_complex G hdeg] at hz
  rcases Multiset.mem_map.mp hz with ⟨t, ht, rfl⟩
  exact ⟨Complex.ofReal_im t,
    by simpa using abs_le_one_of_mem_roots_charpoly_srwMatrix_real G hdeg ht⟩

end SimpleRandomWalk

/-! ### 2. Konno–Sato Formula (Theorem 3) and Spectral Corollary (Corollary 1) -/

section KonnoSato

variable {V : Type*} (G : SimpleGraph V)

private theorem card_darts_fst_eq_deg [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun e : G.Dart ↦ e.fst = v).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun a _ ↦ a.snd) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
    (fun w hw ↦ ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩, by simp, rfl⟩)
  · rw [Finset.mem_filter] at ha
    rw [G.mem_neighborFinset, ← ha.2]
    exact a.adj
  · rw [Finset.mem_filter] at ha₁ ha₂
    exact Dart.ext _ _ (Prod.ext (ha₁.2.trans ha₂.2.symm) h)

/-- Representation of the complex Grover matrix as the transpose of a generalized weighted zeta
matrix with `τ(e) = 2 / d_{o(e)}` and `μ(e) = 1`. -/
theorem groverMatrix_eq_transpose_weightedZetaMatrix [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.groverMatrix =
      (weightedZetaMatrix G (fun e : G.Dart ↦ 2 / (G.degree e.fst : ℂ))
        (fun _ : G.Dart ↦ (1 : ℂ)))ᵀ := by
  ext a b
  rw [G.groverMatrix_apply_eq_ite, Matrix.transpose_apply, weightedZetaMatrix_apply]
  by_cases hab : a = b.symm
  · subst hab
    have hsnd : b.symm.fst = b.snd := rfl
    simp only [hsnd, ↓reduceIte]
    congr 4
  · by_cases hba : b.snd = a.fst
    · simp only [hab, hba, ↓reduceIte, sub_zero]
      congr 2
      exact congrArg Nat.cast (degree_eq_of_eq G _ _ hba)
    · simp [hab, hba]

private theorem eval_charpoly_eq_det {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (x : R) :
    M.charpoly.eval x = (x • (1 : Matrix n n R) - M).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private theorem thm_konno_sato_cleared_of_ne [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} (h0 : lam ≠ 0) (hsq : lam ^ 2 ≠ 1) :
    (lam ^ 2 - 1) ^ Fintype.card V * (lam • (1 : Matrix G.Dart G.Dart ℂ) - G.groverMatrix).det =
      (lam ^ 2 - 1) ^ G.edgeFinset.card *
        ((lam ^ 2 + 1) • (1 : Matrix V V ℂ) - (2 * lam) • srwMatrix G ℂ).det := by
  let u : ℂ := lam⁻¹
  let τ : G.Dart → ℂ := fun e ↦ 2 / (G.degree e.fst : ℂ)
  let μ : G.Dart → ℂ := fun _ ↦ 1
  have hu_one : 1 - u ^ 2 ≠ 0 := by
    intro h
    apply hsq
    have h1 : lam ^ 2 * (1 - u ^ 2) = lam ^ 2 - 1 := by
      simp only [u]
      field_simp [h0]
    rw [h, mul_zero] at h1
    exact sub_eq_zero.mp h1.symm
  have hu : ∀ e : G.Dart, 1 - u ^ 2 * μ e * μ e.symm ≠ 0 := by
    intro _
    simpa [μ] using hu_one
  have hscale : lam • (1 : Matrix G.Dart G.Dart ℂ) - G.groverMatrix =
      lam • (1 - u • G.groverMatrix) := by
    rw [smul_sub, smul_smul]
    simp [u, mul_inv_cancel₀ h0]
  have hdet_U : (lam • (1 : Matrix G.Dart G.Dart ℂ) - G.groverMatrix).det =
      lam ^ (2 * G.edgeFinset.card) * (1 - u • weightedZetaMatrix G τ μ).det := by
    rw [hscale, Matrix.det_smul, G.dart_card_eq_twice_card_edges,
      groverMatrix_eq_transpose_weightedZetaMatrix G]
    have htr : (1 - u • (weightedZetaMatrix G τ μ)ᵀ).det =
        (1 - u • weightedZetaMatrix G τ μ).det := by
      rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_smul, Matrix.transpose_transpose]
    rw [htr]
  have hA : weightedZetaAdjMatrix G τ μ u = (2 / (1 - u ^ 2)) • srwMatrix G ℂ := by
    ext v w
    simp only [weightedZetaAdjMatrix_apply, Matrix.smul_apply, srwMatrix_apply, smul_eq_mul,
      τ, μ, mul_one]
    split_ifs with hvw
    · ring
    · simp
  have hD : weightedZetaDegMatrix G τ μ u = (2 / (1 - u ^ 2)) • (1 : Matrix V V ℂ) := by
    ext v w
    by_cases hvw : v = w
    · subst hvw
      have hdv : (G.degree v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg v))
      simp only [weightedZetaDegMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ↓reduceIte, τ, μ, mul_one]
      have hconst :
          (∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.fst = v),
            2 / (G.degree e.fst : ℂ) / (1 - u ^ 2)) =
            ∑ _e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.fst = v),
              2 / (G.degree v : ℂ) / (1 - u ^ 2) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [(Finset.mem_filter.mp he).2]
      rw [hconst, Finset.sum_const, card_darts_fst_eq_deg G v, nsmul_eq_mul]
      field_simp [hdv, hu_one]
    · simp [weightedZetaDegMatrix_apply, hvw]
  have hP : edgeSymmProd G (fun e ↦ 1 - u ^ 2 * μ e * μ e.symm) =
      (1 - u ^ 2) ^ G.edgeFinset.card := by
    simpa [μ, mul_one] using edgeSymmProd_const G (1 - u ^ 2)
  have hmat :
      (lam ^ 2 - 1) • (1 - u • weightedZetaAdjMatrix G τ μ u +
          u ^ 2 • weightedZetaDegMatrix G τ μ u) =
        (lam ^ 2 + 1) • (1 : Matrix V V ℂ) - (2 * lam) • srwMatrix G ℂ := by
    rw [hA, hD]
    have hlam_u : lam ^ 2 - 1 = lam ^ 2 * (1 - u ^ 2) := by
      simp only [u]
      field_simp [h0]
    ext v w
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [hlam_u]
    have hu_lam : lam ^ 2 * u ^ 2 = 1 := by
      simp only [u]
      field_simp [h0]
    have hu_lam1 : lam ^ 2 * u = lam := by
      simp only [u]
      field_simp [h0]
    by_cases hvw : v = w
    · subst hvw
      simp only [↓reduceIte, mul_one]
      field_simp [hu_one, h0]
      simp only [u]
      field_simp [h0]
      ring
    · simp only [hvw, ↓reduceIte, mul_zero, add_zero]
      field_simp [hu_one, h0]
      simp only [u]
      field_simp [h0]
      ring
  have hdet_wz := thm_weightedZeta_det G τ μ u hu
  rw [hP] at hdet_wz
  have hpow_m : lam ^ (2 * G.edgeFinset.card) * (1 - u ^ 2) ^ G.edgeFinset.card =
      (lam ^ 2 - 1) ^ G.edgeFinset.card := by
    rw [pow_mul, ← mul_pow]
    congr 1
    simp only [u]
    field_simp [h0]
  calc (lam ^ 2 - 1) ^ Fintype.card V *
          (lam • (1 : Matrix G.Dart G.Dart ℂ) - G.groverMatrix).det
      = (lam ^ 2 - 1) ^ Fintype.card V *
          (lam ^ (2 * G.edgeFinset.card) *
            ((1 - u ^ 2) ^ G.edgeFinset.card *
              (1 - u • weightedZetaAdjMatrix G τ μ u +
                u ^ 2 • weightedZetaDegMatrix G τ μ u).det)) := by
        rw [hdet_U, hdet_wz]
    _ = (lam ^ (2 * G.edgeFinset.card) * (1 - u ^ 2) ^ G.edgeFinset.card) *
          ((lam ^ 2 - 1) ^ Fintype.card V *
            (1 - u • weightedZetaAdjMatrix G τ μ u +
              u ^ 2 • weightedZetaDegMatrix G τ μ u).det) := by ring
    _ = (lam ^ 2 - 1) ^ G.edgeFinset.card *
          ((lam ^ 2 - 1) • (1 - u • weightedZetaAdjMatrix G τ μ u +
            u ^ 2 • weightedZetaDegMatrix G τ μ u)).det := by
        rw [hpow_m, Matrix.det_smul]
    _ = (lam ^ 2 - 1) ^ G.edgeFinset.card *
          ((lam ^ 2 + 1) • (1 : Matrix V V ℂ) - (2 * lam) • srwMatrix G ℂ).det := by
        rw [hmat]

private theorem eval_srw_pencil_det [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (lam : ℂ) :
    Polynomial.eval lam
        (((Polynomial.X ^ 2 + 1 : Polynomial ℂ) • (1 : Matrix V V (Polynomial ℂ))) -
          ((2 * Polynomial.X : Polynomial ℂ) • (srwMatrix G ℂ).map Polynomial.C)).det =
      ((lam ^ 2 + 1) • (1 : Matrix V V ℂ) - (2 * lam) • srwMatrix G ℂ).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext v w
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_C]
  split_ifs <;> simp

private theorem poly_konno_sato_cleared [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    (Polynomial.X ^ 2 - 1 : Polynomial ℂ) ^ Fintype.card V * G.groverMatrix.charpoly =
      (Polynomial.X ^ 2 - 1 : Polynomial ℂ) ^ G.edgeFinset.card *
        (((Polynomial.X ^ 2 + 1 : Polynomial ℂ) • (1 : Matrix V V (Polynomial ℂ))) -
          ((2 * Polynomial.X : Polynomial ℂ) • (srwMatrix G ℂ).map Polynomial.C)).det := by
  let p : Polynomial ℂ :=
    (Polynomial.X ^ 2 - 1 : Polynomial ℂ) ^ Fintype.card V * G.groverMatrix.charpoly
  let q : Polynomial ℂ :=
    (Polynomial.X ^ 2 - 1 : Polynomial ℂ) ^ G.edgeFinset.card *
      (((Polynomial.X ^ 2 + 1 : Polynomial ℂ) • (1 : Matrix V V (Polynomial ℂ))) -
        ((2 * Polynomial.X : Polynomial ℂ) • (srwMatrix G ℂ).map Polynomial.C)).det
  have hev_p (lam : ℂ) : p.eval lam =
      (lam ^ 2 - 1) ^ Fintype.card V *
        (lam • (1 : Matrix G.Dart G.Dart ℂ) - G.groverMatrix).det := by
    simp [p, eval_charpoly_eq_det]
  have hev_q (lam : ℂ) : q.eval lam =
      (lam ^ 2 - 1) ^ G.edgeFinset.card *
        ((lam ^ 2 + 1) • (1 : Matrix V V ℂ) - (2 * lam) • srwMatrix G ℂ).det := by
    simp only [q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, eval_srw_pencil_det]
  have hsub : p - q = 0 := by
    by_contra hne
    have hfin : {z : ℂ | (p - q).IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hne
    have hinf : (Set.range (fun k : ℕ ↦ ((k + 2 : ℕ) : ℂ))).Infinite :=
      Set.infinite_range_of_injective (fun a b hab ↦ by
        have hnat : a + 2 = b + 2 := Nat.cast_injective hab
        omega)
    have hsub_set : Set.range (fun k : ℕ ↦ ((k + 2 : ℕ) : ℂ)) ⊆ {z : ℂ | (p - q).IsRoot z} := by
      rintro _ ⟨k, rfl⟩
      change (p - q).eval ((k + 2 : ℕ) : ℂ) = 0
      rw [Polynomial.eval_sub, sub_eq_zero, hev_p, hev_q]
      have h0 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsq : ((k + 2 : ℕ) : ℂ) ^ 2 ≠ 1 := by
        intro h
        have hnat : (k + 2) ^ 2 = 1 := by
          exact_mod_cast h
        have hge : 2 ≤ k + 2 := by omega
        have hk2 : 4 ≤ (k + 2) ^ 2 := by nlinarith
        omega
      exact thm_konno_sato_cleared_of_ne G hdeg h0 hsq
    exact hinf (hfin.subset hsub_set)
  exact sub_eq_zero.mp hsub

/-- **Denominator-Cleared Konno–Sato Formula (Theorem 3, polynomial form)**:
For any finite simple graph `G` with all vertex degrees positive and every `lam : ℂ`,
`(lam² - 1)^{|V|} * det (lam • I - U) = (lam² - 1)^{|E(G)|} * det ((lam² + 1) • I - 2 lam • T)`. -/
theorem thm_konno_sato_cleared [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (lam : ℂ) :
    (lam ^ 2 - 1) ^ Fintype.card V * (lam • (1 : Matrix G.Dart G.Dart ℂ) - G.groverMatrix).det =
      (lam ^ 2 - 1) ^ G.edgeFinset.card *
        ((lam ^ 2 + 1) • (1 : Matrix V V ℂ) - (2 * lam) • srwMatrix G ℂ).det := by
  have hpoly := congrArg (Polynomial.eval lam) (poly_konno_sato_cleared G hdeg)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, eval_charpoly_eq_det,
    eval_srw_pencil_det] at hpoly
  exact hpoly

private theorem poly_konno_sato [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (hcard : Fintype.card V ≤ G.edgeFinset.card) :
    G.groverMatrix.charpoly =
      (Polynomial.X ^ 2 - 1 : Polynomial ℂ) ^ (G.edgeFinset.card - Fintype.card V) *
        (((Polynomial.X ^ 2 + 1 : Polynomial ℂ) • (1 : Matrix V V (Polynomial ℂ))) -
          ((2 * Polynomial.X : Polynomial ℂ) • (srwMatrix G ℂ).map Polynomial.C)).det := by
  have hcl := poly_konno_sato_cleared G hdeg
  have hpow : (Polynomial.X ^ 2 - 1 : Polynomial ℂ) ^ G.edgeFinset.card =
      (Polynomial.X ^ 2 - 1 : Polynomial ℂ) ^ Fintype.card V *
        (Polynomial.X ^ 2 - 1 : Polynomial ℂ) ^ (G.edgeFinset.card - Fintype.card V) := by
    rw [← pow_add, Nat.add_sub_of_le hcard]
  rw [hpow, mul_assoc] at hcl
  have hne : (Polynomial.X ^ 2 - 1 : Polynomial ℂ) ^ Fintype.card V ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have h1 := congrArg (Polynomial.eval 0) h0
    simp at h1
  exact mul_left_cancel₀ hne hcl

private theorem det_srw_pencil_eq_div [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (lam : ℂ) :
    ((lam ^ 2 + 1) • (1 : Matrix V V ℂ) - (2 * lam) • srwMatrix G ℂ).det =
      ((lam ^ 2 + 1) • degMatrix G ℂ - (2 * lam) • G.adjMatrix ℂ).det /
        ∏ v : V, (G.degree v : ℂ) := by
  have hdeg_ne : ∀ v : V, (G.degree v : ℂ) ≠ 0 := fun v ↦
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg v))
  have hprod_ne : (∏ v : V, (G.degree v : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ hdeg_ne v
  have hmul :
      degMatrix G ℂ * ((lam ^ 2 + 1) • (1 : Matrix V V ℂ) - (2 * lam) • srwMatrix G ℂ) =
        (lam ^ 2 + 1) • degMatrix G ℂ - (2 * lam) • G.adjMatrix ℂ := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      degMatrix_mul_srwMatrix G ℂ hdeg_ne]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, degMatrix_def, Matrix.det_diagonal] at hdet
  rw [← degMatrix_def] at hdet
  exact (eq_div_iff_mul_eq hprod_ne).mpr (by rw [mul_comm, hdet])

/-- **Konno–Sato Characteristic Polynomial Formula (Theorem 3)**:
For any finite simple graph `G` with all vertex degrees positive and `|V| ≤ |E(G)|`, and every
`lam : ℂ`, both identities of Theorem 3 hold:
1. `det (lam • I - U) = (lam² - 1)^{|E| - |V|} * det ((lam² + 1) • I - 2 lam • T(G))`, and
2. `det (lam • I - U) = (lam² - 1)^{|E| - |V|} * det ((lam² + 1) • D - 2 lam • A(G)) / ∏ d_v`. -/
theorem thm_konno_sato [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (hcard : Fintype.card V ≤ G.edgeFinset.card) (lam : ℂ) :
    (lam • (1 : Matrix G.Dart G.Dart ℂ) - G.groverMatrix).det =
      (lam ^ 2 - 1) ^ (G.edgeFinset.card - Fintype.card V) *
        ((lam ^ 2 + 1) • (1 : Matrix V V ℂ) - (2 * lam) • srwMatrix G ℂ).det ∧
    (lam • (1 : Matrix G.Dart G.Dart ℂ) - G.groverMatrix).det =
      ((lam ^ 2 - 1) ^ (G.edgeFinset.card - Fintype.card V) *
        ((lam ^ 2 + 1) • degMatrix G ℂ - (2 * lam) • G.adjMatrix ℂ).det) /
        ∏ v : V, (G.degree v : ℂ) := by
  have h1 :
      (lam • (1 : Matrix G.Dart G.Dart ℂ) - G.groverMatrix).det =
        (lam ^ 2 - 1) ^ (G.edgeFinset.card - Fintype.card V) *
          ((lam ^ 2 + 1) • (1 : Matrix V V ℂ) - (2 * lam) • srwMatrix G ℂ).det := by
    have hpoly := congrArg (Polynomial.eval lam) (poly_konno_sato G hdeg hcard)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, eval_charpoly_eq_det,
      eval_srw_pencil_det] at hpoly
    exact hpoly
  refine ⟨h1, ?_⟩
  rw [h1, det_srw_pencil_eq_div G hdeg lam, mul_div_assoc']

/-- **Tree-Inclusive Integer-Exponent Konno–Sato Formula (Theorem 3, `zpow` form)**:
For any finite simple graph `G` with all vertex degrees positive (including trees, where
`|E(G)| = |V| - 1`) and every `lam : ℂ` with `lam² ≠ 1`, both identities of Theorem 3 hold with
the integer exponent `(|E(G)| : ℤ) - (|V| : ℤ)`. -/
theorem thm_konno_sato_zpow [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} (hsq : lam ^ 2 ≠ 1) :
    (lam • (1 : Matrix G.Dart G.Dart ℂ) - G.groverMatrix).det =
      (lam ^ 2 - 1) ^ ((G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)) *
        ((lam ^ 2 + 1) • (1 : Matrix V V ℂ) - (2 * lam) • srwMatrix G ℂ).det ∧
    (lam • (1 : Matrix G.Dart G.Dart ℂ) - G.groverMatrix).det =
      ((lam ^ 2 - 1) ^ ((G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)) *
        ((lam ^ 2 + 1) • degMatrix G ℂ - (2 * lam) • G.adjMatrix ℂ).det) /
        ∏ v : V, (G.degree v : ℂ) := by
  have hne : lam ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hsq
  have hcl := thm_konno_sato_cleared G hdeg lam
  have h1 :
      (lam • (1 : Matrix G.Dart G.Dart ℂ) - G.groverMatrix).det =
        (lam ^ 2 - 1) ^ ((G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)) *
          ((lam ^ 2 + 1) • (1 : Matrix V V ℂ) - (2 * lam) • srwMatrix G ℂ).det := by
    rw [zpow_sub₀ hne, zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero _ hne), mul_comm]
    exact hcl
  refine ⟨h1, ?_⟩
  rw [h1, det_srw_pencil_eq_div G hdeg lam, mul_div_assoc']

private theorem poly_srw_pencil_eq_prod [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    (((Polynomial.X ^ 2 + 1 : Polynomial ℂ) • (1 : Matrix V V (Polynomial ℂ))) -
        ((2 * Polynomial.X : Polynomial ℂ) • (srwMatrix G ℂ).map Polynomial.C)).det =
      ((srwMatrix G ℝ).charpoly.roots.map fun lamT : ℝ ↦
        (Polynomial.X -
          Polynomial.C ((lamT : ℂ) + Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ))) *
        (Polynomial.X -
          Polynomial.C ((lamT : ℂ) - Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ)))).prod := by
  let Q : Polynomial ℂ :=
    (((Polynomial.X ^ 2 + 1 : Polynomial ℂ) • (1 : Matrix V V (Polynomial ℂ))) -
      ((2 * Polynomial.X : Polynomial ℂ) • (srwMatrix G ℂ).map Polynomial.C)).det
  let P : Polynomial ℂ :=
    ((srwMatrix G ℝ).charpoly.roots.map fun lamT : ℝ ↦
      (Polynomial.X -
        Polynomial.C ((lamT : ℂ) + Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ))) *
      (Polynomial.X -
        Polynomial.C ((lamT : ℂ) - Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ)))).prod
  change Q = P
  have hcard_roots : (srwMatrix G ℝ).charpoly.roots.card = Fintype.card V := by
    have hdeg_cp := congrArg Polynomial.natDegree (charpoly_srwMatrix_real_eq_prod G hdeg)
    rw [Matrix.charpoly_natDegree_eq_dim] at hdeg_cp
    have hmon : ∀ p ∈ (srwMatrix G ℝ).charpoly.roots.map (fun t : ℝ ↦
        Polynomial.X - Polynomial.C t), p.Monic := by
      intro p hp
      rcases Multiset.mem_map.mp hp with ⟨t, _, rfl⟩
      exact Polynomial.monic_X_sub_C t
    rw [Polynomial.natDegree_multiset_prod_of_monic _ hmon] at hdeg_cp
    simp only [Multiset.map_map, Function.comp_def, Polynomial.natDegree_X_sub_C,
      Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one] at hdeg_cp
    exact hdeg_cp.symm
  have hquad (lamT : ℝ) (hlam : lamT ∈ (srwMatrix G ℝ).charpoly.roots) (z : ℂ) :
      (z - ((lamT : ℂ) + Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ))) *
        (z - ((lamT : ℂ) - Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ))) =
        z ^ 2 - 2 * (lamT : ℂ) * z + 1 := by
    have habs : |lamT| ≤ 1 := abs_le_one_of_mem_roots_charpoly_srwMatrix_real G hdeg hlam
    have hnn : 0 ≤ 1 - lamT ^ 2 := by
      have hsq : lamT ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg lamT]
      linarith
    have hsqrt : ((Real.sqrt (1 - lamT ^ 2) : ℂ) ^ 2) = (1 - (lamT : ℂ) ^ 2) := by
      norm_cast
      exact Real.sq_sqrt hnn
    calc (z - ((lamT : ℂ) + Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ))) *
            (z - ((lamT : ℂ) - Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ)))
        = (z - (lamT : ℂ)) ^ 2 - Complex.I ^ 2 * (Real.sqrt (1 - lamT ^ 2) : ℂ) ^ 2 := by ring
      _ = (z - (lamT : ℂ)) ^ 2 + (1 - (lamT : ℂ) ^ 2) := by
          rw [Complex.I_sq, hsqrt]
          ring
      _ = z ^ 2 - 2 * (lamT : ℂ) * z + 1 := by ring
  have hev_eq (z : ℂ) (hz : z ≠ 0) : Q.eval z = P.eval z := by
    have hQ : Q.eval z = ((z ^ 2 + 1) • (1 : Matrix V V ℂ) - (2 * z) • srwMatrix G ℂ).det :=
      eval_srw_pencil_det G z
    have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
    have hmat :
        (z ^ 2 + 1) • (1 : Matrix V V ℂ) - (2 * z) • srwMatrix G ℂ =
          (2 * z) • (((z ^ 2 + 1) / (2 * z)) • (1 : Matrix V V ℂ) - srwMatrix G ℂ) := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ h2z]
    have hcpC : (srwMatrix G ℂ).charpoly =
        ((srwMatrix G ℝ).charpoly.roots.map fun t : ℝ ↦
          Polynomial.X - Polynomial.C (t : ℂ)).prod :=
      charpoly_srwMatrix_complex_eq_prod G hdeg
    have hQ2 : Q.eval z =
        (2 * z) ^ (srwMatrix G ℝ).charpoly.roots.card *
          ((srwMatrix G ℝ).charpoly.roots.map fun lamT : ℝ ↦
            (z ^ 2 + 1) / (2 * z) - (lamT : ℂ)).prod := by
      rw [hQ, hmat, Matrix.det_smul, ← eval_charpoly_eq_det, hcpC, hcard_roots,
        Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 2
      refine Multiset.map_congr rfl fun t _ ↦ ?_
      simp
    have hprod_mul :
        (2 * z) ^ (srwMatrix G ℝ).charpoly.roots.card *
          ((srwMatrix G ℝ).charpoly.roots.map fun lamT : ℝ ↦
            (z ^ 2 + 1) / (2 * z) - (lamT : ℂ)).prod =
        ((srwMatrix G ℝ).charpoly.roots.map fun lamT : ℝ ↦
          (2 * z) * ((z ^ 2 + 1) / (2 * z) - (lamT : ℂ))).prod := by
      have hconst : (2 * z) ^ (srwMatrix G ℝ).charpoly.roots.card =
          ((srwMatrix G ℝ).charpoly.roots.map fun _ : ℝ ↦ (2 * z)).prod := by
        simp [Multiset.map_const']
      rw [hconst, ← Multiset.prod_map_mul]
    rw [hQ2, hprod_mul]
    have hP : P.eval z =
        ((srwMatrix G ℝ).charpoly.roots.map fun lamT : ℝ ↦
          (z - ((lamT : ℂ) + Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ))) *
            (z - ((lamT : ℂ) - Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ)))).prod := by
      simp only [P, Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun t _ ↦ ?_
      simp
    rw [hP]
    congr 1
    refine Multiset.map_congr rfl fun lamT hlam ↦ ?_
    rw [hquad lamT hlam z]
    field_simp [h2z]
    ring
  have hsub : Q - P = 0 := by
    by_contra hne
    have hfin : {z : ℂ | (Q - P).IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hne
    have hinf : (Set.range (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ))).Infinite :=
      Set.infinite_range_of_injective (fun a b hab ↦ by
        have hnat : a + 1 = b + 1 := Nat.cast_injective hab
        omega)
    have hsub_set : Set.range (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)) ⊆ {z : ℂ | (Q - P).IsRoot z} := by
      rintro _ ⟨k, rfl⟩
      change (Q - P).eval ((k + 1 : ℕ) : ℂ) = 0
      rw [Polynomial.eval_sub, sub_eq_zero]
      exact hev_eq _ (Nat.cast_ne_zero.mpr (by omega))
    exact hinf (hfin.subset hsub_set)
  exact sub_eq_zero.mp hsub

/-- **Emms–Hancock–Severini–Wilson Spectral Correspondence (Corollary 1, root multiset)**:
For any finite simple graph `G` with all vertex degrees positive and `|V| ≤ |E(G)|`, the multiset
of eigenvalues of `G.groverMatrix` consists of `lamT ± i √(1 - lamT²)` for each eigenvalue
`lamT` of `srwMatrix G ℝ`, together with `|E(G)| - |V|` copies of `+1` and `|E(G)| - |V|` copies
of `-1`. -/
theorem cor_emms_hancock_severini_wilson_roots [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (hcard : Fintype.card V ≤ G.edgeFinset.card) :
    G.groverMatrix.charpoly.roots =
      ((srwMatrix G ℝ).charpoly.roots.bind fun lamT ↦
        ({(lamT : ℂ) + Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ),
          (lamT : ℂ) - Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ)} : Multiset ℂ)) +
      Multiset.replicate (G.edgeFinset.card - Fintype.card V) (1 : ℂ) +
      Multiset.replicate (G.edgeFinset.card - Fintype.card V) (-1 : ℂ) := by
  have hcp := poly_konno_sato G hdeg hcard
  rw [poly_srw_pencil_eq_prod G hdeg] at hcp
  have hX2 : (Polynomial.X ^ 2 - 1 : Polynomial ℂ) =
      (Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X - Polynomial.C (-1 : ℂ)) := by
    simp only [map_one, map_neg]
    ring
  rw [hX2, mul_pow] at hcp
  have hne1 : (Polynomial.X - Polynomial.C (1 : ℂ)) ^ (G.edgeFinset.card - Fintype.card V) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hne2 : (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ (G.edgeFinset.card - Fintype.card V) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hne3 : (0 : Polynomial ℂ) ∉ ((srwMatrix G ℝ).charpoly.roots.map fun lamT : ℝ ↦
      (Polynomial.X -
        Polynomial.C ((lamT : ℂ) + Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ))) *
      (Polynomial.X -
        Polynomial.C ((lamT : ℂ) - Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ)))) := by
    intro hp
    rcases Multiset.mem_map.mp hp with ⟨t, _, ht⟩
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _) ht
  have hne3p : ((srwMatrix G ℝ).charpoly.roots.map fun lamT : ℝ ↦
      (Polynomial.X -
        Polynomial.C ((lamT : ℂ) + Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ))) *
      (Polynomial.X -
        Polynomial.C ((lamT : ℂ) - Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ)))).prod ≠ 0 :=
    Multiset.prod_ne_zero hne3
  rw [hcp, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3p),
    Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_pow, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_multiset_prod _ hne3,
    Multiset.bind_map]
  have hbind :
      ((srwMatrix G ℝ).charpoly.roots.bind fun lamT : ℝ ↦
        ((Polynomial.X -
          Polynomial.C ((lamT : ℂ) + Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ))) *
        (Polynomial.X -
          Polynomial.C ((lamT : ℂ) - Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ)))).roots) =
      (srwMatrix G ℝ).charpoly.roots.bind fun lamT : ℝ ↦
        ({(lamT : ℂ) + Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ),
          (lamT : ℂ) - Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ)} : Multiset ℂ) := by
    refine Multiset.bind_congr fun lamT _ ↦ ?_
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    ext z
    simp [Multiset.insert_eq_cons]
  rw [hbind]
  simp only [Multiset.nsmul_singleton]
  abel

/-- **Emms–Hancock–Severini–Wilson Spectral Correspondence (Corollary 1, membership form)**:
Characterization of membership in `G.groverMatrix.charpoly.roots` for a finite simple graph `G`
with all vertex degrees positive and `|V| ≤ |E(G)|`. -/
theorem cor_emms_hancock_severini_wilson_spec [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (hcard : Fintype.card V ≤ G.edgeFinset.card) (lam : ℂ) :
    lam ∈ G.groverMatrix.charpoly.roots ↔
      (∃ lamT ∈ (srwMatrix G ℝ).charpoly.roots,
        lam = (lamT : ℂ) + Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ) ∨
        lam = (lamT : ℂ) - Complex.I * (Real.sqrt (1 - lamT ^ 2) : ℂ)) ∨
      (Fintype.card V < G.edgeFinset.card ∧ (lam = 1 ∨ lam = -1)) := by
  rw [cor_emms_hancock_severini_wilson_roots G hdeg hcard]
  simp only [Multiset.mem_add, Multiset.mem_bind, Multiset.insert_eq_cons,
    Multiset.mem_cons, Multiset.mem_singleton, Multiset.mem_replicate]
  have hsub_ne : G.edgeFinset.card - Fintype.card V ≠ 0 ↔ Fintype.card V < G.edgeFinset.card := by
    omega
  rw [hsub_ne]
  constructor
  · rintro ((⟨lamT, hlamT, h⟩ | ⟨hlt, rfl⟩) | ⟨hlt, rfl⟩)
    · exact Or.inl ⟨lamT, hlamT, h⟩
    · exact Or.inr ⟨hlt, Or.inl rfl⟩
    · exact Or.inr ⟨hlt, Or.inr rfl⟩
  · rintro (⟨lamT, hlamT, h⟩ | ⟨hlt, rfl | rfl⟩)
    · exact Or.inl (Or.inl ⟨lamT, hlamT, h⟩)
    · exact Or.inl (Or.inr ⟨hlt, rfl⟩)
    · exact Or.inr ⟨hlt, rfl⟩

end KonnoSato

/-! ### 3. Correlated Random Walk Induced by the Grover Matrix (Section 4) -/

section GroverCRW

variable {V : Type*} (G : SimpleGraph V)

/-- The transition probability matrix `P` of the correlated random walk (CRW) induced by the Grover
matrix of `G`, over a field `K`:
- `P_{ef} = (2 / d_{t(f)} - 1)²` if `f = e⁻¹`,
- `P_{ef} = 4 / d_{t(f)}²` if `t(f) = o(e)` and `f ≠ e⁻¹`,
- `P_{ef} = 0` otherwise. -/
def groverCRWMatrix [DecidableEq V] [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K] :
    Matrix G.Dart G.Dart K :=
  Matrix.of fun e f ↦
    if f = e.symm then (2 / (G.degree f.snd : K) - 1) ^ 2
    else if f.snd = e.fst then 4 / (G.degree f.snd : K) ^ 2
    else 0

/-- Definitional expansion of `groverCRWMatrix`. -/
theorem groverCRWMatrix_def [DecidableEq V] [Fintype V] [DecidableRel G.Adj] (K : Type*)
    [Field K] :
    groverCRWMatrix G K =
      Matrix.of fun e f ↦
        if f = e.symm then (2 / (G.degree f.snd : K) - 1) ^ 2
        else if f.snd = e.fst then 4 / (G.degree f.snd : K) ^ 2
        else 0 := by
  rfl

/-- Entrywise formula for `groverCRWMatrix`. -/
@[simp, grind =]
theorem groverCRWMatrix_apply [DecidableEq V] [Fintype V] [DecidableRel G.Adj] (K : Type*)
    [Field K] (e f : G.Dart) :
    groverCRWMatrix G K e f =
      if f = e.symm then (2 / (G.degree f.snd : K) - 1) ^ 2
      else if f.snd = e.fst then 4 / (G.degree f.snd : K) ^ 2
      else 0 := by
  rfl

/-- Each entry of `groverCRWMatrix G ℝ` is the square of the corresponding entry of
`G.groverRealMatrix`. -/
theorem groverCRWMatrix_eq_sq_groverRealMatrix [DecidableEq V] [Fintype V] [DecidableRel G.Adj]
    (e f : G.Dart) :
    groverCRWMatrix G ℝ e f = (G.groverRealMatrix e f) ^ 2 := by
  rw [groverCRWMatrix_apply, G.groverRealMatrix_apply]
  by_cases hfe : f = e.symm
  · subst hfe
    simp only [Dart.symm_symm, ↓reduceIte]
  · have hef : e ≠ f.symm := fun h ↦ hfe (by simp [h])
    by_cases hba : f.snd = e.fst
    · simp only [hfe, hef, hba, ↓reduceIte]
      have hdeg_eq : (G.degree f.snd : ℝ) =
          (@SimpleGraph.degree V G f.snd (Fintype.ofFinite _) : ℝ) := by
        convert rfl
      rw [hdeg_eq]
      ring
    · simp [hfe, hef, hba]

/-- Each entry of `groverCRWMatrix G ℝ` equals the squared modulus `|U_{ef}|²` of the complex
Grover matrix `G.groverMatrix`. -/
theorem groverCRWMatrix_eq_normSq_groverMatrix [DecidableEq V] [Fintype V] [DecidableRel G.Adj]
    (e f : G.Dart) :
    groverCRWMatrix G ℝ e f = ‖G.groverMatrix e f‖ ^ 2 := by
  rw [groverCRWMatrix_eq_sq_groverRealMatrix, G.groverMatrix_apply, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- Every entry of `groverCRWMatrix G ℝ` is nonnegative. -/
theorem groverCRWMatrix_nonneg [DecidableEq V] [Fintype V] [DecidableRel G.Adj] (e f : G.Dart) :
    0 ≤ groverCRWMatrix G ℝ e f := by
  rw [groverCRWMatrix_eq_sq_groverRealMatrix]
  exact sq_nonneg _

/-- Column-stochasticity of `groverCRWMatrix G K` at a dart `f` whenever `(G.degree f.snd : K) ≠ 0`.
-/
theorem sum_groverCRWMatrix_col_of_ne_zero [DecidableEq V] [Fintype V] [DecidableRel G.Adj]
    (K : Type*) [Field K] (f : G.Dart) (hdeg : (G.degree f.snd : K) ≠ 0) :
    ∑ e : G.Dart, groverCRWMatrix G K e f = 1 := by
  let S : Finset G.Dart := Finset.univ.filter fun e : G.Dart ↦ e.fst = f.snd
  have hmem : f.symm ∈ S := by simp [S]
  have hsum :
      (∑ e : G.Dart, groverCRWMatrix G K e f) = ∑ e ∈ S, groverCRWMatrix G K e f := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun e _ he ↦ ?_).symm
    have hne : e.fst ≠ f.snd := by simpa [S] using he
    have hns : f ≠ e.symm := fun h ↦ hne (by simp [h])
    simp [groverCRWMatrix_apply, hns, hne.symm]
  rw [hsum, ← Finset.add_sum_erase S _ hmem]
  have hsymm_val : groverCRWMatrix G K f.symm f = (2 / (G.degree f.snd : K) - 1) ^ 2 := by
    simp [groverCRWMatrix_apply]
  have herase_val :
      (∑ e ∈ S.erase f.symm, groverCRWMatrix G K e f) =
        ∑ _e ∈ S.erase f.symm, 4 / (G.degree f.snd : K) ^ 2 := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hne_symm : e ≠ f.symm := (Finset.mem_erase.mp he).1
    have hfst : e.fst = f.snd := (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).2
    have hns : f ≠ e.symm := fun h ↦ hne_symm (by simp [h])
    simp [groverCRWMatrix_apply, hns, hfst]
  have hcardS : S.card = G.degree f.snd := card_darts_fst_eq_deg G f.snd
  have hdeg_pos : 1 ≤ G.degree f.snd := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨f.fst, (G.mem_neighborFinset f.snd f.fst).mpr f.adj.symm⟩
  rw [hsymm_val, herase_val, Finset.sum_const, Finset.card_erase_of_mem hmem, hcardS, nsmul_eq_mul,
    Nat.cast_sub hdeg_pos, Nat.cast_one]
  field_simp [hdeg]
  ring

/-- Column-stochasticity of `groverCRWMatrix G K` in characteristic zero: for every dart
`f : G.Dart`, `∑ e : G.Dart, P_{ef} = 1`. -/
theorem sum_groverCRWMatrix_col [DecidableEq V] [Fintype V] [DecidableRel G.Adj]
    (K : Type*) [Field K] [CharZero K] (f : G.Dart) :
    ∑ e : G.Dart, groverCRWMatrix G K e f = 1 := by
  have hdeg_pos : 0 < G.degree f.snd := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨f.fst, (G.mem_neighborFinset f.snd f.fst).mpr f.adj.symm⟩
  exact sum_groverCRWMatrix_col_of_ne_zero G K f (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdeg_pos))

/-- The reflection matrix `R` associated with the Grover-induced CRW:
- `R_{ef} = (2 / d_{o(f)} - 1)²` if `f = e`,
- `R_{ef} = 4 / d_{o(f)}²` if `o(e) = o(f)` and `f ≠ e`,
- `R_{ef} = 0` otherwise. -/
def groverCRWReflectMatrix [DecidableEq V] [Fintype V] [DecidableRel G.Adj] (K : Type*)
    [Field K] : Matrix G.Dart G.Dart K :=
  Matrix.of fun e f ↦
    if f = e then (2 / (G.degree f.fst : K) - 1) ^ 2
    else if e.fst = f.fst then 4 / (G.degree f.fst : K) ^ 2
    else 0

/-- Definitional expansion of `groverCRWReflectMatrix`. -/
theorem groverCRWReflectMatrix_def [DecidableEq V] [Fintype V] [DecidableRel G.Adj] (K : Type*)
    [Field K] :
    groverCRWReflectMatrix G K =
      Matrix.of fun e f ↦
        if f = e then (2 / (G.degree f.fst : K) - 1) ^ 2
        else if e.fst = f.fst then 4 / (G.degree f.fst : K) ^ 2
        else 0 := by
  rfl

/-- Entrywise formula for `groverCRWReflectMatrix`. -/
@[simp, grind =]
theorem groverCRWReflectMatrix_apply [DecidableEq V] [Fintype V] [DecidableRel G.Adj] (K : Type*)
    [Field K] (e f : G.Dart) :
    groverCRWReflectMatrix G K e f =
      if f = e then (2 / (G.degree f.fst : K) - 1) ^ 2
      else if e.fst = f.fst then 4 / (G.degree f.fst : K) ^ 2
      else 0 := by
  rfl

/-- `groverCRWReflectMatrix G K` is symmetric. -/
theorem isSymm_groverCRWReflectMatrix [DecidableEq V] [Fintype V] [DecidableRel G.Adj]
    (K : Type*) [Field K] :
    (groverCRWReflectMatrix G K).IsSymm := by
  ext e f
  rw [Matrix.transpose_apply, groverCRWReflectMatrix_apply, groverCRWReflectMatrix_apply]
  by_cases hfe : f = e
  · subst hfe
    rfl
  · have hef : e ≠ f := fun h ↦ hfe h.symm
    by_cases hfst : e.fst = f.fst
    · simp only [hef, hfe, ↓reduceIte]
      simp only [hfst, ↓reduceIte]
      rw [hfst]
    · have hfst' : f.fst ≠ e.fst := fun h ↦ hfst h.symm
      simp [hef, hfe, hfst, hfst']

/-- Corrected factorization `P = R * J₀` of the Grover-induced CRW matrix into the reflection
matrix `groverCRWReflectMatrix` and the dart-reversal involution `G.dartReversal`. -/
theorem groverCRWMatrix_eq_reflect_mul_dartReversal [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (K : Type*) [Field K] [Algebra ℝ K] :
    groverCRWMatrix G K =
      groverCRWReflectMatrix G K * (G.dartReversal.map (algebraMap ℝ K)) := by
  ext e f
  rw [Matrix.mul_apply]
  have hsum :
      (∑ g : G.Dart, groverCRWReflectMatrix G K e g *
          (G.dartReversal.map (algebraMap ℝ K)) g f) =
        groverCRWReflectMatrix G K e f.symm *
          (G.dartReversal.map (algebraMap ℝ K)) f.symm f :=
    Finset.sum_eq_single f.symm
      (fun g _ hne ↦ by simp [Matrix.map_apply, hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hsum]
  simp only [Matrix.map_apply, G.dartReversal_apply, ↓reduceIte, map_one, mul_one,
    groverCRWReflectMatrix_apply, groverCRWMatrix_apply]
  by_cases hfe : f = e.symm
  · subst hfe
    simp only [Dart.symm_symm, ↓reduceIte]
    congr 3
  · have hfs : f.symm ≠ e := fun h ↦ hfe (by simp [← h])
    by_cases hba : f.snd = e.fst
    · simp only [hfe, hfs, hba, Dart.fst_symm, ↓reduceIte]
      congr 3
    · have hne : e.fst ≠ f.snd := fun h ↦ hba h.symm
      simp [hfe, hfs, hba, hne]

/-- Dart weight `τ(e) = 4 / d_{o(e)}²` realizing `groverCRWMatrix` as a transposed generalized
weighted zeta matrix. -/
def groverCRWTau [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K] (e : G.Dart) : K :=
  4 / (G.degree e.fst : K) ^ 2

/-- Definitional expansion of `groverCRWTau`. -/
theorem groverCRWTau_def [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K] :
    groverCRWTau G K = fun e : G.Dart ↦ 4 / (G.degree e.fst : K) ^ 2 := by
  rfl

/-- Evaluation formula for `groverCRWTau`. -/
@[simp, grind =]
theorem groverCRWTau_apply [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K] (e : G.Dart) :
    groverCRWTau G K e = 4 / (G.degree e.fst : K) ^ 2 := by
  rfl

/-- Dart weight `μ(e) = 4 / d_{o(e)} - 1` realizing `groverCRWMatrix` as a transposed generalized
weighted zeta matrix. -/
def groverCRWMu [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K] (e : G.Dart) : K :=
  4 / (G.degree e.fst : K) - 1

/-- Definitional expansion of `groverCRWMu`. -/
theorem groverCRWMu_def [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K] :
    groverCRWMu G K = fun e : G.Dart ↦ 4 / (G.degree e.fst : K) - 1 := by
  rfl

/-- Evaluation formula for `groverCRWMu`. -/
@[simp, grind =]
theorem groverCRWMu_apply [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K] (e : G.Dart) :
    groverCRWMu G K e = 4 / (G.degree e.fst : K) - 1 := by
  rfl

/-- Weighted-zeta representation `P = M(θ)ᵀ` of the Grover-induced CRW matrix with weights
`groverCRWTau` and `groverCRWMu`. -/
theorem groverCRWMatrix_eq_transpose_weightedZetaMatrix [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (K : Type*) [Field K] :
    groverCRWMatrix G K = (weightedZetaMatrix G (groverCRWTau G K) (groverCRWMu G K))ᵀ := by
  ext e f
  rw [groverCRWMatrix_apply, Matrix.transpose_apply, weightedZetaMatrix_apply,
    groverCRWTau_apply, groverCRWMu_apply]
  by_cases hfe : f = e.symm
  · subst hfe
    have hsnd : e.symm.snd = e.fst := rfl
    simp only [Dart.symm_symm, hsnd, ↓reduceIte]
    have hdeg_eq : G.degree e.symm.snd = G.degree e.fst := degree_eq_of_eq G _ _ hsnd
    rw [hdeg_eq]
    ring
  · have hef : e ≠ f.symm := fun h ↦ hfe (by simp [h])
    by_cases hba : f.snd = e.fst
    · simp only [hfe, hba, hef, ↓reduceIte, sub_zero]
      rw [hba]
    · simp [hfe, hba, hef]

/-- The vertex-indexed CRW adjacency matrix `A_CRW` from Theorem 4, with `(x, y)` entry
`(4 / d_x²) / (1 - u² (4 / d_x - 1)(4 / d_y - 1))` when `G.Adj x y` and `0` otherwise. -/
def crwAdjMatrix [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K] (u : K) : Matrix V V K :=
  Matrix.of fun x y ↦
    if G.Adj x y then
      (4 / (G.degree x : K) ^ 2) /
        (1 - u ^ 2 * (4 / (G.degree x : K) - 1) * (4 / (G.degree y : K) - 1))
    else 0

/-- Definitional expansion of `crwAdjMatrix`. -/
theorem crwAdjMatrix_def [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K] (u : K) :
    crwAdjMatrix G K u =
      Matrix.of fun x y ↦
        if G.Adj x y then
          (4 / (G.degree x : K) ^ 2) /
            (1 - u ^ 2 * (4 / (G.degree x : K) - 1) * (4 / (G.degree y : K) - 1))
        else 0 := by
  rfl

/-- Entrywise formula for `crwAdjMatrix`. -/
@[simp, grind =]
theorem crwAdjMatrix_apply [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K] (u : K)
    (x y : V) :
    crwAdjMatrix G K u x y =
      if G.Adj x y then
        (4 / (G.degree x : K) ^ 2) /
          (1 - u ^ 2 * (4 / (G.degree x : K) - 1) * (4 / (G.degree y : K) - 1))
      else 0 := by
  rfl

/-- The diagonal vertex-indexed CRW degree matrix `D_CRW` from Theorem 4, with `(x, x)` entry
`∑_{o(e) = x} (4 / d_x²)(4 / d_{t(e)} - 1) / (1 - u² (4 / d_x - 1)(4 / d_{t(e)} - 1))`. -/
def crwDegMatrix [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (K : Type*) [Field K] (u : K) :
    Matrix V V K :=
  Matrix.diagonal fun x ↦
    ∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.fst = x),
      (4 / (G.degree x : K) ^ 2) * (4 / (G.degree e.snd : K) - 1) /
        (1 - u ^ 2 * (4 / (G.degree x : K) - 1) * (4 / (G.degree e.snd : K) - 1))

/-- Definitional expansion of `crwDegMatrix`. -/
theorem crwDegMatrix_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (K : Type*) [Field K]
    (u : K) :
    crwDegMatrix G K u =
      Matrix.diagonal fun x ↦
        ∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.fst = x),
          (4 / (G.degree x : K) ^ 2) * (4 / (G.degree e.snd : K) - 1) /
            (1 - u ^ 2 * (4 / (G.degree x : K) - 1) * (4 / (G.degree e.snd : K) - 1)) := by
  rfl

/-- Entrywise formula for `crwDegMatrix`. -/
@[simp, grind =]
theorem crwDegMatrix_apply [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (K : Type*) [Field K]
    (u : K) (x y : V) :
    crwDegMatrix G K u x y =
      if x = y then
        ∑ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.fst = x),
          (4 / (G.degree x : K) ^ 2) * (4 / (G.degree e.snd : K) - 1) /
            (1 - u ^ 2 * (4 / (G.degree x : K) - 1) * (4 / (G.degree e.snd : K) - 1))
      else 0 := by
  rw [crwDegMatrix_def, Matrix.diagonal_apply]

/-- `crwAdjMatrix G K u` coincides with `weightedZetaAdjMatrix` at `(groverCRWTau, groverCRWMu)`. -/
theorem crwAdjMatrix_eq_weightedZetaAdjMatrix [Fintype V] [DecidableRel G.Adj] (K : Type*)
    [Field K] (u : K) :
    crwAdjMatrix G K u = weightedZetaAdjMatrix G (groverCRWTau G K) (groverCRWMu G K) u := by
  ext x y
  simp only [crwAdjMatrix_apply, weightedZetaAdjMatrix_apply, groverCRWTau_apply,
    groverCRWMu_apply]
  split_ifs with hxy <;> rfl

/-- `crwDegMatrix G K u` coincides with `weightedZetaDegMatrix` at `(groverCRWTau, groverCRWMu)`. -/
theorem crwDegMatrix_eq_weightedZetaDegMatrix [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (K : Type*) [Field K] (u : K) :
    crwDegMatrix G K u = weightedZetaDegMatrix G (groverCRWTau G K) (groverCRWMu G K) u := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [crwDegMatrix_apply, weightedZetaDegMatrix_apply, ↓reduceIte,
      groverCRWTau_apply, groverCRWMu_apply, Dart.fst_symm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [(Finset.mem_filter.mp he).2]
    rfl
  · simp [crwDegMatrix_apply, weightedZetaDegMatrix_apply, hxy]

private theorem edgeSymmProd_crw_eq [Fintype V] [DecidableRel G.Adj] (K : Type*) [Field K]
    (u : K) :
    edgeSymmProd G (fun e ↦ 1 - u ^ 2 * groverCRWMu G K e * groverCRWMu G K e.symm) =
      edgeSymmProd G (fun e ↦
        1 - u ^ 2 * (4 / (G.degree e.fst : K) - 1) * (4 / (G.degree e.snd : K) - 1)) := by
  congr 1

/-- **Grover-Induced CRW Determinant Formula (Theorem 4)**:
For any finite simple graph `G`, field `K`, and `u : K` such that
`1 - u² (4 / d_{o(e)} - 1)(4 / d_{t(e)} - 1) ≠ 0` for every dart `e : G.Dart`,
`det (1 - u • P) = (∏_{e ∈ E(G)} (1 - u² (4 / d_{o(e)} - 1)(4 / d_{t(e)} - 1))) *`
`det (1 - u • A_CRW + u² • D_CRW)`. -/
theorem thm_groverCRW_det [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (K : Type*) [Field K] (u : K)
    (hu : ∀ e : G.Dart,
      1 - u ^ 2 * (4 / (G.degree e.fst : K) - 1) * (4 / (G.degree e.snd : K) - 1) ≠ 0) :
    (1 - u • groverCRWMatrix G K).det =
      edgeSymmProd G (fun e ↦
        1 - u ^ 2 * (4 / (G.degree e.fst : K) - 1) * (4 / (G.degree e.snd : K) - 1)) *
      (1 - u • crwAdjMatrix G K u + u ^ 2 • crwDegMatrix G K u).det := by
  rw [groverCRWMatrix_eq_transpose_weightedZetaMatrix G K]
  have htr :
      (1 - u • (weightedZetaMatrix G (groverCRWTau G K) (groverCRWMu G K))ᵀ).det =
        (1 - u • weightedZetaMatrix G (groverCRWTau G K) (groverCRWMu G K)).det := by
    rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_transpose]
  have hu' : ∀ e : G.Dart, 1 - u ^ 2 * groverCRWMu G K e * groverCRWMu G K e.symm ≠ 0 :=
    fun e ↦ hu e
  rw [htr, thm_weightedZeta_det G (groverCRWTau G K) (groverCRWMu G K) u hu',
    edgeSymmProd_crw_eq, ← crwAdjMatrix_eq_weightedZetaAdjMatrix,
    ← crwDegMatrix_eq_weightedZetaDegMatrix]

/-- **Denominator-Cleared Polynomial Form of Theorem 4**:
For any finite simple graph `G`, field `K`, and arbitrary `u : K` (without excluding poles),
`P_edge^{|V|} * det (1 - u • P) = P_edge * det (P_edge • I - u • A^{cl} + u² • D^{cl})`,
where `P_edge = ∏_{e ∈ E(G)} (1 - u² (4 / d_{o(e)} - 1)(4 / d_{t(e)} - 1))`. -/
theorem thm_groverCRW_det_cleared [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (K : Type*) [Field K] (u : K) :
    (edgeSymmProd G fun e ↦
        1 - u ^ 2 * (4 / (G.degree e.fst : K) - 1) * (4 / (G.degree e.snd : K) - 1)) ^
        Fintype.card V *
      (1 - u • groverCRWMatrix G K).det =
    (edgeSymmProd G fun e ↦
        1 - u ^ 2 * (4 / (G.degree e.fst : K) - 1) * (4 / (G.degree e.snd : K) - 1)) *
      ((edgeSymmProd G fun e ↦
          1 - u ^ 2 * (4 / (G.degree e.fst : K) - 1) * (4 / (G.degree e.snd : K) - 1)) •
          (1 : Matrix V V K) -
        u • weightedZetaAdjMatrixCleared G (groverCRWTau G K) (groverCRWMu G K) u +
        u ^ 2 • weightedZetaDegMatrixCleared G (groverCRWTau G K) (groverCRWMu G K) u).det := by
  rw [groverCRWMatrix_eq_transpose_weightedZetaMatrix G K]
  have htr :
      (1 - u • (weightedZetaMatrix G (groverCRWTau G K) (groverCRWMu G K))ᵀ).det =
        (1 - u • weightedZetaMatrix G (groverCRWTau G K) (groverCRWMu G K)).det := by
    rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_transpose]
  rw [htr]
  have hcl := thm_weightedZeta_det_cleared G (groverCRWTau G K) (groverCRWMu G K) u
  rwa [edgeSymmProd_crw_eq] at hcl

end GroverCRW

end Papers.arxiv_2012_09619
