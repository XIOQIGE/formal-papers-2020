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

public import Papers.arxiv_2012_09619.GroverCRW
public import Papers.arxiv_2012_09619.CycleAndRegularSecondCRW
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Complex.Sqrt

/-!
# Correlated Random Walk on Regular Graphs (Section 5)

Formalizes Section 5 of `arXiv:2012.09619` (`main.tex`, lines 465–584): Theorem 5, Corollary 2,
Corollary 3, and the `d = 4` / Hadamard remarks.

## Main declarations

- `thm_regular_crw_det_of_ne`, `thm_regular_crw_det`, `cor_regular_crw_charpoly_det`,
  `cor_regular_crw_spectral_mapping`, `cor_regular_crw_charpoly_roots`,
  `cor_regular_crw_charpoly_roots_real`, `cor_regular_crw_spec`.
- `groverCRWMatrix_four_regular_apply`, `groverCRWMatrix_four_regular_eq_transpose_uniform`,
  `charpoly_groverCRWMatrix_four_regular`, `IsNormalizedHadamard`, `isNormalizedHadamard_iff`,
  `isNormalizedHadamard_iff_smul_isHadamard`, `localGroverCoin`, `localGroverCoin_def`,
  `localGroverCoin_apply`, `localGroverCoin_mem_unitaryGroup`,
  `localGroverCoin_isNormalizedHadamard_iff`, `localGroverCoin_isNormalizedHadamard_iff_of_two_le`,
  `groverMatrix_not_isNormalizedHadamard`, `not_isNormalizedHadamard_groverMatrix_of_regular`,
  `not_isNormalizedHadamard_groverMatrix_top_fin_five`.

## Source correspondence

Section 5 (`main.tex`, 465–584): Theorem 5 (471–516), Corollary 2 (523–536), Corollary 3
(545–574), `d = 4` / Hadamard remarks (577–583).

## Source notes

- Line 532: `((\lambda + (4/d - 1)) 1/\lambda)` is a typo for `\lambda + (4/d - 1)/\lambda`.
- Line 549: `4 \lambda_A^2 - d^3 (4 - d)` may be negative (`d = 2, \lambda_A = 0`) (`Complex.sqrt`).
- Lines 577–581: column- vs row-stochastic indexing gives `P = Uᵀ` for `d = 4`.
- Line 583: global `2m × 2m` Grover matrix is never Hadamard (`K_5`); `localGroverCoin d` (`2 ≤ d`)
  is normalized Hadamard iff `d = 4`. All results use only standard Lean axioms.
-/

public section

open Finset Matrix Polynomial SimpleGraph

namespace Papers.arxiv_2012_09619

/-! ### 1. Determinant Formula and Spectral Mapping for Regular Graphs (Theorem 5 & Corollary 2) -/

section RegularCRWDet

private lemma card_vert_le_card_edges_of_regular {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    Fintype.card V ≤ G.edgeFinset.card := by
  have hdeg : ∀ v, G.degree v = d := hreg
  have hsum : Fintype.card V * d = 2 * G.edgeFinset.card := by
    simpa [hdeg] using G.sum_degrees_eq_twice_card_edges
  nlinarith

private lemma card_darts_fst_eq_deg {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun e : G.Dart ↦ e.fst = v).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun a _ ↦ a.snd) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
    (fun w hw ↦ ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩, by simp, rfl⟩)
  · rw [Finset.mem_filter] at ha; rw [G.mem_neighborFinset, ← ha.2]; exact a.adj
  · rw [Finset.mem_filter] at ha₁ ha₂; exact Dart.ext _ _ (Prod.ext (ha₁.2.trans ha₂.2.symm) h)

private lemma poly_eq_of_nat_shift_eval {K : Type*} [Field K] [CharZero K]
    (p q : Polynomial K) (s : ℕ)
    (heval : ∀ k : ℕ, p.eval ((k + s : ℕ) : K) = q.eval ((k + s : ℕ) : K)) : p = q := by
  by_contra hne
  have hfin := Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr hne)
  have hinf : (Set.range (fun k : ℕ ↦ ((k + s : ℕ) : K))).Infinite :=
    Set.infinite_range_of_injective fun a b hab ↦ by
      have : a + s = b + s := Nat.cast_injective hab; omega
  exact hinf (hfin.subset fun x ⟨k, hk⟩ ↦ by
    rw [← hk]; change (p - q).eval ((k + s : ℕ) : K) = 0
    rw [Polynomial.eval_sub, heval k, sub_self])

private lemma eval_matrix_pencil {α K : Type*} [CommRing K] [DecidableEq α]
    (a b : Polynomial K) (M : Matrix α α K) (x : K) :
    (a • (1 : Matrix α α (Polynomial K)) - b • M.map C).map (Polynomial.evalRingHom x) =
      a.eval x • (1 : Matrix α α K) - b.eval x • M := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma eq_div_of_poly_shift {α β K : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Field K] [CharZero K] (c : K) (hc : c ≠ 0) (M₁ : Matrix α α K)
    (M₂ : Matrix β β K) (a₁ b₁ a₂ b₂ f : Polynomial K) (s : ℕ) (u : K)
    (h : ∀ k : ℕ, (a₁.eval ((k + s : ℕ) : K) • (1 : Matrix α α K) -
        b₁.eval ((k + s : ℕ) : K) • M₁).det = f.eval ((k + s : ℕ) : K) / c *
      (a₂.eval ((k + s : ℕ) : K) • (1 : Matrix β β K) - b₂.eval ((k + s : ℕ) : K) • M₂).det) :
    (a₁.eval u • (1 : Matrix α α K) - b₁.eval u • M₁).det =
      f.eval u / c * (a₂.eval u • (1 : Matrix β β K) - b₂.eval u • M₂).det := by
  let p : Polynomial K := C c * (a₁ • (1 : Matrix α α (Polynomial K)) - b₁ • M₁.map C).det
  let q : Polynomial K := f * (a₂ • (1 : Matrix β β (Polynomial K)) - b₂ • M₂.map C).det
  have hp (x : K) : p.eval x = c * (a₁.eval x • (1 : Matrix α α K) - b₁.eval x • M₁).det := by
    simp only [p, eval_mul, eval_C, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
      eval_matrix_pencil]
  have hq (x : K) :
      q.eval x = f.eval x * (a₂.eval x • (1 : Matrix β β K) - b₂.eval x • M₂).det := by
    simp only [q, eval_mul, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
      eval_matrix_pencil]
  have hpq := poly_eq_of_nat_shift_eval p q s fun k ↦ by
    rw [hp, hq, h k, ← mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hc]
  have hev := congrArg (Polynomial.eval u) hpq
  rw [hp, hq] at hev; rw [div_mul_eq_mul_div]
  exact (eq_div_iff hc).mpr (by rw [mul_comm]; exact hev)

/-- **Theorem 5** (`arXiv:2012.09619`, Section 5, off-pole form): determinant formula for
`I - u P` on a finite `d`-regular graph (`2 ≤
  d`) whenever `(d : K) ≠ 0` and `d² - u²(4 - d)² ≠ 0`. -/
theorem thm_regular_crw_det_of_ne {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    (K : Type*) [Field K] (hdK : (d : K) ≠ 0) (u : K)
    (hden : (d : K) ^ 2 - u ^ 2 * (4 - (d : K)) ^ 2 ≠ 0) :
    (1 - u • groverCRWMatrix G K).det =
      ((d : K) ^ 2 - u ^ 2 * (4 - (d : K)) ^ 2) ^ (G.edgeFinset.card - Fintype.card V) /
        (d : K) ^ (2 * G.edgeFinset.card) *
        (((d : K) * ((d : K) + (4 - (d : K)) * u ^ 2)) • (1 : Matrix V V K) -
          (4 * u) • G.adjMatrix K).det := by
  let Δ : K := (d : K) ^ 2 - u ^ 2 * (4 - (d : K)) ^ 2
  have hdeg : ∀ v, G.degree v = d := hreg
  have hfactor (e : G.Dart) :
      1 - u ^ 2 * (4 / (G.degree e.fst : K) - 1) * (4 / (G.degree e.snd : K) - 1) =
        Δ / (d : K) ^ 2 := by rw [hdeg, hdeg]; dsimp only [Δ]; field_simp [hdK]
  have hu : ∀ e : G.Dart,
      1 - u ^ 2 * (4 / (G.degree e.fst : K) - 1) * (4 / (G.degree e.snd : K) - 1) ≠ 0 :=
    fun e ↦ by rw [hfactor e]; exact div_ne_zero hden (pow_ne_zero 2 hdK)
  have hP : edgeSymmProd G (fun e ↦
        1 - u ^ 2 * (4 / (G.degree e.fst : K) - 1) * (4 / (G.degree e.snd : K) - 1)) =
      Δ ^ G.edgeFinset.card / (d : K) ^ (2 * G.edgeFinset.card) := by
    rw [funext hfactor, edgeSymmProd_const, div_pow, ← pow_mul]
  have hA : crwAdjMatrix G K u = (4 / Δ) • G.adjMatrix K := by
    ext x y; simp only [crwAdjMatrix_apply, Matrix.smul_apply, adjMatrix_apply, smul_eq_mul]
    split_ifs <;> [(rw [hdeg, hdeg]; dsimp only [Δ]; field_simp [hdK, hden]); simp]
  have hD : crwDegMatrix G K u = (4 * (4 - (d : K)) / Δ) • (1 : Matrix V V K) := by
    ext x y; by_cases hxy : x = y
    · subst hxy; simp only [crwDegMatrix_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
        smul_eq_mul, mul_one]
      simp_rw [hdeg]; rw [Finset.sum_const, card_darts_fst_eq_deg G x, hdeg, nsmul_eq_mul]
      dsimp only [Δ]; field_simp [hdK, hden]
    · simp [crwDegMatrix_apply, hxy]
  have hmat : Δ • (1 - u • crwAdjMatrix G K u + u ^ 2 • crwDegMatrix G K u) =
      ((d : K) * ((d : K) + (4 - (d : K)) * u ^ 2)) • (1 : Matrix V V K) -
        (4 * u) • G.adjMatrix K := by
    rw [hA, hD]; ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, adjMatrix_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy; simp only [G.loopless.irrefl x, ↓reduceIte, mul_one]
      dsimp only [Δ]; field_simp [hden]; ring
    · simp only [hxy, ↓reduceIte, mul_zero, add_zero]; split_ifs
      · simp only [mul_one]; dsimp only [Δ]; field_simp [hden]; ring
      · simp
  have hdet_mat := congrArg Matrix.det hmat; rw [Matrix.det_smul] at hdet_mat
  have hpow : Δ ^ G.edgeFinset.card =
      Δ ^ (G.edgeFinset.card - Fintype.card V) * Δ ^ Fintype.card V := by
    rw [← pow_add, Nat.sub_add_cancel (card_vert_le_card_edges_of_regular G hreg hd)]
  rw [thm_groverCRW_det G K u hu, hP, hpow, div_mul_eq_mul_div, mul_assoc, mul_div_right_comm,
    hdet_mat]

/-- **Theorem 5** (`arXiv:2012.09619`, Section 5): determinant formula for `I - u P` over any
characteristic zero field `K` and all `u : K`. -/
theorem thm_regular_crw_det {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    (K : Type*) [Field K] [CharZero K] (u : K) :
    (1 - u • groverCRWMatrix G K).det =
      ((d : K) ^ 2 - u ^ 2 * (4 - (d : K)) ^ 2) ^ (G.edgeFinset.card - Fintype.card V) /
        (d : K) ^ (2 * G.edgeFinset.card) *
        (((d : K) * ((d : K) + (4 - (d : K)) * u ^ 2)) • (1 : Matrix V V K) -
          (4 * u) • G.adjMatrix K).det := by
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hres := eq_div_of_poly_shift ((d : K) ^ (2 * G.edgeFinset.card)) (pow_ne_zero _ hdK)
    (groverCRWMatrix G K) (G.adjMatrix K) 1 X
    (C (d : K) * (C (d : K) + C (4 - (d : K)) * X ^ 2)) (C 4 * X)
    ((C ((d : K) ^ 2) - X ^ 2 * C ((4 - (d : K)) ^ 2)) ^ (G.edgeFinset.card - Fintype.card V))
    (d + 1) u fun k ↦ by
    have hden_int : (d : ℤ) ^ 2 - ((k + (d + 1) : ℕ) : ℤ) ^ 2 * (4 - (d : ℤ)) ^ 2 ≠ 0 := by
      by_cases hd4 : d = 4
      · subst hd4; norm_num
      · have : (d : ℤ) ^ 2 < ((k + (d + 1) : ℕ) : ℤ) ^ 2 := by
          nlinarith [show (d : ℤ) < ((k + (d + 1) : ℕ) : ℤ) by omega, show (0 : ℤ) ≤ d by omega]
        have : (1 : ℤ) ≤ (4 - (d : ℤ)) ^ 2 := by
          rcases lt_or_gt_of_ne (by omega : (4 - (d : ℤ)) ≠ 0) with h | h <;> nlinarith
        nlinarith [sq_nonneg ((k + (d + 1) : ℕ) : ℤ)]
    simp only [eval_one, eval_X, eval_mul, eval_add, eval_sub, eval_pow, eval_C, one_smul]
    exact thm_regular_crw_det_of_ne G hreg hd K hdK ((k + (d + 1) : ℕ) : K) fun h ↦
      hden_int (by exact_mod_cast h)
  simpa only [eval_one, eval_X, eval_mul, eval_add, eval_sub, eval_pow, eval_C, one_smul] using
    hres

private lemma cor_regular_crw_charpoly_det_of_ne_zero {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    (K : Type*) [Field K] [CharZero K] {lam : K} (hlam : lam ≠ 0) :
    (lam • (1 : Matrix G.Dart G.Dart K) - groverCRWMatrix G K).det =
      ((d : K) ^ 2 * lam ^ 2 - (4 - (d : K)) ^ 2) ^ (G.edgeFinset.card - Fintype.card V) /
        (d : K) ^ (2 * G.edgeFinset.card) *
        (((d : K) * ((d : K) * lam ^ 2 + (4 - (d : K)))) • (1 : Matrix V V K) -
          (4 * lam) • G.adjMatrix K).det := by
  let u : K := lam⁻¹
  have hscale : lam • (1 : Matrix G.Dart G.Dart K) - groverCRWMatrix G K =
      lam • (1 - u • groverCRWMatrix G K) := by
    rw [smul_sub, smul_smul]; simp [u, mul_inv_cancel₀ hlam]
  rw [hscale, Matrix.det_smul, G.dart_card_eq_twice_card_edges, thm_regular_crw_det G hreg hd K u]
  have hpow : lam ^ (2 * G.edgeFinset.card) =
      lam ^ (2 * (G.edgeFinset.card - Fintype.card V)) * lam ^ (2 * Fintype.card V) := by
    rw [← pow_add, ← mul_add, Nat.sub_add_cancel (card_vert_le_card_edges_of_regular G hreg hd)]
  have hfac1 : lam ^ (2 * (G.edgeFinset.card - Fintype.card V)) *
        ((d : K) ^ 2 - u ^ 2 * (4 - (d : K)) ^ 2) ^ (G.edgeFinset.card - Fintype.card V) =
      ((d : K) ^ 2 * lam ^ 2 - (4 - (d : K)) ^ 2) ^ (G.edgeFinset.card - Fintype.card V) := by
    rw [pow_mul, ← mul_pow]; exact congrArg (· ^ _) (by simp [u]; field_simp [hlam])
  have hfac2 : lam ^ (2 * Fintype.card V) *
        (((d : K) * ((d : K) + (4 - (d : K)) * u ^ 2)) • (1 : Matrix V V K) -
          (4 * u) • G.adjMatrix K).det =
      (((d : K) * ((d : K) * lam ^ 2 + (4 - (d : K)))) • (1 : Matrix V V K) -
        (4 * lam) • G.adjMatrix K).det := by
    rw [pow_mul, ← Matrix.det_smul]; congr 1; ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, u]
    by_cases hxy : x = y <;> simp [hxy] <;> field_simp [hlam]
  have hreord (a b c1 c2 e : K) : (a * b) * (c1 / c2 * e) = (a * c1) / c2 * (b * e) := by ring
  rw [hpow, hreord, hfac1, hfac2]

/-- **Corollary 2 (first identity)** (`arXiv:2012.09619`, Section 5): characteristic polynomial
formula for `groverCRWMatrix G K` over any characteristic zero field `K` and all `lam : K`. -/
theorem cor_regular_crw_charpoly_det {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    (K : Type*) [Field K] [CharZero K] (lam : K) :
    (lam • (1 : Matrix G.Dart G.Dart K) - groverCRWMatrix G K).det =
      ((d : K) ^ 2 * lam ^ 2 - (4 - (d : K)) ^ 2) ^ (G.edgeFinset.card - Fintype.card V) /
        (d : K) ^ (2 * G.edgeFinset.card) *
        (((d : K) * ((d : K) * lam ^ 2 + (4 - (d : K)))) • (1 : Matrix V V K) -
          (4 * lam) • G.adjMatrix K).det := by
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hres := eq_div_of_poly_shift ((d : K) ^ (2 * G.edgeFinset.card)) (pow_ne_zero _ hdK)
    (groverCRWMatrix G K) (G.adjMatrix K) X 1
    (C (d : K) * (C (d : K) * X ^ 2 + C (4 - (d : K)))) (C 4 * X)
    ((C ((d : K) ^ 2) * X ^ 2 - C ((4 - (d : K)) ^ 2)) ^ (G.edgeFinset.card - Fintype.card V))
    1 lam fun k ↦ by
    simp only [eval_one, eval_X, eval_mul, eval_add, eval_sub, eval_pow, eval_C, one_smul]
    exact cor_regular_crw_charpoly_det_of_ne_zero G hreg hd K (Nat.cast_ne_zero.mpr (by omega))
  simpa only [eval_one, eval_X, eval_mul, eval_add, eval_sub, eval_pow, eval_C, one_smul] using
    hres

/-- **Corollary 2 (second identity / spectral mapping)** (`arXiv:2012.09619`, Section 5):
factorization of `det (lam I - P)` for `lam ≠ 0`. -/
theorem cor_regular_crw_spectral_mapping {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    (K : Type*) [Field K] [CharZero K] {lam : K} (hlam : lam ≠ 0) :
    (lam • (1 : Matrix G.Dart G.Dart K) - groverCRWMatrix G K).det =
      (lam ^ 2 - (4 / (d : K) - 1) ^ 2) ^ (G.edgeFinset.card - Fintype.card V) *
        lam ^ Fintype.card V *
        ((lam + (4 / (d : K) - 1) / lam) • (1 : Matrix V V K) -
          (4 / (d : K) ^ 2) • G.adjMatrix K).det := by
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cor_regular_crw_charpoly_det G hreg hd K lam]
  have hle := card_vert_le_card_edges_of_regular G hreg hd
  have hbase : (d : K) ^ 2 * lam ^ 2 - (4 - (d : K)) ^ 2 =
      (d : K) ^ 2 * (lam ^ 2 - (4 / (d : K) - 1) ^ 2) := by
    rw [div_sub_one hdK, div_pow]; field_simp [hdK]
  have hmat : ((d : K) * ((d : K) * lam ^ 2 + (4 - (d : K)))) • (1 : Matrix V V K) -
        (4 * lam) • G.adjMatrix K =
      ((d : K) ^ 2 * lam) • ((lam + (4 / (d : K) - 1) / lam) • (1 : Matrix V V K) -
        (4 / (d : K) ^ 2) • G.adjMatrix K) := by
    ext x y; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x = y <;> simp [hxy] <;> field_simp [hdK, hlam]
  rw [hbase, mul_pow, ← pow_mul, hmat, Matrix.det_smul, mul_pow, ← pow_mul,
    show 2 * G.edgeFinset.card = 2 * (G.edgeFinset.card - Fintype.card V) + 2 * Fintype.card V
      by omega, pow_add]
  field_simp [pow_ne_zero (2 * Fintype.card V) hdK,
    pow_ne_zero (2 * (G.edgeFinset.card - Fintype.card V)) hdK]

end RegularCRWDet

/-! ### 2. Complex Spectrum of the Regular-Graph CRW (Corollary 3) -/

section RegularCRWSpectrum

private lemma eval_charpoly_eq_det {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (x : R) : M.charpoly.eval x = (x • (1 : Matrix n n R) - M).det := by
  rw [Matrix.charpoly, ← coe_evalRingHom, RingHom.map_det]; congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, charmatrix_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, coe_evalRingHom, eval_sub, eval_C]
  by_cases hij : i = j <;> simp [hij]

private lemma ringHom_map_charpoly {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix n n R) :
    (M.map φ).charpoly = M.charpoly.map φ := by
  rw [Matrix.charpoly, Matrix.charpoly, ← coe_mapRingHom, RingHom.map_det]; congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, charmatrix_apply, coe_mapRingHom,
    Polynomial.map_sub, Polynomial.map_C]; by_cases hij : i = j <;> simp [hij]

-- The complex root multiset of `(G.adjMatrix ℂ).charpoly` is the cast of the real root multiset.
private lemma roots_charpoly_adjMatrix_complex {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    (G.adjMatrix ℂ).charpoly.roots = (G.adjMatrix ℝ).charpoly.roots.map Complex.ofReal := by
  have hHerm : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  have hcpR : (G.adjMatrix ℝ).charpoly =
      ((G.adjMatrix ℝ).charpoly.roots.map fun t : ℝ ↦ X - C t).prod := by
    have hcp := hHerm.charpoly_eq
    have hroots : (G.adjMatrix ℝ).charpoly.roots = Finset.univ.val.map hHerm.eigenvalues := by
      rw [hcp, roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)]
      simp [roots_X_sub_C]
    rw [hroots, Multiset.map_map, Function.comp_def, hcp]; rfl
  have hmap : (G.adjMatrix ℝ).map Complex.ofRealHom = G.adjMatrix ℂ := by
    ext x y; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
  have hcpC : (G.adjMatrix ℂ).charpoly =
      (((G.adjMatrix ℝ).charpoly.roots.map Complex.ofReal).map fun z : ℂ ↦ X - C z).prod := by
    conv_lhs => rw [← hmap, ringHom_map_charpoly, hcpR, Polynomial.map_multiset_prod,
      Multiset.map_map]
    rw [Multiset.map_map]; exact congrArg Multiset.prod (Multiset.map_congr rfl fun t _ ↦ by simp)
  rw [hcpC, roots_multiset_prod_X_sub_C]

private lemma card_roots_adjMatrix_complex {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    (G.adjMatrix ℂ).charpoly.roots.card = Fintype.card V := by
  rw [splits_iff_card_roots.mp (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim]

private lemma poly_regular_crw_charpoly {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    (groverCRWMatrix G ℂ).charpoly =
      (X - C ((4 - (d : ℂ)) / d)) ^ (G.edgeFinset.card - Fintype.card V) *
        (X - C (-((4 - (d : ℂ)) / d))) ^ (G.edgeFinset.card - Fintype.card V) *
        (((G.adjMatrix ℂ).charpoly.roots.bind fun lamA : ℂ ↦
          ({(2 * lamA + Complex.sqrt (4 * lamA ^ 2 - (d : ℂ) ^ 3 * (4 - d))) / (d : ℂ) ^ 2,
            (2 * lamA - Complex.sqrt (4 * lamA ^ 2 - (d : ℂ) ^ 3 * (4 - d))) /
              (d : ℂ) ^ 2} : Multiset ℂ)).map fun r ↦ X - C r).prod := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let α : ℂ := (4 - (d : ℂ)) / d
  let rPlus : ℂ → ℂ := fun lamA ↦
    (2 * lamA + Complex.sqrt (4 * lamA ^ 2 - (d : ℂ) ^ 3 * (4 - d))) / (d : ℂ) ^ 2
  let rMinus : ℂ → ℂ := fun lamA ↦
    (2 * lamA - Complex.sqrt (4 * lamA ^ 2 - (d : ℂ) ^ 3 * (4 - d))) / (d : ℂ) ^ 2
  have hquad (lamA z : ℂ) : (d : ℂ) ^ 2 * ((z - rPlus lamA) * (z - rMinus lamA)) =
      (d : ℂ) * ((d : ℂ) * z ^ 2 + (4 - (d : ℂ))) - 4 * z * lamA := by
    set s := Complex.sqrt (4 * lamA ^ 2 - (d : ℂ) ^ 3 * (4 - d))
    have hsq : s ^ 2 = 4 * lamA ^ 2 - (d : ℂ) ^ 3 * (4 - d) := Complex.sq_sqrt _
    have hdiff : (d : ℂ) ^ 2 * ((z - (2 * lamA + s) / (d : ℂ) ^ 2) *
          (z - (2 * lamA - s) / (d : ℂ) ^ 2)) =
        (d : ℂ) ^ 2 * z ^ 2 - 4 * z * lamA + (4 * lamA ^ 2 - s ^ 2) / (d : ℂ) ^ 2 := by
      field_simp [hdC]; ring
    dsimp only [rPlus, rMinus]; rw [hdiff, hsq]; field_simp [hdC]; ring
  have hA_card := card_roots_adjMatrix_complex G
  have hle := card_vert_le_card_edges_of_regular G hreg hd
  apply Polynomial.funext; intro z; rw [eval_charpoly_eq_det,
    cor_regular_crw_charpoly_det G hreg hd ℂ z]
  set c : ℂ := (d : ℂ) * ((d : ℂ) * z ^ 2 + (4 - (d : ℂ)))
  have hdetA : (c • (1 : Matrix V V ℂ) - (4 * z) • G.adjMatrix ℂ).det =
      (d : ℂ) ^ (2 * Fintype.card V) *
        ((G.adjMatrix ℂ).charpoly.roots.map fun lamA ↦
          (z - rPlus lamA) * (z - rMinus lamA)).prod := by
    rw [← show ((G.adjMatrix ℂ).charpoly.roots.map fun _ ↦ (d : ℂ) ^ 2).prod =
        (d : ℂ) ^ (2 * Fintype.card V) by simp [hA_card, ← pow_mul, mul_comm],
      ← Multiset.prod_map_mul]; simp_rw [hquad]
    by_cases hz : z = 0
    · subst hz; simp [c, hA_card]
    · have h4z : 4 * z ≠ 0 := mul_ne_zero (by norm_num) hz
      let w : ℂ := c / (4 * z)
      have hevA : (w • (1 : Matrix V V ℂ) - G.adjMatrix ℂ).det =
          ((G.adjMatrix ℂ).charpoly.roots.map fun lamA ↦ w - lamA).prod := by
        rw [← eval_charpoly_eq_det]
        conv_lhs => rw [(IsAlgClosed.splits (G.adjMatrix ℂ).charpoly).eq_prod_roots_of_monic
          (Matrix.charpoly_monic _)]
        simp [eval_multiset_prod, Multiset.map_map]
      rw [show c • (1 : Matrix V V ℂ) - (4 * z) • G.adjMatrix ℂ =
          (4 * z) • (w • (1 : Matrix V V ℂ) - G.adjMatrix ℂ) by
          rw [smul_sub, smul_smul, show 4 * z * w = c from mul_div_cancel₀ _ h4z],
        Matrix.det_smul, hevA, ← hA_card, ← show ((G.adjMatrix ℂ).charpoly.roots.map fun _ ↦
          4 * z).prod = (4 * z) ^ (G.adjMatrix ℂ).charpoly.roots.card by simp,
        ← Multiset.prod_map_mul]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun lamA _ ↦ by
        dsimp only [w, c]; field_simp [h4z])
  have hpre : ((d : ℂ) ^ 2 * z ^ 2 - (4 - (d : ℂ)) ^ 2) ^ (G.edgeFinset.card - Fintype.card V) /
        (d : ℂ) ^ (2 * G.edgeFinset.card) * (d : ℂ) ^ (2 * Fintype.card V) =
      (z - α) ^ (G.edgeFinset.card - Fintype.card V) *
        (z - -α) ^ (G.edgeFinset.card - Fintype.card V) := by
    have hbase : ((d : ℂ) ^ 2 * z ^ 2 - (4 - (d : ℂ)) ^ 2) / (d : ℂ) ^ 2 = (z - α) * (z - -α) := by
      dsimp only [α]; field_simp [hdC]; ring
    rw [show 2 * G.edgeFinset.card = 2 * (G.edgeFinset.card - Fintype.card V) + 2 * Fintype.card V
        by omega, pow_add, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ hdC), pow_mul, ← div_pow,
      hbase, mul_pow]
  rw [hdetA, ← mul_assoc, hpre]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_multiset_prod, Multiset.map_map,
    Multiset.map_bind, Multiset.prod_bind]
  refine congrArg ((z - α) ^ _ * (z - -α) ^ _ * ·)
    (congrArg Multiset.prod (Multiset.map_congr rfl fun lamA _ ↦ ?_))
  simp [rPlus, rMinus, Multiset.insert_eq_cons]

/-- **Corollary 3 (eigenvalue multiset)** (`arXiv:2012.09619`, Section 5): complex eigenvalue
multiset of `groverCRWMatrix G ℂ` for a finite `d`-regular graph (`2 ≤ d`). -/
theorem cor_regular_crw_charpoly_roots {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    (groverCRWMatrix G ℂ).charpoly.roots =
      ((G.adjMatrix ℂ).charpoly.roots.bind fun lamA ↦
        ({(2 * lamA + Complex.sqrt (4 * lamA ^ 2 - (d : ℂ) ^ 3 * (4 - d))) / (d : ℂ) ^ 2,
          (2 * lamA - Complex.sqrt (4 * lamA ^ 2 - (d : ℂ) ^ 3 * (4 - d))) / (d : ℂ) ^ 2} :
          Multiset ℂ)) +
        Multiset.replicate (G.edgeFinset.card - Fintype.card V) ((4 - (d : ℂ)) / d) +
        Multiset.replicate (G.edgeFinset.card - Fintype.card V) (-((4 - (d : ℂ)) / d)) := by
  have hne : ((X - C ((4 - (d : ℂ)) / d)) ^ (G.edgeFinset.card - Fintype.card V) *
        (X - C (-((4 - (d : ℂ)) / d))) ^ (G.edgeFinset.card - Fintype.card V)) *
      (((G.adjMatrix ℂ).charpoly.roots.bind fun lamA : ℂ ↦
        ({(2 * lamA + Complex.sqrt (4 * lamA ^ 2 - (d : ℂ) ^ 3 * (4 - d))) / (d : ℂ) ^ 2,
          (2 * lamA - Complex.sqrt (4 * lamA ^ 2 - (d : ℂ) ^ 3 * (4 - d))) /
            (d : ℂ) ^ 2} : Multiset ℂ)).map fun r ↦ X - C r).prod ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
      (pow_ne_zero _ (X_sub_C_ne_zero _))) (Multiset.prod_ne_zero fun hp ↦ ?_)
    rcases Multiset.mem_map.mp hp with ⟨r, _, hr⟩; exact X_sub_C_ne_zero r hr
  rw [poly_regular_crw_charpoly G hreg hd, roots_mul hne, roots_mul (mul_ne_zero
    (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _))),
    roots_pow, roots_pow, roots_X_sub_C, roots_X_sub_C, roots_multiset_prod_X_sub_C]
  simp only [Multiset.nsmul_singleton]; abel

/-- **Corollary 3 (real adjacency eigenvalue form)** (`arXiv:2012.09619`, Section 5). -/
theorem cor_regular_crw_charpoly_roots_real {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    (groverCRWMatrix G ℂ).charpoly.roots =
      ((G.adjMatrix ℝ).charpoly.roots.bind fun lamA : ℝ ↦
        ({(2 * (lamA : ℂ) + Complex.sqrt (4 * (lamA : ℂ) ^ 2 - (d : ℂ) ^ 3 * (4 - d))) /
            (d : ℂ) ^ 2,
          (2 * (lamA : ℂ) - Complex.sqrt (4 * (lamA : ℂ) ^ 2 - (d : ℂ) ^ 3 * (4 - d))) /
            (d : ℂ) ^ 2} : Multiset ℂ)) +
        Multiset.replicate (G.edgeFinset.card - Fintype.card V) ((4 - (d : ℂ)) / d) +
        Multiset.replicate (G.edgeFinset.card - Fintype.card V) (-((4 - (d : ℂ)) / d)) := by
  rw [cor_regular_crw_charpoly_roots G hreg hd, roots_charpoly_adjMatrix_complex G,
    Multiset.bind_map]

/-- **Corollary 3 (spectrum membership)** (`arXiv:2012.09619`, Section 5). -/
theorem cor_regular_crw_spec {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) (lam : ℂ) :
    lam ∈ (groverCRWMatrix G ℂ).charpoly.roots ↔
      (∃ lamA ∈ (G.adjMatrix ℂ).charpoly.roots,
        lam = (2 * lamA + Complex.sqrt (4 * lamA ^ 2 - (d : ℂ) ^ 3 * (4 - d))) / (d : ℂ) ^ 2 ∨
        lam = (2 * lamA - Complex.sqrt (4 * lamA ^ 2 - (d : ℂ) ^ 3 * (4 - d))) / (d : ℂ) ^ 2) ∨
      (Fintype.card V < G.edgeFinset.card ∧
        (lam = (4 - (d : ℂ)) / d ∨ lam = -((4 - (d : ℂ)) / d))) := by
  rw [cor_regular_crw_charpoly_roots G hreg hd]
  simp only [Multiset.mem_add, Multiset.mem_bind, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton, Multiset.mem_replicate]
  rw [show (G.edgeFinset.card - Fintype.card V ≠ 0 ↔ Fintype.card V < G.edgeFinset.card) by omega]
  constructor
  · rintro ((⟨lamA, hlamA, h⟩ | ⟨hlt, rfl⟩) | ⟨hlt, rfl⟩)
    exacts [Or.inl ⟨lamA, hlamA, h⟩, Or.inr ⟨hlt, Or.inl rfl⟩, Or.inr ⟨hlt, Or.inr rfl⟩]
  · rintro (⟨lamA, hlamA, h⟩ | ⟨hlt, rfl | rfl⟩)
    exacts [Or.inl (Or.inl ⟨lamA, hlamA, h⟩), Or.inl (Or.inr ⟨hlt, rfl⟩), Or.inr ⟨hlt, rfl⟩]

end RegularCRWSpectrum

/-! ### 3. The `d = 4` Simple Random Walk Reduction and Hadamard Property (Lines 577–583) -/

section FourRegularAndHadamard

/-- For `G.IsRegularOfDegree 4` and `(2 : K) ≠ 0`, `groverCRWMatrix G K` has weight `4⁻¹`. -/
theorem groverCRWMatrix_four_regular_apply {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (e f : G.Dart) :
    groverCRWMatrix G K e f = if f.snd = e.fst then (4 : K)⁻¹ else 0 := by
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  rw [groverCRWMatrix_apply, hreg f.snd, Nat.cast_ofNat]
  by_cases hfe : f = e.symm
  · subst hfe; have hfsnd : e.symm.snd = e.fst := rfl
    simp only [↓reduceIte, hfsnd]; exact eq_inv_of_mul_eq_one_left (by field_simp [h4]; norm_num)
  · by_cases hba : f.snd = e.fst
    · simp only [hfe, hba, ↓reduceIte]; exact eq_inv_of_mul_eq_one_left (by field_simp [h4])
    · simp [hfe, hba]

/-- For `G.IsRegularOfDegree 4` (`[CharZero K]`), `groverCRWMatrix G K` is the transpose of
`regularUniformCRWMatrix G 4 K`. -/
theorem groverCRWMatrix_four_regular_eq_transpose_uniform {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (K : Type*) [Field K] [CharZero K] :
    groverCRWMatrix G K = (regularUniformCRWMatrix G 4 K)ᵀ := by
  ext e f; rw [groverCRWMatrix_four_regular_apply G hreg K (Nat.cast_ne_zero.mpr (by decide)) e f,
    Matrix.transpose_apply, regularUniformCRWMatrix_apply, Nat.cast_ofNat]

/-- When `G.IsRegularOfDegree 4`, `groverCRWMatrix G K` and `regularUniformCRWMatrix G 4 K` share
the same characteristic polynomial. -/
theorem charpoly_groverCRWMatrix_four_regular {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (K : Type*) [Field K] [CharZero K] :
    (groverCRWMatrix G K).charpoly = (regularUniformCRWMatrix G 4 K).charpoly := by
  rw [groverCRWMatrix_four_regular_eq_transpose_uniform G hreg K, Matrix.charpoly_transpose]

/-- A normalized complex Hadamard matrix (`n × n`): unitary with all entries of modulus `1 / √n`. -/
def IsNormalizedHadamard {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : Prop :=
  M ∈ Matrix.unitaryGroup n ℂ ∧ ∀ i j : n, ‖M i j‖ = 1 / Real.sqrt (Fintype.card n)

/-- Definitional characterization of `IsNormalizedHadamard`. -/
theorem isNormalizedHadamard_iff {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    IsNormalizedHadamard M ↔
      M ∈ Matrix.unitaryGroup n ℂ ∧ ∀ i j : n, ‖M i j‖ = 1 / Real.sqrt (Fintype.card n) :=
  Iff.rfl

/-- Equivalence between `IsNormalizedHadamard M` and `Matrix.IsHadamard` after scaling by `√n`. -/
theorem isNormalizedHadamard_iff_smul_isHadamard {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    IsNormalizedHadamard M ↔ ((Real.sqrt (Fintype.card n) : ℂ) • M).IsHadamard := by
  by_cases hcard : Fintype.card n = 0
  · have he := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨fun _ ↦ ⟨fun i ↦ he.elim i, by ext i; exact he.elim i, by ext i; exact he.elim i⟩,
      fun _ ↦ ⟨Matrix.mem_unitaryGroup_iff.mpr (by ext i; exact he.elim i), fun i ↦ he.elim i⟩⟩
  · have hpos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card n) := Real.sqrt_pos.mpr hpos
    let s : ℂ := (Real.sqrt (Fintype.card n) : ℂ)
    have hstar : s * star s = (Fintype.card n : ℂ) := by
      dsimp only [s]; rw [Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast Real.mul_self_sqrt hpos.le
    have hsmul_mul : (s • M) * (s • M)ᴴ = (Fintype.card n : ℂ) • (M * star M) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hstar,
        Matrix.star_eq_conjTranspose]
    have hmul_smul : (s • M)ᴴ * (s • M) = (Fintype.card n : ℂ) • (star M * M) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_comm (star _), hstar, Matrix.star_eq_conjTranspose]
    change IsNormalizedHadamard M ↔ (s • M).IsHadamard
    rw [Matrix.isHadamard_iff, isNormalizedHadamard_iff]; constructor
    · rintro ⟨hU, hentry⟩; refine ⟨fun i j ↦ ?_, ?_, ?_⟩
      · rw [Unitary.mem_iff, Matrix.smul_apply, smul_eq_mul]
        have hnorm : ‖s * M i j‖ = 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, hentry i j]
          field_simp [hsqrt_pos.ne']
        have hmul : (s * M i j) * star (s * M i j) = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
        exact ⟨by rwa [mul_comm], hmul⟩
      · rw [hsmul_mul, Matrix.mem_unitaryGroup_iff.mp hU]
      · rw [hmul_smul, Matrix.mem_unitaryGroup_iff'.mp hU]
    · rintro ⟨hentry, hmul, _⟩; refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, fun i j ↦ ?_⟩
      · rw [hsmul_mul] at hmul
        exact smul_right_injective (Matrix n n ℂ) (Nat.cast_ne_zero.mpr hcard) hmul
      · have hre := congrArg Complex.re (show star (s * M i j) * (s * M i j) = 1 by
          simpa [Matrix.smul_apply, smul_eq_mul] using (Unitary.mem_iff.mp (hentry i j)).1)
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
          Complex.normSq_eq_norm_sq] at hre
        have hnorm : ‖s * M i j‖ = 1 := by nlinarith [norm_nonneg (s * M i j)]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le] at hnorm
        exact (eq_div_iff hsqrt_pos.ne').mpr (by rw [mul_comm]; exact hnorm)

/-- The `d × d` local Grover coin `C_d` (`2/d - 1` on the diagonal, `2/d` off-diagonal). -/
noncomputable def localGroverCoin (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ if i = j then 2 / (d : ℂ) - 1 else 2 / (d : ℂ)

/-- Definitional expansion of `localGroverCoin`. -/
theorem localGroverCoin_def (d : ℕ) :
    localGroverCoin d = Matrix.of fun i j ↦ if i = j then 2 / (d : ℂ) - 1 else 2 / (d : ℂ) := by
  rfl

/-- Entrywise formula for `localGroverCoin`. -/
@[simp, grind =]
theorem localGroverCoin_apply (d : ℕ) (i j : Fin d) :
    localGroverCoin d i j = if i = j then 2 / (d : ℂ) - 1 else 2 / (d : ℂ) := by rfl

/-- For `1 ≤ d`, `localGroverCoin d` is a complex unitary matrix. -/
theorem localGroverCoin_mem_unitaryGroup {d : ℕ} (hd : 1 ≤ d) :
    localGroverCoin d ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let J : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun _ _ ↦ 1
  have hC : localGroverCoin d = (2 / (d : ℂ)) • J - 1 := by
    ext i j; simp only [localGroverCoin_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, J, Matrix.of_apply, smul_eq_mul]; split_ifs <;> ring
  have hstar : star (localGroverCoin d) = localGroverCoin d := by
    ext i j; simp only [Matrix.star_apply, localGroverCoin_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hJJ : J * J = (d : ℂ) • J := by ext i j; simp [J, Matrix.mul_apply]
  rw [Matrix.mem_unitaryGroup_iff, hstar, hC, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, J, Matrix.of_apply,
    smul_eq_mul]; by_cases hij : i = j <;> simp [hij] <;> field_simp [hdC] <;> ring

/-- For `1 ≤ d`, `localGroverCoin d` is normalized Hadamard iff `d = 1` or `d = 4`. -/
theorem localGroverCoin_isNormalizedHadamard_iff {d : ℕ} (hd : 1 ≤ d) :
    IsNormalizedHadamard (localGroverCoin d) ↔ d = 1 ∨ d = 4 := by
  constructor
  · rintro ⟨_, hentry⟩; by_cases hd1 : d = 1
    · exact Or.inl hd1
    · right; have hd2 : 2 ≤ d := by omega
      have he := hentry ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [localGroverCoin_apply, ite_eq_right (by simp [Fin.ext_iff]), Fintype.card_fin] at he
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hnorm : ‖(2 / (d : ℂ))‖ = 2 / (d : ℝ) := by
        rw [show (2 / (d : ℂ)) = ((2 / (d : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hnorm] at he; have hsq := congrArg (· ^ 2) he
      simp only [div_pow, one_pow, Real.sq_sqrt hd_pos.le] at hsq
      have hmul : 4 * (d : ℝ) = (d : ℝ) ^ 2 := by field_simp [hd_pos.ne'] at hsq; nlinarith
      exact_mod_cast (show (d : ℝ) = 4 by nlinarith [hd_pos])
  · rintro (rfl | rfl)
    · refine ⟨localGroverCoin_mem_unitaryGroup hd, fun i j ↦ ?_⟩
      simp [Subsingleton.elim i j]; norm_num
    · refine ⟨localGroverCoin_mem_unitaryGroup hd, fun i j ↦ ?_⟩
      have hs4 : Real.sqrt (Fintype.card (Fin 4)) = 2 := by
        rw [Fintype.card_fin, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [localGroverCoin_apply, hs4]; split_ifs
      · norm_num [show (2 : ℂ) / 4 - 1 = ((-1 / 2 : ℝ) : ℂ) by norm_num]
      · norm_num [show (2 : ℂ) / 4 = ((1 / 2 : ℝ) : ℂ) by norm_num]

/-- For `2 ≤ d`, `localGroverCoin d` is a normalized Hadamard matrix iff `d = 4` (line 583). -/
theorem localGroverCoin_isNormalizedHadamard_iff_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    IsNormalizedHadamard (localGroverCoin d) ↔ d = 4 := by
  rw [localGroverCoin_isNormalizedHadamard_iff (by omega)]; omega

/-- The global `2m × 2m` Grover matrix `G.groverMatrix` is never normalized Hadamard when `G` has
a dart (diagonal entries vanish by looplessness). -/
theorem groverMatrix_not_isNormalizedHadamard {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Nonempty G.Dart] :
    ¬ IsNormalizedHadamard G.groverMatrix := by
  intro ⟨_, hentry⟩; obtain ⟨e⟩ := ‹Nonempty G.Dart›
  have hdiag : G.groverMatrix e e = 0 := by
    rw [G.groverMatrix_apply_eq_ite]; simp [Dart.symm_ne e |>.symm, e.adj.ne.symm]
  have he := hentry e e; rw [hdiag, norm_zero] at he
  linarith [show 0 < 1 / Real.sqrt (Fintype.card G.Dart) by positivity]

/-- For any `d`-regular graph (`1 ≤ d`) on a nonempty vertex set, `G.groverMatrix` is never
normalized Hadamard. -/
theorem not_isNormalizedHadamard_groverMatrix_of_regular {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) [Nonempty V] : ¬ IsNormalizedHadamard G.groverMatrix := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hdeg : 0 < G.degree v := by rw [hreg v]; exact hd
  rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg
  obtain ⟨w, hw⟩ := hdeg
  have : Nonempty G.Dart := ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩⟩
  exact groverMatrix_not_isNormalizedHadamard G

/-- Explicit `4`-regular counterexample to line 583: `K_5` is `4`-regular, yet
`(⊤ : SimpleGraph (Fin 5)).groverMatrix` is not normalized Hadamard. -/
theorem not_isNormalizedHadamard_groverMatrix_top_fin_five :
    (⊤ : SimpleGraph (Fin 5)).IsRegularOfDegree 4 ∧
      ¬ IsNormalizedHadamard (⊤ : SimpleGraph (Fin 5)).groverMatrix :=
  ⟨SimpleGraph.IsRegularOfDegree.top, not_isNormalizedHadamard_groverMatrix_of_regular
    (⊤ : SimpleGraph (Fin 5)) SimpleGraph.IsRegularOfDegree.top (by decide)⟩

end FourRegularAndHadamard

end Papers.arxiv_2012_09619
