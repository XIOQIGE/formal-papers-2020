module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Bourin, Eun-Young Lee, "A
   Pythagorean theorem for partitioned matrices", arXiv:2011.13261,
   https://arxiv.org/abs/2011.13261, DOI: https://doi.org/10.1090/proc/15677. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitaryOrbit.Polar
public import Papers.arxiv_2011_13261.Defs

import PaperLib.Analysis.Matrix.UnitaryOrbit.ConvexInequalities
import PaperLib.Analysis.Matrix.UnitaryOrbit.TraceWeyl
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Papers.arxiv_2011_13261.FourBlocks
import Papers.arxiv_2011_13261.Pythagorean

/-!
# Convex and Concave Function Inequalities for Partitioned Matrices (`arXiv:2011.13261`, Section 5)

Formalization of Section 5 and the abstract's cubic inequality of Jean-Christophe Bourin and
Eun-Young Lee, *A Pythagorean theorem for partitioned matrices*
(`main.tex`): convex and concave functional-calculus inequalities for
`|A|` under row- or column-compatible block partitions (square and rectangular) and 4-block
partitions, grid-partition power and trace-power corollaries, and rank-one projection column- and
row-norm bounds.

## Main declarations

- `Papers.arxiv_2011_13261.cfc_matrixAbs_ge_sum_of_convex_sqrt_rect`,
  `Papers.arxiv_2011_13261.cfc_matrixAbs_ge_sum_of_convex_sqrt`,
  `Papers.arxiv_2011_13261.cfc_matrixAbs_ge_sum_of_convex_sqrt_four_blocks`: convex
  functional-calculus lower bound `∑ k, V k * cfc ψ |P.block A k| * (V k)ᴴ ≤ cfc ψ |A|` for
  compatible and 4-block partitions.
- `Papers.arxiv_2011_13261.matrixAbs_cube_ge_sum`,
  `Papers.arxiv_2011_13261.matrixAbs_cube_ge_sum_three_blocks`,
  `Papers.arxiv_2011_13261.matrixAbs_cube_ge_sum_four_blocks`: cubic lower bound
  `∑ k, V k * |P.block A k| ^ 3 * (V k)ᴴ ≤ |A| ^ 3` for compatible, 3-block, and 4-block
  partitions.
- `Papers.arxiv_2011_13261.cfc_matrixAbs_le_sum_of_concave_sqrt_rect`,
  `Papers.arxiv_2011_13261.cfc_matrixAbs_le_sum_of_concave_sqrt`: concave functional-calculus
  upper bound `cfc φ |A| ≤ ∑ k, U k * cfc φ |P.block A k| * (U k)ᴴ` without `φ 0 = 0`,
  continuity, or invertibility assumptions.
- `Papers.arxiv_2011_13261.matrixAbs_rpow_le_sum_grid`,
  `Papers.arxiv_2011_13261.re_trace_matrixAbs_rpow_le_sum_grid`,
  `Papers.arxiv_2011_13261.matrixAbs_rpow_le_sum_colNorm_rankOneProj`: concave grid-partition
  power, trace-power, and column-norm rank-one projection upper bounds (`0 < q ≤ 2`).
- `Papers.arxiv_2011_13261.matrixAbs_rpow_ge_sum_grid`,
  `Papers.arxiv_2011_13261.re_trace_matrixAbs_rpow_ge_sum_grid`,
  `Papers.arxiv_2011_13261.re_trace_matrixAbs_rpow_grid_unbounded_at_zero`,
  `Papers.arxiv_2011_13261.matrixAbs_rpow_ge_sum_rowNorm_rankOneProj`,
  `Papers.arxiv_2011_13261.matrixAbs_rpow_ge_sum_colNorm_rankOneProj`: convex grid-partition
  power, trace-power, `s → 0⁺` divergence witness, and row- and column-norm rank-one projection
  lower bounds (`2 ≤ p`).

## Source correspondence

- `main.tex`:
  - Abstract (line 65) & Section 5 (, lines 549–552):
    `Papers.arxiv_2011_13261.matrixAbs_cube_ge_sum`,
    `Papers.arxiv_2011_13261.matrixAbs_cube_ge_sum_three_blocks`,
    `Papers.arxiv_2011_13261.cfc_matrixAbs_ge_sum_of_convex_sqrt_four_blocks`,
    `Papers.arxiv_2011_13261.matrixAbs_cube_ge_sum_four_blocks`.
  - Section 5:
    `Papers.arxiv_2011_13261.cfc_matrixAbs_ge_sum_of_convex_sqrt`,
    `Papers.arxiv_2011_13261.cfc_matrixAbs_ge_sum_of_convex_sqrt_rect`.
  - Section 5:
    `Papers.arxiv_2011_13261.cfc_matrixAbs_le_sum_of_concave_sqrt`.
  - Section 5: `Papers.arxiv_2011_13261.matrixAbs_rpow_le_sum_grid`.
  - Section 5: `Papers.arxiv_2011_13261.re_trace_matrixAbs_rpow_le_sum_grid`.
  - Section 5:
    `Papers.arxiv_2011_13261.matrixAbs_rpow_le_sum_colNorm_rankOneProj`.
  - Section 5: `Papers.arxiv_2011_13261.matrixAbs_rpow_ge_sum_grid`.
  - Section 5: `Papers.arxiv_2011_13261.re_trace_matrixAbs_rpow_ge_sum_grid`,
    `Papers.arxiv_2011_13261.re_trace_matrixAbs_rpow_grid_unbounded_at_zero`.
  - Section 5:
    `Papers.arxiv_2011_13261.matrixAbs_rpow_ge_sum_rowNorm_rankOneProj`,
    `Papers.arxiv_2011_13261.matrixAbs_rpow_ge_sum_colNorm_rankOneProj`.
  - Section 5:
    `Papers.arxiv_2011_13261.cfc_matrixAbs_ge_sum_of_convex_sqrt_rect`,
    `Papers.arxiv_2011_13261.cfc_matrixAbs_le_sum_of_concave_sqrt_rect`.

## Formalization Notes

- In  (line 636), `0 ≤ s ≤ 1` requires `0 < s ≤ 1`: at `s = 0` the exponent `1 / s`
  is undefined over `ℝ` and `(re Tr(|A| ^ (2 * s))) ^ (1 / s)` diverges as `s → 0⁺` on `A = 1`
  while the sum of block terms stays equal to `2`
  (`Papers.arxiv_2011_13261.re_trace_matrixAbs_rpow_grid_unbounded_at_zero`). See
  `README.md#formalization-notes` and `Papers/arxiv_2011_13261/README.md` for minor notational
  notes on  and .
-/

public section

namespace Papers.arxiv_2011_13261

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-! ### 1. Functional-Calculus and Continuity Helpers -/

section Helpers

private lemma cfc_comp_sqrt_sq {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosSemidef) (f : ℝ → ℝ) :
    cfc (fun t : ℝ ↦ f (Real.sqrt t)) (M ^ 2) = cfc f M := by
  have hsq : M ^ 2 = cfc (fun t : ℝ ↦ t ^ 2) M := (cfc_pow_id M 2 hM.isHermitian.isSelfAdjoint).symm
  rw [hsq, ← cfc_comp (fun t : ℝ ↦ f (Real.sqrt t)) (fun t : ℝ ↦ t ^ 2) M
    hM.isHermitian.isSelfAdjoint ((M.finite_real_spectrum.image _).continuousOn _)
    (M.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x hx ↦ by
    simp only [Function.comp_apply, Real.sqrt_sq (spectrum_nonneg_of_nonneg hM.nonneg hx)]

private lemma cfc_zero_of_zero {m : ℕ} (hm : 0 < m) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    cfc f (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine (cfc_congr (g := 0) fun x hx ↦ ?_).trans (cfc_zero ℝ _)
  have hx0 : x ∈ ({0} : Set ℝ) := by
    rwa [← spectrum.zero_eq (𝕜 := ℝ) (A := Matrix (Fin m) (Fin m) ℂ)]
  rw [Set.mem_singleton_iff.mp hx0, hf0]; rfl

private lemma matrixAbs_sq_posSemidef {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) : (B.matrixAbs ^ 2).PosSemidef := by
  rw [matrixAbs_sq]; exact posSemidef_conjTranspose_mul_self B

private lemma matrixAbs_rpow_posSemidef {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) (q : ℝ) : (B.matrixAbs ^ q).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := B.matrixAbs) (y := q))

private lemma matrixAbs_padRows {m m' n : ℕ} (hm : m ≤ m') (A : Matrix (Fin m) (Fin n) ℂ) :
    (padRows m' A).matrixAbs = A.matrixAbs := by
  rw [matrixAbs_def, matrixAbs_def, conjTranspose_mul_padRows_self hm A]

private lemma isometry_unitary_mul {l n : Type*} [Fintype l] [DecidableEq l] [DecidableEq n]
    (W : unitaryGroup l ℂ) {U : Matrix l n ℂ} (hU : Uᴴ * U = 1) :
    ((W : Matrix l l ℂ) * U)ᴴ * ((W : Matrix l l ℂ) * U) = 1 := by
  have hW : (W : Matrix l l ℂ)ᴴ * (W : Matrix l l ℂ) = 1 :=
    star_eq_conjTranspose (W : Matrix l l ℂ) ▸ mem_unitaryGroup_iff'.mp W.2
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ, hW, Matrix.mul_one, hU]

private lemma monotoneOn_comp_sqrt {ψ : ℝ → ℝ} (h : MonotoneOn ψ (Set.Ici 0)) :
    MonotoneOn (fun t : ℝ ↦ ψ (Real.sqrt t)) (Set.Ici 0) :=
  fun _ _ _ _ hxy ↦ h (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hxy)

private lemma antitoneOn_comp_sqrt {ψ : ℝ → ℝ} (h : AntitoneOn ψ (Set.Ici 0)) :
    AntitoneOn (fun t : ℝ ↦ ψ (Real.sqrt t)) (Set.Ici 0) :=
  fun _ _ _ _ hxy ↦ h (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hxy)

private lemma concaveOn_sqrt_rpow {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) :
    ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ (Real.sqrt t) ^ q) :=
  (Real.concaveOn_rpow (p := q / 2) (by linarith) (by linarith)).congr fun t ht ↦ by
    dsimp only; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht]; ring_nf

private lemma convexOn_sqrt_rpow {p : ℝ} (hp : 2 ≤ p) :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ (Real.sqrt t) ^ p) :=
  (convexOn_rpow (by linarith : (1 : ℝ) ≤ p / 2)).congr fun t ht ↦ by
    dsimp only; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht]; ring_nf

private lemma continuous_sum_finset {ι X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι X M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] {l : Filter X} (s : Finset ι) {f : ι → X → M} {a : ι → M}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Helpers

/-! ### 2. Convex Functional-Calculus Theorem and Cubic Inequality -/

section ConvexTheorem

private lemma cfc_matrixAbs_ge_sum_of_convex_sqrt_of_pythagorean {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d') (hr : 0 < P.r)
    {U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ}
    (hU : ∀ k, (U k)ᴴ * U k = 1)
    (hpyth : A.matrixAbs ^ 2 = ∑ k : Fin P.r, U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ)
    {ψ : ℝ → ℝ} (hmono : MonotoneOn ψ (Set.Ici 0) ∨ AntitoneOn ψ (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ ψ (Real.sqrt t))) (h0 : ψ 0 = 0) :
    ∃ V : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ,
      (∀ k, (V k)ᴴ * V k = 1) ∧
        ∑ k : Fin P.r, V k * cfc ψ (P.block A k).matrixAbs * (V k)ᴴ ≤ cfc ψ A.matrixAbs := by
  let g : ℝ → ℝ := fun t ↦ ψ (Real.sqrt t)
  have hg0 : g 0 = 0 := by simp [g, h0]
  have : Nonempty (Fin P.r) := ⟨⟨0, hr⟩⟩
  obtain ⟨W, hW⟩ := PosSemidef.exists_mem_unitaryGroup_cfc_sum_ge
    (t := (Finset.univ : Finset (Fin P.r))) Finset.univ_nonempty
    (X := fun k ↦ U k * (P.block A k).matrixAbs ^ 2 * (U k)ᴴ)
    (fun k _ ↦ (matrixAbs_sq_posSemidef (P.block A k)).mul_mul_conjTranspose_same (U k))
    hconv hg0.le (hmono.imp monotoneOn_comp_sqrt antitoneOn_comp_sqrt)
  rw [← hpyth, cfc_comp_sqrt_sq (posSemidef_matrixAbs A) ψ] at hW
  refine ⟨fun k ↦ (W k : Matrix (Fin d') (Fin d') ℂ) * U k,
    fun k ↦ isometry_unitary_mul (W k) (hU k),
    (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)).trans hW⟩
  rw [(matrixAbs_sq_posSemidef (P.block A k)).isHermitian.cfc_isometry_conj_of_map_zero
      (hU k) hg0, cfc_comp_sqrt_sq (posSemidef_matrixAbs (P.block A k)) ψ]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- **Convex functional-calculus inequality for rectangular compatible block partitions.** If
`P : BlockPartition d d'` is row- or column-compatible and `ψ : ℝ → ℝ` is monotone or antitone on
`[0, ∞)` with `t ↦ ψ (√t)` convex on `[0, ∞)` and `ψ 0 = 0`, then there exist isometries
`V k : Matrix (Fin d') (Fin (P.colLen k)) ℂ` such that
`∑ k, V k * cfc ψ |P.block A k| * (V k)ᴴ ≤ cfc ψ |A|`. -/
theorem cfc_matrixAbs_ge_sum_of_convex_sqrt_rect {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d')
    (hP : P.IsRowCompatible ∨ P.IsColCompatible)
    {ψ : ℝ → ℝ} (hmono : MonotoneOn ψ (Set.Ici 0) ∨ AntitoneOn ψ (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ ψ (Real.sqrt t))) (h0 : ψ 0 = 0) :
    ∃ V : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ,
      (∀ k, (V k)ᴴ * V k = 1) ∧
        ∑ k : Fin P.r, V k * cfc ψ (P.block A k).matrixAbs * (V k)ᴴ ≤ cfc ψ A.matrixAbs := by
  let g : ℝ → ℝ := fun t ↦ ψ (Real.sqrt t)
  have hg0 : g 0 = 0 := by simp [g, h0]
  rcases Nat.eq_zero_or_pos P.r with hr0 | hrpos
  · have hfin (k : Fin P.r) : False := by have := k.isLt; omega
    refine ⟨fun k ↦ False.elim (hfin k), fun k ↦ False.elim (hfin k), ?_⟩
    rw [Finset.sum_eq_zero fun k _ ↦ False.elim (hfin k)]
    have hnot : ¬ (0 < d ∧ 0 < d') := by rw [← P.r_pos_iff]; omega
    rcases Nat.eq_zero_or_pos d' with rfl | hd'
    · exact le_of_eq (Subsingleton.elim _ _)
    · have hd0 : d = 0 := by omega
      subst hd0
      have hA0 : A.matrixAbs = 0 := by
        rw [matrixAbs_def, show Aᴴ * A = 0 by ext i j; simp [Matrix.mul_apply], CFC.sqrt_zero]
      rw [hA0, ← cfc_comp_sqrt_sq PosSemidef.zero ψ, zero_pow two_ne_zero, cfc_zero_of_zero hd' hg0]
  · obtain ⟨U, hU, hpyth⟩ := pythagorean_blockPartition A P hP
    exact cfc_matrixAbs_ge_sum_of_convex_sqrt_of_pythagorean A P hrpos hU hpyth hmono hconv h0

/-- **Convex functional-calculus inequality for square compatible block partitions.** If
`P : BlockPartition d d` is row- or column-compatible and `ψ : ℝ → ℝ` is monotone or antitone on
`[0, ∞)` with `t ↦ ψ (√t)` convex on `[0, ∞)` and `ψ 0 = 0`, then there exist isometries
`V k : Matrix (Fin d) (Fin (P.colLen k)) ℂ` such that
`∑ k, V k * cfc ψ |P.block A k| * (V k)ᴴ ≤ cfc ψ |A|`. -/
theorem cfc_matrixAbs_ge_sum_of_convex_sqrt {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (P : BlockPartition d d)
    (hP : P.IsRowCompatible ∨ P.IsColCompatible)
    {ψ : ℝ → ℝ} (hmono : MonotoneOn ψ (Set.Ici 0) ∨ AntitoneOn ψ (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ ψ (Real.sqrt t))) (h0 : ψ 0 = 0) :
    ∃ V : ∀ k : Fin P.r, Matrix (Fin d) (Fin (P.colLen k)) ℂ,
      (∀ k, (V k)ᴴ * V k = 1) ∧
        ∑ k : Fin P.r, V k * cfc ψ (P.block A k).matrixAbs * (V k)ᴴ ≤ cfc ψ A.matrixAbs :=
  cfc_matrixAbs_ge_sum_of_convex_sqrt_rect A P hP hmono hconv h0

/-- **Four-block convex functional-calculus inequality.** For any contiguous 4-block partition
`P : BlockPartition d d'` of `A` and `ψ : ℝ → ℝ` monotone or antitone on `[0, ∞)` with
`t ↦ ψ (√t)` convex on `[0, ∞)` and `ψ 0 = 0`, there exist isometries
`V k : Matrix (Fin d') (Fin (P.colLen k)) ℂ` such that
`∑ k, V k * cfc ψ |P.block A k| * (V k)ᴴ ≤ cfc ψ |A|`. -/
theorem cfc_matrixAbs_ge_sum_of_convex_sqrt_four_blocks {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d') (hr : P.r = 4)
    {ψ : ℝ → ℝ} (hmono : MonotoneOn ψ (Set.Ici 0) ∨ AntitoneOn ψ (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ ψ (Real.sqrt t))) (h0 : ψ 0 = 0) :
    ∃ V : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ,
      (∀ k, (V k)ᴴ * V k = 1) ∧
        ∑ k : Fin P.r, V k * cfc ψ (P.block A k).matrixAbs * (V k)ᴴ ≤ cfc ψ A.matrixAbs := by
  obtain ⟨U, hU, hpyth⟩ := pythagorean_four_blocks A P hr
  exact cfc_matrixAbs_ge_sum_of_convex_sqrt_of_pythagorean A P (by omega) hU hpyth hmono hconv h0

/-- **Cubic modulus lower bound for compatible block partitions.** For any row- or
column-compatible block partition `P : BlockPartition d d'` of `A`, there exist isometries
`V k : Matrix (Fin d') (Fin (P.colLen k)) ℂ` with
`∑ k, V k * |P.block A k| ^ 3 * (V k)ᴴ ≤ |A| ^ 3`. -/
theorem matrixAbs_cube_ge_sum {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d')
    (hP : P.IsRowCompatible ∨ P.IsColCompatible) :
    ∃ V : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ,
      (∀ k, (V k)ᴴ * V k = 1) ∧
        ∑ k : Fin P.r, V k * (P.block A k).matrixAbs ^ 3 * (V k)ᴴ ≤ A.matrixAbs ^ 3 := by
  let ψ : ℝ → ℝ := fun t ↦ t ^ 3
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ ψ (Real.sqrt t)) :=
    (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).congr fun t ht ↦ by
      dsimp only [ψ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  obtain ⟨V, hV, hle⟩ := cfc_matrixAbs_ge_sum_of_convex_sqrt_rect (ψ := ψ) A P hP
    (Or.inl fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx hxy 3) hconv (by simp [ψ])
  have hpow {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) : cfc ψ M.matrixAbs = M.matrixAbs ^ 3 :=
    cfc_pow_id M.matrixAbs 3 (isHermitian_matrixAbs M).isSelfAdjoint
  rw [hpow A] at hle
  exact ⟨V, hV, (le_of_eq (Finset.sum_congr rfl fun k _ ↦ by rw [hpow])).trans hle⟩

/-- **Three-block cubic modulus lower bound (abstract inequality).** Every contiguous 3-block
partition `P : BlockPartition d d'` of `A` admits isometries
`V k : Matrix (Fin d') (Fin (P.colLen k)) ℂ` with
`∑ k, V k * |P.block A k| ^ 3 * (V k)ᴴ ≤ |A| ^ 3`. -/
theorem matrixAbs_cube_ge_sum_three_blocks {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d') (hr : P.r = 3) :
    ∃ V : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ,
      (∀ k, (V k)ᴴ * V k = 1) ∧
        ∑ k : Fin P.r, V k * (P.block A k).matrixAbs ^ 3 * (V k)ᴴ ≤ A.matrixAbs ^ 3 :=
  matrixAbs_cube_ge_sum A P (P.isRowCompatible_or_isColCompatible_of_r_le_three hr.le)

/-- **Four-block cubic modulus lower bound.** Every contiguous 4-block partition
`P : BlockPartition d d'` of `A` admits isometries
`V k : Matrix (Fin d') (Fin (P.colLen k)) ℂ` with
`∑ k, V k * |P.block A k| ^ 3 * (V k)ᴴ ≤ |A| ^ 3`. -/
theorem matrixAbs_cube_ge_sum_four_blocks {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d') (hr : P.r = 4) :
    ∃ V : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ,
      (∀ k, (V k)ᴴ * V k = 1) ∧
        ∑ k : Fin P.r, V k * (P.block A k).matrixAbs ^ 3 * (V k)ᴴ ≤ A.matrixAbs ^ 3 := by
  let ψ : ℝ → ℝ := fun t ↦ t ^ 3
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ ψ (Real.sqrt t)) :=
    (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).congr fun t ht ↦ by
      dsimp only [ψ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  obtain ⟨V, hV, hle⟩ := cfc_matrixAbs_ge_sum_of_convex_sqrt_four_blocks (ψ := ψ) A P hr
    (Or.inl fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx hxy 3) hconv (by simp [ψ])
  have hpow {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) : cfc ψ M.matrixAbs = M.matrixAbs ^ 3 :=
    cfc_pow_id M.matrixAbs 3 (isHermitian_matrixAbs M).isSelfAdjoint
  rw [hpow A] at hle
  exact ⟨V, hV, (le_of_eq (Finset.sum_congr rfl fun k _ ↦ by rw [hpow])).trans hle⟩

end ConvexTheorem

/-! ### 3. Concave Functional-Calculus Corollary (Square and Rectangular) -/

section ConcaveCorollary

private lemma right_secant_smooth_concave {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Set.Ici 0) g) (hg_nn : ∀ t, 0 ≤ t → 0 ≤ g t) {δ : ℝ} (hδ : 0 < δ) :
    let g' : ℝ → ℝ := fun t ↦ if t ≤ δ then g 0 + (t / δ) * (g δ - g 0) else g t
    ConcaveOn ℝ (Set.Ici 0) g' ∧ (∀ t, 0 ≤ t → 0 ≤ g' t) ∧
      ContinuousOn g' (Set.Ici 0) ∧ g' 0 = g 0 ∧ (∀ t, δ ≤ t → g' t = g t) := by
  intro g'
  have hg_mono : MonotoneOn g (Set.Ici 0) := hg_conc.monotoneOn_of_nonneg hg_nn
  have hle_g : ∀ t, 0 ≤ t → g' t ≤ g t := fun t ht ↦ by
    dsimp only [g']; split_ifs with h
    · have hconc := hg_conc.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hδ.le
        (sub_nonneg.mpr ((div_le_one hδ).mpr h)) (div_nonneg ht hδ.le) (sub_add_cancel 1 (t / δ))
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ t hδ.ne'] at hconc; linarith
    · exact le_rfl
  have hle_sec : ∀ t, 0 ≤ t → g' t ≤ g 0 + (t / δ) * (g δ - g 0) := fun t ht ↦ by
    dsimp only [g']; split_ifs with h
    · exact le_rfl
    · have ht_pos : 0 < t := hδ.trans (lt_of_not_ge h)
      have hconc := hg_conc.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht
        (sub_nonneg.mpr ((div_le_one ht_pos).mpr (le_of_not_ge h))) (div_nonneg hδ.le ht_pos.le)
        (sub_add_cancel 1 (δ / t))
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ δ ht_pos.ne'] at hconc
      have hmul := mul_le_mul_of_nonneg_left
        (show (δ / t) * (g t - g 0) ≤ g δ - g 0 by linarith) (div_nonneg ht_pos.le hδ.le)
      have hcancel : (t / δ) * ((δ / t) * (g t - g 0)) = g t - g 0 := by
        field_simp [ht_pos.ne', hδ.ne']
      linarith
  have hg'_conc : ConcaveOn ℝ (Set.Ici 0) g' := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    by_cases hz : a * x + b * y ≤ δ <;> simp only [g', hz, ↓reduceIte]
    · have h1 := add_le_add (mul_le_mul_of_nonneg_left (hle_sec x hx) ha)
        (mul_le_mul_of_nonneg_left (hle_sec y hy) hb)
      have hrhs : a * (g 0 + x / δ * (g δ - g 0)) + b * (g 0 + y / δ * (g δ - g 0)) =
          g 0 + (a * x + b * y) / δ * (g δ - g 0) := by
        rw [show a * (g 0 + x / δ * (g δ - g 0)) + b * (g 0 + y / δ * (g δ - g 0)) =
          (a + b) * g 0 + (a * x + b * y) / δ * (g δ - g 0) by ring, hab, one_mul]
      linarith
    · exact (add_le_add (mul_le_mul_of_nonneg_left (hle_g x hx) ha)
        (mul_le_mul_of_nonneg_left (hle_g y hy) hb)).trans
        (by simpa only [smul_eq_mul] using hg_conc.2 hx hy ha hb hab)
  have hg'_nn : ∀ t, 0 ≤ t → 0 ≤ g' t := fun t ht ↦ by
    dsimp only [g']; split_ifs with h
    · exact add_nonneg (hg_nn 0 le_rfl) (mul_nonneg (div_nonneg ht hδ.le)
        (sub_nonneg.mpr (hg_mono le_rfl hδ.le hδ.le)))
    · exact hg_nn t ht
  have hg'_cont0 : ContinuousWithinAt g' (Set.Ici 0) 0 := by
    have hcont_aff : ContinuousWithinAt (fun t : ℝ ↦ g 0 + (t / δ) * (g δ - g 0)) (Set.Ici 0) 0 :=
      (continuous_const.add ((continuous_id.div_const δ).mul continuous_const)).continuousWithinAt
    refine hcont_aff.congr_of_eventuallyEq ?_ (by simp [g', hδ.le])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht
    simp [g', (Set.mem_Iio.mp ht).le]
  refine ⟨hg'_conc, hg'_nn, hg'_conc.continuousOn_Ici hg'_cont0, by simp [g', hδ.le], fun t ht ↦ ?_⟩
  dsimp only [g']; split_ifs with h
  · rw [le_antisymm h ht, div_self hδ.ne', one_mul, add_sub_cancel]
  · rfl

private lemma exists_pos_lt_pos_eigenvalues_fin {ι : Type*} [Finite ι] {m : ι → ℕ}
    (M : ∀ k : ι, Matrix (Fin (m k)) (Fin (m k)) ℂ) (hM : ∀ k, (M k).IsHermitian) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k (i : Fin (m k)), 0 < (hM k).eigenvalues i → δ ≤ (hM k).eigenvalues i := by
  classical
  have := Fintype.ofFinite ι
  let s : Finset ℝ :=
    (Finset.univ.biUnion fun k : ι ↦ Finset.univ.image (hM k).eigenvalues).filter (0 < ·)
  rcases s.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, zero_lt_one, fun k i hi ↦ False.elim ?_⟩
    have hmem : (hM k).eigenvalues i ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
        hi⟩
    rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
  · exact ⟨s.min' hne, (Finset.mem_filter.mp (Finset.min'_mem s hne)).2, fun k i hi ↦
      Finset.min'_le s _ (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, hi⟩)⟩

private lemma isCompact_isometrySet (m n : ℕ) :
    IsCompact {U : Matrix (Fin m) (Fin n) ℂ | Uᴴ * U = 1} := by
  have hentry (r : Fin m) (a : Fin n) : Continuous (fun U : Matrix (Fin m) (Fin n) ℂ ↦ U r a) :=
    (continuous_apply a).comp (continuous_apply r)
  have hclosed_eq : IsClosed (⋂ a : Fin n, ⋂ b : Fin n,
      {U : Matrix (Fin m) (Fin n) ℂ |
        ∑ r : Fin m, star (U r a) * U r b = (1 : Matrix (Fin n) (Fin n) ℂ) a b}) :=
    isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_eq (continuous_sum_finset Finset.univ fun r _ ↦ (hentry r a).star.mul (hentry r b))
        continuous_const
  have hclosed : IsClosed {U : Matrix (Fin m) (Fin n) ℂ | Uᴴ * U = 1} := by
    convert hclosed_eq using 1; ext U
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ← Matrix.ext_iff, Matrix.mul_apply,
      conjTranspose_apply]
  let B : Set (Matrix (Fin m) (Fin n) ℂ) :=
    Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) 1
  have hB : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  refine hB.of_isClosed_subset hclosed fun U hU i _ j _ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := congrArg Complex.re (show (Uᴴ * U) j j = 1 by rw [hU, Matrix.one_apply_eq])
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Complex.one_re,
    Complex.star_def] at h1
  have hre : ∑ r : Fin m, ‖U r j‖ ^ 2 = 1 := Eq.trans (Finset.sum_congr rfl fun r _ ↦ by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]) h1
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp <| hre ▸
    Finset.single_le_sum (f := fun r : Fin m ↦ ‖U r j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)

open scoped Matrix.Norms.L2Operator in
private lemma tendsto_cfc_of_continuousOn_Ici {m : ℕ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) {X : ℕ → Matrix (Fin m) (Fin m) ℂ}
    {X₀ : Matrix (Fin m) (Fin m) ℂ} (hX_psd : ∀ n, (X n).PosSemidef) (hX₀_psd : X₀.PosSemidef)
    (hlim : Filter.Tendsto X Filter.atTop (nhds X₀)) :
    Filter.Tendsto (fun n ↦ cfc g (X n)) Filter.atTop (nhds (cfc g X₀)) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ‖X n‖ ≤ R ∧ ‖X₀‖ ≤ R := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim.norm 1 zero_lt_one
    let M : ℝ := Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun n ↦ ‖X n‖)
    refine ⟨max M (‖X₀‖ + 1), le_trans (by positivity) (le_max_right _ _), fun n ↦ ⟨?_, ?_⟩⟩
    · by_cases hn : n < N
      · exact (Finset.le_sup' (f := fun k ↦ ‖X k‖) (Finset.mem_range.mpr (by omega))).trans
          (le_max_left _ _)
      · have hdist := hN n (not_lt.mp hn); rw [Real.dist_eq, abs_lt] at hdist
        exact (by linarith : ‖X n‖ ≤ ‖X₀‖ + 1).trans (le_max_right _ _)
    · exact (by linarith : ‖X₀‖ ≤ ‖X₀‖ + 1).trans (le_max_right _ _)
  have hspec {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosSemidef) (hMnorm : ‖M‖ ≤ R) :
      spectrum ℝ M ⊆ Set.Icc 0 R := fun x hx ↦ by
    have hnn := spectrum_nonneg_of_nonneg hM.nonneg hx
    have hxc : (x : ℂ) ∈ quasispectrum ℂ M :=
      (quasispectrum_eq_spectrum_union_zero ℂ M).symm ▸ Or.inl (spectrum.algebraMap_mem ℂ hx)
    have hle := quasispectrum.norm_le_norm_of_mem hxc
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at hle
    exact ⟨hnn, hle.trans hMnorm⟩
  exact hlim.cfc isCompact_Icc g
    (Filter.Eventually.of_forall fun n ↦ hspec (hX_psd n) (hR.2 n).1)
    (Filter.Eventually.of_forall fun n ↦ (hX_psd n).isHermitian.isSelfAdjoint)
    (hspec hX₀_psd (hR.2 0).2) hX₀_psd.isHermitian.isSelfAdjoint (hg.mono fun _ hx ↦ hx.1)

private lemma posDef_sq {m : ℕ} {B : Matrix (Fin m) (Fin m) ℂ} (hB : B.PosDef) :
    (B ^ 2).PosDef := by
  rw [show B ^ 2 = Bᴴ * B by rw [sq, hB.isHermitian.eq]]
  refine ⟨by simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose], fun x hx ↦ ?_⟩
  have hBx : B *ᵥ (fun i : Fin m ↦ x i) ≠ 0 := fun h0 ↦ by
    have hquad := hB.dotProduct_mulVec_pos (fun h ↦ hx (Finsupp.ext fun i ↦ congr_fun h i))
    rw [h0, dotProduct_zero] at hquad; exact lt_irrefl 0 hquad
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, (B *ᵥ (fun j ↦ x j)) i ≠ 0 := by
    by_contra! hall; exact hBx (funext hall)
  have hpos_sum : 0 < ∑ i : Fin m, ‖(B *ᵥ (fun j ↦ x j)) i‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
      (Finset.single_le_sum (f := fun i : Fin m ↦ ‖(B *ᵥ (fun j ↦ x j)) i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hFinsupp : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Bᴴ * B) i j * xj) =
      ((∑ i : Fin m, ‖(B *ᵥ (fun j ↦ x j)) i‖ ^ 2 : ℝ) : ℂ) := by
    calc (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Bᴴ * B) i j * xj)
        = star (fun i ↦ x i) ⬝ᵥ ((Bᴴ * B) *ᵥ fun i ↦ x i) := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
      _ = star (B *ᵥ (fun i ↦ x i)) ⬝ᵥ (B *ᵥ (fun i ↦ x i)) := by
          rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
      _ = ((∑ i : Fin m, ‖(B *ᵥ (fun i ↦ x i)) i‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [hFinsupp]; exact RCLike.ofReal_pos.mpr hpos_sum

private lemma tendsto_matrixAbs_sq {a b : ℕ} {Bseq : ℕ → Matrix (Fin a) (Fin b) ℂ}
    {B : Matrix (Fin a) (Fin b) ℂ} (hB : Filter.Tendsto Bseq Filter.atTop (nhds B)) :
    Filter.Tendsto (fun n ↦ (Bseq n).matrixAbs ^ 2) Filter.atTop (nhds (B.matrixAbs ^ 2)) := by
  simp_rw [matrixAbs_sq]
  have hcont : Continuous (fun X : Matrix (Fin a) (Fin b) ℂ ↦ Xᴴ * X) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_sum_finset Finset.univ fun r _ ↦
      ((continuous_apply i).comp (continuous_apply r)).star.mul
        ((continuous_apply j).comp (continuous_apply r))
  exact (hcont.tendsto B).comp hB

private lemma tendsto_block_apply {d d' : ℕ} (P : BlockPartition d d') (k : Fin P.r)
    {Aseq : ℕ → Matrix (Fin d) (Fin d') ℂ} {A : Matrix (Fin d) (Fin d') ℂ}
    (hA : Filter.Tendsto Aseq Filter.atTop (nhds A)) :
    Filter.Tendsto (fun n ↦ P.block (Aseq n) k) Filter.atTop (nhds (P.block A k)) := by
  have hcont : Continuous (fun X : Matrix (Fin d) (Fin d') ℂ ↦ P.block X k) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (P.colEmb k j)).comp (continuous_apply (P.rowEmb k i))
  exact (hcont.tendsto A).comp hA

private lemma tendsto_matrix_mul {a b c : ℕ}
    {Xseq : ℕ → Matrix (Fin a) (Fin b) ℂ} {X : Matrix (Fin a) (Fin b) ℂ}
    {Yseq : ℕ → Matrix (Fin b) (Fin c) ℂ} {Y : Matrix (Fin b) (Fin c) ℂ}
    (hX : Filter.Tendsto Xseq Filter.atTop (nhds X))
    (hY : Filter.Tendsto Yseq Filter.atTop (nhds Y)) :
    Filter.Tendsto (fun n ↦ Xseq n * Yseq n) Filter.atTop (nhds (X * Y)) := by
  have hcont : Continuous (fun p : Matrix (Fin a) (Fin b) ℂ × Matrix (Fin b) (Fin c) ℂ ↦
      p.1 * p.2) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_sum_finset Finset.univ fun k _ ↦
      ((continuous_apply k).comp ((continuous_apply i).comp continuous_fst)).mul
        ((continuous_apply j).comp ((continuous_apply k).comp continuous_snd))
  exact (hcont.tendsto (X, Y)).comp (hX.prodMk_nhds hY)

private lemma tendsto_isometry_conj {a b : ℕ}
    {Useq : ℕ → Matrix (Fin a) (Fin b) ℂ} {U : Matrix (Fin a) (Fin b) ℂ}
    {Bseq : ℕ → Matrix (Fin b) (Fin b) ℂ} {B : Matrix (Fin b) (Fin b) ℂ}
    (hU : Filter.Tendsto Useq Filter.atTop (nhds U))
    (hB : Filter.Tendsto Bseq Filter.atTop (nhds B)) :
    Filter.Tendsto (fun n ↦ Useq n * Bseq n * (Useq n)ᴴ) Filter.atTop (nhds (U * B * Uᴴ)) := by
  have hcont : Continuous (fun X : Matrix (Fin a) (Fin b) ℂ ↦ Xᴴ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  exact tendsto_matrix_mul (tendsto_matrix_mul hU hB) ((hcont.tendsto U).comp hU)

private lemma exists_subseq_isometry_family {d' r : ℕ} {colLen : Fin r → ℕ}
    (Useq : ℕ → ∀ k : Fin r, Matrix (Fin d') (Fin (colLen k)) ℂ)
    (hUseq : ∀ n k, (Useq n k)ᴴ * Useq n k = 1) :
    ∃ U : ∀ k : Fin r, Matrix (Fin d') (Fin (colLen k)) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      ∃ α : ℕ → ℕ, StrictMono α ∧
        ∀ k, Filter.Tendsto (fun n ↦ Useq (α n) k) Filter.atTop (nhds (U k)) := by
  let _ : ∀ k : Fin r, FirstCountableTopology (Matrix (Fin d') (Fin (colLen k)) ℂ) :=
    fun k ↦ inferInstanceAs (FirstCountableTopology (Fin d' → Fin (colLen k) → ℂ))
  obtain ⟨U, hU_mem, α, hα_mono, hα_lim⟩ :=
    (isCompact_univ_pi fun k ↦ isCompact_isometrySet d' (colLen k)).tendsto_subseq
      (x := Useq) (fun n k _ ↦ hUseq n k)
  exact ⟨U, fun k ↦ hU_mem k (Set.mem_univ k), α, hα_mono,
    fun k ↦ (continuous_apply k).continuousAt.tendsto.comp hα_lim⟩

private lemma cfc_matrixAbs_le_sum_of_concave_sqrt_tall {d d' : ℕ} (hdd' : d' ≤ d)
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d') (hr : 0 < P.r)
    (hP : P.IsRowCompatible ∨ P.IsColCompatible)
    {φ : ℝ → ℝ} (hnn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hconc : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ φ (Real.sqrt t))) :
    ∃ U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) ∧
        cfc φ A.matrixAbs ≤ ∑ k : Fin P.r, U k * cfc φ (P.block A k).matrixAbs * (U k)ᴴ := by
  let g : ℝ → ℝ := fun t ↦ φ (Real.sqrt t)
  let mats : ∀ i : Option (Fin P.r),
      Matrix (Fin (Option.elim i d' P.colLen)) (Fin (Option.elim i d' P.colLen)) ℂ :=
    fun i ↦ match i with | none => A.matrixAbs ^ 2 | some k => (P.block A k).matrixAbs ^ 2
  have hmats_h : ∀ i, (mats i).IsHermitian := fun i ↦ match i with
    | none => (matrixAbs_sq_posSemidef A).isHermitian
    | some k => (matrixAbs_sq_posSemidef (P.block A k)).isHermitian
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_lt_pos_eigenvalues_fin mats hmats_h
  let g' : ℝ → ℝ := fun t ↦ if t ≤ δ then g 0 + (t / δ) * (g δ - g 0) else g t
  obtain ⟨hg'_conc, hg'_nn, hg'_cont, hg'0, hg'_eq⟩ :=
    right_secant_smooth_concave (g := g) hconc (fun t _ ↦ hnn _ (Real.sqrt_nonneg t)) hδ_pos
  have hcfc_agree {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosSemidef)
      (hspec : ∀ i : Fin m, 0 < hM.isHermitian.eigenvalues i → δ ≤ hM.isHermitian.eigenvalues i) :
      cfc g' M = cfc g M := cfc_congr fun x hx ↦ by
    obtain ⟨i, rfl⟩ := hM.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
    rcases eq_or_lt_of_le (hM.eigenvalues_nonneg i) with h0 | hpos
    · rw [← h0]; exact hg'0
    · exact hg'_eq _ (hspec i hpos)
  have hcfc_A : cfc g' (A.matrixAbs ^ 2) = cfc φ A.matrixAbs := by
    rw [hcfc_agree (matrixAbs_sq_posSemidef A) (fun i hi ↦ hδ_le none i hi),
      cfc_comp_sqrt_sq (posSemidef_matrixAbs A) φ]
  have hcfc_blk (k : Fin P.r) : cfc g' ((P.block A k).matrixAbs ^ 2) =
      cfc φ (P.block A k).matrixAbs := by
    rw [hcfc_agree (matrixAbs_sq_posSemidef (P.block A k)) (fun i hi ↦ hδ_le (some k) i hi),
      cfc_comp_sqrt_sq (posSemidef_matrixAbs (P.block A k)) φ]
  obtain ⟨W, hW_iso, hAW⟩ := exists_isometry_mul_matrixAbs A (by simpa using hdd')
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let Aseq : ℕ → Matrix (Fin d) (Fin d') ℂ := fun n ↦ A + (ε n : ℂ) • W
  have hAseq_posDef (n : ℕ) : ((Aseq n).matrixAbs ^ 2).PosDef := by
    have hfactor : Aseq n = W * (A.matrixAbs + ε n • (1 : Matrix (Fin d') (Fin d') ℂ)) := by
      dsimp only [Aseq]; rw [Matrix.mul_add, ← hAW, Matrix.mul_smul, Matrix.mul_one,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
    have hH : (A.matrixAbs + ε n • (1 : Matrix (Fin d') (Fin d') ℂ)).IsHermitian :=
      (isHermitian_matrixAbs A).add (isHermitian_one.smul (IsSelfAdjoint.all (ε n)))
    rw [show (Aseq n).matrixAbs ^ 2 = (A.matrixAbs + ε n • (1 : Matrix (Fin d') (Fin d') ℂ)) ^ 2 by
      rw [matrixAbs_sq, hfactor, conjTranspose_mul, hH.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ,
        hW_iso, Matrix.one_mul, sq]]
    exact posDef_sq (PosDef.posSemidef_add (posSemidef_matrixAbs A)
      (PosDef.one.smul (one_div_pos.mpr (by positivity))))
  have : Nonempty (Fin P.r) := ⟨⟨0, hr⟩⟩
  have hstep (n : ℕ) : ∃ U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) ∧ cfc g' ((Aseq n).matrixAbs ^ 2) ≤
        ∑ k : Fin P.r, U k * cfc g' ((P.block (Aseq n) k).matrixAbs ^ 2) * (U k)ᴴ := by
    obtain ⟨U₀, hU₀, hpyth⟩ := pythagorean_blockPartition (Aseq n) P hP
    obtain ⟨V, hV_iso, hV_le⟩ := PosSemidef.exists_isometry_cfc_sum_le_of_posDef
      (t := (Finset.univ : Finset (Fin P.r))) Finset.univ_nonempty
      (B := fun k ↦ (P.block (Aseq n) k).matrixAbs ^ 2)
      (fun k _ ↦ matrixAbs_sq_posSemidef (P.block (Aseq n) k))
      (fun k _ ↦ hU₀ k) (hpyth ▸ hAseq_posDef n) hg'_conc hg'_nn
    exact ⟨V, fun k ↦ hV_iso k (Finset.mem_univ k), hpyth ▸ hV_le⟩
  choose Useq hUseq_iso hUseq_le using hstep
  obtain ⟨U, hU_iso, α, hα_mono, hα_lim⟩ := exists_subseq_isometry_family Useq hUseq_iso
  refine ⟨U, hU_iso, ?_⟩
  have hAseq_lim : Filter.Tendsto Aseq Filter.atTop (nhds A) := by
    have h0 : Filter.Tendsto (fun n ↦ A + (ε n : ℂ) • W) Filter.atTop (nhds (A + (0 : ℂ) • W)) :=
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0 |>.comp
        tendsto_one_div_add_atTop_nhds_zero_nat).smul tendsto_const_nhds)
    simpa only [zero_smul, add_zero] using h0
  have hlhs_lim := (tendsto_cfc_of_continuousOn_Ici hg'_cont
    (fun n ↦ matrixAbs_sq_posSemidef (Aseq n)) (matrixAbs_sq_posSemidef A)
    (tendsto_matrixAbs_sq hAseq_lim)).comp hα_mono.tendsto_atTop
  have hrhs_lim := tendsto_sum_finset Finset.univ fun k _ ↦
    tendsto_isometry_conj (hα_lim k) <| (tendsto_cfc_of_continuousOn_Ici hg'_cont
      (fun n ↦ matrixAbs_sq_posSemidef (P.block (Aseq n) k))
      (matrixAbs_sq_posSemidef (P.block A k))
      (tendsto_matrixAbs_sq (tendsto_block_apply P k hAseq_lim))).comp hα_mono.tendsto_atTop
  have hlim_le := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (Filter.Eventually.of_forall fun n ↦ hUseq_le (α n))
  rw [hcfc_A] at hlim_le
  exact hlim_le.trans_eq (Finset.sum_congr rfl fun k _ ↦ by rw [hcfc_blk k])

private lemma matrixAbs_padRowsBottom_block {d d' : ℕ} (P : BlockPartition d d')
    (hr : 0 < P.r) (hdd' : d ≤ d') (A : Matrix (Fin d) (Fin d') ℂ)
    (k : Fin (P.padRowsBottom hr hdd').r) :
    ((P.padRowsBottom hr hdd').block (padRows d' A) k).matrixAbs = (P.block A k).matrixAbs := by
  rw [show (P.padRowsBottom hr hdd').block (padRows d' A) k =
      padRows ((P.padRowsBottom hr hdd').rowLen k) (P.block A k) from
    BlockPartition.padRowsBottom_block_padRows P hr hdd' A k]
  exact matrixAbs_padRows (P.rowLen_le_padRowsBottom_rowLen hr hdd' k) (P.block A k)

/-- **Concave functional-calculus inequality for rectangular compatible block partitions.** If
`0 < P.r`, `P : BlockPartition d d'` is row- or column-compatible, and `φ : ℝ → ℝ` is nonnegative
on `[0, ∞)` with `t ↦ φ (√t)` concave on `[0, ∞)`, then there exist isometries
`U k : Matrix (Fin d') (Fin (P.colLen k)) ℂ` such that
`cfc φ |A| ≤ ∑ k, U k * cfc φ |P.block A k| * (U k)ᴴ`. -/
theorem cfc_matrixAbs_le_sum_of_concave_sqrt_rect {d d' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℂ) (P : BlockPartition d d') (hr : 0 < P.r)
    (hP : P.IsRowCompatible ∨ P.IsColCompatible)
    {φ : ℝ → ℝ} (hnn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hconc : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ φ (Real.sqrt t))) :
    ∃ U : ∀ k : Fin P.r, Matrix (Fin d') (Fin (P.colLen k)) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) ∧
        cfc φ A.matrixAbs ≤ ∑ k : Fin P.r, U k * cfc φ (P.block A k).matrixAbs * (U k)ᴴ := by
  rcases le_or_gt d' d with hdd' | hdd'
  · exact cfc_matrixAbs_le_sum_of_concave_sqrt_tall hdd' A P hr hP hnn hconc
  · have hP' : (P.padRowsBottom hr hdd'.le).IsRowCompatible ∨
        (P.padRowsBottom hr hdd'.le).IsColCompatible := by
      simpa only [BlockPartition.isRowCompatible_padRowsBottom_iff,
        BlockPartition.isColCompatible_padRowsBottom_iff] using hP
    obtain ⟨U, hU, hle⟩ := cfc_matrixAbs_le_sum_of_concave_sqrt_tall le_rfl (padRows d' A)
      (P.padRowsBottom hr hdd'.le) hr hP' hnn hconc
    rw [matrixAbs_padRows hdd'.le A] at hle
    exact ⟨U, hU, hle.trans_eq (Finset.sum_congr rfl fun k _ ↦ by
      rw [matrixAbs_padRowsBottom_block P hr hdd'.le A k]; rfl)⟩

/-- **Concave functional-calculus inequality for square compatible block partitions.** If
`P : BlockPartition d d` is row- or column-compatible and `φ : ℝ → ℝ` is nonnegative on `[0, ∞)`
with `t ↦ φ (√t)` concave on `[0, ∞)`, then there exist isometries
`U k : Matrix (Fin d) (Fin (P.colLen k)) ℂ` such that
`cfc φ |A| ≤ ∑ k, U k * cfc φ |P.block A k| * (U k)ᴴ`. -/
theorem cfc_matrixAbs_le_sum_of_concave_sqrt {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (P : BlockPartition d d)
    (hP : P.IsRowCompatible ∨ P.IsColCompatible)
    {φ : ℝ → ℝ} (hnn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hconc : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ φ (Real.sqrt t))) :
    ∃ U : ∀ k : Fin P.r, Matrix (Fin d) (Fin (P.colLen k)) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) ∧
        cfc φ A.matrixAbs ≤ ∑ k : Fin P.r, U k * cfc φ (P.block A k).matrixAbs * (U k)ᴴ := by
  rcases Nat.eq_zero_or_pos P.r with hr0 | hrpos
  · have hfin (k : Fin P.r) : False := by have := k.isLt; omega
    have hd0 : d = 0 := by have := P.r_pos_iff; omega
    subst hd0
    exact ⟨fun k ↦ False.elim (hfin k), fun k ↦ False.elim (hfin k),
      le_of_eq (Subsingleton.elim _ _)⟩
  · exact cfc_matrixAbs_le_sum_of_concave_sqrt_rect A P hrpos hP hnn hconc

end ConcaveCorollary

/-! ### 4. Grid-Partition and Rank-One Projection Corollaries -/

section GridAndRankOneCorollaries

private lemma rpow_matrixAbs_eq_cfc {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) (q : ℝ) :
    M.matrixAbs ^ q = cfc (fun t : ℝ ↦ t ^ q) M.matrixAbs :=
  CFC.rpow_eq_cfc_real (posSemidef_matrixAbs M).nonneg

private lemma grid_cfc_rpow_sum_eq {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) (q : ℝ)
    (V : ∀ k : Fin (BlockPartition.grid (m := m) hn).r,
      Matrix (Fin (m * n)) (Fin ((BlockPartition.grid (m := m) hn).colLen k)) ℂ)
    (U : Fin m → Fin m → Matrix (Fin (m * n)) (Fin n) ℂ)
    (hU : ∀ i j, U i j = V (finProdFinEquiv (i, j))) :
    ∑ k : Fin (BlockPartition.grid (m := m) hn).r,
        V k * cfc (fun t : ℝ ↦ t ^ q) ((BlockPartition.grid hn).block A k).matrixAbs * (V k)ᴴ =
      ∑ i : Fin m, ∑ j : Fin m, U i j * (gridBlock A i j).matrixAbs ^ q * (U i j)ᴴ := by
  let V' : Fin (m * m) → Matrix (Fin (m * n)) (Fin n) ℂ := V
  let B : Fin (m * m) → Matrix (Fin n) (Fin n) ℂ := (BlockPartition.grid hn).block A
  change ∑ k : Fin (m * m), V' k * cfc (fun t : ℝ ↦ t ^ q) (B k).matrixAbs * (V' k)ᴴ =
    ∑ i : Fin m, ∑ j : Fin m, U i j * (gridBlock A i j).matrixAbs ^ q * (U i j)ᴴ
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ ?_
  have hUk : U (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 = V' k := by
    rw [hU]; dsimp only [V']; rw [Prod.mk.eta, Equiv.apply_symm_apply]
  have hblk : B k = gridBlock A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
    BlockPartition.grid_block_eq_gridBlock hn A k
  rw [hUk, ← rpow_matrixAbs_eq_cfc, hblk]

/-- **Grid-partition concave power inequality (`0 < q ≤ 2`).** For an `(m * n) × (m * n)` complex
matrix `A` partitioned into `m × m` blocks `gridBlock A i j` of size `n × n`, there exist
isometries `U i j : Matrix (Fin (m * n)) (Fin n) ℂ` such that
`|A| ^ q ≤ ∑ i, ∑ j, U i j * |gridBlock A i j| ^ q * (U i j)ᴴ`. -/
theorem matrixAbs_rpow_le_sum_grid {m n : ℕ}
    (A : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) :
    ∃ U : Fin m → Fin m → Matrix (Fin (m * n)) (Fin n) ℂ, (∀ i j, (U i j)ᴴ * U i j = 1) ∧
      A.matrixAbs ^ q ≤
        ∑ i : Fin m, ∑ j : Fin m, U i j * (gridBlock A i j).matrixAbs ^ q * (U i j)ᴴ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ Subsingleton.elim _ _, le_of_eq ?_⟩
    ext i; exact Fin.elim0 (Fin.cast (Nat.mul_zero m) i)
  · obtain ⟨V, hV_iso, hV_le⟩ := cfc_matrixAbs_le_sum_of_concave_sqrt A (BlockPartition.grid hn)
      (Or.inl (BlockPartition.isRowCompatible_grid hn))
      (fun t ht ↦ Real.rpow_nonneg ht q) (concaveOn_sqrt_rpow hq0 hq2)
    let U : Fin m → Fin m → Matrix (Fin (m * n)) (Fin n) ℂ := fun i j ↦ V (finProdFinEquiv (i, j))
    refine ⟨U, fun i j ↦ hV_iso (finProdFinEquiv (i, j)), ?_⟩
    rwa [rpow_matrixAbs_eq_cfc A q, ← grid_cfc_rpow_sum_eq hn A q V U (fun _ _ ↦ rfl)]

/-- **Grid-partition trace-power upper bound (`1 ≤ s`, `0 < q ≤ 2`).** For an `(m * n) × (m * n)`
complex matrix `A`,
`(re Tr(|A| ^ (q * s))) ^ (1 / s) ≤ ∑ i, ∑ j, (re Tr(|gridBlock A i j| ^ (q * s))) ^ (1 / s)`. -/
theorem re_trace_matrixAbs_rpow_le_sum_grid {m n : ℕ}
    (A : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) {s q : ℝ} (hs : 1 ≤ s)
    (hq0 : 0 < q) (hq2 : q ≤ 2) :
    (RCLike.re (A.matrixAbs ^ (q * s)).trace) ^ (1 / s) ≤
      ∑ i : Fin m, ∑ j : Fin m,
        (RCLike.re ((gridBlock A i j).matrixAbs ^ (q * s)).trace) ^ (1 / s) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  obtain ⟨U, hU, hle⟩ := matrixAbs_rpow_le_sum_grid A hq0 hq2
  let X : Fin m × Fin m → Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
    fun p ↦ U p.1 p.2 * (gridBlock A p.1 p.2).matrixAbs ^ q * (U p.1 p.2)ᴴ
  have hX_psd (p : Fin m × Fin m) : (X p).PosSemidef :=
    (matrixAbs_rpow_posSemidef (gridBlock A p.1 p.2) q).mul_mul_conjTranspose_same (U p.1 p.2)
  have htr_nn : 0 ≤ RCLike.re ((A.matrixAbs ^ q) ^ s).trace := by
    rw [CFC.rpow_rpow_of_exponent_nonneg _ q s hq0.le hs0.le (posSemidef_matrixAbs A).nonneg,
      re_trace_matrixAbs_rpow (mul_pos hq0 hs0)]
    exact Finsupp.sum_nonneg fun i _ ↦ Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) _
  have hle' : A.matrixAbs ^ q ≤ ∑ p : Fin m × Fin m, X p := by rw [Fintype.sum_prod_type]; exact hle
  have hstep := (Real.rpow_le_rpow htr_nn ((matrixAbs_rpow_posSemidef A q).re_trace_rpow_mono hle'
    hs0) (one_div_pos.mpr hs0).le).trans
    (PosSemidef.re_trace_sum_rpow_one_div_le Finset.univ (fun p _ ↦ hX_psd p) hs)
  rw [CFC.rpow_rpow_of_exponent_nonneg _ q s hq0.le hs0.le (posSemidef_matrixAbs A).nonneg] at hstep
  refine hstep.trans_eq ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(matrixAbs_rpow_posSemidef (gridBlock A i j) q).re_trace_rpow_isometry_conj (hU i j) hs0,
    CFC.rpow_rpow_of_exponent_nonneg _ q s hq0.le hs0.le
      (posSemidef_matrixAbs (gridBlock A i j)).nonneg]

private lemma isometry_fin_one_proj_properties {n : ℕ}
    {V : Matrix (Fin n) (Fin 1) ℂ} (hV : Vᴴ * V = 1) :
    (V * Vᴴ).IsHermitian ∧ (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ ∧ (V * Vᴴ).rank = 1 :=
  ⟨by simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul],
    by rw [rank_self_mul_conjTranspose, ← rank_conjTranspose_mul_self, hV, rank_one,
      Fintype.card_fin]⟩

private lemma singleCols_block_apply {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k i : Fin n) :
    ((BlockPartition.singleCols (d' := n) hn).block A k : Matrix (Fin n) (Fin 1) ℂ) i (0 : Fin 1) =
      A i k := by
  change A ((BlockPartition.singleCols (d' := n) hn).rowEmb k i)
    ((BlockPartition.singleCols (d' := n) hn).colEmb k (0 : Fin 1)) = A i k
  congr 1; apply Fin.ext; change 0 + (i : ℕ) = (i : ℕ); omega

private lemma singleCols_block_cfc_rpow {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) (q : ℝ) :
    cfc (fun t : ℝ ↦ t ^ q)
        (((BlockPartition.singleCols (d' := n) hn).block A k :
          Matrix (Fin n) (Fin 1) ℂ)).matrixAbs =
      ((Real.sqrt (∑ i : Fin n, ‖A i k‖ ^ 2)) ^ q) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  let B : Matrix (Fin n) (Fin 1) ℂ := (BlockPartition.singleCols (d' := n) hn).block A k
  let c : ℝ := Real.sqrt (∑ i : Fin n, ‖A i k‖ ^ 2)
  have hgram : Bᴴ * B = (c ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    change ∑ i : Fin n, star (B i 0) * B i 0 = ((∑ i : Fin n, ‖A i k‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show B i 0 = A i k from singleCols_block_apply hn A k i,
        Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have habs : B.matrixAbs = c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [matrixAbs_def]; refine CFC.sqrt_unique ?_ (PosSemidef.one.smul (Real.sqrt_nonneg _)).nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq, hgram]
  change cfc (fun t : ℝ ↦ t ^ q) B.matrixAbs = _
  rw [habs, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap c (fun t : ℝ ↦ t ^ q),
    Algebra.algebraMap_eq_smul_one]

private lemma singleCols_term_eq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (q : ℝ) (k : Fin (BlockPartition.singleCols (d' := n) hn).r)
    (U : Matrix (Fin n) (Fin ((BlockPartition.singleCols (d' := n) hn).colLen k)) ℂ) :
    let k' : Fin n := k
    U * cfc (fun t : ℝ ↦ t ^ q) ((BlockPartition.singleCols (d' := n) hn).block A k).matrixAbs *
        Uᴴ = (Real.sqrt (∑ i : Fin n, ‖A i k'‖ ^ 2) ^ q) • (U * Uᴴ) := by
  let k' : Fin n := k; let U' : Matrix (Fin n) (Fin 1) ℂ := U
  let B : Matrix (Fin n) (Fin 1) ℂ := (BlockPartition.singleCols (d' := n) hn).block A k'
  have hB : cfc (fun t : ℝ ↦ t ^ q) B.matrixAbs =
      ((Real.sqrt (∑ i : Fin n, ‖A i k'‖ ^ 2)) ^ q) • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    singleCols_block_cfc_rpow hn A k' q
  change U' * cfc (fun t : ℝ ↦ t ^ q) B.matrixAbs * U'ᴴ =
    (Real.sqrt (∑ i : Fin n, ‖A i k'‖ ^ 2) ^ q) • (U' * U'ᴴ)
  rw [hB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- **Column-norm rank-one projection upper bound (`0 < q ≤ 2`).** For
`A : Matrix (Fin n) (Fin n) ℂ` and `0 < q ≤ 2`, letting `c k = √(∑ i, ‖A i k‖ ^ 2)` be the
Euclidean norm of the `k`-th column, there exist rank-one orthogonal projections
`E k : Matrix (Fin n) (Fin n) ℂ` such that `|A| ^ q ≤ ∑ k, (c k ^ q) • E k`. -/
theorem matrixAbs_rpow_le_sum_colNorm_rankOneProj {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) :
    ∃ E : Fin n → Matrix (Fin n) (Fin n) ℂ,
      (∀ k, (E k).IsHermitian ∧ E k * E k = E k ∧ (E k).rank = 1) ∧
        A.matrixAbs ^ q ≤ ∑ k : Fin n, (Real.sqrt (∑ i : Fin n, ‖A i k‖ ^ 2) ^ q) • E k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, le_of_eq (Subsingleton.elim _ _)⟩
  · obtain ⟨U, hU_iso, hU_le⟩ := cfc_matrixAbs_le_sum_of_concave_sqrt A
      (BlockPartition.singleCols (d' := n) hn)
      (Or.inr (BlockPartition.isColCompatible_singleCols hn))
      (fun t ht ↦ Real.rpow_nonneg ht q) (concaveOn_sqrt_rpow hq0 hq2)
    refine ⟨fun k ↦ U k * (U k)ᴴ, fun k ↦ isometry_fin_one_proj_properties (hU_iso k), ?_⟩
    rw [rpow_matrixAbs_eq_cfc A q]
    exact hU_le.trans_eq (Finset.sum_congr rfl fun k _ ↦ singleCols_term_eq hn A q k (U k))

private lemma rpow_matrixAbs_ge_sum_of_isRowOrColCompatible {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (P : BlockPartition d d)
    (hP : P.IsRowCompatible ∨ P.IsColCompatible) {p : ℝ} (hp : 2 ≤ p) :
    ∃ V : ∀ k : Fin P.r, Matrix (Fin d) (Fin (P.colLen k)) ℂ, (∀ k, (V k)ᴴ * V k = 1) ∧
      ∑ k : Fin P.r, V k * cfc (fun t : ℝ ↦ t ^ p) (P.block A k).matrixAbs * (V k)ᴴ ≤
        A.matrixAbs ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨V, hV_iso, hV_le⟩ := cfc_matrixAbs_ge_sum_of_convex_sqrt A P hP
    (Or.inl fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy hp0.le) (convexOn_sqrt_rpow hp)
    (Real.zero_rpow hp0.ne')
  rw [← rpow_matrixAbs_eq_cfc A p] at hV_le; exact ⟨V, hV_iso, hV_le⟩

/-- **Grid-partition convex power inequality (`2 ≤ p`).** For an `(m * n) × (m * n)` complex matrix
`A` partitioned into `m × m` blocks `gridBlock A i j` of size `n × n`, there exist isometries
`U i j : Matrix (Fin (m * n)) (Fin n) ℂ` such that
`∑ i, ∑ j, U i j * |gridBlock A i j| ^ p * (U i j)ᴴ ≤ |A| ^ p`. -/
theorem matrixAbs_rpow_ge_sum_grid {m n : ℕ}
    (A : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ U : Fin m → Fin m → Matrix (Fin (m * n)) (Fin n) ℂ, (∀ i j, (U i j)ᴴ * U i j = 1) ∧
      ∑ i : Fin m, ∑ j : Fin m, U i j * (gridBlock A i j).matrixAbs ^ p * (U i j)ᴴ ≤
        A.matrixAbs ^ p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ Subsingleton.elim _ _, le_of_eq ?_⟩
    ext i; exact Fin.elim0 (Fin.cast (Nat.mul_zero m) i)
  · obtain ⟨V, hV_iso, hV_le⟩ := rpow_matrixAbs_ge_sum_of_isRowOrColCompatible A
      (BlockPartition.grid hn) (Or.inl (BlockPartition.isRowCompatible_grid hn)) hp
    let U : Fin m → Fin m → Matrix (Fin (m * n)) (Fin n) ℂ := fun i j ↦ V (finProdFinEquiv (i, j))
    refine ⟨U, fun i j ↦ hV_iso (finProdFinEquiv (i, j)), ?_⟩
    rwa [← grid_cfc_rpow_sum_eq hn A p V U (fun _ _ ↦ rfl)]

/-- **Grid-partition trace-power lower bound (`0 < s ≤ 1`, `2 ≤ p`).** For an `(m * n) × (m * n)`
complex matrix `A`,
`∑ i, ∑ j, (re Tr(|gridBlock A i j| ^ (p * s))) ^ (1 / s) ≤ (re Tr(|A| ^ (p * s))) ^ (1 / s)`. -/
theorem re_trace_matrixAbs_rpow_ge_sum_grid {m n : ℕ}
    (A : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) {s p : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : 2 ≤ p) :
    ∑ i : Fin m, ∑ j : Fin m,
        (RCLike.re ((gridBlock A i j).matrixAbs ^ (p * s)).trace) ^ (1 / s) ≤
      (RCLike.re (A.matrixAbs ^ (p * s)).trace) ^ (1 / s) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨U, hU, hle⟩ := matrixAbs_rpow_ge_sum_grid A hp
  let X : Fin m × Fin m → Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
    fun p' ↦ U p'.1 p'.2 * (gridBlock A p'.1 p'.2).matrixAbs ^ p * (U p'.1 p'.2)ᴴ
  have hX_psd (p' : Fin m × Fin m) : (X p').PosSemidef :=
    (matrixAbs_rpow_posSemidef (gridBlock A p'.1 p'.2) p).mul_mul_conjTranspose_same (U p'.1 p'.2)
  have hsum_psd : (∑ p' : Fin m × Fin m, X p').PosSemidef := by
    induction (Finset.univ : Finset (Fin m × Fin m)) using Finset.induction_on with
    | empty => simpa using PosSemidef.zero
    | insert a t ha ih => rw [Finset.sum_insert ha]; exact (hX_psd a).add ih
  have hsum_tr_nn : 0 ≤ RCLike.re ((∑ p' : Fin m × Fin m, X p') ^ s).trace := by
    have h := re_trace_matrixAbs_rpow hs0 (∑ p' : Fin m × Fin m, X p')
    rw [hsum_psd.matrixAbs_eq] at h; rw [h]
    exact Finsupp.sum_nonneg fun i _ ↦
      Real.rpow_nonneg ((∑ p' : Fin m × Fin m, X p').toEuclideanLin.singularValues_nonneg i) _
  have hle' : ∑ p' : Fin m × Fin m, X p' ≤ A.matrixAbs ^ p := by
    rw [Fintype.sum_prod_type]; exact hle
  have hstep := (PosSemidef.sum_re_trace_rpow_one_div_le Finset.univ (fun p' _ ↦ hX_psd p')
    hs0 hs1).trans (Real.rpow_le_rpow hsum_tr_nn (hsum_psd.re_trace_rpow_mono hle' hs0)
    (one_div_pos.mpr hs0).le)
  rw [CFC.rpow_rpow_of_exponent_nonneg _ p s hp0.le hs0.le (posSemidef_matrixAbs A).nonneg] at hstep
  refine Eq.trans_le ?_ hstep; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(matrixAbs_rpow_posSemidef (gridBlock A i j) p).re_trace_rpow_isometry_conj (hU i j) hs0,
    CFC.rpow_rpow_of_exponent_nonneg _ p s hp0.le hs0.le
      (posSemidef_matrixAbs (gridBlock A i j)).nonneg]

private lemma one_matrixAbs_rpow (m : ℕ) (q : ℝ) :
    (1 : Matrix (Fin m) (Fin m) ℂ).matrixAbs ^ q = 1 := by
  rw [rpow_matrixAbs_eq_cfc, PosSemidef.one.matrixAbs_eq,
    show (1 : Matrix (Fin m) (Fin m) ℂ) = algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) 1 from
      (map_one _).symm,
    cfc_algebraMap (1 : ℝ) (fun t : ℝ ↦ t ^ q), Real.one_rpow, map_one]

private lemma zero_fin_one_matrixAbs_rpow {q : ℝ} (hq : 0 < q) :
    (0 : Matrix (Fin 1) (Fin 1) ℂ).matrixAbs ^ q = 0 := by
  rw [rpow_matrixAbs_eq_cfc, PosSemidef.zero.matrixAbs_eq]
  exact cfc_zero_of_zero Nat.one_pos (Real.zero_rpow hq.ne')

/-- **Divergence as `s → 0⁺` for the grid-partition trace-power inequality.** On the invertible
positive-definite identity matrix `A = 1` on `Fin (2 * 1)`, the sum of block trace powers
`∑ i, ∑ j, (re Tr(|gridBlock A i j| ^ (2 * s))) ^ (1 / s)` equals `2` for every `s > 0`, whereas
`(re Tr(|A| ^ (2 * s))) ^ (1 / s) = 2 ^ (1 / s)` is unbounded on `(0, 1]` as `s → 0⁺`. -/
theorem re_trace_matrixAbs_rpow_grid_unbounded_at_zero :
    let A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ := 1
    A.PosDef ∧
      (∀ s : ℝ, 0 < s →
        ∑ i : Fin 2, ∑ j : Fin 2,
          (RCLike.re ((gridBlock A i j).matrixAbs ^ ((2 : ℝ) * s)).trace) ^ (1 / s) = 2) ∧
      (∀ M : ℝ, ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
        M < (RCLike.re (A.matrixAbs ^ ((2 : ℝ) * s)).trace) ^ (1 / s)) := by
  dsimp only
  have hblk_diag (i : Fin 2) :
      gridBlock (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) i i = 1 := by
    ext a b; fin_cases a; fin_cases b
    simp [gridBlock_apply]
  have hblk_off {i j : Fin 2} (hij : i ≠ j) :
      gridBlock (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) i j = 0 := by
    ext a b; fin_cases a; fin_cases b
    have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    simp [gridBlock_apply, Fin.ext_iff, hne]
  refine ⟨PosDef.one, ?_, ?_⟩
  · intro s hs
    have h2s : 0 < (2 : ℝ) * s := mul_pos zero_lt_two hs
    have h1s : (1 : ℝ) / s ≠ 0 := one_div_ne_zero hs.ne'
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      hblk_diag 0, hblk_diag 1,
      hblk_off (by decide : (0 : Fin 2) ≠ 1), hblk_off (by decide : (1 : Fin 2) ≠ 0),
      one_matrixAbs_rpow, zero_fin_one_matrixAbs_rpow h2s]
    simp only [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.one_apply_eq,
      Matrix.zero_apply, RCLike.one_re, map_zero, Real.one_rpow, Real.zero_rpow h1s]
    norm_num
  · intro M
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (one_lt_two : (1 : ℝ) < 2)
    have hn1 : M < (2 : ℝ) ^ (n + 1) :=
      hn.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ n))
    let s : ℝ := 1 / ((n : ℝ) + 1)
    have hs_pos : 0 < s := one_div_pos.mpr (by positivity)
    have hs_le : s ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    refine ⟨s, hs_pos, hs_le, ?_⟩
    have htr : RCLike.re (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ).trace = 2 := by
      rw [show (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ).trace = 2 by
        simp [Matrix.trace, Fintype.card_fin]]
      norm_num
    rw [one_matrixAbs_rpow, htr, show 1 / s = ((n + 1 : ℕ) : ℝ) by
      dsimp only [s]; rw [one_div_one_div, Nat.cast_add, Nat.cast_one],
      Real.rpow_natCast]
    exact hn1

/-- **Column-norm rank-one projection lower bound (`2 ≤ p`).** For `A : Matrix (Fin n) (Fin n) ℂ`
and `2 ≤ p`, letting `c k = √(∑ i, ‖A i k‖ ^ 2)` be the Euclidean norm of the `k`-th column, there
exist rank-one orthogonal projections `E k : Matrix (Fin n) (Fin n) ℂ` such that
`∑ k, (c k ^ p) • E k ≤ |A| ^ p`. -/
theorem matrixAbs_rpow_ge_sum_colNorm_rankOneProj {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ E : Fin n → Matrix (Fin n) (Fin n) ℂ,
      (∀ k, (E k).IsHermitian ∧ E k * E k = E k ∧ (E k).rank = 1) ∧
        ∑ k : Fin n, (Real.sqrt (∑ i : Fin n, ‖A i k‖ ^ 2) ^ p) • E k ≤ A.matrixAbs ^ p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, le_of_eq (Subsingleton.elim _ _)⟩
  · obtain ⟨V, hV_iso, hV_le⟩ := rpow_matrixAbs_ge_sum_of_isRowOrColCompatible A
      (BlockPartition.singleCols (d' := n) hn)
      (Or.inr (BlockPartition.isColCompatible_singleCols hn)) hp
    exact ⟨fun k ↦ V k * (V k)ᴴ, fun k ↦ isometry_fin_one_proj_properties (hV_iso k),
      (le_of_eq (Finset.sum_congr rfl fun k _ ↦ (singleCols_term_eq hn A p k (V k)).symm)).trans
        hV_le⟩

private lemma singleRows_block_apply {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k j : Fin n) :
    ((BlockPartition.singleRows (d := n) hn).block A k : Matrix (Fin 1) (Fin n) ℂ) (0 : Fin 1) j =
      A k j := by
  change A ((BlockPartition.singleRows (d := n) hn).rowEmb k (0 : Fin 1))
    ((BlockPartition.singleRows (d := n) hn).colEmb k j) = A k j
  congr 1; apply Fin.ext; change 0 + (j : ℕ) = (j : ℕ); omega

private lemma singleRows_block_cfc_rpow_eq_rankOneProj {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) {p : ℝ} (hp : 0 < p) :
    ∃ W : Matrix (Fin n) (Fin 1) ℂ, Wᴴ * W = 1 ∧
      cfc (fun t : ℝ ↦ t ^ p)
          (((BlockPartition.singleRows (d := n) hn).block A k : Matrix (Fin 1) (Fin n) ℂ)).matrixAbs
        = (Real.sqrt (∑ j : Fin n, ‖A k j‖ ^ 2) ^ p) • (W * Wᴴ) := by
  let B : Matrix (Fin 1) (Fin n) ℂ := (BlockPartition.singleRows (d := n) hn).block A k
  let r : ℝ := Real.sqrt (∑ j : Fin n, ‖A k j‖ ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  obtain ⟨W, hW, hconj⟩ := exists_isometry_conj_gram Bᴴ (by simp [Nat.succ_le_of_lt hn])
  rw [conjTranspose_conjTranspose] at hconj
  have hBB : B * Bᴴ = (r ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    change ∑ j : Fin n, B 0 j * star (B 0 j) = ((∑ j : Fin n, ‖A k j‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show B 0 j = A k j from singleRows_block_apply hn A k j,
        Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  let I₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
  have habs : B.matrixAbs = W * (r • I₁) * Wᴴ := by
    rw [matrixAbs_def]
    refine CFC.sqrt_unique ?_ ((PosSemidef.one.smul hr_nn).mul_mul_conjTranspose_same W).nonneg
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_mul_smul_comm, ← sq,
      Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, hconj, hBB,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  refine ⟨W, hW, ?_⟩
  change cfc (fun t : ℝ ↦ t ^ p) B.matrixAbs = (r ^ p) • (W * Wᴴ)
  rw [habs, (PosSemidef.one.smul hr_nn).isHermitian.cfc_isometry_conj_of_map_zero
      (f := fun t : ℝ ↦ t ^ p) hW (Real.zero_rpow hp.ne'),
    ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap r (fun t : ℝ ↦ t ^ p),
    Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

private lemma singleRows_term_eq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    {p : ℝ} (k : Fin (BlockPartition.singleRows (d := n) hn).r)
    (V : Matrix (Fin n) (Fin ((BlockPartition.singleRows (d := n) hn).colLen k)) ℂ)
    (W : Matrix (Fin n) (Fin 1) ℂ)
    (hW_eq : cfc (fun t : ℝ ↦ t ^ p)
        (((BlockPartition.singleRows (d := n) hn).block A (k : Fin n) :
          Matrix (Fin 1) (Fin n) ℂ)).matrixAbs =
      (Real.sqrt (∑ j : Fin n, ‖A (k : Fin n) j‖ ^ 2) ^ p) • (W * Wᴴ)) :
    let k' : Fin n := k; let V' : Matrix (Fin n) (Fin n) ℂ := V
    (Real.sqrt (∑ j : Fin n, ‖A k' j‖ ^ 2) ^ p) • ((V' * W) * (V' * W)ᴴ) =
      V * cfc (fun t : ℝ ↦ t ^ p)
        ((BlockPartition.singleRows (d := n) hn).block A k).matrixAbs * Vᴴ := by
  let k' : Fin n := k; let V' : Matrix (Fin n) (Fin n) ℂ := V
  let B : Matrix (Fin 1) (Fin n) ℂ := (BlockPartition.singleRows (d := n) hn).block A k'
  have hB : cfc (fun t : ℝ ↦ t ^ p) B.matrixAbs =
      (Real.sqrt (∑ j : Fin n, ‖A k' j‖ ^ 2) ^ p) • (W * Wᴴ) := hW_eq
  change (Real.sqrt (∑ j : Fin n, ‖A k' j‖ ^ 2) ^ p) • ((V' * W) * (V' * W)ᴴ) =
    V' * cfc (fun t : ℝ ↦ t ^ p) B.matrixAbs * V'ᴴ
  rw [hB, Matrix.mul_smul, Matrix.smul_mul]; simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- **Row-norm rank-one projection lower bound (`2 ≤ p`).** For `A : Matrix (Fin n) (Fin n) ℂ` and
`2 ≤ p`, letting `r k = √(∑ j, ‖A k j‖ ^ 2)` be the Euclidean norm of the `k`-th row, there exist
rank-one orthogonal projections `E k : Matrix (Fin n) (Fin n) ℂ` such that
`∑ k, (r k ^ p) • E k ≤ |A| ^ p`. -/
theorem matrixAbs_rpow_ge_sum_rowNorm_rankOneProj {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ E : Fin n → Matrix (Fin n) (Fin n) ℂ,
      (∀ k, (E k).IsHermitian ∧ E k * E k = E k ∧ (E k).rank = 1) ∧
        ∑ k : Fin n, (Real.sqrt (∑ j : Fin n, ‖A k j‖ ^ 2) ^ p) • E k ≤ A.matrixAbs ^ p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, le_of_eq (Subsingleton.elim _ _)⟩
  · obtain ⟨V, hV_iso, hV_le⟩ := rpow_matrixAbs_ge_sum_of_isRowOrColCompatible A
      (BlockPartition.singleRows (d := n) hn)
      (Or.inl (BlockPartition.isRowCompatible_singleRows hn)) hp
    let V' : Fin n → Matrix (Fin n) (Fin n) ℂ := V
    have hV'_iso (k : Fin n) : (V' k)ᴴ * V' k = 1 := hV_iso k
    choose W hW_iso hW_eq using fun k : Fin n ↦
      singleRows_block_cfc_rpow_eq_rankOneProj hn A k (by linarith : 0 < p)
    have hVW_iso (k : Fin n) : (V' k * W k)ᴴ * (V' k * W k) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V' k)ᴴ, hV'_iso k,
        Matrix.one_mul, hW_iso k]
    refine ⟨fun k ↦ (V' k * W k) * (V' k * W k)ᴴ,
      fun k ↦ isometry_fin_one_proj_properties (hVW_iso k),
      (le_of_eq (Finset.sum_congr rfl fun k _ ↦
        singleRows_term_eq hn A k (V k) (W k) (hW_eq k))).trans hV_le⟩

end GridAndRankOneCorollaries

end Papers.arxiv_2011_13261
