module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Nava-Tudela, "Predictive refinement
   methodology for compressed sensing imaging", arXiv:2002.09765 (v1),
   https://arxiv.org/abs/2002.09765. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Papers.arxiv_2002_09765.Sparsity

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.Compact

/-!
# Unitary Sparsifying Transforms, Energy Squeezing, and Unique Optimal Exponent

This module formalizes unitary energy preservation
(`norm_toEuclideanLin_of_mem_orthogonalGroup`, `norm_toEuclideanLin_sq_of_mem_orthogonalGroup`),
sparsifying transforms (`IsSparsifyingMatrix`, `IsSparseRepresentationUnder`), ordered energy
squeezing (`exists_energy_squeezing_index`), infimal sparsity reduction under sparsifying matrices
(`sparsity_toEuclideanLin_le`, `sparsity_toEuclideanLin_lt`), the two-point orthonormal DCT-II
witness (`isSparsifyingMatrix_dctTwo_singleton`, `sparsity_dctTwo_dctWitnessVec`), the continuous
extension of order-`p` sparsity to `[0, 1]` (`extendedSparsity`, `continuousOn_extendedSparsity`),
and uniqueness of the minimizing exponent (`strictConvexOn_extendedSparsity`,
`existsUnique_pStar_mem_Icc`) from Alfredo Nava-Tudela, *"Predictive refinement methodology for
compressed sensing imaging"*, `arXiv:2002.09765v1`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

open Finset Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2002_09765

/-! ### Orthogonal matrix energy preservation and sparsifying transforms -/

private lemma sum_toEuclideanLin_sq_of_mem_orthogonalGroup {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (T.toEuclideanLin v i) ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  have hTtT : Tᵀ * T = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 hT
  change ∑ i : Fin n, (T *ᵥ v.ofLp) i ^ 2 = ∑ i : Fin n, v.ofLp i ^ 2
  simp only [sq]
  calc dotProduct (T *ᵥ v.ofLp) (T *ᵥ v.ofLp)
      = dotProduct (v.ofLp ᵥ* Tᵀ) (T *ᵥ v.ofLp) := by rw [Matrix.vecMul_transpose]
    _ = dotProduct v.ofLp (Tᵀ *ᵥ (T *ᵥ v.ofLp)) :=
        (Matrix.dotProduct_mulVec v.ofLp Tᵀ (T *ᵥ v.ofLp)).symm
    _ = dotProduct v.ofLp ((Tᵀ * T) *ᵥ v.ofLp) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct v.ofLp v.ofLp := by rw [hTtT, Matrix.one_mulVec]

/-- An orthogonal matrix `T ∈ O(n)` preserves the Euclidean `ℓ²` norm on
`EuclideanSpace ℝ (Fin n)`. -/
theorem norm_toEuclideanLin_of_mem_orthogonalGroup {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖T.toEuclideanLin v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs, sq_abs]
  exact congrArg Real.sqrt (sum_toEuclideanLin_sq_of_mem_orthogonalGroup hT v)

/-- An orthogonal matrix `T ∈ O(n)` preserves Euclidean signal energy `‖T v‖² = ‖v‖²`. -/
theorem norm_toEuclideanLin_sq_of_mem_orthogonalGroup {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖T.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [norm_toEuclideanLin_of_mem_orthogonalGroup hT v]

/-- Synthesis recovery `Tᵀ (T v) = v` for an orthogonal matrix `T ∈ O(n)`. -/
theorem toEuclideanLin_transpose_apply_of_mem_orthogonalGroup {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Tᵀ.toEuclideanLin (T.toEuclideanLin v) = v := by
  have hTtT : Tᵀ * T = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 hT
  ext i; change (Tᵀ *ᵥ (T *ᵥ v.ofLp)) i = v.ofLp i
  rw [Matrix.mulVec_mulVec, hTtT, Matrix.one_mulVec]

/-- Forward reconstruction `T (Tᵀ x) = x` for an orthogonal matrix `T ∈ O(n)`. -/
theorem toEuclideanLin_apply_transpose_of_mem_orthogonalGroup {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    T.toEuclideanLin (Tᵀ.toEuclideanLin x) = x := by
  have hTTt : T * Tᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 hT
  ext i; change (T *ᵥ (Tᵀ *ᵥ x.ofLp)) i = x.ofLp i
  rw [Matrix.mulVec_mulVec, hTTt, Matrix.one_mulVec]

/-- Predicate expressing that `T` is a real orthogonal (unitary) sparsifying matrix for a subset
`V ⊆ ℝⁿ`: `T ∈ O(n)` and `T v <_{s_p} v` for all `v ∈ V` and all `p ∈ (0, 1]`. -/
def IsSparsifyingMatrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (V : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  T ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
    ∀ v ∈ V, ∀ p ∈ Set.Ioc (0 : ℝ) 1, SparsityLt p (T.toEuclideanLin v) v

/-- Definitional unfolding of `IsSparsifyingMatrix`. -/
theorem isSparsifyingMatrix_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (V : Set (EuclideanSpace ℝ (Fin n))) :
    IsSparsifyingMatrix T V =
      (T ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        ∀ v ∈ V, ∀ p ∈ Set.Ioc (0 : ℝ) 1, SparsityLt p (T.toEuclideanLin v) v) := rfl

/-- Equivalence unfolding of `IsSparsifyingMatrix`. -/
@[simp] theorem isSparsifyingMatrix_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} :
    IsSparsifyingMatrix T V ↔
      T ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        ∀ v ∈ V, ∀ p ∈ Set.Ioc (0 : ℝ) 1, SparsityLt p (T.toEuclideanLin v) v := Iff.rfl

/-- Every sparsifying matrix belongs to `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem IsSparsifyingMatrix.mem_orthogonalGroup {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hT : IsSparsifyingMatrix T V) :
    T ∈ Matrix.orthogonalGroup (Fin n) ℝ := hT.1

/-- Pointwise strict `SparsityLt` comparison for `v ∈ V` and `p ∈ (0, 1]`. -/
theorem IsSparsifyingMatrix.sparsityLt {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hT : IsSparsifyingMatrix T V)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ V) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    SparsityLt p (T.toEuclideanLin v) v := hT.2 v hv p hp

/-- Pointwise strict `sparsityOrderP` decrease `s_p(T v) < s_p(v)` for `v ∈ V` and `p ∈ (0, 1]`. -/
theorem IsSparsifyingMatrix.sparsityOrderP_lt {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hT : IsSparsifyingMatrix T V)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ V) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    sparsityOrderP p (T.toEuclideanLin v) < sparsityOrderP p v :=
  ((sparsityLt_iff_sparsityOrderP hp.1).1 (hT.2 v hv p hp)).2

/-- Predicate expressing that `x = T v` is a sparse representation of `v ∈ V` under a sparsifying
matrix `T` (with synthesis matrix `A = T⁻¹ = Tᵀ`). -/
def IsSparseRepresentationUnder {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (V : Set (EuclideanSpace ℝ (Fin n))) (v x : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsSparsifyingMatrix T V ∧ v ∈ V ∧ x = T.toEuclideanLin v

/-- Definitional unfolding of `IsSparseRepresentationUnder`. -/
theorem isSparseRepresentationUnder_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (V : Set (EuclideanSpace ℝ (Fin n))) (v x : EuclideanSpace ℝ (Fin n)) :
    IsSparseRepresentationUnder T V v x =
      (IsSparsifyingMatrix T V ∧ v ∈ V ∧ x = T.toEuclideanLin v) := rfl

/-- Equivalence unfolding of `IsSparseRepresentationUnder`. -/
@[simp] theorem isSparseRepresentationUnder_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} {v x : EuclideanSpace ℝ (Fin n)} :
    IsSparseRepresentationUnder T V v x ↔
      IsSparsifyingMatrix T V ∧ v ∈ V ∧ x = T.toEuclideanLin v := Iff.rfl

/-- Synthesis recovery `Tᵀ x = v` and `T⁻¹ = Tᵀ` for a sparse representation `x = T v`. -/
theorem IsSparseRepresentationUnder.synthesis_eq {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} {v x : EuclideanSpace ℝ (Fin n)}
    (hx : IsSparseRepresentationUnder T V v x) :
    Tᵀ.toEuclideanLin x = v ∧ T⁻¹ = Tᵀ := by
  rcases hx with ⟨hT, _, rfl⟩
  have hTTt : T * Tᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 hT.1
  exact ⟨toEuclideanLin_transpose_apply_of_mem_orthogonalGroup hT.1 v, Matrix.inv_eq_right_inv hTTt⟩

/-! ### Energy squeezing into upper-tail ordered coordinates -/

/-- For a sparsifying matrix `T` on `V` and `v ∈ V` with transform `x = T v` and nondecreasing
rearrangements `y = ordering x` and `w = ordering v`, there exists a threshold index `iNat : Fin n`
such that `y iNat < w iNat`, `w i ≤ y i` for all `i > iNat`, and squared-magnitude energy shifts
from `{i ≤ iNat}` to `{i > iNat}`. -/
theorem exists_energy_squeezing_index {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n)}
    (hT : IsSparsifyingMatrix T V) (hv : v ∈ V) :
    let x := T.toEuclideanLin v
    let y := ordering x
    let w := ordering v
    ∃ iNat : Fin n,
      y iNat < w iNat ∧
      (∀ i : Fin n, iNat < i → w i ≤ y i) ∧
      (∑ i ∈ Finset.univ.filter (· ≤ iNat), y i ^ 2 ≤
        ∑ i ∈ Finset.univ.filter (· ≤ iNat), w i ^ 2) ∧
      (∑ i ∈ Finset.univ.filter (iNat < ·), w i ^ 2 ≤
        ∑ i ∈ Finset.univ.filter (iNat < ·), y i ^ 2) := by
  intro x y w
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 := (hT.sparsityLt hv ⟨zero_lt_one, le_rfl⟩).2
      rw [Subsingleton.elim (T.toEuclideanLin v) 0, Subsingleton.elim v 0] at h1
      exact (lt_irrefl _ h1).elim
    · exact hn
  have : NeZero n := ⟨hn.ne'⟩
  let k := iStar v 1
  have hsp_lt : sparsityOrderP 1 x < sparsityOrderP 1 v :=
    hT.sparsityOrderP_lt hv ⟨zero_lt_one, le_rfl⟩
  have hkx : ((n - k.1 : ℕ) : ℝ) * y k ≤ sparsityOrderP 1 x := by
    rw [sparsityOrderP_def, weakLpNorm_rpow_eq_max_sub zero_lt_one x]
    have h := Finset.le_sup'
      (fun i : Fin n ↦ ((n - i.1 : ℕ) : ℝ) * ordering x i ^ (1 : ℝ)) (Finset.mem_univ k)
    rwa [Real.rpow_one] at h
  have hkv : ((n - k.1 : ℕ) : ℝ) * w k = sparsityOrderP 1 v := by
    have h := sub_iStar_mul_ordering_rpow_eq v zero_lt_one
    rwa [Real.rpow_one, ← sparsityOrderP_def] at h
  have hc_pos : 0 < ((n - k.1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt k.2)
  have hyk_lt : y k < w k :=
    lt_of_mul_lt_mul_left (hkx.trans_lt (hsp_lt.trans_eq hkv.symm)) hc_pos.le
  let I := Finset.univ.filter fun i : Fin n ↦ y i < w i
  have hI : I.Nonempty := ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hyk_lt⟩⟩
  let iNat := I.max' hI
  have hiNat_lt : y iNat < w iNat := (Finset.mem_filter.1 (Finset.max'_mem I hI)).2
  have hgt : ∀ i : Fin n, iNat < i → w i ≤ y i := fun i hi ↦ by
    by_contra hlt
    exact not_le_of_gt hi
      (Finset.le_max' I i (Finset.mem_filter.2 ⟨Finset.mem_univ i, lt_of_not_ge hlt⟩))
  have hsum_eq : ∑ i : Fin n, y i ^ 2 = ∑ i : Fin n, w i ^ 2 := by
    have hy_sum : ∑ i : Fin n, y i ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
      rw [show y = ordering x from rfl, sum_ordering_comp x (fun t ↦ t ^ 2)]; simp only [sq_abs]
    have hw_sum : ∑ i : Fin n, w i ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
      rw [show w = ordering v from rfl, sum_ordering_comp v (fun t ↦ t ^ 2)]; simp only [sq_abs]
    rw [hy_sum, hw_sum]
    exact sum_toEuclideanLin_sq_of_mem_orthogonalGroup hT.1 v
  have hfilt_not : Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ iNat) =
      Finset.univ.filter (iNat < ·) := by ext i; simp [not_le]
  have hsplit_y : (∑ i ∈ Finset.univ.filter (· ≤ iNat), y i ^ 2) +
      (∑ i ∈ Finset.univ.filter (iNat < ·), y i ^ 2) = ∑ i : Fin n, y i ^ 2 := by
    rw [← hfilt_not]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ iNat) (fun i ↦ y i ^ 2)
  have hsplit_w : (∑ i ∈ Finset.univ.filter (· ≤ iNat), w i ^ 2) +
      (∑ i ∈ Finset.univ.filter (iNat < ·), w i ^ 2) = ∑ i : Fin n, w i ^ 2 := by
    rw [← hfilt_not]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ iNat) (fun i ↦ w i ^ 2)
  have htail_le : ∑ i ∈ Finset.univ.filter (iNat < ·), w i ^ 2 ≤
      ∑ i ∈ Finset.univ.filter (iNat < ·), y i ^ 2 :=
    Finset.sum_le_sum fun i hi ↦
      pow_le_pow_left₀ (ordering_apply_nonneg v i) (hgt i (Finset.mem_filter.1 hi).2) 2
  exact ⟨iNat, hiNat_lt, hgt, by linarith, htail_le⟩

/-! ### Infimal sparsity reduction under sparsifying transforms and DCT-II witness -/

/-- A sparsifying matrix `T` for `V` never increases the infimal sparsity `s`:
`sparsity (T v) ≤ sparsity v` for every `v ∈ V`. -/
theorem sparsity_toEuclideanLin_le {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n)}
    (hT : IsSparsifyingMatrix T V) (hv : v ∈ V) :
    sparsity (T.toEuclideanLin v) ≤ sparsity v :=
  le_sparsity_iff.2 fun _ hp ↦
    (sparsity_le_sparsityOrderP (T.toEuclideanLin v) hp).trans (hT.sparsityOrderP_lt hv hp).le

/-- If `sparsity v < l0Count v`, then any sparsifying matrix `T` for `V` strictly decreases the
infimal sparsity: `sparsity (T v) < sparsity v`. -/
theorem sparsity_toEuclideanLin_lt {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n)}
    (hT : IsSparsifyingMatrix T V) (hv : v ∈ V) (hlt : sparsity v < (l0Count v : ℝ)) :
    sparsity (T.toEuclideanLin v) < sparsity v := by
  let m := (sparsity v + (l0Count v : ℝ)) / 2
  have hm_gt : sparsity v < m := by dsimp [m]; linarith
  have hm_lt : m < (l0Count v : ℝ) := by dsimp [m]; linarith
  have hev : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), m < sparsityOrderP p v :=
    (tendsto_weakLpNorm_rpow_zero v).eventually (Ioi_mem_nhds hm_lt)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  have hex_p₁ : ∃ p₁ ∈ Set.Ioc (0 : ℝ) 1, sparsityOrderP p₁ v < m := by
    by_contra! hall; exact hm_gt.not_ge (le_sparsity_iff.2 hall)
  obtain ⟨p₁, hp₁, hp₁_lt⟩ := hex_p₁
  have hδ_le_p₁ : δ ≤ p₁ := by
    by_contra hp₁_lt_δ
    have hp₁_ball : p₁ ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp₁.1]; linarith, hp₁.1⟩
    exact hp₁_lt.not_gt (hδ hp₁_ball)
  have hcont : ContinuousOn (fun p ↦ sparsityOrderP p v) (Set.Icc δ 1) :=
    (continuousOn_weakLpNorm_rpow v).mono fun p hp ↦ hδ_pos.trans_le hp.1
  obtain ⟨pStar, hpStar, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨p₁, hδ_le_p₁, hp₁.2⟩ hcont
  have hpStar_Ioc : pStar ∈ Set.Ioc (0 : ℝ) 1 := ⟨hδ_pos.trans_le hpStar.1, hpStar.2⟩
  have hpStar_lt_m : sparsityOrderP pStar v < m := (hmin ⟨hδ_le_p₁, hp₁.2⟩).trans_lt hp₁_lt
  have hsp_eq : sparsity v = sparsityOrderP pStar v := by
    refine le_antisymm (sparsity_le_sparsityOrderP v hpStar_Ioc) (le_sparsity_iff.2 fun p hp ↦ ?_)
    rcases lt_or_ge p δ with hp_lt_δ | hδ_le_p
    · have hp_ball : p ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp.1]; exact hp_lt_δ, hp.1⟩
      exact (hpStar_lt_m.trans (hδ hp_ball)).le
    · exact hmin ⟨hδ_le_p, hp.2⟩
  exact (sparsity_le_sparsityOrderP (T.toEuclideanLin v) hpStar_Ioc).trans_lt
    ((hT.sparsityOrderP_lt hv hpStar_Ioc).trans_eq hsp_eq.symm)

/-- Constant-energy two-point signal `(1 / √2, 1 / √2) ∈ ℝ²` sparsified by the transpose of the
orthonormal DCT-II matrix `Matrix.dctTwoMatrix 2`. -/
def dctWitnessVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]

/-- Definitional unfolding of `dctWitnessVec`. -/
theorem dctWitnessVec_def :
    dctWitnessVec = WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] := rfl

/-- The transpose `(Matrix.dctTwoMatrix N)ᵀ` of the orthonormal DCT-II matrix belongs to
`Matrix.orthogonalGroup (Fin N) ℝ`. -/
theorem dctTwoMatrix_transpose_mem_orthogonalGroup (N : ℕ) :
    (Matrix.dctTwoMatrix N)ᵀ ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact Matrix.dctTwoMatrix_transpose_mul_self N

/-- Applying `(Matrix.dctTwoMatrix 2)ᵀ` to `dctWitnessVec` concentrates all energy into `(1, 0)`. -/
theorem dctTwoMatrix_transpose_dctWitnessVec :
    (Matrix.dctTwoMatrix 2)ᵀ.toEuclideanLin dctWitnessVec = WithLp.toLp 2 ![1, 0] := by
  ext k; change ((Matrix.dctTwoMatrix 2)ᵀ *ᵥ dctWitnessVec.ofLp) k = (![1, 0] : Fin 2 → ℝ) k
  fin_cases k
  · dsimp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rw [Fin.sum_univ_two]
    have h00 : Matrix.dctTwoMatrix 2 0 0 = 1 / Real.sqrt 2 := by simp [Matrix.dctTwoMatrix_apply]
    have h10 : Matrix.dctTwoMatrix 2 1 0 = 1 / Real.sqrt 2 := by simp [Matrix.dctTwoMatrix_apply]
    change Matrix.dctTwoMatrix 2 0 0 * (1 / Real.sqrt 2) +
        Matrix.dctTwoMatrix 2 1 0 * (1 / Real.sqrt 2) = 1
    rw [h00, h10]
    have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 : ℝ) / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
    linarith
  · dsimp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rw [Fin.sum_univ_two]
    have h11 : Matrix.dctTwoMatrix 2 1 1 = -Matrix.dctTwoMatrix 2 0 1 := by
      simpa using Matrix.dctTwoMatrix_last_eq 2 1
    change Matrix.dctTwoMatrix 2 0 1 * (1 / Real.sqrt 2) +
        Matrix.dctTwoMatrix 2 1 1 * (1 / Real.sqrt 2) = 0
    rw [h11]; ring

/-- Rearrangement of `dctWitnessVec` is `dctWitnessVec` itself. -/
theorem ordering_dctWitnessVec : ordering dctWitnessVec = dctWitnessVec :=
  (eq_ordering_iff_exists_perm_and_monotone.2
    ⟨⟨Equiv.refl _, fun i ↦ by
      fin_cases i <;> simp [dctWitnessVec, abs_of_nonneg (Real.sqrt_nonneg 2)]⟩,
      fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp [dctWitnessVec]⟩).symm

/-- Exact support count `l0Count dctWitnessVec = 2`. -/
theorem l0Count_dctWitnessVec : l0Count dctWitnessVec = 2 := by
  have hf : Finset.univ.filter (fun j : Fin 2 ↦ dctWitnessVec j ≠ 0) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ by fin_cases j <;> simp [dctWitnessVec]
  rw [l0Count_def, hf, Finset.card_univ, Fintype.card_fin]

/-- Exact sparsity `sparsity dctWitnessVec = √2`. -/
theorem sparsity_dctWitnessVec : sparsity dctWitnessVec = Real.sqrt 2 := by
  have hsqrt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hlt1 : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).2 hsqrt
  have hconst : ∀ i : Fin 2, ordering dctWitnessVec i = 1 / Real.sqrt 2 := fun i ↦ by
    rw [ordering_dctWitnessVec]; fin_cases i <;> rfl
  rw [sparsity_of_ordering_eq_const hconst]; split_ifs with hge
  · linarith
  · calc (1 / Real.sqrt 2) * ((2 : ℕ) : ℝ)
        = (Real.sqrt 2 * Real.sqrt 2) / Real.sqrt 2 := by rw [Real.mul_self_sqrt zero_le_two]; ring
      _ = Real.sqrt 2 := mul_div_cancel_right₀ _ (by positivity)

private lemma sparsityOrderP_dcMode {p : ℝ} (hp : 0 < p) :
    sparsityOrderP p (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) = 1 := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hu_ord : ordering u = WithLp.toLp 2 ![0, 1] :=
    (eq_ordering_iff_exists_perm_and_monotone.2
      ⟨⟨Equiv.swap 0 1, fun i ↦ by fin_cases i <;> norm_num [u, Equiv.swap_apply_def]⟩,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩).symm
  rw [sparsityOrderP_def, weakLpNorm_rpow_eq_max_sub hp u, hu_ord]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> dsimp only <;> norm_num [Real.zero_rpow hp.ne']
  · have h1 : ((2 - (1 : Fin 2).1 : ℕ) : ℝ) *
        (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) 1 ^ p = 1 := by norm_num
    exact h1.symm.le.trans (Finset.le_sup' (fun i : Fin 2 ↦ ((2 - i.1 : ℕ) : ℝ) *
      (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) i ^ p) (Finset.mem_univ 1))

/-- `(Matrix.dctTwoMatrix 2)ᵀ` is a genuine orthogonal sparsifying matrix for `{dctWitnessVec}`. -/
theorem isSparsifyingMatrix_dctTwo_singleton :
    IsSparsifyingMatrix (Matrix.dctTwoMatrix 2)ᵀ {dctWitnessVec} := by
  refine ⟨dctTwoMatrix_transpose_mem_orthogonalGroup 2, ?_⟩
  rintro v (rfl : v = dctWitnessVec) p hp
  rw [sparsityLt_iff_sparsityOrderP hp.1]
  refine ⟨norm_toEuclideanLin_of_mem_orthogonalGroup
    (dctTwoMatrix_transpose_mem_orthogonalGroup 2) dctWitnessVec, ?_⟩
  rw [dctTwoMatrix_transpose_dctWitnessVec, sparsityOrderP_dcMode hp.1]
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact hsqrt_gt.trans_le (sparsity_dctWitnessVec ▸ sparsity_le_sparsityOrderP dctWitnessVec hp)

/-- Exact transformed sparsity `sparsity ((Matrix.dctTwoMatrix 2)ᵀ v) = 1 < √2 = sparsity v`. -/
theorem sparsity_dctTwo_dctWitnessVec :
    sparsity ((Matrix.dctTwoMatrix 2)ᵀ.toEuclideanLin dctWitnessVec) = 1 ∧
      sparsity ((Matrix.dctTwoMatrix 2)ᵀ.toEuclideanLin dctWitnessVec) <
        sparsity dctWitnessVec ∧
      sparsity dctWitnessVec < (l0Count dctWitnessVec : ℝ) := by
  have hlt_l0 : sparsity dctWitnessVec < (l0Count dctWitnessVec : ℝ) := by
    rw [sparsity_dctWitnessVec, l0Count_dctWitnessVec, Nat.cast_ofNat]
    exact (Real.sqrt_lt_sqrt zero_le_two (by norm_num : (2 : ℝ) < 2 ^ 2)).trans_eq
      (Real.sqrt_sq zero_le_two)
  refine ⟨?_, sparsity_toEuclideanLin_lt isSparsifyingMatrix_dctTwo_singleton rfl hlt_l0, hlt_l0⟩
  rw [dctTwoMatrix_transpose_dctWitnessVec]
  exact le_antisymm ((sparsity_le_sparsityOrderP _ ⟨zero_lt_one, le_rfl⟩).trans_eq
    (sparsityOrderP_dcMode zero_lt_one))
    (le_sparsity_iff.2 fun _ hp ↦ (sparsityOrderP_dcMode hp.1).ge)

/-! ### Continuous extension to `[0, 1]` and uniqueness of the optimal exponent `p_⋆` -/

/-- Continuous extension of `p ↦ sparsityOrderP p x` to `0` by setting value `l0Count x` at `0`. -/
def extendedSparsity {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) : ℝ :=
  if p = 0 then (l0Count x : ℝ) else sparsityOrderP p x

/-- Definitional unfolding of `extendedSparsity`. -/
theorem extendedSparsity_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    extendedSparsity x p = if p = 0 then (l0Count x : ℝ) else sparsityOrderP p x := rfl

/-- At `p = 0`, `extendedSparsity x 0` equals `(l0Count x : ℝ)`. -/
@[simp] theorem extendedSparsity_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    extendedSparsity x 0 = (l0Count x : ℝ) := by simp [extendedSparsity_def]

/-- For `p ≠ 0`, `extendedSparsity x p` agrees with `sparsityOrderP p x`. -/
theorem extendedSparsity_of_ne_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : p ≠ 0) :
    extendedSparsity x p = sparsityOrderP p x := by simp [extendedSparsity_def, hp]

/-- Rearrangement invariance of `extendedSparsity`. -/
@[simp] theorem extendedSparsity_ordering {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    extendedSparsity (ordering x) p = extendedSparsity x p := by
  simp only [extendedSparsity_def]; split_ifs <;> simp

private lemma bddBelow_extendedSparsity_Icc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow (extendedSparsity x '' Set.Icc 0 1) := by
  refine ⟨0, ?_⟩; rintro _ ⟨p, _, rfl⟩; rw [extendedSparsity_def]; split_ifs
  · exact Nat.cast_nonneg _
  · exact sparsityOrderP_nonneg p x

/-- `extendedSparsity x` is continuous on the closed unit interval `[0, 1]`. -/
theorem continuousOn_extendedSparsity {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (extendedSparsity x) (Set.Icc 0 1) := by
  have hcont_pos : ContinuousOn (extendedSparsity x) (Set.Ioi 0) :=
    (continuousOn_weakLpNorm_rpow x).congr fun q (hq : 0 < q) ↦
      extendedSparsity_of_ne_zero x hq.ne'
  intro p hp
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · have hright : Filter.Tendsto (extendedSparsity x) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (extendedSparsity x 0)) := by
      rw [extendedSparsity_zero]
      refine (tendsto_weakLpNorm_rpow_zero x).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      exact (extendedSparsity_of_ne_zero x hq.ne').symm
    have hins : Filter.Tendsto (extendedSparsity x) (nhdsWithin 0 (insert 0 (Set.Ioi 0)))
        (nhds (extendedSparsity x 0)) := by
      rw [nhdsWithin_insert]; exact (tendsto_pure_nhds _ _).sup hright
    refine hins.mono_left (nhdsWithin_mono 0 fun q hq ↦ Set.mem_insert_iff.2 ?_)
    exact (eq_or_lt_of_le hq.1).elim (fun h0 ↦ Or.inl h0.symm) Or.inr
  · exact ((hcont_pos p hp_pos).continuousAt (Ioi_mem_nhds hp_pos)).continuousWithinAt

/-- Taking the infimum of `extendedSparsity x` over `[0, 1]` recovers `sparsity x`. -/
theorem sInf_extendedSparsity_Icc_eq_sparsity {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    sInf (extendedSparsity x '' Set.Icc 0 1) = sparsity x := by
  refine le_antisymm (le_sparsity_iff.2 fun p hp ↦ ?_)
    (le_csInf ((Set.nonempty_Icc.2 zero_le_one).image _) ?_)
  · rw [← extendedSparsity_of_ne_zero x hp.1.ne']
    exact csInf_le (bddBelow_extendedSparsity_Icc x) (Set.mem_image_of_mem _ ⟨hp.1.le, hp.2⟩)
  · rintro _ ⟨p, hp, rfl⟩
    rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
    · simpa using sparsity_le_l0Count x
    · rw [extendedSparsity_of_ne_zero x hp_pos.ne']
      exact sparsity_le_sparsityOrderP x ⟨hp_pos, hp.2⟩

/-- For every `x : EuclideanSpace ℝ (Fin n)`, there exists at least one minimizer
`pStar ∈ [0, 1]` attaining `extendedSparsity x pStar = sparsity x`. -/
theorem exists_pStar_mem_Icc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃ pStar ∈ Set.Icc (0 : ℝ) 1, extendedSparsity x pStar = sparsity x := by
  obtain ⟨pStar, hpStar, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one) (continuousOn_extendedSparsity x)
  refine ⟨pStar, hpStar, ?_⟩
  rw [← sInf_extendedSparsity_Icc_eq_sparsity x]
  refine le_antisymm ?_
    (csInf_le (bddBelow_extendedSparsity_Icc x) (Set.mem_image_of_mem _ hpStar))
  refine le_csInf ((Set.nonempty_Icc.2 zero_le_one).image _) ?_
  rintro _ ⟨q, hq, rfl⟩; exact hmin hq

private lemma rpow_combo_lt_ext {y p₁ p₂ a b : ℝ} (hy_pos : 0 < y) (hy_ne_one : y ≠ 1)
    (hp₁₂ : p₁ ≠ p₂) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    y ^ (a * p₁ + b * p₂) < a * y ^ p₁ + b * y ^ p₂ := by
  rw [Real.rpow_def_of_pos hy_pos, Real.rpow_def_of_pos hy_pos, Real.rpow_def_of_pos hy_pos]
  have hlog_ne : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy_pos hy_ne_one
  have hne : Real.log y * p₁ ≠ Real.log y * p₂ := fun h ↦ hp₁₂ (mul_left_cancel₀ hlog_ne h)
  have hlin : Real.log y * (a * p₁ + b * p₂) =
      a • (Real.log y * p₁) + b • (Real.log y * p₂) := by simp [smul_eq_mul]; ring
  rw [hlin]; exact strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hne ha hb hab

private lemma mul_rpow_le_extendedSparsity {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    {k : Fin n} (hy_pos : 0 < ordering x k) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (tailGeCount (ordering x) k : ℝ) * ordering x k ^ q ≤ extendedSparsity x q := by
  rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
  · rw [Real.rpow_zero, mul_one, extendedSparsity_zero, ← l0Count_ordering x]
    exact Nat.cast_le.2 (Finset.card_le_card fun j hj ↦ Finset.mem_filter.2
      ⟨Finset.mem_univ j, (hy_pos.trans_le (Finset.mem_filter.1 hj).2).ne'⟩)
  · rw [extendedSparsity_of_ne_zero x hq_pos.ne', sparsityOrderP_def]
    exact (mul_rpow_le_iStar x q k).trans_eq (iStar_spec x hq_pos)

/-- If `{ordering x i : i ∈ iStarSet x}` is disjoint from `{0, 1}`, then `extendedSparsity x`
is strictly convex on the full closed interval `[0, 1]`. -/
theorem strictConvexOn_extendedSparsity {n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (Fin n)}
    (h : Disjoint ((fun i ↦ ordering x i) '' iStarSet x) ({0, 1} : Set ℝ)) :
    StrictConvexOn ℝ (Set.Icc 0 1) (extendedSparsity x) := by
  refine ⟨convex_Icc 0 1, fun p₁ hp₁ p₂ hp₂ hp₁₂ a b ha hb hab ↦ ?_⟩
  have hp_pos : 0 < a * p₁ + b * p₂ := by
    have hsum_pos : 0 < p₁ + p₂ := by
      rcases eq_or_lt_of_le hp₁.1 with rfl | hp₁_pos
      · have hp₂_pos : 0 < p₂ := lt_of_le_of_ne hp₂.1 hp₁₂; linarith
      · linarith [hp₂.1]
    calc 0 < min a b * (p₁ + p₂) := mul_pos (lt_min ha hb) hsum_pos
      _ = min a b * p₁ + min a b * p₂ := mul_add _ _ _
      _ ≤ a * p₁ + b * p₂ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hp₁.1)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hp₂.1)
  have hp_le : a * p₁ + b * p₂ ≤ 1 := by
    calc a * p₁ + b * p₂ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp₁.2 ha.le)
          (mul_le_mul_of_nonneg_left hp₂.2 hb.le)
      _ = 1 := by linarith
  set p := a * p₁ + b * p₂
  let k := iStar x p
  have hk_not : ordering x k ∉ ({0, 1} : Set ℝ) :=
    Set.disjoint_left.1 h (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ ⟨hp_pos, hp_le⟩))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk_not
  have hy_pos : 0 < ordering x k := lt_of_le_of_ne (ordering_apply_nonneg x k) (Ne.symm hk_not.1)
  have htail_pos : 0 < (tailGeCount (ordering x) k : ℝ) := by
    rw [tailGeCount_ordering_iStar]; exact Nat.cast_pos.2 (Nat.sub_pos_of_lt k.2)
  calc extendedSparsity x (a • p₁ + b • p₂)
      = sparsityOrderP p x := extendedSparsity_of_ne_zero x hp_pos.ne'
    _ = (tailGeCount (ordering x) k : ℝ) * ordering x k ^ p := (iStar_spec x hp_pos).symm
    _ < (tailGeCount (ordering x) k : ℝ) * (a * ordering x k ^ p₁ + b * ordering x k ^ p₂) :=
        mul_lt_mul_of_pos_left (rpow_combo_lt_ext hy_pos hk_not.2 hp₁₂ ha hb hab) htail_pos
    _ = a * ((tailGeCount (ordering x) k : ℝ) * ordering x k ^ p₁) +
          b * ((tailGeCount (ordering x) k : ℝ) * ordering x k ^ p₂) := by ring
    _ ≤ a • extendedSparsity x p₁ + b • extendedSparsity x p₂ := by
        simp only [smul_eq_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (mul_rpow_le_extendedSparsity x hy_pos hp₁) ha.le)
          (mul_le_mul_of_nonneg_left (mul_rpow_le_extendedSparsity x hy_pos hp₂) hb.le)

/-- If `{ordering x i : i ∈ iStarSet x}` is disjoint from `{0, 1}`, then there exists a unique
`pStar ∈ [0, 1]` such that `extendedSparsity x pStar = sparsity x`. -/
theorem existsUnique_pStar_mem_Icc {n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (Fin n)}
    (h : Disjoint ((fun i ↦ ordering x i) '' iStarSet x) ({0, 1} : Set ℝ)) :
    ∃! pStar : ℝ, pStar ∈ Set.Icc (0 : ℝ) 1 ∧ extendedSparsity x pStar = sparsity x := by
  obtain ⟨pStar, hpStar, heq⟩ := exists_pStar_mem_Icc x
  refine ⟨pStar, ⟨hpStar, heq⟩, ?_⟩
  rintro q ⟨hq, hq_eq⟩; by_contra hne
  have hsc := (strictConvexOn_extendedSparsity h).2 hq hpStar hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hq_eq, heq] at hsc
  have hmid : (1 / 2 : ℝ) * q + (1 / 2 : ℝ) * pStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hq.1, hpStar.1], by linarith [hq.2, hpStar.2]⟩
  have hge : sparsity x ≤ extendedSparsity x ((1 / 2 : ℝ) * q + (1 / 2 : ℝ) * pStar) := by
    rw [← sInf_extendedSparsity_Icc_eq_sparsity x]
    exact csInf_le (bddBelow_extendedSparsity_Icc x) (Set.mem_image_of_mem _ hmid)
  linarith

/-- Boundary minimizer characterization: `extendedSparsity x 0 = sparsity x` if and only if
`sparsity x = l0Count x`. -/
theorem extendedSparsity_zero_eq_sparsity_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    extendedSparsity x 0 = sparsity x ↔ sparsity x = (l0Count x : ℝ) := by
  rw [extendedSparsity_zero, eq_comm]

/-- Boundary-regime (`pStar = 0`) non-vacuity witness on `(2, 2) ∈ ℝ²`: `pStar = 0` is the unique
minimizer of `extendedSparsity` on `[0, 1]`. -/
theorem unique_pStar_zero_witness :
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    Disjoint ((fun i ↦ ordering z i) '' iStarSet z) ({0, 1} : Set ℝ) ∧
      sparsity z = (l0Count z : ℝ) ∧
      ∀ pStar ∈ Set.Icc (0 : ℝ) 1, extendedSparsity z pStar = sparsity z ↔ pStar = 0 := by
  intro z
  have hz_ord : ordering z = z :=
    (eq_ordering_iff_exists_perm_and_monotone.2
      ⟨⟨Equiv.refl _, fun i ↦ by fin_cases i <;> norm_num [z]⟩,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [z]⟩).symm
  have hdisj : Disjoint ((fun i ↦ ordering z i) '' iStarSet z) ({0, 1} : Set ℝ) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, _, rfl⟩; rw [hz_ord]; fin_cases i <;> norm_num [z]
  have hsp : sparsity z = 2 := by
    have h0 : 1 ≤ ordering z 0 := by rw [hz_ord]; norm_num [z]
    simpa using sparsity_eq_dim_of_one_le_ordering_zero h0
  have hl0 : l0Count z = 2 := by
    have hf : Finset.univ.filter (fun j : Fin 2 ↦ z j ≠ 0) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ by fin_cases j <;> norm_num [z]
    rw [l0Count_def, hf, Finset.card_univ, Fintype.card_fin]
  have h0_eq : extendedSparsity z 0 = sparsity z := by
    rw [extendedSparsity_zero, hsp, hl0]; norm_num
  have hex := existsUnique_pStar_mem_Icc hdisj
  refine ⟨hdisj, by rw [hsp, hl0]; norm_num, fun pStar hpStar ↦ ?_⟩
  exact ⟨fun hp ↦ hex.unique ⟨hpStar, hp⟩ ⟨⟨le_rfl, zero_le_one⟩, h0_eq⟩, fun hp ↦ hp ▸ h0_eq⟩

/-- Interior-regime (`pStar ∈ (0, 1)`) non-vacuity witness on `exampleVec2`: `exampleP0` is the
unique minimizer of `extendedSparsity exampleVec2` on `[0, 1]`. -/
theorem unique_pStar_exampleVec2 :
    (∃! pStar : ℝ, pStar ∈ Set.Icc (0 : ℝ) 1 ∧
      extendedSparsity exampleVec2 pStar = sparsity exampleVec2) ∧
    ∀ pStar ∈ Set.Icc (0 : ℝ) 1,
      extendedSparsity exampleVec2 pStar = sparsity exampleVec2 ↔ pStar = exampleP0 := by
  have hex := existsUnique_pStar_mem_Icc disjoint_ordering_iStarSet_exampleVec2
  have hp0_Ioo := exampleP0_mem_Ioo
  have hp0_Icc : exampleP0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0_Ioo.1.le, hp0_Ioo.2.le⟩
  have hcross : 4 * (10 : ℝ) ^ (-16 * exampleP0) = (2 : ℝ) ^ exampleP0 := by
    have hl : 0 < 4 * (10 : ℝ) ^ (-16 * exampleP0) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
    rw [← Real.exp_log hl, ← Real.exp_log (Real.rpow_pos_of_pos two_pos exampleP0)]
    congr 1
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 10), Real.log_rpow two_pos]
    have hmul : exampleP0 * (Real.log 2 + 16 * Real.log 10) = Real.log 4 :=
      div_mul_cancel₀ _ (by
        linarith [Real.log_pos one_lt_two, Real.log_pos (by norm_num : (1 : ℝ) < 10)])
    linarith
  have hp0_eq : extendedSparsity exampleVec2 exampleP0 = sparsity exampleVec2 := by
    rw [extendedSparsity_of_ne_zero exampleVec2 hp0_Ioo.1.ne', sparsityOrderP_exampleVec2 hp0_Ioo.1,
      hcross, max_self, sparsity_exampleVec2]
  exact ⟨hex, fun pStar hpStar ↦
    ⟨fun hp ↦ hex.unique ⟨hpStar, hp⟩ ⟨hp0_Icc, hp0_eq⟩, fun hp ↦ hp ▸ hp0_eq⟩⟩

end Papers.arxiv_2002_09765
