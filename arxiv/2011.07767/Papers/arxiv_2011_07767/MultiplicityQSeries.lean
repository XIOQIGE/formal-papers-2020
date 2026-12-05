module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Bibekananda Maji, "Generalization of five q-series identities of Ramanujan and unexplored
   weighted partition identities", arXiv:2011.07767, https://arxiv.org/abs/2011.07767, DOI:
   https://doi.org/10.1007/s11139-021-00529-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07767.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Shared Multiplicity-Tuple Equivalences, Geometric Sums, and Coefficient Extraction

This module provides the shared multiplicity-tuple bijections, differentiated geometric series
identities, double-sum product summability, and analytic power-series coefficient comparison helpers
used across the partition-theoretic sections (Sections 4.4, 5, 6, and 6.1) of `arXiv:2011.07767`
under standard Lean axioms:

- **Fin-indexed multiplicity sums**: `sum_fin_partMult`, `sum_fin_mul_partMult`.
- **Sigma-level partition equivalences**: `compactTupleEquiv` (between multiplicity tuples and
  positive-weight compact partitions) and `rankTupleEquiv` (between unrestricted multiplicity tuples
  and all positive-weight partitions), with explicit `_symm_apply` evaluation lemmas.
- **Geometric derivatives and product-of-sums summability**: `tsum_succ_mul_pow`,
  `summable_succ_mul_pow_norm`, `tsum_two_mul_add_one_mul_pow`, `summable_sigma_prod`.
- **Analytic reindexing and coefficient extraction**: `reindexed_tsum_eq`,
  `reindexed_coeff_summable`, `eq_of_tsum_succ_eq_on_Ioo`, and `eq_of_two_reindexed_qseries`.

## Main declarations

- `Papers.«arxiv-2011.07767».compactTupleEquiv`
- `Papers.«arxiv-2011.07767».rankTupleEquiv`
- `Papers.«arxiv-2011.07767».tsum_succ_mul_pow`
- `Papers.«arxiv-2011.07767».eq_of_two_reindexed_qseries`
- `Papers.«arxiv-2011.07767».summable_sigma_prod`

## Source correspondence

Source file: `main.tex`:
- Section 4.4 (`L873–883`), Section 5 (`L911–914`), Section 6 (`L1220–1239`, `L1322–1342`,
  `L1380–1391`), and Section 6.1 (`L1578–1643`): partition multiplicity expansions and coefficient
  extraction.
-/

public section

namespace Papers.arxiv_2011_07767

/-! ### Fin-indexed multiplicity sums and tuple equivalences -/

/-- Total part count `p.parts.card` written as a sum over `Fin (L + 1)` when
`p.largestPart ≤ L + 1`. -/
lemma sum_fin_partMult {n L : ℕ} (p : n.Partition) (hL : p.largestPart ≤ L + 1) :
    (∑ i : Fin (L + 1), partMult p (i.1 + 1)) = p.parts.card := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ partMult p (j + 1)) (L + 1), ← sum_partMult_Icc p hL,
    ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

/-- Partition weight `n` written as a weighted sum over `Fin (L + 1)` when `p.largestPart ≤ L + 1`.
-/
lemma sum_fin_mul_partMult {n L : ℕ} (p : n.Partition) (hL : p.largestPart ≤ L + 1) :
    (∑ i : Fin (L + 1), (i.1 + 1) * partMult p (i.1 + 1)) = n := by
  refine Eq.trans ?_ (sum_mul_partMult_Icc p hL)
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (j + 1) * partMult p (j + 1)) (L + 1),
    ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

private def castPartition {a b : ℕ} (h : a = b) (p : a.Partition) : b.Partition := h ▸ p

@[simp]
private lemma castPartition_parts {a b : ℕ} (h : a = b) (p : a.Partition) :
    (castPartition h p).parts = p.parts := by subst h; rfl

private lemma partMult_castPartition {a b : ℕ} (h : a = b) (p : a.Partition) (k : ℕ) :
    partMult (castPartition h p) k = partMult p k := by subst h; rfl

private lemma castPartition_mem_compact {a b : ℕ} (h : a = b) {p : a.Partition}
    (hp : p ∈ compactPartitions a) : castPartition h p ∈ compactPartitions b := by
  subst h; exact hp

private lemma sigma_succ_partition_ext {x y : Σ m : ℕ, (m + 1).Partition}
    (h : x.2.parts = y.2.parts) : x = y := by
  rcases x with ⟨m₁, p₁⟩; rcases y with ⟨m₂, p₂⟩; dsimp at h
  have hm : m₁ = m₂ := by
    have := congrArg Multiset.sum h; rw [p₁.parts_sum, p₂.parts_sum] at this; omega
  subst hm; simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; exact Nat.Partition.ext h

private lemma sigma_compact_ext
    {x y : Σ m : ℕ, {p : (m + 1).Partition // p ∈ compactPartitions (m + 1)}}
    (h : x.2.1.parts = y.2.1.parts) : x = y := by
  have h1 := sigma_succ_partition_ext (x := ⟨x.1, x.2.1⟩) (y := ⟨y.1, y.2.1⟩) h
  rcases x with ⟨m₁, ⟨p₁, hp₁⟩⟩; rcases y with ⟨m₂, ⟨p₂, hp₂⟩⟩
  cases h1; rfl

private lemma sigma_fun_ext {L₁ L₂ : ℕ} {f₁ : Fin (L₁ + 1) → ℕ} {f₂ : Fin (L₂ + 1) → ℕ}
    (hL : L₁ = L₂) (hf : ∀ i : ℕ, (hi₁ : i < L₁ + 1) → f₁ ⟨i, hi₁⟩ = f₂ ⟨i, hL ▸ hi₁⟩) :
    (⟨L₁, f₁⟩ : Σ L : ℕ, (Fin (L + 1) → ℕ)) = ⟨L₂, f₂⟩ := by
  subst hL; congr 1; funext i; exact hf i.1 i.2

private lemma tupleWeight_pos_of_last {L : ℕ} {κ : Fin (L + 1) → ℕ} (h : 1 ≤ κ (Fin.last L)) :
    0 < tupleWeight L κ := by
  rw [tupleWeight_apply]
  have hterm : 0 < ((Fin.last L).1 + 1) * κ (Fin.last L) := Nat.mul_pos (Nat.succ_pos _) h
  exact hterm.trans_le (Finset.single_le_sum (f := fun i : Fin (L + 1) ↦ (i.1 + 1) * κ i)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last L)))

/-- Equivalence between arbitrary multiplicity tuples `(L, k)` and positive-weight compact
partitions `(m, p)` via `k i = ν(i + 1) - 1`. -/
noncomputable def compactTupleEquiv :
    (Σ L : ℕ, (Fin (L + 1) → ℕ)) ≃
      (Σ m : ℕ, {p : (m + 1).Partition // p ∈ compactPartitions (m + 1)}) where
  toFun t :=
    let x := (equivLargestPartEq t.1).symm ⟨fun i ↦ t.2 i + 1, Nat.succ_pos _⟩
    have hx : 0 < x.1 := by simpa [x] using tupleWeight_pos_of_last (L := t.1) (Nat.succ_pos _)
    ⟨x.1 - 1, ⟨castPartition (Nat.sub_add_cancel hx).symm x.2.1,
      castPartition_mem_compact _ ((mem_compactPartitions_iff_equivLargestPartEq t.1 x).mpr
        fun i ↦ by rw [Equiv.apply_symm_apply]; exact Nat.succ_pos _)⟩⟩
  invFun x := ⟨x.2.1.largestPart - 1, fun i ↦ partMult x.2.1 (i.1 + 1) - 1⟩
  left_inv t := by
    rcases t with ⟨L, k⟩; dsimp only
    set x := (equivLargestPartEq L).symm ⟨fun i ↦ k i + 1, Nat.succ_pos _⟩
    have hx : 0 < x.1 := by simpa [x] using tupleWeight_pos_of_last (L := L) (Nat.succ_pos _)
    have hL : (castPartition (Nat.sub_add_cancel hx).symm x.2.1).largestPart - 1 = L := by
      simp only [Nat.Partition.largestPart_def, castPartition_parts]
      rw [← Nat.Partition.largestPart_def, x.2.2]; omega
    refine sigma_fun_ext hL fun i hi ↦ ?_
    have hiL : i < L + 1 := hL ▸ hi
    change partMult (castPartition (Nat.sub_add_cancel hx).symm x.2.1) (i + 1) - 1 = k ⟨i, hiL⟩
    rw [partMult_castPartition, show i + 1 = (⟨i, hiL⟩ : Fin (L + 1)).1 + 1 from rfl,
      partMult_equivLargestPartEq_symm]
    dsimp
  right_inv x := by
    rcases x with ⟨m, ⟨p, hp⟩⟩; refine sigma_compact_ext ?_
    have hLp : 1 ≤ p.largestPart := Nat.Partition.largestPart_pos (Nat.succ_pos m) p
    set L := p.largestPart - 1
    have hL : p.largestPart = L + 1 := (Nat.sub_add_cancel hLp).symm
    have hmult : ∀ i : Fin (L + 1), 1 ≤ partMult p (i.1 + 1) := fun i ↦
      partMult_pos_iff.mpr ((isCompactPartition_iff.mp (mem_compactPartitions.mp hp)).2
        (i.1 + 1) (by omega) (by omega))
    have hk : (⟨fun i ↦ partMult p (i.1 + 1) - 1 + 1, Nat.succ_pos _⟩ :
        {κ : Fin (L + 1) → ℕ // 1 ≤ κ (Fin.last L)}) = equivLargestPartEq L ⟨m + 1, ⟨p, hL⟩⟩ := by
      ext i; dsimp; rw [equivLargestPartEq_apply_val]; exact Nat.sub_add_cancel (hmult i)
    rw [castPartition_parts]
    exact congrArg
      (fun z : (n : ℕ) × {q : n.Partition // q.largestPart = L + 1} ↦ z.2.1.parts)
      ((equivLargestPartEq L).symm_apply_eq.mpr hk)

/-- Explicit formula for `compactTupleEquiv.symm` on a positive-weight compact partition. -/
lemma compactTupleEquiv_symm_apply {m : ℕ} (p : (m + 1).Partition)
    (hp : p ∈ compactPartitions (m + 1)) :
    compactTupleEquiv.symm ⟨m, ⟨p, hp⟩⟩ =
      ⟨p.largestPart - 1, fun i ↦ partMult p (i.1 + 1) - 1⟩ := by
  rfl

/-- Equivalence between arbitrary multiplicity tuples `(L, k)` and all positive-weight partitions
`(m, p)` via `k (Fin.last L) = ν(L + 1) - 1` and `k i = ν(i + 1)` for `i < L`. -/
noncomputable def rankTupleEquiv :
    (Σ L : ℕ, (Fin (L + 1) → ℕ)) ≃ (Σ m : ℕ, (m + 1).Partition) where
  toFun t :=
    let κ : Fin (t.1 + 1) → ℕ := fun i ↦ if i = Fin.last t.1 then t.2 i + 1 else t.2 i
    let x := (equivLargestPartEq t.1).symm ⟨κ, by simp [κ]⟩
    have hx : 0 < x.1 := by simpa [x] using tupleWeight_pos_of_last (L := t.1) (by simp [κ])
    ⟨x.1 - 1, castPartition (Nat.sub_add_cancel hx).symm x.2.1⟩
  invFun x :=
    ⟨x.2.largestPart - 1, fun i ↦
      if i = Fin.last _ then partMult x.2 (i.1 + 1) - 1 else partMult x.2 (i.1 + 1)⟩
  left_inv t := by
    rcases t with ⟨L, k⟩; dsimp only
    set κ : Fin (L + 1) → ℕ := fun i ↦ if i = Fin.last L then k i + 1 else k i
    set x := (equivLargestPartEq L).symm ⟨κ, by simp [κ]⟩
    have hx : 0 < x.1 := by simpa [x] using tupleWeight_pos_of_last (L := L) (by simp [κ])
    have hL : (castPartition (Nat.sub_add_cancel hx).symm x.2.1).largestPart - 1 = L := by
      simp only [Nat.Partition.largestPart_def, castPartition_parts]
      rw [← Nat.Partition.largestPart_def, x.2.2]; omega
    refine sigma_fun_ext hL fun i hi ↦ ?_
    have hiL : i < L + 1 := hL ▸ hi
    have hpm : partMult (castPartition (Nat.sub_add_cancel hx).symm x.2.1) (i + 1) =
        κ ⟨i, hiL⟩ := by
      rw [partMult_castPartition, show i + 1 = (⟨i, hiL⟩ : Fin (L + 1)).1 + 1 from rfl,
        partMult_equivLargestPartEq_symm]
    by_cases hi_eq : i = L
    · have ha : (⟨i, hi⟩ : Fin _) = Fin.last _ := Fin.ext (show i = _ from hi_eq.trans hL.symm)
      have hb : (⟨i, hiL⟩ : Fin (L + 1)) = Fin.last L := Fin.ext hi_eq
      dsimp only; simp only [ha, ↓reduceIte]; rw [hpm, hb]; simp [κ]
    · have ha : (⟨i, hi⟩ : Fin _) ≠ Fin.last _ := fun h ↦
        hi_eq (by simpa using (congrArg Fin.val h).trans hL)
      have hb : (⟨i, hiL⟩ : Fin (L + 1)) ≠ Fin.last L := fun h ↦ hi_eq (congrArg Fin.val h)
      dsimp only; simp only [ha, ↓reduceIte]; rw [hpm]; simp [κ, hb]
  right_inv x := by
    rcases x with ⟨m, p⟩; refine sigma_succ_partition_ext ?_
    have hLp : 1 ≤ p.largestPart := Nat.Partition.largestPart_pos (Nat.succ_pos m) p
    set L := p.largestPart - 1
    have hL : p.largestPart = L + 1 := (Nat.sub_add_cancel hLp).symm
    have hpm : 1 ≤ partMult p (L + 1) := by
      have hmem := Nat.Partition.largestPart_mem_parts (Nat.succ_pos m) p
      rw [hL] at hmem; exact partMult_pos_iff.mpr hmem
    have hk : (⟨fun i ↦ if i = Fin.last L then
          (if i = Fin.last L then partMult p (i.1 + 1) - 1 else partMult p (i.1 + 1)) + 1
        else if i = Fin.last L then partMult p (i.1 + 1) - 1 else partMult p (i.1 + 1), by simp⟩ :
        {κ : Fin (L + 1) → ℕ // 1 ≤ κ (Fin.last L)}) = equivLargestPartEq L ⟨m + 1, ⟨p, hL⟩⟩ := by
      ext i; by_cases hi : i = Fin.last L
      · subst hi; simp only [↓reduceIte, Fin.val_last, equivLargestPartEq_apply_val]
        exact Nat.sub_add_cancel hpm
      · simp [hi, equivLargestPartEq_apply_val]
    rw [castPartition_parts]
    exact congrArg
      (fun z : (n : ℕ) × {q : n.Partition // q.largestPart = L + 1} ↦ z.2.1.parts)
      ((equivLargestPartEq L).symm_apply_eq.mpr hk)

/-- Explicit formula for `rankTupleEquiv.symm` on a positive-weight partition. -/
lemma rankTupleEquiv_symm_apply {m : ℕ} (p : (m + 1).Partition) :
    rankTupleEquiv.symm ⟨m, p⟩ =
      ⟨p.largestPart - 1, fun i ↦
        if i = Fin.last _ then partMult p (i.1 + 1) - 1 else partMult p (i.1 + 1)⟩ := by
  rfl

/-! ### Differentiated geometric sums and reindexed power-series extraction -/

/-- Differentiated geometric sum `∑' k, (k + 1) * x ^ k = (1 - x)⁻¹ ^ 2` for `‖x‖ < 1`. -/
lemma tsum_succ_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {x : 𝕜}
    (hx : ‖x‖ < 1) :
    (∑' k : ℕ, ((k : 𝕜) + 1) * x ^ k) = (1 - x)⁻¹ ^ 2 := by
  have hS : Summable fun j : ℕ ↦ ‖x ^ j‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg x) hx
  have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hS hS
  rw [tsum_geometric_of_norm_lt_one hx, ← sq] at hmul
  rw [hmul]; refine tsum_congr fun k ↦ ?_
  have hcongr : ∀ j ∈ Finset.range (k + 1), x ^ j * x ^ (k - j) = x ^ k := fun j hj ↦ by
    have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← pow_add, show j + (k - j) = k by omega]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; rfl

/-- Absolute summability of `((k : 𝕜) + 1) * x ^ k` for `‖x‖ < 1`. -/
lemma summable_succ_mul_pow_norm {𝕜 : Type*} [NormedField 𝕜] {x : 𝕜} (hx : ‖x‖ < 1) :
    Summable fun k : ℕ ↦ ‖((k : 𝕜) + 1) * x ^ k‖ := by
  have h1 : Summable fun k : ℕ ↦ (k : ℝ) * ‖x‖ ^ k := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (by simpa [Real.norm_of_nonneg (norm_nonneg x)] using hx)
  have h2 : Summable fun k : ℕ ↦ ‖x‖ ^ k := summable_geometric_of_lt_one (norm_nonneg x) hx
  refine (h1.add h2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul, norm_pow]
  have htri : ‖(k : 𝕜) + 1‖ ≤ (k : ℝ) + 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]; gcongr
    simpa [nsmul_eq_mul] using (norm_nsmul_le (a := (1 : 𝕜)) (n := k))
  exact (mul_le_mul_of_nonneg_right htri (pow_nonneg (norm_nonneg x) k)).trans_eq (by ring)

/-- Odd-linear geometric sum `∑' k, (2 * k + 1) * x ^ k = (1 + x) / (1 - x) ^ 2` for `‖x‖ < 1`. -/
lemma tsum_two_mul_add_one_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {x : 𝕜} (hx : ‖x‖ < 1) :
    (∑' k : ℕ, (2 * (k : 𝕜) + 1) * x ^ k) = (1 + x) / (1 - x) ^ 2 := by
  have hS1 : Summable fun k : ℕ ↦ ((k : 𝕜) + 1) * x ^ k := (summable_succ_mul_pow_norm hx).of_norm
  have hS2 : Summable fun k : ℕ ↦ x ^ k := summable_geometric_of_norm_lt_one hx
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hx; exact lt_irrefl 1 hx
  calc (∑' k : ℕ, (2 * (k : 𝕜) + 1) * x ^ k)
      = ∑' k : ℕ, (2 * (((k : 𝕜) + 1) * x ^ k) - x ^ k) := tsum_congr fun k ↦ by ring
    _ = 2 * (∑' k : ℕ, ((k : 𝕜) + 1) * x ^ k) - ∑' k : ℕ, x ^ k := by
        rw [(hS1.mul_left 2).tsum_sub hS2, tsum_mul_left]
    _ = 2 * (1 - x)⁻¹ ^ 2 - (1 - x)⁻¹ := by
        rw [tsum_succ_mul_pow hx, tsum_geometric_of_norm_lt_one hx]
    _ = (1 + x) / (1 - x) ^ 2 := by field_simp [h1x]; ring

/-- Reindexes a summable tuple series `∑' L, F L` along an equivalence `e` into a power series
over finite index types `α m`. -/
lemma reindexed_tsum_eq {α : ℕ → Type*} [∀ m, Fintype (α m)]
    (e : (Σ L : ℕ, (Fin (L + 1) → ℕ)) ≃ (Σ m : ℕ, α m))
    {G : (Σ L : ℕ, (Fin (L + 1) → ℕ)) → ℂ} {F : ℕ → ℂ} (C : ∀ m, α m → ℂ) {q : ℂ}
    (hG : Summable G) (hL : ∀ L : ℕ, F L = ∑' k : Fin (L + 1) → ℕ, G ⟨L, k⟩)
    (hC : ∀ m (a : α m), G (e.symm ⟨m, a⟩) = C m a * q ^ (m + 1)) :
    (∑' L : ℕ, F L) = ∑' m : ℕ, (∑ a : α m, C m a) * q ^ (m + 1) := by
  calc (∑' L : ℕ, F L)
      = ∑' t : (Σ L : ℕ, (Fin (L + 1) → ℕ)), G t := by
        rw [tsum_congr hL]
        exact (hG.tsum_sigma' fun _ ↦ hG.comp_injective sigma_mk_injective).symm
    _ = ∑' u : (Σ m : ℕ, α m), G (e.symm u) := (Equiv.tsum_eq e.symm _).symm
    _ = ∑' m : ℕ, ∑' a : α m, G (e.symm ⟨m, a⟩) :=
        (e.symm.summable_iff.mpr hG).tsum_sigma' fun _ ↦ Summable.of_finite
    _ = _ := tsum_congr fun m ↦ by simp_rw [tsum_fintype, hC, ← Finset.sum_mul]

/-- Derives weighted coefficient summability `∑' m, ‖A m‖ * (1 / 3) ^ m` from tuple
summability at `q = 1 / 3`. -/
lemma reindexed_coeff_summable {α : ℕ → Type*} [∀ m, Fintype (α m)]
    (e : (Σ L : ℕ, (Fin (L + 1) → ℕ)) ≃ (Σ m : ℕ, α m))
    {G : (Σ L : ℕ, (Fin (L + 1) → ℕ)) → ℂ} (C : ∀ m, α m → ℂ) (A : ℕ → ℂ)
    (hG : Summable G) (hC : ∀ m (a : α m), G (e.symm ⟨m, a⟩) = C m a * (1 / 3 : ℂ) ^ (m + 1))
    (hA : ∀ m : ℕ, A (m + 1) = ∑ a : α m, C m a) :
    Summable fun m : ℕ ↦ ‖A m‖ * (1 / 3 : ℝ) ^ m := by
  have hGn : Summable fun u : Σ m : ℕ, α m ↦ ‖G (e.symm u)‖ :=
    summable_norm_iff.mpr (e.symm.summable_iff.mpr hG)
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)] at hGn
  rw [← summable_nat_add_iff 1]
  refine hGn.2.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  rw [tsum_fintype, hA m, show ((1 / 3 : ℝ) ^ (m + 1)) = ‖(1 / 3 : ℂ) ^ (m + 1)‖ by norm_num,
    ← norm_mul, Finset.sum_mul]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ congrArg norm (hC m a).symm)

/-- Extracts `A n = B n` from equality of shifted power series on `‖(q : ℂ)‖ ≤ 1 / 3`. -/
lemma eq_of_tsum_succ_eq_on_Ioo {A B : ℕ → ℂ} (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hA : Summable fun m : ℕ ↦ ‖A m‖ * (1 / 3 : ℝ) ^ m)
    (hB : Summable fun m : ℕ ↦ ‖B m‖ * (1 / 3 : ℝ) ^ m)
    (heq : ∀ q : ℝ, ‖(q : ℂ)‖ ≤ 1 / 3 → ‖(q : ℂ)‖ < 1 →
      (∑' m : ℕ, A (m + 1) * (q : ℂ) ^ (m + 1)) = ∑' m : ℕ, B (m + 1) * (q : ℂ) ^ (m + 1))
    (n : ℕ) : A n = B n := by
  refine eq_of_tsum_pow_eq_on_Ioo (by norm_num : (0 : ℝ) < 1 / 3) hA hB (fun q hq0 hq13 ↦ ?_) n
  have hAq : Summable fun m : ℕ ↦ A m * (q : ℂ) ^ m :=
    Summable.of_norm_bounded hA fun m ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hq13.le m) (norm_nonneg _)
  have hBq : Summable fun m : ℕ ↦ B m * (q : ℂ) ^ m :=
    Summable.of_norm_bounded hB fun m ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hq13.le m) (norm_nonneg _)
  have hqn : ‖(q : ℂ)‖ ≤ 1 / 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq13.le
  rw [hAq.tsum_eq_zero_add, hBq.tsum_eq_zero_add, hA0, hB0, zero_mul, zero_add, zero_add]
  exact heq q hqn (hqn.trans_lt (by norm_num))

/-- Coefficient comparison principle equating two finite combinatorial sums `A n` and `B n` from an
equality of reindexed `q`-series on the unit disk. -/
lemma eq_of_two_reindexed_qseries {α₁ α₂ : ℕ → Type*}
    [∀ m, Fintype (α₁ m)] [∀ m, Fintype (α₂ m)]
    (e₁ : (Σ L : ℕ, (Fin (L + 1) → ℕ)) ≃ (Σ m : ℕ, α₁ m))
    (e₂ : (Σ L : ℕ, (Fin (L + 1) → ℕ)) ≃ (Σ m : ℕ, α₂ m))
    (G₁ G₂ : ℂ → (Σ L : ℕ, (Fin (L + 1) → ℕ)) → ℂ) (F₁ F₂ : ℂ → ℕ → ℂ)
    (C₁ : ∀ m, α₁ m → ℂ) (C₂ : ∀ m, α₂ m → ℂ) (A B : ℕ → ℂ)
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hCA : ∀ m, A (m + 1) = ∑ a : α₁ m, C₁ m a) (hCB : ∀ m, B (m + 1) = ∑ a : α₂ m, C₂ m a)
    (hG₁ : ∀ q : ℂ, ‖q‖ ≤ 1 / 3 → Summable (G₁ q))
    (hG₂ : ∀ q : ℂ, ‖q‖ ≤ 1 / 3 → Summable (G₂ q))
    (hL₁ : ∀ q : ℂ, ‖q‖ < 1 → ∀ L, F₁ q L = ∑' k, G₁ q ⟨L, k⟩)
    (hL₂ : ∀ q : ℂ, ‖q‖ < 1 → ∀ L, F₂ q L = ∑' k, G₂ q ⟨L, k⟩)
    (hC₁ : ∀ q : ℂ, ‖q‖ ≤ 1 / 3 → ∀ m a, G₁ q (e₁.symm ⟨m, a⟩) = C₁ m a * q ^ (m + 1))
    (hC₂ : ∀ q : ℂ, ‖q‖ ≤ 1 / 3 → ∀ m a, G₂ q (e₂.symm ⟨m, a⟩) = C₂ m a * q ^ (m + 1))
    (hq : ∀ q : ℂ, ‖q‖ < 1 → (∑' L, F₁ q L) = ∑' L, F₂ q L) (n : ℕ) :
    A n = B n := by
  have hA := reindexed_coeff_summable e₁ C₁ A (hG₁ (1 / 3) (by norm_num))
    (hC₁ (1 / 3) (by norm_num)) hCA
  have hB := reindexed_coeff_summable e₂ C₂ B (hG₂ (1 / 3) (by norm_num))
    (hC₂ (1 / 3) (by norm_num)) hCB
  refine eq_of_tsum_succ_eq_on_Ioo hA0 hB0 hA hB (fun q hq_norm hq_lt1 ↦ ?_) n
  have hL := reindexed_tsum_eq e₁ C₁ (hG₁ q hq_norm) (hL₁ q hq_lt1) (hC₁ q hq_norm)
  have hR := reindexed_tsum_eq e₂ C₂ (hG₂ q hq_norm) (hL₂ q hq_lt1) (hC₂ q hq_norm)
  simp_rw [← hCA] at hL; simp_rw [← hCB] at hR
  rw [← hL, ← hR]; exact hq q hq_lt1

/-- Summability over `(L, k)` for finite-product terms `c L * ∏ i, T L i (k i)` controlled by a
geometric bound `M * r ^ L`. -/
lemma summable_sigma_prod (c : ℕ → ℂ) (T : ∀ L : ℕ, Fin (L + 1) → ℕ → ℂ)
    (M r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : ∀ L, ‖c L‖ ≤ 1)
    (hT : ∀ L i, Summable fun k ↦ ‖T L i k‖)
    (hB : ∀ L, (∏ i : Fin (L + 1), ∑' k : ℕ, ‖T L i k‖) ≤ M * r ^ L) :
    Summable fun t : Σ L : ℕ, (Fin (L + 1) → ℕ) ↦
      c t.1 * ∏ i : Fin (t.1 + 1), T t.1 i (t.2 i) := by
  refine Summable.of_norm ?_
  rw [summable_sigma_of_nonneg fun _ ↦ norm_nonneg _]
  refine ⟨fun L ↦ ((TauCeti.summable_norm_prod_of_summable_norm (hT L)).mul_left ‖c L‖).congr
    fun k ↦ by simp [norm_prod], Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦
      norm_nonneg _) (fun L ↦ ?_) ((summable_geometric_of_lt_one hr0 hr1).mul_left M)⟩
  have h1 : (fun k : Fin (L + 1) → ℕ ↦ ‖c L * ∏ i, T L i (k i)‖) =
      fun k ↦ ‖c L‖ * ∏ i, ‖T L i (k i)‖ := by ext k; simp [norm_prod]
  rw [h1, tsum_mul_left, ← TauCeti.prod_tsum_of_summable_norm
    (fun i ↦ Summable.congr (hT L i) fun k ↦ (norm_norm (T L i k)).symm)]
  exact (mul_le_mul_of_nonneg_right (hc L)
    (Finset.prod_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)).trans
    ((one_mul _).trans_le (hB L))

end Papers.arxiv_2011_07767
