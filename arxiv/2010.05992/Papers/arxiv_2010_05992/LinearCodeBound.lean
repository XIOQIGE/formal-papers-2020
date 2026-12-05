module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noga Alon, Ron Holzman, "Near-sunflowers and focal families", arXiv:2010.05992v1,
https://arxiv.org/abs/2010.05992, DOI: https://doi.org/10.1007/s11856-023-2500-1. Original
paper copyright (c) 2020 the author(s) (published in Israel Journal of Mathematics, 2023),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2010_05992.Defs
public import TauCeti.InformationTheory.Coding.Basic
public import PaperLib.InformationTheory.Coding.LinearProgramming
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Improved Upper Bound for Linear Codes via the First MRRW Bound

This module formalizes Section 4 of Alon–Holzman, *Near-sunflowers and focal families*
(`arXiv:2010.05992v1`, `near1.tex`), verified under standard Lean axioms:

1. **Entropy rate numerical estimates**: `mrrwFirstRate_213_lt` (`R_MRRW(0.213) < 0.44`) and
   `mrrwFirstRate_287_lt` (`R_MRRW(0.287) < 0.28`), proved via
   `Real.qaryEntropyBase_strictMonoOn`, `Real.rpow_two_qaryEntropyBase_le`, and exact integer
   power comparisons.
2. **Theorem 4.1**: `exists_three_pairs_pairwise_disjoint_symmDiff` — any family `ℱ ⊆ Finset ι`
   of size at least `2 ^ (0.44 * |ι|)` for sufficiently large `|ι|` contains three pairs of
   distinct sets whose symmetric differences `A ∆ B`, `C ∆ D`, and `E ∆ F` are pairwise disjoint,
   via two applications of `Finset.mrrw_first_bound_symmDiff` and two pigeonhole projections.
3. **Corollary 4.2**: `exists_focal_four_of_linearCode` — any binary linear code
   `𝒞 : TauCeti.LinearCode (ZMod 2) ι` of dimension at least `0.44 * |ι|` for sufficiently large
   `|ι|` contains a 4-element focal family.
4. **Non-vacuity witness**: `exists_linearCode_fin_six_focal_four` constructs an explicit
   3-dimensional linear code in `Fin 6 → ZMod 2` (`3 ≥ 0.44 * 6`) containing `{0, e₀, e₁, e₂}`.
-/

public section

namespace Papers.arxiv_2010_05992

open Finset
open scoped symmDiff

/-! ### 1. Numerical Bounds for the First MRRW Rate -/

section EntropyBounds

private lemma lt_of_rpow_two_le_lt {a b u : ℝ} (h1 : (2 : ℝ) ^ a ≤ u)
    (h2 : u < (2 : ℝ) ^ b) : a < b := by
  by_contra hba
  rw [not_lt] at hba
  have hle : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le (by norm_num) hba
  linarith

/-- Numerical bound for `δ = 0.213`: `R_MRRW(213 / 1000) < 44 / 100`. -/
theorem mrrwFirstRate_213_lt :
    Real.mrrwFirstRate (213 / 1000 : ℝ) < (44 / 100 : ℝ) := by
  have hsq_hi : (213 / 1000 : ℝ) * (1 - 213 / 1000) < (1 / 2 : ℝ) ^ 2 := by norm_num
  have hsqrt_hi : Real.sqrt ((213 / 1000 : ℝ) * (1 - 213 / 1000)) < 1 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr hsq_hi
  have hsq_lo : (1 / 2 - 1 / 11 : ℝ) ^ 2 < (213 / 1000 : ℝ) * (1 - 213 / 1000) := by norm_num
  have hsqrt_lo : (1 / 2 - 1 / 11 : ℝ) < Real.sqrt ((213 / 1000 : ℝ) * (1 - 213 / 1000)) :=
    Real.lt_sqrt_of_sq_lt hsq_lo
  set x : ℝ := 1 / 2 - Real.sqrt ((213 / 1000 : ℝ) * (1 - 213 / 1000))
  have hx0 : 0 < x := sub_pos.mpr hsqrt_hi
  have hx_lt : x < 1 / 11 := by dsimp [x]; linarith
  have hmono : Real.mrrwFirstRate (213 / 1000 : ℝ) < Real.qaryEntropyBase 2 (1 / 11) := by
    rw [Real.mrrwFirstRate_def]
    exact Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
      ⟨hx0.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ hx_lt
  have htan : (2 : ℝ) ^ Real.qaryEntropyBase 2 (1 / 11) ≤
      (11 / 10 : ℝ) * (10 : ℝ) ^ (1 / 11 : ℝ) := by
    have h := Real.rpow_two_qaryEntropyBase_le (x := 1 / 11) (z := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num)
    have hz : (1 / 10 : ℝ) ^ (-(1 / 11 : ℝ)) = (10 : ℝ) ^ (1 / 11 : ℝ) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    rw [hz] at h
    linarith
  set u : ℝ := (11 / 10 : ℝ) * (10 : ℝ) ^ (1 / 11 : ℝ)
  have hu11 : u ^ (11 : ℕ) = (11 : ℝ) ^ 11 / (10 : ℝ) ^ 10 := by
    dsimp [u]
    rw [mul_pow, ← Real.rpow_natCast ((10 : ℝ) ^ (1 / 11 : ℝ)) 11, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hu11_lt : u ^ (11 : ℕ) < 2855 / 100 := by
    rw [hu11]
    norm_num
  have hu275_lt : u ^ (275 : ℕ) < (2 : ℝ) ^ (121 : ℕ) := by
    have h25 : (u ^ (11 : ℕ)) ^ (25 : ℕ) < (2855 / 100 : ℝ) ^ (25 : ℕ) :=
      pow_lt_pow_left₀ hu11_lt (by positivity) (by norm_num)
    have h2855 : (2855 / 100 : ℝ) ^ (25 : ℕ) < (2 : ℝ) ^ (121 : ℕ) := by norm_num
    rw [← pow_mul] at h25
    exact h25.trans h2855
  have hrhs275 : ((2 : ℝ) ^ (44 / 100 : ℝ)) ^ (275 : ℕ) = (2 : ℝ) ^ (121 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (44 / 100 : ℝ)) 275, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hu_lt : u < (2 : ℝ) ^ (44 / 100 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 275 (by positivity) ?_
    rwa [hrhs275]
  have h11_lt : Real.qaryEntropyBase 2 (1 / 11) < 44 / 100 := lt_of_rpow_two_le_lt htan hu_lt
  exact hmono.trans h11_lt

/-- Numerical bound for `δ' = 0.287`: `R_MRRW(287 / 1000) < 28 / 100`. -/
theorem mrrwFirstRate_287_lt :
    Real.mrrwFirstRate (287 / 1000 : ℝ) < (28 / 100 : ℝ) := by
  have hsq_hi : (287 / 1000 : ℝ) * (1 - 287 / 1000) < (1 / 2 : ℝ) ^ 2 := by norm_num
  have hsqrt_hi : Real.sqrt ((287 / 1000 : ℝ) * (1 - 287 / 1000)) < 1 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr hsq_hi
  have hsq_lo : (1 / 2 - 6 / 125 : ℝ) ^ 2 < (287 / 1000 : ℝ) * (1 - 287 / 1000) := by norm_num
  have hsqrt_lo : (1 / 2 - 6 / 125 : ℝ) < Real.sqrt ((287 / 1000 : ℝ) * (1 - 287 / 1000)) :=
    Real.lt_sqrt_of_sq_lt hsq_lo
  set x : ℝ := 1 / 2 - Real.sqrt ((287 / 1000 : ℝ) * (1 - 287 / 1000))
  have hx0 : 0 < x := sub_pos.mpr hsqrt_hi
  have hx_lt : x < 6 / 125 := by dsimp [x]; linarith
  have hmono : Real.mrrwFirstRate (287 / 1000 : ℝ) < Real.qaryEntropyBase 2 (6 / 125) := by
    rw [Real.mrrwFirstRate_def]
    exact Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
      ⟨hx0.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ hx_lt
  have htan : (2 : ℝ) ^ Real.qaryEntropyBase 2 (6 / 125) ≤
      (21 / 20 : ℝ) * (20 : ℝ) ^ (6 / 125 : ℝ) := by
    have h := Real.rpow_two_qaryEntropyBase_le (x := 6 / 125) (z := 1 / 20)
      (by norm_num) (by norm_num) (by norm_num)
    have hz : (1 / 20 : ℝ) ^ (-(6 / 125 : ℝ)) = (20 : ℝ) ^ (6 / 125 : ℝ) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    rw [hz] at h
    linarith
  set v : ℝ := (21 / 20 : ℝ) * (20 : ℝ) ^ (6 / 125 : ℝ)
  have hv125 : v ^ (125 : ℕ) = (21 / 20 : ℝ) ^ 125 * (20 : ℝ) ^ 6 := by
    dsimp [v]
    rw [mul_pow, ← Real.rpow_natCast ((20 : ℝ) ^ (6 / 125 : ℝ)) 125,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hv125_lt : v ^ (125 : ℕ) < (2 : ℝ) ^ (35 : ℕ) := by
    rw [hv125]
    norm_num
  have hrhs125 : ((2 : ℝ) ^ (28 / 100 : ℝ)) ^ (125 : ℕ) = (2 : ℝ) ^ (35 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (28 / 100 : ℝ)) 125, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hv_lt : v < (2 : ℝ) ^ (28 / 100 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 125 (by positivity) ?_
    rwa [hrhs125]
  have h6_lt : Real.qaryEntropyBase 2 (6 / 125) < 28 / 100 := lt_of_rpow_two_le_lt htan hv_lt
  exact hmono.trans h6_lt

end EntropyBounds

/-! ### 2. Three Pairwise Disjoint Symmetric Differences (Theorem 4.1) -/

section ThreePairs

private lemma disjoint_symmDiff_of_inter_eq {ι : Type*} [DecidableEq ι] {A B S : Finset ι}
    (h : A ∩ S = B ∩ S) : Disjoint (A ∆ B) S := by
  rw [Finset.disjoint_left]
  intro i hiAB hiS
  have hi := Finset.ext_iff.mp h i
  simp only [Finset.mem_inter, Finset.mem_symmDiff] at hiAB hi
  tauto

private lemma exists_inter_fiber_card_ge {ι : Type*} [DecidableEq ι]
    (ℱ : Finset (Finset ι)) (S : Finset ι) {r : ℝ}
    (hr : (2 : ℝ) ^ (#S : ℝ) * r ≤ (#ℱ : ℝ)) :
    ∃ T ∈ S.powerset, r ≤ (#(ℱ.filter fun X ↦ X ∩ S = T) : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hne : S.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset S⟩
  have hsum_lt :
      ∑ T ∈ S.powerset, (#(ℱ.filter fun X ↦ X ∩ S = T) : ℝ) < ∑ _T ∈ S.powerset, r :=
    Finset.sum_lt_sum_of_nonempty hne hlt
  have hfib : ∑ T ∈ S.powerset, #(ℱ.filter fun X ↦ X ∩ S = T) = #ℱ := by
    symm
    exact Finset.card_eq_sum_card_fiberwise (f := fun X ↦ X ∩ S) (s := ℱ) (t := S.powerset)
      fun X _ ↦ Finset.mem_powerset.mpr Finset.inter_subset_right
  have hfibR : ∑ T ∈ S.powerset, (#(ℱ.filter fun X ↦ X ∩ S = T) : ℝ) = (#ℱ : ℝ) := by
    exact_mod_cast hfib
  have hrhs : ∑ _T ∈ S.powerset, r = (2 : ℝ) ^ (#S : ℝ) * r := by
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast]
  linarith

private lemma subtype_symmDiff_card {ι : Type*} [DecidableEq ι] {A B S : Finset ι}
    (hdisj : Disjoint (A ∆ B) S) :
    #((A.subtype (· ∉ S)) ∆ (B.subtype (· ∉ S))) = #(A ∆ B) := by
  have heq : (A.subtype (· ∉ S)) ∆ (B.subtype (· ∉ S)) = (A ∆ B).subtype (· ∉ S) := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_symmDiff, Finset.mem_subtype]
  rw [heq]
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ (Finset.mem_subtype.mp hx))
    (fun _ _ _ _ h ↦ Subtype.ext h) fun i hi ↦ ?_
  have hiS : i ∉ S := Finset.disjoint_left.mp hdisj hi
  exact ⟨⟨i, hiS⟩, Finset.mem_subtype.mpr hi, rfl⟩

/-- **Theorem 4.1**: For sufficiently large `|ι|`, any family `ℱ ⊆ Finset ι`
of cardinality at least `2 ^ (0.44 * |ι|)` contains three pairs of distinct sets `(A, B)`,
`(C, D)`, `(E, F)` whose symmetric differences `A ∆ B`, `C ∆ D`, and `E ∆ F` are pairwise
disjoint. -/
theorem exists_three_pairs_pairwise_disjoint_symmDiff : ∃ N₀ : ℕ,
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι], N₀ ≤ Fintype.card ι →
    ∀ ℱ : Finset (Finset ι), (2 : ℝ) ^ ((44 / 100 : ℝ) * (Fintype.card ι : ℝ)) ≤ (#ℱ : ℝ) →
    ∃ A B C D E F : Finset ι,
      A ∈ ℱ ∧ B ∈ ℱ ∧ C ∈ ℱ ∧ D ∈ ℱ ∧ E ∈ ℱ ∧ F ∈ ℱ ∧
      A ≠ B ∧ C ≠ D ∧ E ≠ F ∧
      Disjoint (A ∆ B) (C ∆ D) ∧ Disjoint (A ∆ B) (E ∆ F) ∧ Disjoint (C ∆ D) (E ∆ F) := by
  set δ₁ : ℝ := 213 / 1000
  set ε₁ : ℝ := (44 / 100 - Real.mrrwFirstRate δ₁) / 2
  have hε₁ : 0 < ε₁ := by
    dsimp [ε₁, δ₁]
    linarith [mrrwFirstRate_213_lt]
  obtain ⟨N₁, hN₁⟩ := Finset.mrrw_first_bound_symmDiff (δ := δ₁) (ε := ε₁)
    (by norm_num) (by norm_num) hε₁
  set δ₂ : ℝ := 287 / 1000
  set ε₂ : ℝ := (28 / 100 - Real.mrrwFirstRate δ₂) / 2
  have hε₂ : 0 < ε₂ := by
    dsimp [ε₂, δ₂]
    linarith [mrrwFirstRate_287_lt]
  obtain ⟨N₂, hN₂⟩ := Finset.mrrw_first_bound_symmDiff (δ := δ₂) (ε := ε₂)
    (by norm_num) (by norm_num) hε₂
  refine ⟨max 1 (max N₁ (2 * N₂)), fun {ι} _ _ hι ℱ hℱ ↦ ?_⟩
  set n : ℕ := Fintype.card ι
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hι
  have hnN₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hι
  have hnN₂ : 2 * N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hι
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hstep1_exp : (Real.mrrwFirstRate δ₁ + ε₁) * (n : ℝ) < (44 / 100 : ℝ) * (n : ℝ) := by
    have hlt : Real.mrrwFirstRate δ₁ + ε₁ < 44 / 100 := by
      dsimp [ε₁, δ₁]
      linarith [mrrwFirstRate_213_lt]
    exact mul_lt_mul_of_pos_right hlt hn_pos
  have hstep1_not : ¬ (∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → δ₁ * (n : ℝ) ≤ (#(A ∆ B) : ℝ)) := by
    intro hdist
    have hmrrw := hN₁ hnN₁ ℱ hdist
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hstep1_exp
    linarith
  push Not at hstep1_not
  obtain ⟨A, hA, B, hB, hAB_ne, hAB_lt⟩ := hstep1_not
  set S₁ : Finset ι := A ∆ B
  set k₁ : ℕ := #S₁
  have hk₁_le : k₁ ≤ n := by
    simpa [k₁, n] using Finset.card_le_univ S₁
  set r₁ : ℝ := (2 : ℝ) ^ ((44 / 100 : ℝ) * (n : ℝ) - (k₁ : ℝ))
  have hr₁ : (2 : ℝ) ^ (k₁ : ℝ) * r₁ ≤ (#ℱ : ℝ) := by
    have hprod : (2 : ℝ) ^ (k₁ : ℝ) * r₁ = (2 : ℝ) ^ ((44 / 100 : ℝ) * (n : ℝ)) := by
      dsimp [r₁]
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rwa [hprod]
  obtain ⟨T₁, -, hT₁⟩ := exists_inter_fiber_card_ge ℱ S₁ hr₁
  let ℱ₁ : Finset (Finset ι) := ℱ.filter fun X ↦ X ∩ S₁ = T₁
  let ι' := {i : ι // i ∉ S₁}
  have hι'_card : Fintype.card ι' = n - k₁ := by
    rw [Fintype.card_subtype, show Finset.univ.filter (· ∉ S₁) = Finset.univ \ S₁ by
      ext i; simp, Finset.card_sdiff_of_subset (Finset.subset_univ S₁), Finset.card_univ]
  set n' : ℕ := Fintype.card ι'
  have hn'_real : (n' : ℝ) = (n : ℝ) - (k₁ : ℝ) := by
    rw [hι'_card, Nat.cast_sub hk₁_le]
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by
    rw [hn'_real]
    have : (k₁ : ℝ) < δ₁ * (n : ℝ) := hAB_lt
    dsimp [δ₁] at this
    linarith
  have hn'N₂ : N₂ ≤ n' := by
    have hn2_real : (2 * N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₂
    have hk₁_real : (k₁ : ℝ) < (213 / 1000 : ℝ) * (n : ℝ) := hAB_lt
    have hn'_ge : (N₂ : ℝ) ≤ (n' : ℝ) := by
      rw [hn'_real]
      linarith
    exact_mod_cast hn'_ge
  let proj : Finset ι → Finset ι' := fun X ↦ X.subtype (· ∉ S₁)
  have hproj_inj : Set.InjOn proj (ℱ₁ : Set (Finset ι)) := by
    intro X hX Y hY hXY
    have hXT : X ∩ S₁ = T₁ := (Finset.mem_filter.mp hX).2
    have hYT : Y ∩ S₁ = T₁ := (Finset.mem_filter.mp hY).2
    ext i
    by_cases hi : i ∈ S₁
    · have := Finset.ext_iff.mp (hXT.trans hYT.symm) i
      simpa [hi] using this
    · have hL := Finset.ext_iff.mp hXY ⟨i, hi⟩
      dsimp only [proj] at hL
      rwa [Finset.mem_subtype, Finset.mem_subtype] at hL
  let ℱ' : Finset (Finset ι') := ℱ₁.image proj
  have hℱ'_card : #ℱ' = #ℱ₁ := Finset.card_image_of_injOn hproj_inj
  have hstep2_exp : (Real.mrrwFirstRate δ₂ + ε₂) * (n' : ℝ) <
      (44 / 100 : ℝ) * (n : ℝ) - (k₁ : ℝ) := by
    have hlt1 : Real.mrrwFirstRate δ₂ + ε₂ < 28 / 100 := by
      dsimp [ε₂, δ₂]
      linarith [mrrwFirstRate_287_lt]
    have hlt2 : (28 / 100 : ℝ) * (n' : ℝ) < (44 / 100 : ℝ) * (n : ℝ) - (k₁ : ℝ) := by
      rw [hn'_real]
      have hk_lt : (k₁ : ℝ) < (213 / 1000 : ℝ) * (n : ℝ) := hAB_lt
      linarith
    exact (mul_lt_mul_of_pos_right hlt1 hn'_pos).trans hlt2
  have hstep2_not : ¬ (∀ X' ∈ ℱ', ∀ Y' ∈ ℱ', X' ≠ Y' → δ₂ * (n' : ℝ) ≤ (#(X' ∆ Y') : ℝ)) := by
    intro hdist
    have hmrrw := hN₂ hn'N₂ ℱ' hdist
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hstep2_exp
    have hle : r₁ ≤ (#ℱ' : ℝ) := by rw [hℱ'_card]; exact hT₁
    dsimp [r₁] at hle
    linarith
  push Not at hstep2_not
  obtain ⟨C', hC', D', hD', hCD'_ne, hCD'_lt⟩ := hstep2_not
  obtain ⟨C, hC₁, rfl⟩ := Finset.mem_image.mp hC'
  obtain ⟨D, hD₁, rfl⟩ := Finset.mem_image.mp hD'
  have hC : C ∈ ℱ := (Finset.mem_filter.mp hC₁).1
  have hD : D ∈ ℱ := (Finset.mem_filter.mp hD₁).1
  have hCD_ne : C ≠ D := fun h ↦ hCD'_ne (by subst h; rfl)
  have hCD_disj : Disjoint (C ∆ D) S₁ :=
    disjoint_symmDiff_of_inter_eq
      ((Finset.mem_filter.mp hC₁).2.trans (Finset.mem_filter.mp hD₁).2.symm)
  have hCD_card : #(C ∆ D) = #(proj C ∆ proj D) := (subtype_symmDiff_card hCD_disj).symm
  have hCD_lt : (#(C ∆ D) : ℝ) < δ₂ * (n' : ℝ) := by rw [hCD_card]; exact hCD'_lt
  set S₂ : Finset ι := (A ∆ B) ∪ (C ∆ D)
  have hS₂_lt : (#S₂ : ℝ) < (44 / 100 : ℝ) * (n : ℝ) := by
    have hle_nat : #S₂ ≤ #(A ∆ B) + #(C ∆ D) := Finset.card_union_le (A ∆ B) (C ∆ D)
    have hle_real : (#S₂ : ℝ) ≤ (k₁ : ℝ) + (#(C ∆ D) : ℝ) := by exact_mod_cast hle_nat
    have hk₁_real : (k₁ : ℝ) < (213 / 1000 : ℝ) * (n : ℝ) := hAB_lt
    have hCD_real : (#(C ∆ D) : ℝ) < (287 / 1000 : ℝ) * ((n : ℝ) - (k₁ : ℝ)) := by
      rwa [← hn'_real]
    linarith
  have hpow_lt : (#(S₂.powerset) : ℝ) < (#ℱ : ℝ) := by
    rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hS₂_lt).trans_le hℱ
  have hpow_lt_nat : #(S₂.powerset) < #ℱ := by exact_mod_cast hpow_lt
  obtain ⟨E, hE, F, hF, hEF_ne, hEF_inter⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hpow_lt_nat
      (fun X _ ↦ Finset.mem_powerset.mpr Finset.inter_subset_right)
  have hEF_disj : Disjoint (E ∆ F) S₂ := disjoint_symmDiff_of_inter_eq hEF_inter
  exact ⟨A, B, C, D, E, F, hA, hB, hC, hD, hE, hF, hAB_ne, hCD_ne, hEF_ne,
    hCD_disj.symm, (hEF_disj.mono_right Finset.subset_union_left).symm,
    (hEF_disj.mono_right Finset.subset_union_right).symm⟩

end ThreePairs

/-! ### 3. Linear Codes and Focal Families of Size 4 (Corollary 4.2) -/

section LinearCodeBound

/-- Three nonempty pairwise disjoint subsets `X₁, X₂, X₃ ⊆ ι` yield a `4`-element binary focal
family `{0, equivZMod2Fun X₁, equivZMod2Fun X₂, equivZMod2Fun X₃}` with focus `0`. -/
theorem isFocalWithFocus_zero_of_three_pairwiseDisjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq (ι → ZMod 2)] {X₁ X₂ X₃ : Finset ι}
    (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty) (hX₃ : X₃.Nonempty)
    (h12 : Disjoint X₁ X₂) (h13 : Disjoint X₁ X₃) (h23 : Disjoint X₂ X₃) :
    #{0, equivZMod2Fun X₁, equivZMod2Fun X₂, equivZMod2Fun X₃} = 4 ∧
      IsFocalWithFocus {0, equivZMod2Fun X₁, equivZMod2Fun X₂, equivZMod2Fun X₃} 0 := by
  set x₁ : ι → ZMod 2 := equivZMod2Fun X₁
  set x₂ : ι → ZMod 2 := equivZMod2Fun X₂
  set x₃ : ι → ZMod 2 := equivZMod2Fun X₃
  have hx0 : ∀ {X : Finset ι}, X.Nonempty → (0 : ι → ZMod 2) ≠ equivZMod2Fun X :=
    fun hX h ↦ hX.ne_empty (equivZMod2Fun.injective (by simpa using h)).symm
  have hx_ne : ∀ {X Y : Finset ι}, X.Nonempty → Disjoint X Y →
      equivZMod2Fun X ≠ equivZMod2Fun Y := fun hX hXY h ↦ by
    obtain ⟨i, hi⟩ := hX
    exact Finset.disjoint_left.mp ((equivZMod2Fun.injective h) ▸ hXY) hi hi
  have hx₁0 : (0 : ι → ZMod 2) ≠ x₁ := hx0 hX₁
  have hx₂0 : (0 : ι → ZMod 2) ≠ x₂ := hx0 hX₂
  have hx₃0 : (0 : ι → ZMod 2) ≠ x₃ := hx0 hX₃
  have hx₁₂ : x₁ ≠ x₂ := hx_ne hX₁ h12
  have hx₁₃ : x₁ ≠ x₃ := hx_ne hX₁ h13
  have hx₂₃ : x₂ ≠ x₃ := hx_ne hX₂ h23
  let ℋ : Finset (ι → ZMod 2) := {0, x₁, x₂, x₃}
  have hℋ_card : #ℋ = 4 := by
    have h0n : (0 : ι → ZMod 2) ∉ ({x₁, x₂, x₃} : Finset (ι → ZMod 2)) := by
      simp [hx₁0, hx₂0, hx₃0]
    have h1n : x₁ ∉ ({x₂, x₃} : Finset (ι → ZMod 2)) := by simp [hx₁₂, hx₁₃]
    have h2n : x₂ ∉ ({x₃} : Finset (ι → ZMod 2)) := by simp [hx₂₃]
    simp [ℋ, Finset.card_insert_of_notMem h0n, Finset.card_insert_of_notMem h1n,
      Finset.card_insert_of_notMem h2n]
  refine ⟨hℋ_card, ?_⟩
  rw [isFocalWithFocus_iff_card_filter, hℋ_card]
  refine ⟨by simp, fun i ↦ ?_⟩
  have h3 : ∀ {u v : ι → ZMod 2}, u ∈ ℋ → v ∈ ℋ → (0 : ι → ZMod 2) ≠ u →
      (0 : ι → ZMod 2) ≠ v → u ≠ v → u i = 0 → v i = 0 →
      3 ≤ #(ℋ.filter fun x ↦ x i = 0) := fun {u v} hu hv h0u h0v huv hui hvi ↦ by
    have hsub : ({0, u, v} : Finset (ι → ZMod 2)) ⊆ ℋ.filter fun x ↦ x i = 0 := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨by simp [ℋ], rfl⟩
      · exact Finset.mem_filter.mpr ⟨hu, hui⟩
      · exact Finset.mem_filter.mpr ⟨hv, hvi⟩
    have hcard3 : #({0, u, v} : Finset (ι → ZMod 2)) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h0u, h0v]),
        Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
    exact hcard3 ▸ Finset.card_le_card hsub
  have hzero_of_notMem : ∀ {X : Finset ι}, i ∉ X → equivZMod2Fun X i = 0 := fun {X} hiX ↦ by
    simp [equivZMod2Fun_apply, hiX]
  by_cases hi1 : i ∈ X₁
  · have hi2 : i ∉ X₂ := Finset.disjoint_left.mp h12 hi1
    have hi3 : i ∉ X₃ := Finset.disjoint_left.mp h13 hi1
    exact h3 (by simp [ℋ]) (by simp [ℋ]) hx₂0 hx₃0 hx₂₃
      (hzero_of_notMem hi2) (hzero_of_notMem hi3)
  · by_cases hi2 : i ∈ X₂
    · have hi3 : i ∉ X₃ := Finset.disjoint_left.mp h23 hi2
      exact h3 (by simp [ℋ]) (by simp [ℋ]) hx₁0 hx₃0 hx₁₃
        (hzero_of_notMem hi1) (hzero_of_notMem hi3)
    · exact h3 (by simp [ℋ]) (by simp [ℋ]) hx₁0 hx₂0 hx₁₂
        (hzero_of_notMem hi1) (hzero_of_notMem hi2)

/-- **Corollary 4.2**: For sufficiently large `|ι|`, any binary linear code
`𝒞 : TauCeti.LinearCode (ZMod 2) ι` of dimension `Module.finrank (ZMod 2) 𝒞 ≥ 0.44 * |ι|`
contains a focal family of size `4`. -/
theorem exists_focal_four_of_linearCode : ∃ N₀ : ℕ, ∀ {ι : Type*} [Fintype ι],
    N₀ ≤ Fintype.card ι →
    ∀ 𝒞 : TauCeti.LinearCode (ZMod 2) ι,
      (44 / 100 : ℝ) * (Fintype.card ι : ℝ) ≤ (Module.finrank (ZMod 2) 𝒞 : ℝ) →
      ∃ ℋ : Finset (ι → ZMod 2), (∀ x ∈ ℋ, x ∈ 𝒞) ∧ #ℋ = 4 ∧ IsFocalFamily ℋ := by
  obtain ⟨N₀, hN₀⟩ := exists_three_pairs_pairwise_disjoint_symmDiff
  refine ⟨N₀, fun {ι} _ hι 𝒞 hdim ↦ ?_⟩
  classical
  let 𝒞_fin : Finset (ι → ZMod 2) := Finset.univ.filter (· ∈ 𝒞)
  let ℱ : Finset (Finset ι) := 𝒞_fin.image equivZMod2Fun.symm
  have h𝒞_card : #𝒞_fin = 2 ^ Module.finrank (ZMod 2) 𝒞 := by
    have h1 : #𝒞_fin = Fintype.card 𝒞 := by
      simpa [𝒞_fin] using (Fintype.card_subtype (· ∈ 𝒞)).symm
    rw [h1, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hℱ_card : #ℱ = 2 ^ Module.finrank (ZMod 2) 𝒞 := by
    rw [Finset.card_image_of_injective _ equivZMod2Fun.symm.injective, h𝒞_card]
  have hℱ_bound : (2 : ℝ) ^ ((44 / 100 : ℝ) * (Fintype.card ι : ℝ)) ≤ (#ℱ : ℝ) := by
    rw [hℱ_card, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdim
  obtain ⟨A, B, C, D, E, F, hA, hB, hC, hD, hE, hF, hAB_ne, hCD_ne, hEF_ne, h12, h13, h23⟩ :=
    hN₀ hι ℱ hℱ_bound
  have mem_code_of_mem_ℱ : ∀ {S : Finset ι}, S ∈ ℱ → equivZMod2Fun S ∈ 𝒞 := fun {S} hS ↦ by
    obtain ⟨x, hx, hSx⟩ := Finset.mem_image.mp hS
    have hx𝒞 : x ∈ 𝒞 := (Finset.mem_filter.mp hx).2
    have hxeq : equivZMod2Fun S = x := by rw [← hSx, Equiv.apply_symm_apply]
    rwa [hxeq]
  set X₁ : Finset ι := A ∆ B
  set X₂ : Finset ι := C ∆ D
  set X₃ : Finset ι := E ∆ F
  have hX₁_ne : X₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simp [X₁, hAB_ne])
  have hX₂_ne : X₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simp [X₂, hCD_ne])
  have hX₃_ne : X₃.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simp [X₃, hEF_ne])
  obtain ⟨hcard, hfoc⟩ :=
    isFocalWithFocus_zero_of_three_pairwiseDisjoint hX₁_ne hX₂_ne hX₃_ne h12 h13 h23
  refine ⟨{0, equivZMod2Fun X₁, equivZMod2Fun X₂, equivZMod2Fun X₃}, ?_, hcard, 0, hfoc⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact 𝒞.zero_mem
  · simpa [X₁, equivZMod2Fun_symmDiff] using
      𝒞.add_mem (mem_code_of_mem_ℱ hA) (mem_code_of_mem_ℱ hB)
  · simpa [X₂, equivZMod2Fun_symmDiff] using
      𝒞.add_mem (mem_code_of_mem_ℱ hC) (mem_code_of_mem_ℱ hD)
  · simpa [X₃, equivZMod2Fun_symmDiff] using
      𝒞.add_mem (mem_code_of_mem_ℱ hE) (mem_code_of_mem_ℱ hF)

end LinearCodeBound

/-! ### 4. Concrete Non-Vacuity Witness in `Fin 6 → ZMod 2` -/

section Witness

/-- Concrete non-vacuity witness for `exists_focal_four_of_linearCode`: in `Fin 6 → ZMod 2`,
the 3-dimensional binary linear code spanned by `e₀, e₁, e₂` has `finrank = 3 ≥ 0.44 * 6` and
contains the 4-element focal family `{0, e₀, e₁, e₂}`. -/
theorem exists_linearCode_fin_six_focal_four :
    ∃ (𝒞 : TauCeti.LinearCode (ZMod 2) (Fin 6)) (ℋ : Finset (Fin 6 → ZMod 2)),
      𝒞 = Submodule.span (ZMod 2) {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} ∧
      Module.finrank (ZMod 2) 𝒞 = 3 ∧
      (44 / 100 : ℝ) * (Fintype.card (Fin 6) : ℝ) ≤ (Module.finrank (ZMod 2) 𝒞 : ℝ) ∧
      (∀ x ∈ ℋ, x ∈ 𝒞) ∧ #ℋ = 4 ∧ IsFocalFamily ℋ := by
  let v : Fin 3 → Fin 6 → ZMod 2 := fun j ↦ Pi.single ⟨j.1, by omega⟩ (1 : ZMod 2)
  let 𝒞 : TauCeti.LinearCode (ZMod 2) (Fin 6) :=
    Submodule.span (ZMod 2) {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1}
  have hrange : Set.range v = {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [v]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hv_lin : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hcoord := congrFun hg ⟨j.1, by omega⟩
    rw [Finset.sum_apply, Fin.sum_univ_three] at hcoord
    fin_cases j <;> simpa [v] using hcoord
  have hfinrank : Module.finrank (ZMod 2) 𝒞 = 3 := by
    have h𝒞_eq : 𝒞 = Submodule.span (ZMod 2) (Set.range v) := by
      dsimp [𝒞]
      rw [hrange]
    have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 3 := by
      rw [finrank_span_eq_card hv_lin, Fintype.card_fin]
    exact (congrArg (fun S : Submodule (ZMod 2) (Fin 6 → ZMod 2) ↦ Module.finrank (ZMod 2) S)
      h𝒞_eq).trans hspan
  have hdim_ge : (44 / 100 : ℝ) * (Fintype.card (Fin 6) : ℝ) ≤
      (Module.finrank (ZMod 2) 𝒞 : ℝ) := by
    rw [hfinrank, Fintype.card_fin]
    norm_num
  have hsing : ∀ k : Fin 6, equivZMod2Fun ({k} : Finset (Fin 6)) = Pi.single k 1 := fun k ↦ by
    ext i
    by_cases hi : i = k <;> simp [equivZMod2Fun_apply, hi]
  obtain ⟨hcard, hfoc⟩ := isFocalWithFocus_zero_of_three_pairwiseDisjoint
    (Finset.singleton_nonempty (0 : Fin 6)) (Finset.singleton_nonempty (1 : Fin 6))
    (Finset.singleton_nonempty (2 : Fin 6)) (Finset.disjoint_singleton.mpr (by decide))
    (Finset.disjoint_singleton.mpr (by decide)) (Finset.disjoint_singleton.mpr (by decide))
  rw [hsing 0, hsing 1, hsing 2] at hcard hfoc
  let ℋ : Finset (Fin 6 → ZMod 2) := {0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1}
  have hmem : ∀ x ∈ ℋ, x ∈ 𝒞 := by
    intro x hx
    simp only [ℋ, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact 𝒞.zero_mem
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  exact ⟨𝒞, ℋ, rfl, hfinrank, hdim_ge, hmem, hcard, 0, hfoc⟩

end Witness

end Papers.arxiv_2010_05992
