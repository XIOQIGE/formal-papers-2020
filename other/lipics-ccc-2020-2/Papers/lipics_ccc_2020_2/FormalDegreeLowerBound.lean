module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prerona Chatterjee, Mrinal Kumar, Adrian
   She, Ben Lee Volk, "A Quadratic Lower Bound for Algebraic Branching Programs",
   lipics-ccc-2020-2, DOI: https://doi.org/10.4230/LIPIcs.CCC.2020.2. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2020_2.Defs
public import Papers.lipics_ccc_2020_2.AlgebraicGeometry
public import Papers.lipics_ccc_2020_2.Decomposition
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal-Degree Lower Bounds for Algebraic Branching Programs (Theorems 9 and 10)

This module proves the robust formal-degree size lower bound for unlayered, multilayered, and
layered algebraic branching programs computing `∑_{i=1}^n x_i^n` (Theorems 9 and 10) together with
the matching explicit upper-bound construction from Section 1.2 of Chatterjee, Kumar, She, and Volk
(*A Quadratic Lower Bound for Algebraic Branching Programs*, LIPIcs CCC 2020,
`doi:10.4230/LIPIcs.CCC.2020.2`).

## Main definitions

* `Papers.lipics_ccc_2020_2.powerSumLayeredABP`: the canonical `n`-parallel-path layered ABP of
  edge-label degree `≤ Δ` computing `∑_{i=1}^n x_i^n` with `⌈n / Δ⌉ + 1` layers and size
  `2 + n * (⌈n / Δ⌉ - 1) ≤ n * (n / Δ) + 2`.

## Main results

* `Papers.lipics_ccc_2020_2.theorem_10`: robust lower bound
  `((n : ℚ) / 2 - r) * n / (2 * Δ) ≤ M.size` for unlayered ABPs of formal degree `≤ n` and edge
  degree `≤ Δ` computing `∑ x_i^n + ∑_{j=1}^r A_j B_j + R` (with `theorem_10_real`,
  `theorem_10_multilayered`, and `theorem_10_layered` corollaries).
* `Papers.lipics_ccc_2020_2.theorem_9_explicit`, `Papers.lipics_ccc_2020_2.theorem_9`, and
  `Papers.lipics_ccc_2020_2.theorem_9_paperLib`: quadratic lower bound `Ω(n^2)` for formal-degree
  `≤ n`, edge-degree `≤ 1` ABPs computing `∑ x_i^n` (Kumar's Theorem 9).
* `Papers.lipics_ccc_2020_2.theorem_10_witness`: non-degenerate joint-hypothesis witness for
  Theorems 9 and 10 on `n = 10`, `Δ = 1` over `ℚ`.
-/

public section

namespace Papers.lipics_ccc_2020_2

open PaperLib

/-! ### 1. Degree helper lemmas for constant-term stripping -/

private lemma totalDegree_mul_C_le {K σ : Type*} [CommSemiring K]
    (p : MvPolynomial σ K) (c : K) :
    (p * MvPolynomial.C c).totalDegree ≤ p.totalDegree := by
  calc
    (p * MvPolynomial.C c).totalDegree ≤ p.totalDegree + (MvPolynomial.C c).totalDegree :=
      MvPolynomial.totalDegree_mul p (MvPolynomial.C c)
    _ = p.totalDegree := by rw [MvPolynomial.totalDegree_C, add_zero]

private lemma totalDegree_C_mul_le {K σ : Type*} [CommSemiring K]
    (c : K) (p : MvPolynomial σ K) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree := by
  rw [mul_comm]
  exact totalDegree_mul_C_le p c

private lemma totalDegree_finset_sum_le {K σ ι : Type*} [CommSemiring K]
    (s : Finset ι) (f : ι → MvPolynomial σ K) {d : ℕ}
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma nat_div_sub_one_ge_div_two {n Δ : ℕ} (hΔ_pos : 1 ≤ Δ) (hΔ_le : 10 * Δ ≤ n) :
    (n : ℚ) / (2 * (Δ : ℚ)) ≤ ((n / Δ - 1 : ℕ) : ℚ) := by
  have hq_ge : 10 ≤ n / Δ := (Nat.le_div_iff_mul_le hΔ_pos).mpr hΔ_le
  have hn_lt : n < (n / Δ + 1) * Δ := by
    have hmod := Nat.mod_lt n hΔ_pos
    have hdiv := Nat.div_add_mod n Δ
    nlinarith
  have hnat : n ≤ (n / Δ - 1) * (2 * Δ) := by
    have hstep : n / Δ + 1 ≤ 2 * (n / Δ - 1) := by omega
    have hmul : (n / Δ + 1) * Δ ≤ (2 * (n / Δ - 1)) * Δ := Nat.mul_le_mul_right Δ hstep
    calc
      n ≤ (n / Δ + 1) * Δ := le_of_lt hn_lt
      _ ≤ 2 * (n / Δ - 1) * Δ := hmul
      _ = (n / Δ - 1) * (2 * Δ) := by ring
  have hq : (n : ℚ) ≤ ((n / Δ - 1 : ℕ) : ℚ) * (2 * (Δ : ℚ)) := by
    exact_mod_cast hnat
  have hden : (0 : ℚ) < 2 * (Δ : ℚ) := by positivity
  exact (div_le_iff₀ hden).mpr hq

/-! ### 2. Theorem 10: Robust formal-degree lower bound -/

private lemma theorem_10_slice_card_ge {K : Type*} [Field K] [IsAlgClosed K] {n r Δ k : ℕ}
    (hcharK : (n : K) ≠ 0) (hΔ_pos : 1 ≤ Δ) (h2Δ : 2 * Δ ≤ n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n / Δ - 1)
    (A B : Fin r → MvPolynomial (Fin n) K)
    (hA : ∀ j, HasZeroConstTerm (A j)) (hB : ∀ j, HasZeroConstTerm (B j))
    (R : MvPolynomial (Fin n) K) (hR : R.totalDegree ≤ n - 1)
    (M : UnlayeredABP K (Fin n)) (hfd : M.HasFormalDegLe n) (hdeg : M.HasDegLe Δ)
    (hcomp : M.toMvPolynomial = powerSumPoly K n + (∑ j : Fin r, A j * B j) + R) :
    (n : ℚ) / 2 - (r : ℚ) ≤
      ((Finset.univ.filter (fun u : Fin (M.internalVerts + 2) =>
        ((k * Δ : ℕ) : WithBot ℕ) ≤ M.fdeg u ∧
          M.fdeg u < (((k + 1) * Δ : ℕ) : WithBot ℕ))).card : ℚ) := by
  classical
  set V : Finset (Fin (M.internalVerts + 2)) :=
    Finset.univ.filter (fun u =>
      ((k * Δ : ℕ) : WithBot ℕ) ≤ M.fdeg u ∧ M.fdeg u < (((k + 1) * Δ : ℕ) : WithBot ℕ))
  obtain ⟨Q', R₁, hQ'deg, hP'deg, hR₁deg, hdecomp⟩ :=
    lemma_4 M hfd hdeg hΔ_pos h2Δ hk1 hk2
  let e : Fin V.card ≃ V := V.equivFin.symm
  let P₀ : Fin V.card → MvPolynomial (Fin n) K := fun i => M.polyBetween M.source (e i).1
  let Q₀ : Fin V.card → MvPolynomial (Fin n) K := fun i => Q' (e i).1
  let cP : Fin V.card → K := fun i => MvPolynomial.constantCoeff (P₀ i)
  let cQ : Fin V.card → K := fun i => MvPolynomial.constantCoeff (Q₀ i)
  let P : Fin V.card → MvPolynomial (Fin n) K := fun i => P₀ i - MvPolynomial.C (cP i)
  let Q : Fin V.card → MvPolynomial (Fin n) K := fun i => Q₀ i - MvPolynomial.C (cQ i)
  let rem : Fin V.card → MvPolynomial (Fin n) K := fun i =>
    MvPolynomial.C (cP i) * Q₀ i + P₀ i * MvPolynomial.C (cQ i) -
      MvPolynomial.C (cP i) * MvPolynomial.C (cQ i)
  let R₂ : MvPolynomial (Fin n) K := (∑ i : Fin V.card, rem i) + R₁ - R
  have hrem_deg : ∀ i : Fin V.card, (rem i).totalDegree ≤ n - 1 := by
    intro i
    have h1 : (MvPolynomial.C (cP i) * Q₀ i).totalDegree ≤ n - 1 :=
      le_trans (totalDegree_C_mul_le (cP i) (Q₀ i)) (hQ'deg (e i).1 (e i).2)
    have h2 : (P₀ i * MvPolynomial.C (cQ i)).totalDegree ≤ n - 1 :=
      le_trans (totalDegree_mul_C_le (P₀ i) (cQ i)) (hP'deg (e i).1 (e i).2)
    have h3 :
        ((MvPolynomial.C (cP i) : MvPolynomial (Fin n) K) * MvPolynomial.C (cQ i)).totalDegree ≤
          n - 1 := by
      rw [← map_mul, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    exact le_trans (MvPolynomial.totalDegree_sub _ _)
      (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le h1 h2)) h3)
  have hR₂_deg : R₂.totalDegree ≤ n - 1 := by
    have hsum : (∑ i : Fin V.card, rem i).totalDegree ≤ n - 1 :=
      totalDegree_finset_sum_le Finset.univ rem fun i _ => hrem_deg i
    exact le_trans (MvPolynomial.totalDegree_sub _ _)
      (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le hsum hR₁deg)) hR)
  have hsum_V : (∑ u ∈ V, M.polyBetween M.source u * Q' u) = ∑ i : Fin V.card, P₀ i * Q₀ i := by
    rw [← Finset.sum_coe_sort V (fun u => M.polyBetween M.source u * Q' u)]
    exact (Equiv.sum_comp e (fun u : V => M.polyBetween M.source u.1 * Q' u.1)).symm
  have hPQ_split : ∀ i : Fin V.card, P₀ i * Q₀ i = P i * Q i + rem i := by
    intro i
    dsimp only [P, Q, rem]
    ring
  have hid : powerSumPoly K n + ∑ j : Fin r, A j * B j = R₂ + ∑ i : Fin V.card, P i * Q i := by
    have hsum_split : (∑ i : Fin V.card, P₀ i * Q₀ i) =
        (∑ i : Fin V.card, P i * Q i) + ∑ i : Fin V.card, rem i := by
      simp_rw [hPQ_split, Finset.sum_add_distrib]
    have hM_eq : powerSumPoly K n + (∑ j : Fin r, A j * B j) + R =
        (∑ i : Fin V.card, P i * Q i) + (∑ i : Fin V.card, rem i) + R₁ := by
      rw [← hcomp, hdecomp, hsum_V, hsum_split]
    dsimp only [R₂]
    calc
      powerSumPoly K n + ∑ j : Fin r, A j * B j =
          (powerSumPoly K n + (∑ j : Fin r, A j * B j) + R) - R := by ring
      _ = ((∑ i : Fin V.card, P i * Q i) + (∑ i : Fin V.card, rem i) + R₁) - R := by
          rw [hM_eq]
      _ = ((∑ i : Fin V.card, rem i) + R₁ - R) + ∑ i : Fin V.card, P i * Q i := by ring
  have h0_mem : (0 : Fin n → K) ∈
      affineVariety K (Set.range P ∪ Set.range Q ∪ Set.range A ∪ Set.range B) := by
    rw [mem_affineVariety_iff]
    intro f hf
    rw [← hasZeroConstTerm_iff_eval_zero]
    rcases hf with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact hasZeroConstTerm_sub_C (P₀ i)
    · exact hasZeroConstTerm_sub_C (Q₀ i)
    · exact hA j
    · exact hB j
  exact lemma_11_rat K hcharK P Q A B R₂ hR₂_deg ⟨0, h0_mem⟩ hid

/-- **Theorem 10** (`paper.md:228-312`): if an unlayered ABP `M` of formal degree at most `n` and
edge-label degree at most `Δ` computes `∑_{i=1}^n x_i^n + ∑_{j=1}^r A_j B_j + R` with
`A_j(0) = B_j(0) = 0`, `deg(R) ≤ n - 1`, `char(F) ∤ n`, and `1 ≤ Δ ≤ n / 10`, then
`M.size ≥ (n / 2 - r) * n / (2 * Δ)`. -/
theorem theorem_10 (F : Type*) [Field F] {n r Δ : ℕ}
    (hchar : ¬ ringChar F ∣ n)
    (hΔ_pos : 1 ≤ Δ) (hΔ_le : 10 * Δ ≤ n)
    (A B : Fin r → MvPolynomial (Fin n) F)
    (hA : ∀ j, HasZeroConstTerm (A j)) (hB : ∀ j, HasZeroConstTerm (B j))
    (R : MvPolynomial (Fin n) F) (hR : R.totalDegree ≤ n - 1)
    (M : UnlayeredABP F (Fin n))
    (hfd : M.HasFormalDegLe n) (hdeg : M.HasDegLe Δ)
    (hcomp : M.toMvPolynomial = powerSumPoly F n + (∑ j : Fin r, A j * B j) + R) :
    ((n : ℚ) / 2 - (r : ℚ)) * (n : ℚ) / (2 * (Δ : ℚ)) ≤ (M.size : ℚ) := by
  classical
  by_cases hnonpos : (n : ℚ) / 2 - (r : ℚ) ≤ 0
  · have hlhs : ((n : ℚ) / 2 - (r : ℚ)) * (n : ℚ) / (2 * (Δ : ℚ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hnonpos (Nat.cast_nonneg n)) (by positivity)
    exact le_trans hlhs (Nat.cast_nonneg M.size)
  · push Not at hnonpos
    let K := AlgebraicClosure F
    let f : F →+* K := algebraMap F K
    have hcharK : (n : K) ≠ 0 := by
      have hnF : (n : F) ≠ 0 := natCast_ne_zero_of_not_dvd_char F hchar
      rw [← map_natCast f n]
      exact fun h0 => hnF (f.injective (by rw [h0, map_zero]))
    let M' : UnlayeredABP K (Fin n) := M.mapScalars f
    let A' : Fin r → MvPolynomial (Fin n) K := fun j => MvPolynomial.map f (A j)
    let B' : Fin r → MvPolynomial (Fin n) K := fun j => MvPolynomial.map f (B j)
    let R' : MvPolynomial (Fin n) K := MvPolynomial.map f R
    have hfd' : M'.HasFormalDegLe n := UnlayeredABP.hasFormalDegLe_mapScalars f hfd
    have hdeg' : M'.HasDegLe Δ := UnlayeredABP.hasDegLe_mapScalars f hdeg
    have hA' : ∀ j, HasZeroConstTerm (A' j) := fun j => hasZeroConstTerm_map f (hA j)
    have hB' : ∀ j, HasZeroConstTerm (B' j) := fun j => hasZeroConstTerm_map f (hB j)
    have hR' : R'.totalDegree ≤ n - 1 := le_trans (totalDegree_map_le f R) hR
    have hcomp' : M'.toMvPolynomial = powerSumPoly K n + (∑ j : Fin r, A' j * B' j) + R' := by
      rw [UnlayeredABP.toMvPolynomial_mapScalars, hcomp, map_add, map_add, map_powerSumPoly,
        map_sum]
      simp only [map_mul, A', B', R']
    let I : Finset ℕ := Finset.Icc 1 (n / Δ - 1)
    let V : ℕ → Finset (Fin (M'.internalVerts + 2)) := fun k =>
      Finset.univ.filter (fun u =>
        ((k * Δ : ℕ) : WithBot ℕ) ≤ M'.fdeg u ∧ M'.fdeg u < (((k + 1) * Δ : ℕ) : WithBot ℕ))
    have hslice : ∀ k ∈ I, (n : ℚ) / 2 - (r : ℚ) ≤ ((V k).card : ℚ) := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      exact theorem_10_slice_card_ge hcharK hΔ_pos (by omega) hk1 hk2 A' B' hA' hB' R' hR'
        M' hfd' hdeg' hcomp'
    have hdisj : (I : Set ℕ).PairwiseDisjoint V := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      rcases (Finset.mem_filter.mp hu₁).2 with ⟨hlo₁, hhi₁⟩
      rcases (Finset.mem_filter.mp hu₂).2 with ⟨hlo₂, hhi₂⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (((k₁ + 1) * Δ : ℕ) : WithBot ℕ) ≤ ((k₂ * Δ : ℕ) : WithBot ℕ) :=
          WithBot.coe_le_coe.mpr (Nat.mul_le_mul_right Δ hlt)
        exact not_lt_of_ge (le_trans hle hlo₂) hhi₁
      · have hle : (((k₂ + 1) * Δ : ℕ) : WithBot ℕ) ≤ ((k₁ * Δ : ℕ) : WithBot ℕ) :=
          WithBot.coe_le_coe.mpr (Nat.mul_le_mul_right Δ hgt)
        exact not_lt_of_ge (le_trans hle hlo₁) hhi₂
    have hsum_le : ∑ k ∈ I, (V k).card ≤ M.size := by
      rw [← Finset.card_biUnion hdisj]
      calc
        (I.biUnion V).card ≤ (Finset.univ : Finset (Fin (M'.internalVerts + 2))).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = M.size := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact UnlayeredABP.size_mapScalars f M
    have hI_card : I.card = n / Δ - 1 := by
      have hq : 10 ≤ n / Δ := (Nat.le_div_iff_mul_le hΔ_pos).mpr hΔ_le
      simp only [I, Nat.card_Icc]
      omega
    have hsum_rat : ((n / Δ - 1 : ℕ) : ℚ) * ((n : ℚ) / 2 - (r : ℚ)) ≤ (M.size : ℚ) := by
      calc
        ((n / Δ - 1 : ℕ) : ℚ) * ((n : ℚ) / 2 - (r : ℚ)) =
            ∑ _k ∈ I, ((n : ℚ) / 2 - (r : ℚ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hI_card]
        _ ≤ ∑ k ∈ I, ((V k).card : ℚ) := Finset.sum_le_sum hslice
        _ = ((∑ k ∈ I, (V k).card : ℕ) : ℚ) := by push_cast; rfl
        _ ≤ (M.size : ℚ) := by exact_mod_cast hsum_le
    have hdiv_ge := nat_div_sub_one_ge_div_two hΔ_pos hΔ_le
    calc
      ((n : ℚ) / 2 - (r : ℚ)) * (n : ℚ) / (2 * (Δ : ℚ)) =
          ((n : ℚ) / (2 * (Δ : ℚ))) * ((n : ℚ) / 2 - (r : ℚ)) := by ring
      _ ≤ ((n / Δ - 1 : ℕ) : ℚ) * ((n : ℚ) / 2 - (r : ℚ)) :=
          mul_le_mul_of_nonneg_right hdiv_ge (le_of_lt hnonpos)
      _ ≤ (M.size : ℚ) := hsum_rat

/-- Real-valued form of **Theorem 10** (`paper.md:228-312`). -/
theorem theorem_10_real (F : Type*) [Field F] {n r Δ : ℕ}
    (hchar : ¬ ringChar F ∣ n)
    (hΔ_pos : 1 ≤ Δ) (hΔ_le : 10 * Δ ≤ n)
    (A B : Fin r → MvPolynomial (Fin n) F)
    (hA : ∀ j, HasZeroConstTerm (A j)) (hB : ∀ j, HasZeroConstTerm (B j))
    (R : MvPolynomial (Fin n) F) (hR : R.totalDegree ≤ n - 1)
    (M : UnlayeredABP F (Fin n))
    (hfd : M.HasFormalDegLe n) (hdeg : M.HasDegLe Δ)
    (hcomp : M.toMvPolynomial = powerSumPoly F n + (∑ j : Fin r, A j * B j) + R) :
    ((n : ℝ) / 2 - (r : ℝ)) * (n : ℝ) / (2 * (Δ : ℝ)) ≤ (M.size : ℝ) := by
  have h := theorem_10 F hchar hΔ_pos hΔ_le A B hA hB R hR M hfd hdeg hcomp
  have h' : ((((n : ℚ) / 2 - (r : ℚ)) * (n : ℚ) / (2 * (Δ : ℚ)) : ℚ) : ℝ) ≤
      ((M.size : ℚ) : ℝ) := Rat.cast_le.mpr h
  simpa using h'

/-- **Theorem 10** specialized to multilayered ABPs with at most `n / Δ + 1` layers. -/
theorem theorem_10_multilayered (F : Type*) [Field F] {n r Δ : ℕ}
    (hchar : ¬ ringChar F ∣ n)
    (hΔ_pos : 1 ≤ Δ) (hΔ_le : 10 * Δ ≤ n)
    (A B : Fin r → MvPolynomial (Fin n) F)
    (hA : ∀ j, HasZeroConstTerm (A j)) (hB : ∀ j, HasZeroConstTerm (B j))
    (R : MvPolynomial (Fin n) F) (hR : R.totalDegree ≤ n - 1)
    (M : MultilayeredABP F (Fin n))
    (hlayers : M.numLayers ≤ n / Δ + 1) (hdeg : M.HasDegLe Δ)
    (hcomp : M.toMvPolynomial = powerSumPoly F n + (∑ j : Fin r, A j * B j) + R) :
    ((n : ℚ) / 2 - (r : ℚ)) * (n : ℚ) / (2 * (Δ : ℚ)) ≤ (M.size : ℚ) := by
  have hsub : M.numLayers - 1 ≤ n / Δ := Nat.sub_le_of_le_add hlayers
  have hmul : (M.numLayers - 1) * Δ ≤ n :=
    le_trans (Nat.mul_le_mul_right Δ hsub) (Nat.div_mul_le_self n Δ)
  have hfd : M.toUnlayered.HasFormalDegLe n := by
    rw [UnlayeredABP.hasFormalDegLe_iff]
    intro u
    exact le_trans
      ((UnlayeredABP.hasFormalDegLe_iff _ _).mp (M.hasFormalDegLe_toUnlayered hdeg) u)
      (WithBot.coe_le_coe.mpr hmul)
  have h := theorem_10 F hchar hΔ_pos hΔ_le A B hA hB R hR M.toUnlayered hfd
    (M.hasDegLe_toUnlayered hdeg) (by rw [M.toMvPolynomial_toUnlayered, hcomp])
  simpa [M.size_toUnlayered] using h

/-- **Theorem 10** specialized to layered ABPs with at most `n / Δ + 1` layers. -/
theorem theorem_10_layered (F : Type*) [Field F] {n r Δ : ℕ}
    (hchar : ¬ ringChar F ∣ n)
    (hΔ_pos : 1 ≤ Δ) (hΔ_le : 10 * Δ ≤ n)
    (A B : Fin r → MvPolynomial (Fin n) F)
    (hA : ∀ j, HasZeroConstTerm (A j)) (hB : ∀ j, HasZeroConstTerm (B j))
    (R : MvPolynomial (Fin n) F) (hR : R.totalDegree ≤ n - 1)
    (M : LayeredABP F (Fin n))
    (hlayers : M.numLayers ≤ n / Δ + 1) (hdeg : M.HasDegLe Δ)
    (hcomp : M.toMvPolynomial = powerSumPoly F n + (∑ j : Fin r, A j * B j) + R) :
    ((n : ℚ) / 2 - (r : ℚ)) * (n : ℚ) / (2 * (Δ : ℚ)) ≤ (M.size : ℚ) := by
  have h := theorem_10_multilayered F hchar hΔ_pos hΔ_le A B hA hB R hR
    (MultilayeredABP.ofLayered M) (by simpa using hlayers)
    (MultilayeredABP.hasDegLe_ofLayered hdeg) (by simpa using hcomp)
  simpa using h

/-! ### 3. Theorem 9: Quadratic lower bound for formal-degree `≤ n` ABPs (Kumar) -/

/-- Explicit-constant form of **Theorem 9** (Kumar, `paper.md:224`): for `n ≥ 10` with
`char(F) ∤ n`, any unlayered ABP of formal degree at most `n` and edge-label degree at most `1`
computing `∑_{i=1}^n x_i^n` has size at least `n^2 / 4`. -/
theorem theorem_9_explicit (F : Type*) [Field F] {n : ℕ}
    (hn : 10 ≤ n) (hchar : ¬ ringChar F ∣ n)
    (M : UnlayeredABP F (Fin n))
    (hfd : M.HasFormalDegLe n) (hdeg : M.HasDegLe 1)
    (hcomp : M.toMvPolynomial = powerSumPoly F n) :
    (n : ℚ) ^ 2 / 4 ≤ (M.size : ℚ) := by
  have h := theorem_10 F hchar (r := 0) (Δ := 1) le_rfl (by omega)
    Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0)
    0 (by simp) M hfd hdeg (by simpa using hcomp)
  have heq : ((n : ℚ) / 2 - ((0 : ℕ) : ℚ)) * (n : ℚ) / (2 * ((1 : ℕ) : ℚ)) = (n : ℚ) ^ 2 / 4 := by
    push_cast
    ring
  rwa [heq] at h

/-- **Theorem 9** (Kumar, `paper.md:224`): for all `n` with `char(F) ∤ n`, any unlayered ABP of
formal degree at most `n` and edge-label degree at most `1` computing `∑_{i=1}^n x_i^n` has size
at least `n^2 / 100`. -/
theorem theorem_9 (F : Type*) [Field F] {n : ℕ}
    (hchar : ¬ ringChar F ∣ n)
    (M : UnlayeredABP F (Fin n))
    (hfd : M.HasFormalDegLe n) (hdeg : M.HasDegLe 1)
    (hcomp : M.toMvPolynomial = powerSumPoly F n) :
    (1 : ℚ) / 100 * (n : ℚ) ^ 2 ≤ (M.size : ℚ) := by
  by_cases hn : 10 ≤ n
  · have h := theorem_9_explicit F hn hchar M hfd hdeg hcomp
    have hle : (1 : ℚ) / 100 * (n : ℚ) ^ 2 ≤ (n : ℚ) ^ 2 / 4 := by nlinarith
    exact le_trans hle h
  · have hn9 : (n : ℚ) ≤ 9 := by exact_mod_cast (show n ≤ 9 by omega)
    have h2 : (2 : ℚ) ≤ (M.size : ℚ) := by exact_mod_cast M.two_le_size
    nlinarith

/-- **Theorem 9** stated directly on the canonical `PaperLib.AlgebraicBranchingProgram` carrier. -/
theorem theorem_9_paperLib (F : Type*) [Field F] {n : ℕ}
    (hchar : ¬ ringChar F ∣ n)
    (B : PaperLib.AlgebraicBranchingProgram F (Fin n))
    (hfd : (UnlayeredABP.ofPaperLibABP B).HasFormalDegLe n)
    (hcomp : B.toMvPolynomial = powerSumPoly F n) :
    (1 : ℚ) / 100 * (n : ℚ) ^ 2 ≤ (B.internalVerts + 2 : ℚ) := by
  have h := theorem_9 F hchar (UnlayeredABP.ofPaperLibABP B) hfd
    (UnlayeredABP.hasDegLe_one_ofPaperLibABP B)
    (by rw [UnlayeredABP.toMvPolynomial_ofPaperLibABP, hcomp])
  simpa [UnlayeredABP.size_ofPaperLibABP] using h

/-! ### 4. Canonical upper-bound construction `powerSumLayeredABP` (§1.2) -/

private def powerSumWidth (n k : ℕ) (ℓ : Fin (k + 1)) : ℕ :=
  if ℓ.val = 0 ∨ ℓ.val = k then 1 else n

private lemma powerSumWidth_eq_n {n k : ℕ} {ℓ : Fin (k + 1)}
    (h0 : ℓ.val ≠ 0) (hk : ℓ.val ≠ k) : powerSumWidth n k ℓ = n := by
  simp [powerSumWidth, h0, hk]

private lemma totalDegree_X_pow_le {F σ : Type*} [CommSemiring F] (i : σ) (d : ℕ) :
    ((MvPolynomial.X i : MvPolynomial σ F) ^ d).totalDegree ≤ d := by
  rw [MvPolynomial.X_pow_eq_monomial]
  exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by simp)

/-- Canonical `n`-parallel-path layered ABP of edge-label degree at most `Δ` computing
`∑_{i=1}^n x_i^n` (`paper.md:83`). With `k = ⌈n / Δ⌉ = (n + Δ - 1) / Δ` edge layers, when `k = 1`
(`n ≤ Δ`) it uses a single edge labeled `∑ x_i^n`, and when `k ≥ 2` it consists of `n` disjoint
paths where path `j` carries `x_j^Δ` on the first `k - 1` steps and `x_j^{n - (k - 1)Δ}` on the
final step. -/
noncomputable def powerSumLayeredABP (F : Type*) [CommSemiring F]
    (n Δ : ℕ) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) : LayeredABP F (Fin n) :=
  let k : ℕ := (n + Δ - 1) / Δ
  { numEdgeLayers := k
    hpos := Nat.div_pos (by omega) hΔ
    width := powerSumWidth n k
    width_start := by simp [powerSumWidth]
    width_end := by simp [powerSumWidth]
    weight := fun i u v =>
      if h1 : i.val = 0 ∧ i.val + 1 = k then
        powerSumPoly F n
      else if h2 : i.val = 0 then
        have hv : v.val < n :=
          lt_of_lt_of_eq v.isLt (powerSumWidth_eq_n (by simp) (by simp; omega))
        MvPolynomial.X ⟨v.val, hv⟩ ^ Δ
      else if h3 : i.val + 1 = k then
        have hu : u.val < n :=
          lt_of_lt_of_eq u.isLt (powerSumWidth_eq_n (by simp [h2]) (by simp; omega))
        MvPolynomial.X ⟨u.val, hu⟩ ^ (n - (k - 1) * Δ)
      else
        have hv : v.val < n :=
          lt_of_lt_of_eq v.isLt (powerSumWidth_eq_n (by simp) (by simp; omega))
        if u.val = v.val then MvPolynomial.X ⟨v.val, hv⟩ ^ Δ else 0 }

theorem numLayers_powerSumLayeredABP (F : Type*) [CommSemiring F]
    (n Δ : ℕ) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) :
    (powerSumLayeredABP F n Δ hn hΔ).numLayers = (n + Δ - 1) / Δ + 1 := by rfl

theorem size_powerSumLayeredABP (F : Type*) [CommSemiring F]
    (n Δ : ℕ) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) :
    (powerSumLayeredABP F n Δ hn hΔ).size = 2 + n * ((n + Δ - 1) / Δ - 1) := by
  classical
  set k : ℕ := (n + Δ - 1) / Δ
  have hk_pos : 1 ≤ k := Nat.div_pos (by omega) hΔ
  rw [LayeredABP.size_eq_sum]
  change ∑ ℓ : Fin (k + 1), powerSumWidth n k ℓ = 2 + n * (k - 1)
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  let ends : Finset (Fin (k + 1)) := {0, Fin.last k}
  rw [← Finset.sum_sdiff (Finset.subset_univ ends)]
  have hends : ∑ ℓ ∈ ends, powerSumWidth n k ℓ = 2 := by
    rw [Finset.sum_pair hne]
    simp [powerSumWidth]
  have hmid : ∑ ℓ ∈ Finset.univ \ ends, powerSumWidth n k ℓ = n * (k - 1) := by
    have hconst : ∀ ℓ ∈ Finset.univ \ ends, powerSumWidth n k ℓ = n := by
      intro ℓ hℓ
      have hnot : ℓ ∉ ends := (Finset.mem_sdiff.mp hℓ).2
      have h0 : ℓ.val ≠ 0 := fun hv => hnot (by
        have : ℓ = 0 := Fin.ext hv
        simp [ends, this])
      have hk : ℓ.val ≠ k := fun hv => hnot (by
        have : ℓ = Fin.last k := Fin.ext hv
        simp [ends, this])
      exact powerSumWidth_eq_n h0 hk
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ \ ends).card = k - 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hne]
      omega
    rw [hcard, mul_comm]
  rw [hends, hmid, add_comm]

theorem size_powerSumLayeredABP_le (F : Type*) [CommSemiring F]
    (n Δ : ℕ) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) :
    (powerSumLayeredABP F n Δ hn hΔ).size ≤ n * (n / Δ) + 2 := by
  rw [size_powerSumLayeredABP]
  have hdiv : (n + Δ - 1) / Δ - 1 ≤ n / Δ := by
    have hmod := Nat.mod_lt n hΔ
    have hdm := Nat.div_add_mod n Δ
    have h1 : n < (n / Δ + 1) * Δ := by nlinarith
    have h2 : (n / Δ + 1) * Δ + Δ = (n / Δ + 2) * Δ := by ring
    have hlt : n + Δ - 1 < (n / Δ + 2) * Δ := by omega
    have hq : (n + Δ - 1) / Δ < n / Δ + 2 := (Nat.div_lt_iff_lt_mul hΔ).mpr hlt
    exact Nat.sub_le_of_le_add (Nat.le_of_lt_succ hq)
  have hmul : n * ((n + Δ - 1) / Δ - 1) ≤ n * (n / Δ) := Nat.mul_le_mul_left n hdiv
  omega

theorem hasDegLe_powerSumLayeredABP (F : Type*) [CommSemiring F]
    (n Δ : ℕ) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) :
    (powerSumLayeredABP F n Δ hn hΔ).HasDegLe Δ := by
  set k : ℕ := (n + Δ - 1) / Δ with hk_def
  rw [LayeredABP.hasDegLe_iff]
  intro i u v
  dsimp only [powerSumLayeredABP]
  have hlt_k : n + Δ - 1 < (k + 1) * Δ := by
    have hmod := Nat.mod_lt (n + Δ - 1) hΔ
    have hdm := Nat.div_add_mod (n + Δ - 1) Δ
    rw [← hk_def] at hdm
    nlinarith
  have hle_k : n ≤ k * Δ := by
    have hmul : (k + 1) * Δ = k * Δ + Δ := by ring
    omega
  split_ifs with h1 h2 h3 h4
  · have hk1 : k = 1 := by omega
    have hn_le : n ≤ Δ := by rw [hk1, one_mul] at hle_k; exact hle_k
    rw [powerSumPoly_eq]
    exact totalDegree_finset_sum_le Finset.univ (fun j : Fin n => MvPolynomial.X j ^ n)
      fun j _ => le_trans (totalDegree_X_pow_le j n) hn_le
  · exact totalDegree_X_pow_le _ Δ
  · have hrem_le : n - (k - 1) * Δ ≤ Δ := by
      have : 1 ≤ k := Nat.div_pos (by omega) hΔ
      have hmul : (k - 1) * Δ + Δ = k * Δ := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      omega
    exact le_trans (totalDegree_X_pow_le _ _) hrem_le
  · exact totalDegree_X_pow_le _ Δ
  · rw [MvPolynomial.totalDegree_zero]
    exact Nat.zero_le Δ

private lemma layeredABP_polyTo_eq_one_of_zero {F σ : Type*} [CommSemiring F]
    (A : LayeredABP F σ) {ℓ : Fin (A.numEdgeLayers + 1)} (hℓ : ℓ = 0)
    (u : Fin (A.width ℓ)) : A.polyTo ℓ u = 1 := by
  subst hℓ
  exact A.polyTo_zero u

private lemma layeredABP_polyTo_congr {F σ : Type*} [CommSemiring F]
    (A : LayeredABP F σ) {ℓ₁ ℓ₂ : Fin (A.numEdgeLayers + 1)} (h : ℓ₁ = ℓ₂)
    (u₁ : Fin (A.width ℓ₁)) (u₂ : Fin (A.width ℓ₂)) (hu : u₁.val = u₂.val) :
    A.polyTo ℓ₁ u₁ = A.polyTo ℓ₂ u₂ := by
  subst h
  congr 1
  exact Fin.ext hu

private lemma powerSumLayeredABP_polyTo_mid (F : Type*) [CommSemiring F]
    (n Δ : ℕ) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ)
    (ℓ : Fin ((powerSumLayeredABP F n Δ hn hΔ).numEdgeLayers + 1)) :
    ∀ (h0 : 0 < ℓ.val) (hlt : ℓ.val < (powerSumLayeredABP F n Δ hn hΔ).numEdgeLayers)
      (v : Fin ((powerSumLayeredABP F n Δ hn hΔ).width ℓ)),
    (powerSumLayeredABP F n Δ hn hΔ).polyTo ℓ v =
      MvPolynomial.X ⟨v.val,
        lt_of_lt_of_eq v.isLt (powerSumWidth_eq_n (by omega) (by omega))⟩ ^ (ℓ.val * Δ) := by
  let A := powerSumLayeredABP F n Δ hn hΔ
  set k : ℕ := (n + Δ - 1) / Δ
  induction ℓ using Fin.induction with
  | zero =>
    intro h0
    simp at h0
  | succ i ih =>
    intro h0 hlt v
    have hlt_k : i.succ.val < k := hlt
    rw [LayeredABP.polyTo_succ]
    by_cases hi0 : i.val = 0
    · have hw0 : A.width i.castSucc = 1 := by
        change powerSumWidth n k i.castSucc = 1
        simp [powerSumWidth, hi0]
      let u0 : Fin (A.width i.castSucc) := ⟨0, by rw [hw0]; exact Nat.zero_lt_one⟩
      rw [Finset.sum_eq_single u0]
      · have hpt0 : A.polyTo i.castSucc u0 = 1 :=
          layeredABP_polyTo_eq_one_of_zero A (Fin.ext (by simp [hi0])) u0
        rw [hpt0, one_mul]
        have hne_end : ¬ (i.val = 0 ∧ i.val + 1 = k) := by
          simp at hlt_k
          omega
        change (if h1 : i.val = 0 ∧ i.val + 1 = k then _
          else if h2 : i.val = 0 then _ else _) = _
        split_ifs
        simp [hi0]
      · intro u _ hu
        exfalso
        apply hu
        ext
        have := u.isLt
        omega
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hwi : A.width i.castSucc = n :=
        powerSumWidth_eq_n (by simp [hi0]) (by simp; omega)
      have hv_lt : v.val < n :=
        lt_of_lt_of_eq v.isLt (powerSumWidth_eq_n (by simp) (by omega))
      let u_v : Fin (A.width i.castSucc) := ⟨v.val, by rw [hwi]; exact hv_lt⟩
      have hnot1 : ¬ (i.val = 0 ∧ i.val + 1 = k) := by omega
      have hnot3 : ¬ (i.val + 1 = k) := by
        simp at hlt_k
        omega
      rw [Finset.sum_eq_single u_v]
      · rw [ih (by simp [hi_pos]) (by exact i.isLt)]
        change _ * (if h1 : i.val = 0 ∧ i.val + 1 = k then _
          else if h2 : i.val = 0 then _
          else if h3 : i.val + 1 = k then _
          else if u_v.val = v.val then _ else 0) = _
        split_ifs
        · simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_mul, pow_add, u_v]
        · exfalso; simp [u_v] at *
      · intro u _ hu
        have hne_val : u.val ≠ v.val := fun hv => hu (Fin.ext hv)
        change _ * (if h1 : i.val = 0 ∧ i.val + 1 = k then _
          else if h2 : i.val = 0 then _
          else if h3 : i.val + 1 = k then _
          else if u.val = v.val then _ else 0) = 0
        split_ifs
        exact mul_zero _
      · intro h
        exact absurd (Finset.mem_univ _) h

theorem toMvPolynomial_powerSumLayeredABP (F : Type*) [CommSemiring F]
    (n Δ : ℕ) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) :
    (powerSumLayeredABP F n Δ hn hΔ).toMvPolynomial = powerSumPoly F n := by
  let A := powerSumLayeredABP F n Δ hn hΔ
  set k : ℕ := (n + Δ - 1) / Δ
  have hk_pos : 1 ≤ k := Nat.div_pos (by omega) hΔ
  let i_last : Fin A.numEdgeLayers := ⟨k - 1, by change k - 1 < k; omega⟩
  have hlast_eq : Fin.last A.numEdgeLayers = i_last.succ :=
    Fin.ext (by change k = k - 1 + 1; omega)
  rw [LayeredABP.toMvPolynomial_eq_sum_layer A (Fin.last A.numEdgeLayers)]
  let t0 : Fin (A.width (Fin.last A.numEdgeLayers)) :=
    ⟨0, by rw [A.width_end]; exact Nat.zero_lt_one⟩
  rw [Finset.sum_eq_single t0]
  · rw [LayeredABP.polyFrom_last, mul_one]
    let t1 : Fin (A.width i_last.succ) :=
      ⟨0, by rw [← hlast_eq, A.width_end]; exact Nat.zero_lt_one⟩
    rw [layeredABP_polyTo_congr A hlast_eq t0 t1 rfl, LayeredABP.polyTo_succ]
    by_cases hk1 : k = 1
    · have hi0 : i_last.val = 0 := by simp [i_last, hk1]
      have hw0 : A.width i_last.castSucc = 1 := by
        change powerSumWidth n k i_last.castSucc = 1
        simp [powerSumWidth, hi0]
      let u0 : Fin (A.width i_last.castSucc) := ⟨0, by rw [hw0]; exact Nat.zero_lt_one⟩
      rw [Finset.sum_eq_single u0]
      · have hpt0 : A.polyTo i_last.castSucc u0 = 1 :=
          layeredABP_polyTo_eq_one_of_zero A (Fin.ext (by simp [hi0])) u0
        rw [hpt0, one_mul]
        change (if h1 : i_last.val = 0 ∧ i_last.val + 1 = k then powerSumPoly F n else _) = _
        split_ifs
        · rfl
        · exfalso; omega
      · intro u _ hu
        exfalso
        apply hu
        ext
        have := u.isLt
        omega
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hk2 : 2 ≤ k := by omega
      have hi_ne0 : i_last.val ≠ 0 := by simp [i_last]; omega
      have hi_end : i_last.val + 1 = k := by simp [i_last]; omega
      have hnot1 : ¬ (i_last.val = 0 ∧ i_last.val + 1 = k) := by omega
      have hwi : A.width i_last.castSucc = n :=
        powerSumWidth_eq_n (by simp [hi_ne0]) (by simp [i_last]; omega)
      have hmul_le : (k - 1) * Δ ≤ n := by
        have hle : k * Δ ≤ n + Δ - 1 := Nat.div_mul_le_self (n + Δ - 1) Δ
        have hstep : (k - 1) * Δ + Δ = k * Δ := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hk_pos]
        omega
      have hexp : i_last.castSucc.val * Δ + (n - (k - 1) * Δ) = n := by
        simp only [Fin.val_castSucc, i_last]
        omega
      rw [powerSumPoly_eq]
      refine Finset.sum_bij (fun u _ => (⟨u.val, lt_of_lt_of_eq u.isLt hwi⟩ : Fin n))
        (fun _ _ => Finset.mem_univ _)
        (fun u₁ _ u₂ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h))
        (fun j _ => ⟨⟨j.val, by rw [hwi]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) ?_
      intro u _
      rw [powerSumLayeredABP_polyTo_mid F n Δ hn hΔ i_last.castSucc
        (by simp [i_last]; omega) i_last.isLt u]
      change _ * (if h1 : i_last.val = 0 ∧ i_last.val + 1 = k then _
        else if h2 : i_last.val = 0 then _
        else if h3 : i_last.val + 1 = k then _ else _) = _
      split_ifs
      rw [← pow_add, hexp]
  · intro u _ hu
    exfalso
    apply hu
    ext
    have hcard := A.width_end
    have := u.isLt
    omega
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### 5. Non-degenerate joint-hypothesis witness for Theorems 9 and 10 -/

/-- Non-degenerate joint-hypothesis witness showing that all hypotheses of `theorem_10` and
`theorem_9` are simultaneously satisfied on a genuine `10`-variable ABP over `ℚ` of size `92`. -/
theorem theorem_10_witness :
    ∃ (M : UnlayeredABP ℚ (Fin 10)),
      (¬ ringChar ℚ ∣ 10) ∧
      M.HasFormalDegLe 10 ∧
      M.HasDegLe 1 ∧
      M.toMvPolynomial =
        powerSumPoly ℚ 10 + (∑ j : Fin 0, (Fin.elim0 j : MvPolynomial (Fin 10) ℚ) * Fin.elim0 j) +
          0 ∧
      M.toMvPolynomial = powerSumPoly ℚ 10 ∧
      M.size = 92 := by
  let L : LayeredABP ℚ (Fin 10) := powerSumLayeredABP ℚ 10 1 (by omega) le_rfl
  refine ⟨L.toUnlayered, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ringChar.eq_zero]
    decide
  · have hfd := L.hasFormalDegLe_toUnlayered (hasDegLe_powerSumLayeredABP ℚ 10 1 (by omega) le_rfl)
    have hnl : (L.numLayers - 1) * 1 = 10 := by
      simp [L, numLayers_powerSumLayeredABP]
    rwa [hnl] at hfd
  · exact L.hasDegLe_toUnlayered (hasDegLe_powerSumLayeredABP ℚ 10 1 (by omega) le_rfl)
  · simp [L.toMvPolynomial_toUnlayered, L, toMvPolynomial_powerSumLayeredABP]
  · rw [L.toMvPolynomial_toUnlayered]
    exact toMvPolynomial_powerSumLayeredABP ℚ 10 1 (by omega) le_rfl
  · rw [L.size_toUnlayered]
    simp [L, size_powerSumLayeredABP]

end Papers.lipics_ccc_2020_2
