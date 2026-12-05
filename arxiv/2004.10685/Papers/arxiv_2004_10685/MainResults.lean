module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Korándi, Alexander Roberts, Alex
   Scott, "Exact stability for Tur\'an's Theorem", arXiv:2004.10685,
   https://arxiv.org/abs/2004.10685, DOI: https://doi.org/10.19086/aic.31079. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_10685.EdgeComparison
public import Papers.arxiv_2004_10685.MissingCrossing
public import PaperLib.Combinatorics.ExtremalGraphTheory.OddCycleStability
import Papers.arxiv_2004_10685.VeryDense

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Exact Turán Stability Results and Corollaries

This module completes the formalization of Korándi, Roberts, and Scott (`arXiv:2004.10685`),
combining the earlier modules under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

## Main declarations

- **Turán recurrences (, Lemma 2.1)**:
  `turanNumber_eq_pred_add_ceil`, `turanNumber_eq_pred_add_floor`, `turanNumber_ge_choose`,
  `turanNumber_le_add_choose` (complementing the multi-step bounds in
  `PaperLib.Combinatorics.ExtremalGraphTheory.MultipartiteEditDistance`).
- **Equipartition characterization of pentagonal Turán graphs (Section 1 / Section 2)**:
  `isPentagonalTuran_iff_floor_or_ceil`.
- **Candidate comparison (, Proposition 4.4)**:
  `candidateGraph_edgeFinset_ge_and_partiteDist_ge`.
- **Weak pentagonal stability (, Theorem 4.1)**:
  `weakStabilityDelta`, `exists_cprGraph_of_edgeFinset_ge`, `exists_cprGraph_stability`.
- **Exact stability for Turán's theorem (, Theorem 1.2)**:
  `exists_pentagonalTuranGraph_of_edgeFinset_ge`, `exists_pentagonalTuranGraph_stability`.
- **Section 5 connection (`Conjecture 5.1` at `k = 2`) and non-vacuity**:
  `pentagonalTuranSeed_two_iso_cycleGraph_five`, `isBlowup_cycleGraph_five_of_isCPRGraph_two`,
  `oddCycleBipartiteStabilityAt_two`, `nonvacuity_pentagonalTuranGraph_three_eight`,
  `nonvacuity_exists_pentagonalTuranGraph_two_dense`, `nonvacuity_partiteMatching_witness`.

## Source correspondence

-  (Lemma 2.1): `turanNumber_eq_pred_add_ceil`, `turanNumber_eq_pred_add_floor`,
  `turanNumber_ge_choose`, `turanNumber_le_add_choose`.
-  (Proposition 4.4): `candidateGraph_edgeFinset_ge_and_partiteDist_ge`.
-  (Theorem 4.1): `exists_cprGraph_stability`.
-  (Theorem 1.2): `exists_pentagonalTuranGraph_stability`.
- Section 1 / Section 5 (`cycleGraph 5` blow-up at `r = 2`, Conjecture 5.1 at `k = 2`):
  `isBlowup_cycleGraph_five_of_isCPRGraph_two`, `oddCycleBipartiteStabilityAt_two`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2004_10685

/-! ### 1. Turán Number Recurrences (Lemma 2.1, ) -/

section TuranLemmas

/-- Ceiling Turán recurrence: for integers `r ≥ 2` and `n ≥ 1`,
`t_r(n) = t_r(n - 1) + ⌈((r - 1) / r) * (n - 1)⌉`. -/
theorem turanNumber_eq_pred_add_ceil {n r : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    turanNumber n r =
      turanNumber (n - 1) r + Nat.ceil (((r : ℝ) - 1) / (r : ℝ) * ((n : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hr_pos : 0 < r := by omega
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  rw [Nat.add_sub_cancel m 1, turanNumber_succ m r hr_pos]
  congr 1
  rcases m with rfl | m
  · have hm0 : (0 : ℕ) - 0 / r = 0 := by simp
    rw [hm0]
    norm_num
  · set q : ℕ := m + 1 - (m + 1) / r
    have hdiv_le2 : (m + 1) / r ≤ (m + 1) / 2 := Nat.div_le_div_left hr (by omega)
    have h2div : 2 * ((m + 1) / 2) ≤ m + 1 := Nat.mul_div_le (m + 1) 2
    have hdiv_lt : (m + 1) / r < m + 1 := by omega
    have hq_pos : 0 < q := Nat.sub_pos_of_lt hdiv_lt
    have hcast_m1 : (((m + 1 + 1 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast_m1]
    have hrat : ((r : ℝ) - 1) / (r : ℝ) * ((m + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) / (r : ℝ) := by
      field_simp [hrR.ne']
    rw [hrat]
    have hdiv_leR : (((m + 1) / r : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (r : ℝ) := Nat.cast_div_le
    have hlt_divR : ((m + 1 : ℕ) : ℝ) / (r : ℝ) < (((m + 1) / r : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hrR]
      have hmod := Nat.div_add_mod' (m + 1) r
      have hrem := Nat.mod_lt (m + 1) hr_pos
      have hnat : m + 1 < ((m + 1) / r + 1) * r := by nlinarith
      exact_mod_cast hnat
    have hq_real : (q : ℝ) = ((m + 1 : ℕ) : ℝ) - (((m + 1) / r : ℕ) : ℝ) := by
      dsimp [q]; rw [Nat.cast_sub hdiv_lt.le]
    symm
    rw [Nat.ceil_eq_iff hq_pos.ne']
    refine ⟨?_, ?_⟩
    · have h1 : (q : ℝ) - 1 < ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) / (r : ℝ) := by linarith
      rwa [Nat.cast_sub hq_pos, Nat.cast_one]
    · linarith

/-- Floor Turán recurrence: for integers `r ≥ 2` and `n ≥ 1`,
`t_r(n) = t_r(n - 1) + ⌊((r - 1) / r) * n⌋`. -/
theorem turanNumber_eq_pred_add_floor {n r : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    turanNumber n r =
      turanNumber (n - 1) r + Nat.floor (((r : ℝ) - 1) / (r : ℝ) * (n : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hr_pos : 0 < r := by omega
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  rw [Nat.add_sub_cancel m 1, turanNumber_succ m r hr_pos]
  congr 1
  set q : ℕ := m - m / r
  have hdiv_le : m / r ≤ m := Nat.div_le_self m r
  have hmod : m = (m / r) * r + m % r := (Nat.div_add_mod' m r).symm
  have hrem : m % r ≤ r - 1 := Nat.le_pred_of_lt (Nat.mod_lt m hr_pos)
  have hqZ : (q : ℤ) = (m : ℤ) - ((m / r : ℕ) : ℤ) := by
    dsimp [q]; exact Nat.cast_sub hdiv_le
  have hmodZ : (m : ℤ) = ((m / r : ℕ) : ℤ) * (r : ℤ) + ((m % r : ℕ) : ℤ) := by
    exact_mod_cast hmod
  have hrem_nnZ : (0 : ℤ) ≤ ((m % r : ℕ) : ℤ) := Int.natCast_nonneg _
  have hrem_leZ : ((m % r : ℕ) : ℤ) ≤ (r : ℤ) - 1 := by omega
  have hnat_lo : r * q ≤ (r - 1) * (m + 1) := by
    have hZ : (r : ℤ) * (q : ℤ) ≤ ((r : ℤ) - 1) * ((m : ℤ) + 1) := by
      have h1 : (r : ℤ) * (q : ℤ) =
          (r : ℤ) * ((m / r : ℕ) : ℤ) * ((r : ℤ) - 1) + (r : ℤ) * ((m % r : ℕ) : ℤ) := by
        rw [hqZ, hmodZ]; ring
      have h2 : ((r : ℤ) - 1) * ((m : ℤ) + 1) =
          (r : ℤ) * ((m / r : ℕ) : ℤ) * ((r : ℤ) - 1) + ((r : ℤ) - 1) * ((m % r : ℕ) : ℤ) +
            ((r : ℤ) - 1) := by
        rw [hmodZ]; ring
      nlinarith
    zify [show 1 ≤ r by omega]
    exact hZ
  have hnat_hi : (r - 1) * (m + 1) < r * (q + 1) := by
    have hZ : ((r : ℤ) - 1) * ((m : ℤ) + 1) < (r : ℤ) * ((q : ℤ) + 1) := by
      have h1 : (r : ℤ) * ((q : ℤ) + 1) =
          (r : ℤ) * ((m / r : ℕ) : ℤ) * ((r : ℤ) - 1) + (r : ℤ) * ((m % r : ℕ) : ℤ) +
            (r : ℤ) := by
        rw [hqZ, hmodZ]; ring
      have h2 : ((r : ℤ) - 1) * ((m : ℤ) + 1) =
          (r : ℤ) * ((m / r : ℕ) : ℤ) * ((r : ℤ) - 1) + ((r : ℤ) - 1) * ((m % r : ℕ) : ℤ) +
            ((r : ℤ) - 1) := by
        rw [hmodZ]; ring
      linarith
    zify [show 1 ≤ r by omega]
    exact hZ
  have hloR : (q : ℝ) ≤ ((r : ℝ) - 1) / (r : ℝ) * ((m.succ : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hrR, mul_comm]
    have hcast : ((r * q : ℕ) : ℝ) ≤ (((r - 1) * (m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat_lo
    push_cast [show 1 ≤ r by omega] at hcast ⊢
    exact hcast
  have hhiR : ((r : ℝ) - 1) / (r : ℝ) * ((m.succ : ℕ) : ℝ) < (q : ℝ) + 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hrR, mul_comm]
    have hcast : (((r - 1) * (m + 1) : ℕ) : ℝ) < ((r * (q + 1) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hnat_hi
    push_cast [show 1 ≤ r by omega] at hcast ⊢
    linarith
  exact ((Nat.floor_eq_iff (le_trans (Nat.cast_nonneg q) hloR)).mpr ⟨hloR, hhiR⟩).symm

/-- Lower bound `((r - 1) / r) * C(n, 2) ≤ t_r(n)` for `r ≥ 1`. -/
theorem turanNumber_ge_choose {n r : ℕ} (hr : 0 < r) :
    ((r : ℝ) - 1) / (r : ℝ) * ((Nat.choose n 2 : ℕ) : ℝ) ≤ (turanNumber n r : ℝ) := by
  have h := SimpleGraph.turanNumber_ge_choose_real n r hr
  have hch : ((Nat.choose n 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    rcases n with _ | m
    · simp
    · have h2 : 2 ∣ (m + 1) * m := by
        simpa [mul_comm] using Nat.even_mul_pred_self (m + 1) |>.two_dvd
      rw [Nat.add_sub_cancel, Nat.cast_div h2 (by norm_num)]
      push_cast
      ring
  rwa [hch]

/-- Upper bound `t_r(n) ≤ ((r - 1) / r) * C(n + 1, 2)` for `r ≥ 1`. -/
theorem turanNumber_le_add_choose {n r : ℕ} (hr : 0 < r) :
    (turanNumber n r : ℝ) ≤ ((r : ℝ) - 1) / (r : ℝ) * ((Nat.choose (n + 1) 2 : ℕ) : ℝ) := by
  have h := SimpleGraph.turanNumber_le_add_choose_real n r hr
  have hch : ((Nat.choose (n + 1) 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have h2 : 2 ∣ (n + 1) * n := by
      simpa [mul_comm] using Nat.even_mul_pred_self (n + 1) |>.two_dvd
    rw [Nat.cast_div h2 (by norm_num)]
    push_cast
    ring
  rwa [hch]

end TuranLemmas

/-! ### 2. Equipartition Characterization of Pentagonal Turán Graphs -/

section PentagonalCharacterization

private lemma ptgPartSize_eq {r : ℕ} (x y : ℕ) (n : Fin r → ℕ) (i : Fin r) :
    ptgPartSize x y n i =
      if i.1 = 0 then x + y + n i else if i.1 = 1 then x + y + n i else n i :=
  rfl

private lemma sum_ptgPartSize {r : ℕ} (hr : 2 ≤ r) (x y : ℕ) (n : Fin r → ℕ) :
    (∑ i : Fin r, ptgPartSize x y n i) = (x + 2 * y + ∑ i : Fin r, n i) + x := by
  rw [sum_fin_split_two hr (ptgPartSize x y n), sum_fin_split_two hr n]
  have hs0 : ptgPartSize x y n ⟨0, by omega⟩ = x + y + n ⟨0, by omega⟩ := by
    simp [ptgPartSize_eq]
  have hs1 : ptgPartSize x y n ⟨1, by omega⟩ = x + y + n ⟨1, by omega⟩ := by
    simp [ptgPartSize_eq]
  have htail :
      (∑ i : Fin r, if 2 ≤ i.1 then ptgPartSize x y n i else 0) =
        ∑ i : Fin r, if 2 ≤ i.1 then n i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 2 ≤ i.1
    · have h0 : i.1 ≠ 0 := by omega
      have h1 : i.1 ≠ 1 := by omega
      simp [ptgPartSize_eq, hi, h0, h1]
    · simp [hi]
  rw [hs0, hs1, htail]
  ring

private lemma equipartition_nat_iff_floor_or_ceil {r M : ℕ} (hr : 0 < r) (S : Fin r → ℕ)
    (hsum : (∑ i : Fin r, S i) = M) :
    (∀ i j : Fin r, S i ≤ S j + 1) ↔
      ∀ i : Fin r, S i = M / r ∨ S i = (M + r - 1) / r := by
  have hdiv_eq : ∀ a c : ℕ, r * c ≤ a → a < r * (c + 1) → a / r = c := fun a c h1 h2 ↦
    Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith)))
      ((Nat.le_div_iff_mul_le hr).mpr (by linarith))
  have hsum_const_split : ∀ (i : Fin r) (v : ℕ),
      (∑ _j ∈ Finset.univ.erase i, v) + v = r * v := fun i v ↦ by
    have hcard : (Finset.univ.erase i : Finset (Fin r)).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, smul_eq_mul, hcard, Nat.sub_mul, Nat.one_mul]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left v hr)
  constructor
  · intro hdiff i
    by_cases hdiv : r ∣ M
    · obtain ⟨q, rfl⟩ := hdiv
      have hMdiv : (r * q) / r = q := Nat.mul_div_right q hr
      have hMceil : (r * q + r - 1) / r = q :=
        hdiv_eq (r * q + r - 1) q (by omega) (by rw [Nat.mul_add, mul_one]; omega)
      have hSi_le_q : S i ≤ q := by
        by_contra hgt
        have h1 : (r - 1) * q ≤ ∑ j ∈ Finset.univ.erase i, S j := by
          calc (r - 1) * q = ∑ _j ∈ Finset.univ.erase i, q := by
                rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_univ, Fintype.card_fin]
            _ ≤ ∑ j ∈ Finset.univ.erase i, S j :=
                Finset.sum_le_sum fun j _ ↦ by have := hdiff i j; omega
        have hsplit := Finset.add_sum_erase Finset.univ S (Finset.mem_univ i)
        have hmul : (r - 1) * q + q = r * q := by
          rw [Nat.sub_mul, Nat.one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left q hr)
        omega
      have hq_le_Si : q ≤ S i := by
        by_contra hlt
        have h1 : ∑ j ∈ Finset.univ.erase i, S j ≤ (r - 1) * q := by
          calc ∑ j ∈ Finset.univ.erase i, S j
              ≤ ∑ _j ∈ Finset.univ.erase i, q :=
                Finset.sum_le_sum fun j _ ↦ by have := hdiff j i; omega
            _ = (r - 1) * q := by
                rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_univ, Fintype.card_fin]
        have hsplit := Finset.add_sum_erase Finset.univ S (Finset.mem_univ i)
        have hmul : (r - 1) * q + q = r * q := by
          rw [Nat.sub_mul, Nat.one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left q hr)
        omega
      left; omega
    · set q := M / r
      set rem := M % r
      have hrem_pos : 0 < rem := Nat.pos_of_ne_zero fun h ↦ hdiv ⟨q, by omega⟩
      have hrem_lt : rem < r := Nat.mod_lt M hr
      have hM : M = r * q + rem := by rw [mul_comm]; exact (Nat.div_add_mod' M r).symm
      have hmul1 : r * (q + 1) = r * q + r := by ring
      have hmul2 : r * (q + 1 + 1) = r * q + r + r := by ring
      have hMceil : (M + r - 1) / r = q + 1 :=
        hdiv_eq (M + r - 1) (q + 1) (by rw [hmul1]; omega) (by rw [hmul2]; omega)
      have hlo : q ≤ S i := by
        by_contra hlt
        have h1 : ∑ j ∈ Finset.univ.erase i, S j ≤ ∑ _j ∈ Finset.univ.erase i, q :=
          Finset.sum_le_sum fun j _ ↦ by have := hdiff j i; omega
        have h2 := hsum_const_split i q
        have hsplit := Finset.add_sum_erase Finset.univ S (Finset.mem_univ i)
        omega
      have hhi : S i ≤ q + 1 := by
        by_contra hgt
        have h1 : ∑ _j ∈ Finset.univ.erase i, (q + 1) ≤ ∑ j ∈ Finset.univ.erase i, S j :=
          Finset.sum_le_sum fun j _ ↦ by have := hdiff i j; omega
        have h2 := hsum_const_split i (q + 1)
        have hsplit := Finset.add_sum_erase Finset.univ S (Finset.mem_univ i)
        have hmul : r * (q + 1) = r * q + r := by ring
        omega
      rw [hMceil]
      omega
  · intro hfc i j
    have hceil_le : (M + r - 1) / r ≤ M / r + 1 := by
      have hlt : M + r - 1 < r * (M / r + 2) := by
        have hmod : M = r * (M / r) + M % r := by
          rw [mul_comm]; exact (Nat.div_add_mod' M r).symm
        have hrem := Nat.mod_lt M hr
        have hmul : r * (M / r + 2) = r * (M / r) + r + r := by ring
        rw [hmul]
        omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
    have hdiv_le : M / r ≤ (M + r - 1) / r :=
      Nat.div_le_div_right (by omega)
    rcases hfc i with hi | hi <;> rcases hfc j with hj | hj <;> omega

/-- Equipartition characterization of pentagonal Turán parameters: for `r ≥ 2`,
`IsPentagonalTuran x y n` holds iff `IsCPR x y n` holds and each `ptgPartSize x y n i` equals
`⌊(N + x) / r⌋` or `⌈(N + x) / r⌉`. -/
theorem isPentagonalTuran_iff_floor_or_ceil {r : ℕ} (hr : 2 ≤ r) {x y : ℕ} {n : Fin r → ℕ} :
    let N := x + 2 * y + ∑ i : Fin r, n i
    IsPentagonalTuran x y n ↔
      IsCPR x y n ∧
        ∀ i : Fin r, ptgPartSize x y n i = (N + x) / r ∨
          ptgPartSize x y n i = (N + x + r - 1) / r := by
  intro N
  have heq := equipartition_nat_iff_floor_or_ceil (by omega : 0 < r) (ptgPartSize x y n)
    (sum_ptgPartSize hr x y n)
  exact and_congr_right fun _ ↦ heq

end PentagonalCharacterization

/-! ### 3. Candidate Comparison (Proposition 4.4, ) -/

section CandidateComparison

/-- For `r ≥ 2`, a `K_{r+1}`-free graph `G`, and a partite matching partition
`D : PartiteMatchingPartition G r`, the candidate `CPR_r` graph `candidateGraph D hr` satisfies
`e(G*) ≥ e(G)` and `D_r(G*) ≥ D_r(G)`. -/
theorem candidateGraph_edgeFinset_ge_and_partiteDist_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) (D : PartiteMatchingPartition G r)
    [DecidableRel (candidateGraph D hr).Adj] :
    G.edgeFinset.card ≤ (candidateGraph D hr).edgeFinset.card ∧
      G.partiteDist r ≤ (candidateGraph D hr).partiteDist r := by
  refine ⟨?_, partiteDist_le_candidateGraph D hr⟩
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  let m₁ := aCount D i₀ + bCount D i₀ + cCount D i₀
  let missAll := (SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset \ G.edgeFinset
  let missBothQ := missAll.filter fun e ↦ ∀ v ∈ e, v ∈ allQ D
  let missNotBothQ := missAll.filter fun e ↦ ¬ ∀ v ∈ e, v ∈ allQ D
  have hsplit : missBothQ.card + missNotBothQ.card = missAll.card :=
    Finset.card_filter_add_card_filter_not (s := missAll) (fun e ↦ ∀ v ∈ e, v ∈ allQ D)
  have hQ_sub := sdiff_partQ_subset_sdiff_VPart_bothQ D
  have hQ_card : D.Δ ^ 2 + bCount D i₀ * bCount D i₁ ≤ missBothQ.card :=
    (card_sdiff_completeMultipartiteOn_partQ_ge hr hcf D).trans (Finset.card_le_card hQ_sub)
  have hR_card := two_mul_card_sdiff_not_bothQ_ge hr hcf D
  dsimp only at hR_card
  have hpart := SimpleGraph.card_edgeFinset_add_sdiff_completeMultipartiteOn G D.hV_disj D.hV_cov
  have hint : ∑ i : Fin r, (G.induce (D.VPart i : Set V)).edgeFinset.card ≤ kCard D * D.Δ :=
    D.he_int_le.trans_eq (by rw [kCard_def])
  have hyay := two_mul_candidateGraph_card_add_wanted_ge hr D
  dsimp only at hyay
  change 2 * m₁ * κ D i₁ + 2 * (kCard D - m₁) * κ D i₀ +
      (aCount D i₀ + aCount D i₁) * D.Δ ≤ 2 * missNotBothQ.card at hR_card
  change 2 * (SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset.card + 2 * (kCard D * D.Δ) ≤
      2 * (candidateGraph D hr).edgeFinset.card +
        (2 * D.Δ ^ 2 + 2 * (bCount D i₀ * bCount D i₁) +
          2 * m₁ * κ D i₁ + 2 * (kCard D - m₁) * κ D i₀ +
          (aCount D i₀ + aCount D i₁) * D.Δ) at hyay
  change G.edgeFinset.card + missAll.card =
      (SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset.card +
        ∑ i : Fin r, (G.induce (D.VPart i : Set V)).edgeFinset.card at hpart
  omega

end CandidateComparison

/-! ### 4. Weak Pentagonal Stability (Theorem 4.1) and Exact Stability (Theorem 1.2) -/

section MainStability

/-- Concrete stability threshold `r ^ (-61)` (`≤ 2^{-59} * r^{-2} < r^{-60}`). -/
@[expose] noncomputable def weakStabilityDelta (r : ℕ) : ℝ :=
  (r : ℝ) ^ (-61 : ℤ)

theorem weakStabilityDelta_def (r : ℕ) :
    weakStabilityDelta r = (r : ℝ) ^ (-61 : ℤ) :=
  rfl

/-- Positivity `0 < weakStabilityDelta r` for `r ≥ 2`. -/
theorem weakStabilityDelta_pos {r : ℕ} (hr : 2 ≤ r) : 0 < weakStabilityDelta r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [weakStabilityDelta_def]
  positivity

private lemma colorable_of_turanNumber_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r)
    (hcf : G.CliqueFree (r + 1))
    (hle : turanNumber (Fintype.card V) r ≤ G.edgeFinset.card) :
    G.Colorable r := by
  classical
  have hmax : G.IsTuranMaximal r := by
    refine ⟨hcf, fun H _ hHcf ↦ ?_⟩
    exact hHcf.card_edgeFinset_le.trans hle
  obtain ⟨iso⟩ := (SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph hr).mp hmax
  have : NeZero r := ⟨by omega⟩
  exact ⟨(SimpleGraph.Coloring.turanGraph (Fintype.card V) r).comp iso.toHom⟩

private lemma exists_cprGraph_of_colorable {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) (hcol : G.Colorable r) :
    ∃ (GStar : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel GStar.Adj),
      IsCPRGraph r GStar ∧
      G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
      G.partiteDist r ≤ GStar.partiteDist r := by
  classical
  set n := Fintype.card V
  have hr_pos : 0 < r := by omega
  have hdist0 : G.partiteDist r = 0 := (G.partiteDist_eq_zero_iff_colorable hr_pos).mpr hcol
  obtain ⟨x, y, m, hm_cpr, hcard_m, hedge_m, _⟩ :=
    exists_cprGraph_sample (r := r) (n := n) (s := 0) hr
      (by simp only [CharP.cast_eq_zero]; positivity)
  rw [card_cprVertex hr x y m] at hcard_m
  let GStar := cprGraphOnFin hr x y m hcard_m
  refine ⟨GStar, inferInstance, isCPRGraph_cprGraphOnFin hr hm_cpr hcard_m, ?_, ?_⟩
  · rw [card_edgeFinset_cprGraphOnFin hr x y m hcard_m]
    have hedge_nat : turanNumber n r ≤ (cprGraph r x y m).edgeFinset.card := by
      have : (turanNumber n r : ℝ) ≤ ((cprGraph r x y m).edgeFinset.card : ℝ) := by
        simpa using hedge_m
      exact_mod_cast this
    exact hcf.card_edgeFinset_le.trans hedge_nat
  · rw [hdist0]
    exact Nat.zero_le _

/-- Explicit-threshold weak pentagonal stability: if `r ≥ 2` and `G` is `K_{r+1}`-free with
`e(G) ≥ t_r(n) - r^(-61) * n^2`, then there exists a `CPR_r` graph `G*` on `n` vertices with
`e(G*) ≥ e(G)` and `D_r(G*) ≥ D_r(G)`. -/
theorem exists_cprGraph_of_edgeFinset_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1))
    (hedge :
      (turanNumber (Fintype.card V) r : ℝ) -
        weakStabilityDelta r * (Fintype.card V : ℝ) ^ 2 ≤
        (G.edgeFinset.card : ℝ)) :
    ∃ (GStar : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel GStar.Adj),
      IsCPRGraph r GStar ∧
      G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
      G.partiteDist r ≤ GStar.partiteDist r := by
  classical
  set n := Fintype.card V
  have hr_pos : 0 < r := by omega
  have hrR : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hr_posR : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  by_cases hfull : turanNumber n r ≤ G.edgeFinset.card
  · exact exists_cprGraph_of_colorable G hr hcf (colorable_of_turanNumber_le G hr_pos hcf hfull)
  · have hlt_nat : G.edgeFinset.card < turanNumber n r := Nat.lt_of_not_le hfull
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      have ht0 : turanNumber 0 r = 0 := by
        change (turanGraph 0 r).edgeFinset.card = 0
        simp [Finset.eq_empty_of_isEmpty]
      rw [hn0, ht0] at hlt_nat
      omega
    have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    set diff : ℝ := (turanNumber n r : ℝ) - (G.edgeFinset.card : ℝ)
    have hdiff_ge1 : (1 : ℝ) ≤ diff := by
      have : G.edgeFinset.card + 1 ≤ turanNumber n r := hlt_nat
      have : ((G.edgeFinset.card + 1 : ℕ) : ℝ) ≤ (turanNumber n r : ℝ) := by exact_mod_cast this
      dsimp [diff]; push_cast at this; linarith
    set δ : ℝ := diff / (n : ℝ) ^ 2
    have hδ_pos : 0 < δ := div_pos (by linarith) (sq_pos_of_pos hn_posR)
    have hδ_mul : δ * (n : ℝ) ^ 2 = diff := div_mul_cancel₀ diff (pow_ne_zero 2 hn_posR.ne')
    have hedge_eq : (G.edgeFinset.card : ℝ) = (turanNumber n r : ℝ) - δ * (n : ℝ) ^ 2 := by
      dsimp [diff] at hδ_mul; linarith
    have hδ_le : δ ≤ weakStabilityDelta r := by
      have hdiff_le : diff ≤ weakStabilityDelta r * (n : ℝ) ^ 2 := by
        dsimp [diff]; linarith
      exact (div_le_iff₀ (sq_pos_of_pos hn_posR)).mpr hdiff_le
    have hδ_lt : δ < (r : ℝ) ^ (-60 : ℤ) := by
      have h1 : (r : ℝ) ^ (-61 : ℤ) = (r : ℝ) ^ (-60 : ℤ) / (r : ℝ) := by
        rw [show (-61 : ℤ) = (-60 : ℤ) + (-1 : ℤ) by norm_num, zpow_add₀ hr_posR.ne',
          zpow_neg_one, div_eq_mul_inv]
      have hpos60 : (0 : ℝ) < (r : ℝ) ^ (-60 : ℤ) := by positivity
      have hlt60 : (r : ℝ) ^ (-60 : ℤ) / (r : ℝ) < (r : ℝ) ^ (-60 : ℤ) :=
        div_lt_self hpos60 (by linarith)
      rw [weakStabilityDelta_def, h1] at hδ_le
      linarith
    have hr60_lt_n2 : (r : ℝ) ^ 60 < (n : ℝ) ^ 2 := by
      have hlt' : δ < 1 / (r : ℝ) ^ 60 := by simpa [zpow_neg, one_div] using hδ_lt
      have hmul : δ * (r : ℝ) ^ 60 < 1 := (lt_div_iff₀ (by positivity)).mp hlt'
      have h1 : 1 ≤ δ * (n : ℝ) ^ 2 := by linarith [hdiff_ge1, hδ_mul]
      nlinarith [show (0 : ℝ) < (r : ℝ) ^ 60 by positivity]
    have hr30_lt_n : (r : ℝ) ^ 30 < (n : ℝ) := by
      have hsq : ((r : ℝ) ^ 30) ^ 2 < (n : ℝ) ^ 2 := by
        have : ((r : ℝ) ^ 30) ^ 2 = (r : ℝ) ^ 60 := by ring
        linarith
      nlinarith [show (0 : ℝ) ≤ (r : ℝ) ^ 30 by positivity]
    have hn_dense_pow : 2 ^ 8 * r ^ 4 ≤ n := by
      have h8 : 2 ^ 8 ≤ r ^ 8 := Nat.pow_le_pow_left hr 8
      have h18 : r ^ 12 ≤ r ^ 30 := Nat.pow_le_pow_right hr_pos (by decide)
      have hr30_nat : r ^ 30 < n := by
        have hR : ((r ^ 30 : ℕ) : ℝ) < (n : ℝ) := by push_cast; exact hr30_lt_n
        exact Nat.cast_lt.mp hR
      calc 2 ^ 8 * r ^ 4 ≤ r ^ 8 * r ^ 4 := Nat.mul_le_mul_right _ h8
        _ = r ^ 12 := by ring
        _ ≤ r ^ 30 := h18
        _ ≤ n := hr30_nat.le
    by_cases hvery : δ * (n : ℝ) ^ 2 ≤ (n : ℝ) / (r : ℝ) * (1 + 1 / (r : ℝ) ^ 3)
    · exact exists_cprGraph_of_very_dense G hr hcf hn_dense_pow (by linarith)
    · push Not at hvery
      have hn_ge : 1 / (δ * (r : ℝ)) ≤ (n : ℝ) := by
        have hpos3 : (0 : ℝ) < 1 / (r : ℝ) ^ 3 := by positivity
        have hlt_nr : (n : ℝ) / (r : ℝ) < δ * (n : ℝ) ^ 2 := by
          have : (n : ℝ) / (r : ℝ) ≤ (n : ℝ) / (r : ℝ) * (1 + 1 / (r : ℝ) ^ 3) :=
            le_mul_of_one_le_right (by positivity) (by linarith)
          linarith
        have hinv : 1 < δ * (r : ℝ) * (n : ℝ) := by
          have hmul := mul_lt_mul_of_pos_left hlt_nr hr_posR
          have hL : (r : ℝ) * ((n : ℝ) / (r : ℝ)) = (n : ℝ) := by field_simp [hr_posR.ne']
          have hR : (r : ℝ) * (δ * (n : ℝ) ^ 2) = (n : ℝ) * (δ * (r : ℝ) * (n : ℝ)) := by ring
          have hmul' : (n : ℝ) * 1 < (n : ℝ) * (δ * (r : ℝ) * (n : ℝ)) := by linarith
          exact lt_of_mul_lt_mul_left hmul' hn_posR.le
        exact (div_le_iff₀ (mul_pos hδ_pos hr_posR)).mpr (by linarith)
      obtain ⟨S, U, hS_card, hU_disj, hU_cov, hU_indep, hU_size, hmiss⟩ :=
        exists_weeding_partition G hr hcf hδ_pos hδ_lt hn_ge (le_of_eq hedge_eq.symm)
      obtain ⟨VPart, hV_disj, hV_cov, hUV, hmaxcut⟩ :=
        exists_maxCut_extension G hr_pos S U hU_disj hU_cov
      rcases claim_Ddef G hr hcf hδ_pos hδ_lt hvery hedge_eq S U VPart hS_card hU_disj hU_cov
          hU_indep hmiss hV_disj hV_cov hUV hmaxcut with
          hres | ⟨hncol, hS_pos, hΔ_ge, hu_deg, hΔ_bound, hsum_ind⟩
      · exact hres
      · obtain ⟨D⟩ := exists_partiteMatchingPartition_of_structure G hr hδ_lt S U VPart hS_card
          hU_indep hU_size hV_disj hV_cov hUV hmaxcut hncol hS_pos hΔ_ge hu_deg hΔ_bound hsum_ind
        exact ⟨candidateGraph D hr, inferInstance, isCPRGraph_candidateGraph D hr,
          candidateGraph_edgeFinset_ge_and_partiteDist_ge hr hcf D⟩

/-- Weak pentagonal Turán stability: for every `r ≥ 2`, there exists `δ_r > 0` such that every
`K_{r+1}`-free graph `G` on `n` vertices with `e(G) ≥ t_r(n) - δ_r n²` admits a `CPR_r` graph
`G*` on `n` vertices with `e(G*) ≥ e(G)` and `D_r(G*) ≥ D_r(G)`. -/
theorem exists_cprGraph_stability {r : ℕ} (hr : 2 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree (r + 1) →
        (turanNumber (Fintype.card V) r : ℝ) - δ * (Fintype.card V : ℝ) ^ 2 ≤
          (G.edgeFinset.card : ℝ) →
        ∃ (GStar : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel GStar.Adj),
          IsCPRGraph r GStar ∧
          G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
          G.partiteDist r ≤ GStar.partiteDist r :=
  ⟨weakStabilityDelta r, weakStabilityDelta_pos hr,
    fun G _ hcf hedge ↦ exists_cprGraph_of_edgeFinset_ge G hr hcf hedge⟩

private lemma sum_sq_sub_shift_two {r : ℕ} (S : Fin r → ℕ) {i₀ j₀ : Fin r} (hne : i₀ ≠ j₀)
    (hi0_ge : 1 ≤ S i₀) (hgap : S j₀ + 2 ≤ S i₀) :
    let S' : Fin r → ℕ := fun k ↦ if k = i₀ then S i₀ - 1 else if k = j₀ then S j₀ + 1 else S k
    (∑ k : Fin r, (S' k : ℤ)) = (∑ k : Fin r, (S k : ℤ)) ∧
    2 ≤ (∑ k : Fin r, (S k : ℤ) ^ 2) - ∑ k : Fin r, (S' k : ℤ) ^ 2 := by
  intro S'
  have hi_ne_j : j₀ ≠ i₀ := hne.symm
  have h1 :
      (∑ k : Fin r, (S' k : ℤ)) =
        (S' i₀ : ℤ) + (S' j₀ : ℤ) + ∑ k ∈ (Finset.univ.erase i₀).erase j₀, (S' k : ℤ) := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (S' k : ℤ)) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) (fun k ↦ (S' k : ℤ))
        (Finset.mem_erase.mpr ⟨hi_ne_j, Finset.mem_univ j₀⟩)]
    ring
  have h2 :
      (∑ k : Fin r, (S k : ℤ)) =
        (S i₀ : ℤ) + (S j₀ : ℤ) + ∑ k ∈ (Finset.univ.erase i₀).erase j₀, (S k : ℤ) := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (S k : ℤ)) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) (fun k ↦ (S k : ℤ))
        (Finset.mem_erase.mpr ⟨hi_ne_j, Finset.mem_univ j₀⟩)]
    ring
  have htail1 :
      (∑ k ∈ (Finset.univ.erase i₀).erase j₀, (S' k : ℤ)) =
        ∑ k ∈ (Finset.univ.erase i₀).erase j₀, (S k : ℤ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j₀ := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [S', hki, hkj]
  have h1sq :
      (∑ k : Fin r, (S' k : ℤ) ^ 2) =
        (S' i₀ : ℤ) ^ 2 + (S' j₀ : ℤ) ^ 2 +
          ∑ k ∈ (Finset.univ.erase i₀).erase j₀, (S' k : ℤ) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (S' k : ℤ) ^ 2) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) (fun k ↦ (S' k : ℤ) ^ 2)
        (Finset.mem_erase.mpr ⟨hi_ne_j, Finset.mem_univ j₀⟩)]
    ring
  have h2sq :
      (∑ k : Fin r, (S k : ℤ) ^ 2) =
        (S i₀ : ℤ) ^ 2 + (S j₀ : ℤ) ^ 2 +
          ∑ k ∈ (Finset.univ.erase i₀).erase j₀, (S k : ℤ) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (S k : ℤ) ^ 2) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) (fun k ↦ (S k : ℤ) ^ 2)
        (Finset.mem_erase.mpr ⟨hi_ne_j, Finset.mem_univ j₀⟩)]
    ring
  have htail2 :
      (∑ k ∈ (Finset.univ.erase i₀).erase j₀, (S' k : ℤ) ^ 2) =
        ∑ k ∈ (Finset.univ.erase i₀).erase j₀, (S k : ℤ) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j₀ := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [S', hki, hkj]
  have hSi' : (S' i₀ : ℤ) = (S i₀ : ℤ) - 1 := by
    simp only [S', reduceIte]
    rw [Nat.cast_sub hi0_ge, Nat.cast_one]
  have hSj' : (S' j₀ : ℤ) = (S j₀ : ℤ) + 1 := by
    simp only [S', hi_ne_j, reduceIte]
    push_cast; rfl
  refine ⟨?_, ?_⟩
  · rw [h1, h2, htail1, hSi', hSj']; ring
  · rw [h1sq, h2sq, htail2, hSi', hSj']
    have hgapZ : (S j₀ : ℤ) + 2 ≤ (S i₀ : ℤ) := by exact_mod_cast hgap
    nlinarith

private lemma two_mul_sum_pair_lt_int {r : ℕ} (S : Fin r → ℤ) :
    2 * (∑ i : Fin r, ∑ j : Fin r, if i < j then S i * S j else 0) =
      (∑ i : Fin r, S i) ^ 2 - ∑ i : Fin r, S i ^ 2 := by
  have h1 :
      (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then S i * S j else 0) =
        (∑ i : Fin r, ∑ j : Fin r, if i < j then S i * S j else 0) +
        (∑ i : Fin r, ∑ j : Fin r, if j < i then S i * S j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, hij.not_gt]
    · simp
    · simp [hji, hji.ne', hji.not_gt]
  have h2 :
      (∑ i : Fin r, ∑ j : Fin r, if j < i then S i * S j else 0) =
        ∑ i : Fin r, ∑ j : Fin r, if i < j then S i * S j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  have h3 :
      (∑ i : Fin r, S i) ^ 2 =
        (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then S i * S j else 0) + ∑ i : Fin r, S i ^ 2 := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ S i * S j) (Finset.mem_univ i)]
    have hrest :
        (∑ j ∈ Finset.univ.erase i, S i * S j) =
          ∑ j : Fin r, if i ≠ j then S i * S j else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp [Finset.mem_erase, ne_comm]
    rw [hrest, sq]
    ring
  linarith

private lemma cpr_shift_increases_edges {r n : ℕ} (hr : 2 ≤ r) {x y : ℕ} {m : Fin r → ℕ}
    (hcpr : IsCPR x y m) (hN : x + 2 * y + ∑ i : Fin r, m i = n)
    (hy_bound : 16 * r ^ 2 * y ^ 2 ≤ n ^ 2) {i₀ j₀ : Fin r}
    (hmax : ∀ k : Fin r, ptgPartSize x y m k ≤ ptgPartSize x y m i₀)
    (hgap : ptgPartSize x y m j₀ + 2 ≤ ptgPartSize x y m i₀) :
    let m' : Fin r → ℕ := fun k ↦ if k = i₀ then m k - 1 else if k = j₀ then m k + 1 else m k
    IsCPR x y m' ∧
      x + 2 * y + ∑ i : Fin r, m' i = n ∧
      (cprGraph r x y m).edgeFinset.card < (cprGraph r x y m').edgeFinset.card := by
  intro m'
  have hne : i₀ ≠ j₀ := fun heq ↦ by rw [heq] at hgap; omega
  have hy_le_m : y + 1 ≤ m i₀ := by
    rcases Nat.eq_zero_or_pos y with rfl | hy_pos
    · have hx0 : x = 0 := by have := hcpr.1; omega
      rcases eq_or_ne i₀.1 0 with h0 | h0
      · have : ptgPartSize x 0 m i₀ = m i₀ := by simp [ptgPartSize_eq, h0, hx0]
        omega
      · rcases eq_or_ne i₀.1 1 with h1 | h1
        · have : ptgPartSize x 0 m i₀ = m i₀ := by simp [ptgPartSize_eq, h1, hx0]
          omega
        · have : ptgPartSize x 0 m i₀ = m i₀ := by simp [ptgPartSize_eq, h0, h1]
          omega
    · have h4ry : 4 * r * y ≤ n := by
        by_contra hlt
        have : n ^ 2 < (4 * r * y) ^ 2 := by nlinarith
        have hsq : (4 * r * y) ^ 2 = 16 * r ^ 2 * y ^ 2 := by ring
        omega
      have hsum_ptg := sum_ptgPartSize hr x y m
      have hrS : n + x ≤ r * ptgPartSize x y m i₀ := by
        calc n + x = ∑ k : Fin r, ptgPartSize x y m k := by omega
          _ ≤ ∑ _k : Fin r, ptgPartSize x y m i₀ := Finset.sum_le_sum fun k _ ↦ hmax k
          _ = r * ptgPartSize x y m i₀ := by simp
      have hS_ge_4y : 4 * y ≤ ptgPartSize x y m i₀ := by
        have h1 : 4 * r * y ≤ r * ptgPartSize x y m i₀ := by omega
        have h2 : r * (4 * y) ≤ r * ptgPartSize x y m i₀ := by linarith
        exact Nat.le_of_mul_le_mul_left h2 (by omega)
      have hx_le_y := hcpr.1
      rw [ptgPartSize_eq] at hS_ge_4y
      split_ifs at hS_ge_4y <;> omega
  have hm'_cpr : IsCPR x y m' := by
    refine ⟨hcpr.1, fun k ↦ ?_⟩
    dsimp [m']
    split_ifs with h1 h2
    · subst h1; omega
    · exact (hcpr.2 k).trans (Nat.le_succ _)
    · exact hcpr.2 k
  have hm'_sum : x + 2 * y + ∑ k : Fin r, m' k = n := by
    have h1 : ∑ k : Fin r, m' k = ∑ k : Fin r, m k := by
      have hi_ne_j : j₀ ≠ i₀ := hne.symm
      rw [← Finset.add_sum_erase Finset.univ m' (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) m'
          (Finset.mem_erase.mpr ⟨hi_ne_j, Finset.mem_univ j₀⟩),
        ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) m
          (Finset.mem_erase.mpr ⟨hi_ne_j, Finset.mem_univ j₀⟩)]
      have htail :
          (∑ k ∈ (Finset.univ.erase i₀).erase j₀, m' k) =
            ∑ k ∈ (Finset.univ.erase i₀).erase j₀, m k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j₀ := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [m', hki, hkj]
      have hmi : m' i₀ = m i₀ - 1 := by simp [m']
      have hmj : m' j₀ = m j₀ + 1 := by simp [m', hi_ne_j]
      omega
    omega
  have hi0_ge_S : 1 ≤ ptgPartSize x y m i₀ := by omega
  have hS'_eq : ∀ k : Fin r, ptgPartSize x y m' k =
      if k = i₀ then ptgPartSize x y m i₀ - 1
      else if k = j₀ then ptgPartSize x y m j₀ + 1
      else ptgPartSize x y m k := by
    intro k
    by_cases hki : k = i₀
    · subst hki
      have hmi' : m' k = m k - 1 := by simp [m']
      simp only [↓reduceIte]
      rw [ptgPartSize_eq, ptgPartSize_eq, hmi']
      split_ifs <;> omega
    · by_cases hkj : k = j₀
      · subst hkj
        have hmj' : m' k = m k + 1 := by simp [m', hki]
        simp only [hki, ↓reduceIte]
        rw [ptgPartSize_eq, ptgPartSize_eq, hmj']
        split_ifs <;> omega
      · have hmk' : m' k = m k := by simp [m', hki, hkj]
        simp only [hki, hkj, ↓reduceIte]
        rw [ptgPartSize_eq, ptgPartSize_eq, hmk']
  have hshift := sum_sq_sub_shift_two (ptgPartSize x y m) hne hi0_ge_S hgap
  dsimp only at hshift
  have hS'_sum_congr :
      (∑ k : Fin r, (ptgPartSize x y m' k : ℤ)) =
        ∑ k : Fin r, (ptgPartSize x y m k : ℤ) := by
    calc (∑ k : Fin r, (ptgPartSize x y m' k : ℤ))
        = ∑ k : Fin r,
            ((if k = i₀ then ptgPartSize x y m i₀ - 1
              else if k = j₀ then ptgPartSize x y m j₀ + 1
              else ptgPartSize x y m k : ℕ) : ℤ) := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [hS'_eq k]
      _ = ∑ k : Fin r, (ptgPartSize x y m k : ℤ) := hshift.1
  have hS'_sq_congr :
      2 ≤ (∑ k : Fin r, (ptgPartSize x y m k : ℤ) ^ 2) -
        ∑ k : Fin r, (ptgPartSize x y m' k : ℤ) ^ 2 := by
    have heq :
        (∑ k : Fin r, (ptgPartSize x y m' k : ℤ) ^ 2) =
          ∑ k : Fin r,
            ((if k = i₀ then ptgPartSize x y m i₀ - 1
              else if k = j₀ then ptgPartSize x y m j₀ + 1
              else ptgPartSize x y m k : ℕ) : ℤ) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hS'_eq k]
    rw [heq]
    exact hshift.2
  have hsymm1 := card_edgeFinset_cprGraph_eq_symm_int hr x y m
  have hsymm2 := card_edgeFinset_cprGraph_eq_symm_int hr x y m'
  dsimp only at hsymm1 hsymm2
  have hpair1 := two_mul_sum_pair_lt_int (fun i : Fin r ↦ (ptgPartSize x y m i : ℤ))
  have hpair2 := two_mul_sum_pair_lt_int (fun i : Fin r ↦ (ptgPartSize x y m' i : ℤ))
  rw [hS'_sum_congr] at hpair2
  have hN12 : x + 2 * y + ∑ i : Fin r, m' i = x + 2 * y + ∑ i : Fin r, m i := by omega
  rw [hN12] at hsymm2
  have hedge_ltZ :
      ((cprGraph r x y m).edgeFinset.card : ℤ) < ((cprGraph r x y m').edgeFinset.card : ℤ) := by
    linarith
  exact ⟨hm'_cpr, hm'_sum, by exact_mod_cast hedge_ltZ⟩

private lemma exists_pentagonalTuran_of_cpr_gap {r n : ℕ} (hr : 2 ≤ r)
    (hδ_sq : ∀ x y : ℕ, ∀ m : Fin r → ℕ, IsCPR x y m → x + 2 * y + ∑ i : Fin r, m i = n →
      turanNumber n r - (cprGraph r x y m).edgeFinset.card ≤ n ^ 2 / (16 * r ^ 2) →
      16 * r ^ 2 * y ^ 2 ≤ n ^ 2)
    (e_min d_min : ℕ) :
    ∀ K x y : ℕ, ∀ m : Fin r → ℕ,
      K = turanNumber n r - (cprGraph r x y m).edgeFinset.card →
      IsCPR x y m →
      x + 2 * y + ∑ i : Fin r, m i = n →
      e_min ≤ (cprGraph r x y m).edgeFinset.card →
      d_min ≤ x * y →
      turanNumber n r - (cprGraph r x y m).edgeFinset.card ≤ n ^ 2 / (16 * r ^ 2) →
      ∃ (x' y' : ℕ) (m' : Fin r → ℕ),
        IsPentagonalTuran x' y' m' ∧
        x' + 2 * y' + ∑ i : Fin r, m' i = n ∧
        e_min ≤ (cprGraph r x' y' m').edgeFinset.card ∧
        d_min ≤ x' * y' := by
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro x y m hK hcpr hN he hd hgap_turan
    by_cases hptg : ∀ i j : Fin r, ptgPartSize x y m i ≤ ptgPartSize x y m j + 1
    · exact ⟨x, y, m, ⟨hcpr, hptg⟩, hN, he, hd⟩
    · have hr_pos : 0 < r := by omega
      have hne_univ : (Finset.univ : Finset (Fin r)).Nonempty :=
        ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀_max⟩ := Finset.univ.exists_max_image (ptgPartSize x y m) hne_univ
      obtain ⟨j₀, _, hj₀_min⟩ := Finset.univ.exists_min_image (ptgPartSize x y m) hne_univ
      have hgap : ptgPartSize x y m j₀ + 2 ≤ ptgPartSize x y m i₀ := by
        push Not at hptg
        obtain ⟨a, b, hab⟩ := hptg
        have ha := hi₀_max a (Finset.mem_univ a)
        have hb := hj₀_min b (Finset.mem_univ b)
        omega
      have hy_bound := hδ_sq x y m hcpr hN hgap_turan
      obtain ⟨hm'_cpr, hm'_sum, hm'_edge⟩ :=
        cpr_shift_increases_edges hr hcpr hN hy_bound (fun k ↦ hi₀_max k (Finset.mem_univ k)) hgap
      set m' : Fin r → ℕ :=
        fun k ↦ if k = i₀ then m k - 1 else if k = j₀ then m k + 1 else m k
      have hm'_turan : (cprGraph r x y m').edgeFinset.card ≤ turanNumber n r := by
        have hcf' := cprGraph_cliqueFree hr x y m'
        have hcard' : Fintype.card (CPRVertex r x y m') = n := by
          rw [card_cprVertex hr x y m', hm'_sum]
        simpa only [hcard'] using hcf'.card_edgeFinset_le
      have hm_turan : (cprGraph r x y m).edgeFinset.card ≤ turanNumber n r := by
        have hcf := cprGraph_cliqueFree hr x y m
        have hcard : Fintype.card (CPRVertex r x y m) = n := by
          rw [card_cprVertex hr x y m, hN]
        simpa only [hcard] using hcf.card_edgeFinset_le
      set K' := turanNumber n r - (cprGraph r x y m').edgeFinset.card
      have hK' : K' < K := by omega
      exact ih K' hK' x y m' rfl hm'_cpr hm'_sum (he.trans hm'_edge.le) hd (by omega)

/-- Explicit-threshold exact Turán stability: if `r ≥ 2` and `G` is `K_{r+1}`-free with
`e(G) ≥ t_r(n) - r^(-61) * n^2`, then there exists a pentagonal Turán graph `G*` on `n` vertices
with `e(G*) ≥ e(G)` and `D_r(G*) ≥ D_r(G)`. -/
theorem exists_pentagonalTuranGraph_of_edgeFinset_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1))
    (hedge :
      (turanNumber (Fintype.card V) r : ℝ) -
        weakStabilityDelta r * (Fintype.card V : ℝ) ^ 2 ≤
        (G.edgeFinset.card : ℝ)) :
    ∃ (GStar : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel GStar.Adj),
      IsPentagonalTuranGraph r GStar ∧
      G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
      G.partiteDist r ≤ GStar.partiteDist r := by
  classical
  set n := Fintype.card V
  obtain ⟨G₁, _, hcpr₁, he₁, hd₁⟩ := exists_cprGraph_of_edgeFinset_ge G hr hcf hedge
  obtain ⟨x, y, m, hcpr_xym, ⟨hiso₁⟩⟩ := hcpr₁
  have hN : x + 2 * y + ∑ i : Fin r, m i = n := by
    have hcard := Fintype.card_congr hiso₁.toEquiv
    rw [Fintype.card_fin, card_cprVertex hr x y m] at hcard
    exact hcard.symm
  have he_xym : G.edgeFinset.card ≤ (cprGraph r x y m).edgeFinset.card := by
    rw [← hiso₁.card_edgeFinset_eq]
    exact he₁
  have hd_xym : G.partiteDist r ≤ x * y := by
    rw [← partiteDist_cprGraph hr hcpr_xym, ← partiteDist_eq_of_iso hiso₁ r]
    exact hd₁
  have hrR : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hr_posR : (0 : ℝ) < r := by linarith
  have h16_pos : 0 < 16 * r ^ 2 := Nat.mul_pos (by decide) (pow_pos (by omega) 2)
  have h16_le : 16 * r ^ 2 ≤ r ^ 61 := by
    have h16 : 16 ≤ r ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ r ^ 4 := Nat.pow_le_pow_left hr 4
    have h55 : 1 ≤ r ^ 55 := Nat.one_le_pow 55 r (by omega)
    calc 16 * r ^ 2 ≤ r ^ 4 * r ^ 2 := Nat.mul_le_mul_right _ h16
      _ = r ^ 6 := by ring
      _ = r ^ 6 * 1 := (mul_one _).symm
      _ ≤ r ^ 6 * r ^ 55 := Nat.mul_le_mul_left _ h55
      _ = r ^ 61 := by ring
  have hgap_turan :
      turanNumber n r - (cprGraph r x y m).edgeFinset.card ≤ n ^ 2 / (16 * r ^ 2) := by
    have hle_real : ((turanNumber n r - (cprGraph r x y m).edgeFinset.card : ℕ) : ℝ) ≤
        weakStabilityDelta r * (n : ℝ) ^ 2 := by
      rcases le_or_gt (turanNumber n r) (cprGraph r x y m).edgeFinset.card with hge | hlt
      · rw [Nat.sub_eq_zero_of_le hge, Nat.cast_zero]
        have := weakStabilityDelta_pos hr
        positivity
      · rw [Nat.cast_sub hlt.le]
        have he_R : (G.edgeFinset.card : ℝ) ≤ ((cprGraph r x y m).edgeFinset.card : ℝ) := by
          exact_mod_cast he_xym
        linarith
    have hδ_le_16 : weakStabilityDelta r ≤ 1 / (16 * (r : ℝ) ^ 2) := by
      rw [weakStabilityDelta_def, show (-61 : ℤ) = -((61 : ℕ) : ℤ) by rfl, zpow_neg,
        zpow_natCast, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 16 * (r : ℝ) ^ 2) ?_
      have hcast : ((16 * r ^ 2 : ℕ) : ℝ) ≤ ((r ^ 61 : ℕ) : ℝ) := Nat.cast_le.mpr h16_le
      push_cast at hcast
      exact hcast
    have hmul_div : weakStabilityDelta r * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) := by
      calc weakStabilityDelta r * (n : ℝ) ^ 2
          ≤ (1 / (16 * (r : ℝ) ^ 2)) * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hδ_le_16 (sq_nonneg _)
        _ = (n : ℝ) ^ 2 / (16 * (r : ℝ) ^ 2) := by ring
    have hle_div :
        ((turanNumber n r - (cprGraph r x y m).edgeFinset.card : ℕ) : ℝ) * (16 * (r : ℝ) ^ 2) ≤
          (n : ℝ) ^ 2 :=
      (le_div_iff₀ (by positivity)).mp (hle_real.trans hmul_div)
    have hnat_mul :
        (turanNumber n r - (cprGraph r x y m).edgeFinset.card) * (16 * r ^ 2) ≤ n ^ 2 := by
      exact_mod_cast hle_div
    exact (Nat.le_div_iff_mul_le h16_pos).mpr hnat_mul
  have hy_bound : ∀ x₀ y₀ : ℕ, ∀ m₀ : Fin r → ℕ, IsCPR x₀ y₀ m₀ →
      x₀ + 2 * y₀ + ∑ i : Fin r, m₀ i = n →
      turanNumber n r - (cprGraph r x₀ y₀ m₀).edgeFinset.card ≤ n ^ 2 / (16 * r ^ 2) →
      16 * r ^ 2 * y₀ ^ 2 ≤ n ^ 2 := fun x₀ y₀ m₀ hcpr₀ hN₀ hgap₀ ↦ by
    have hy_turan := card_edgeFinset_cprGraph_add_sq_le_turanNumber hr hcpr₀
    rw [hN₀] at hy_turan
    have h1 : y₀ ^ 2 ≤ turanNumber n r - (cprGraph r x₀ y₀ m₀).edgeFinset.card := by omega
    have h2 : y₀ ^ 2 ≤ n ^ 2 / (16 * r ^ 2) := h1.trans hgap₀
    have h3 := (Nat.le_div_iff_mul_le h16_pos).mp h2
    linarith
  obtain ⟨x', y', m', hptg', hN', he', hd'⟩ :=
    exists_pentagonalTuran_of_cpr_gap hr hy_bound G.edgeFinset.card (G.partiteDist r)
      (turanNumber n r - (cprGraph r x y m).edgeFinset.card) x y m rfl hcpr_xym hN he_xym
      hd_xym hgap_turan
  let GStar := cprGraphOnFin hr x' y' m' hN'
  refine ⟨GStar, inferInstance, isPentagonalTuranGraph_cprGraphOnFin hr hptg' hN', ?_, ?_⟩
  · rw [card_edgeFinset_cprGraphOnFin hr x' y' m' hN']
    exact he'
  · rw [partiteDist_cprGraphOnFin hr hptg'.1 hN']
    exact hd'

/-- Exact stability for Turán's theorem: for every `r ≥ 2`, there exists `δ_r > 0` such that if
`G` is a `K_{r+1}`-free graph on `n` vertices with `e(G) ≥ t_r(n) - δ_r n²`, then there is a
pentagonal Turán graph `G*` on `n` vertices with `e(G*) ≥ e(G)` and `D_r(G*) ≥ D_r(G)`. -/
theorem exists_pentagonalTuranGraph_stability {r : ℕ} (hr : 2 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree (r + 1) →
        (turanNumber (Fintype.card V) r : ℝ) - δ * (Fintype.card V : ℝ) ^ 2 ≤
          (G.edgeFinset.card : ℝ) →
        ∃ (GStar : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel GStar.Adj),
          IsPentagonalTuranGraph r GStar ∧
          G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
          G.partiteDist r ≤ GStar.partiteDist r :=
  ⟨weakStabilityDelta r, weakStabilityDelta_pos hr,
    fun G _ hcf hedge ↦ exists_pentagonalTuranGraph_of_edgeFinset_ge G hr hcf hedge⟩

end MainStability

/-! ### 5. Section 5 Connection (`cycleGraph 5` Blow-Ups & Conjecture 5.1 at `k = 2`) and
Non-Vacuity Witnesses -/

section ConcludingAndWitnesses

/-- At `r = 2`, the seed graph `pentagonalTuranSeed 2` is isomorphic to `cycleGraph 5`. -/
def pentagonalTuranSeed_two_iso_cycleGraph_five :
    pentagonalTuranSeed 2 ≃g SimpleGraph.cycleGraph 5 where
  toFun
    | Sum.inl a => a
    | Sum.inr k => Fin.elim0 k
  invFun a := Sum.inl a
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr k => Fin.elim0 k
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    rcases u with a | k
    · rcases v with b | l
      · exact (pentagonalTuranSeed_adj_inl_inl 2 a b).symm
      · exact Fin.elim0 l
    · exact Fin.elim0 k

/-- Every `CPR_2` graph (in particular every pentagonal Turán graph for `r = 2`) is a blow-up of
`cycleGraph 5`. -/
theorem isBlowup_cycleGraph_five_of_isCPRGraph_two {W : Type*} {G : SimpleGraph W}
    (hG : IsCPRGraph 2 G) :
    PaperLib.SimpleGraph.IsBlowup G (SimpleGraph.cycleGraph 5) := by
  obtain ⟨x, y, m, _, ⟨hiso⟩⟩ := hG
  have h1 : PaperLib.SimpleGraph.IsBlowup (cprGraph 2 x y m) (pentagonalTuranSeed 2) :=
    (pentagonalTuranSeed 2).blowup_isBlowup _
  have h2 : PaperLib.SimpleGraph.IsBlowup G (pentagonalTuranSeed 2) :=
    (PaperLib.SimpleGraph.IsBlowup.congr hiso SimpleGraph.Iso.refl).mpr h1
  exact (PaperLib.SimpleGraph.IsBlowup.congr SimpleGraph.Iso.refl
    pentagonalTuranSeed_two_iso_cycleGraph_five.symm).mpr h2

/-- Every pentagonal Turán graph for `r = 2` is a blow-up of `cycleGraph 5`. -/
theorem isBlowup_cycleGraph_five_of_isPentagonalTuranGraph_two {W : Type*} {G : SimpleGraph W}
    (hG : IsPentagonalTuranGraph 2 G) :
    PaperLib.SimpleGraph.IsBlowup G (SimpleGraph.cycleGraph 5) :=
  isBlowup_cycleGraph_five_of_isCPRGraph_two (isCPRGraph_of_isPentagonalTuranGraph hG)

/-- Triangle-freeness is equivalent to `(cycleGraph 3).Free`. -/
theorem cliqueFree_three_iff_cycleGraph_three_free {V : Type*} (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ (SimpleGraph.cycleGraph 3).Free G := by
  classical
  have hcyc : ∀ i j : Fin 3, (SimpleGraph.cycleGraph 3).Adj i j ↔ i ≠ j := by decide
  constructor
  · intro hcf ⟨c⟩
    let C : Finset V := Finset.univ.image (fun i : Fin 3 ↦ c i)
    have hinj : Function.Injective (fun i : Fin 3 ↦ c i) := c.injective
    have hcard : C.card = 3 := by
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
    refine hcf C ⟨fun x hx y hy hxy ↦ ?_, hcard⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun h ↦ hxy (congrArg c h)
    exact c.toHom.map_rel ((hcyc i j).mpr hij)
  · intro hfree C hC
    let e : Fin 3 ≃ C := (Fintype.equivFinOfCardEq (by simp [hC.2])).symm
    have hinj : Function.Injective (fun i : Fin 3 ↦ (e i).1) :=
      Subtype.val_injective.comp e.injective
    let c : SimpleGraph.Copy (SimpleGraph.cycleGraph 3) G :=
      ⟨⟨fun i ↦ (e i).1, fun {i j} hij ↦
        hC.1 (e i).2 (e j).2 (fun heq ↦ ((hcyc i j).mp hij) (e.injective (Subtype.ext heq)))⟩,
        hinj⟩
    exact hfree ⟨c⟩

/-- Unconditional verification of `SimpleGraph.OddCycleBipartiteStabilityAt 2` (the
Erdős–Győri–Simonovits case) deduced from exact stability for Turán's theorem at `r = 2`. -/
theorem oddCycleBipartiteStabilityAt_two :
    SimpleGraph.OddCycleBipartiteStabilityAt 2 := by
  rw [SimpleGraph.oddCycleBipartiteStabilityAt_iff]
  intro _
  refine ⟨weakStabilityDelta 2, weakStabilityDelta_pos (by decide),
    fun δ _ hδ δ₀ _ _ ↦ ⟨0, fun V _ G _ _ hfree hlo _ ↦ ?_⟩⟩
  have hcf : G.CliqueFree 3 := (cliqueFree_three_iff_cycleGraph_three_free G).mpr hfree
  have ht2 : (turanNumber (Fintype.card V) 2 : ℝ) ≤ (1 / 4 : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
    have hnat : 4 * turanNumber (Fintype.card V) 2 ≤ (Fintype.card V) ^ 2 := by
      rw [SimpleGraph.turanNumber_two]
      exact Nat.mul_div_le _ 4
    have hR : 4 * (turanNumber (Fintype.card V) 2 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      exact_mod_cast hnat
    linarith
  have hδw : weakStabilityDelta 2 * (Fintype.card V : ℝ) ^ 2 ≥ δ * (Fintype.card V : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hδ (sq_nonneg _)
  have hedge :
      (turanNumber (Fintype.card V) 2 : ℝ) -
        weakStabilityDelta 2 * (Fintype.card V : ℝ) ^ 2 ≤
        (G.edgeFinset.card : ℝ) := by
    linarith
  obtain ⟨GStar, dStar, hptg, he, hd⟩ :=
    exists_pentagonalTuranGraph_of_edgeFinset_ge G (by decide : 2 ≤ 2) hcf hedge
  exact ⟨GStar, dStar, isBlowup_cycleGraph_five_of_isPentagonalTuranGraph_two hptg, he, hd⟩

/-- Concrete non-vacuity witness for `r = 3`, `n = 8`: `cprGraph 3 1 1 ![1, 1, 3]` is a genuine
non-`3`-colorable `K_4`-free pentagonal Turán graph on `8` vertices with `e = 20 = t_3(8) - 1`
and `3`-partite edit distance `1`. -/
theorem nonvacuity_pentagonalTuranGraph_three_eight :
    let m : Fin 3 → ℕ := ![1, 1, 3]
    let G := cprGraph 3 1 1 m
    Fintype.card (CPRVertex 3 1 1 m) = 8 ∧
      G.CliqueFree 4 ∧
      ¬ G.Colorable 3 ∧
      IsPentagonalTuranGraph 3 G ∧
      G.edgeFinset.card = 20 ∧
      G.partiteDist 3 = 1 := by
  intro m G
  have hcpr : IsCPR 1 1 m := ⟨le_rfl, fun i ↦ by fin_cases i <;> decide⟩
  have hptg : IsPentagonalTuran 1 1 m := ⟨hcpr, fun i j ↦ by
    rw [ptgPartSize_eq, ptgPartSize_eq]
    dsimp [m]
    fin_cases i <;> fin_cases j <;> decide⟩
  have hcard : Fintype.card (CPRVertex 3 1 1 m) = 8 := by
    rw [card_cprVertex (by decide : 2 ≤ 3) 1 1 m]
    simp [m, Fin.sum_univ_three]
  have hdist : G.partiteDist 3 = 1 := by
    dsimp [G]
    rw [partiteDist_cprGraph (by decide : 2 ≤ 3) hcpr]
  have hncol : ¬ G.Colorable 3 := by
    intro hcol
    have h0 := (G.partiteDist_eq_zero_iff_colorable (by decide : 0 < 3)).mpr hcol
    omega
  have hedge : G.edgeFinset.card = 20 := by
    have hstd := card_edgeFinset_cprGraph_eq_std (by decide : 2 ≤ 3) 1 1 m
    dsimp [G] at hstd ⊢
    simp [m, Fin.sum_univ_three] at hstd
    omega
  exact ⟨hcard, cprGraph_cliqueFree (by decide : 2 ≤ 3) 1 1 m, hncol,
    ⟨1, 1, m, hptg, ⟨SimpleGraph.Iso.refl⟩⟩, hedge, hdist⟩

/-- Concrete non-vacuity check for `exists_pentagonalTuranGraph_of_edgeFinset_ge`: there exists a
genuine non-bipartite `K_3`-free graph on `n = 2 ^ 70` vertices satisfying
`e(G) ≥ t_2(n) - 2^(-61) n²` with `D_2(G) ≥ 1`, yielding a pentagonal Turán witness. -/
theorem nonvacuity_exists_pentagonalTuranGraph_two_dense :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.CliqueFree 3 ∧
      ¬ G.Colorable 2 ∧
      (turanNumber n 2 : ℝ) - weakStabilityDelta 2 * (n : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) ∧
      ∃ (GStar : SimpleGraph (Fin n)) (_ : DecidableRel GStar.Adj),
        IsPentagonalTuranGraph 2 GStar ∧
        G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
        1 ≤ GStar.partiteDist 2 := by
  classical
  let hr2 : 2 ≤ 2 := Nat.le_refl 2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ 70 := ⟨2 ^ 70, rfl⟩
  have hs : ((1 : ℕ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ 4 := by
    rw [hn]; norm_num
  obtain ⟨x, y, m, hcpr, hcard_m, hedge_m, hdist_m⟩ :=
    exists_cprGraph_sample (r := 2) (n := n) (s := 1) hr2 hs
  rw [card_cprVertex hr2 x y m] at hcard_m
  let G := cprGraphOnFin hr2 x y m hcard_m
  have hcf : G.CliqueFree 3 :=
    (cprGraph_cliqueFree hr2 x y m).comap
      ⟨(cprGraphOnFinIso hr2 x y m hcard_m).toCopy⟩
  have hdist_ge : 1 ≤ G.partiteDist 2 := by
    rw [partiteDist_cprGraphOnFin hr2 hcpr hcard_m,
      ← partiteDist_cprGraph hr2 hcpr]
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (((1 : ℕ) : ℝ) ^ 3 * (n : ℝ)) / (2 : ℝ) ^ 2 := by
      rw [hn, Nat.cast_one, one_pow, one_mul, le_div_iff₀ (by norm_num)]
      refine Real.le_sqrt_of_sq_le ?_
      norm_num
    have hR : (1 : ℝ) ≤ ((cprGraph 2 x y m).partiteDist 2 : ℝ) := hsqrt.trans hdist_m
    exact_mod_cast hR
  have hncol : ¬ G.Colorable 2 := by
    intro hcol
    have h0 := (G.partiteDist_eq_zero_iff_colorable (by decide : 0 < 2)).mpr hcol
    omega
  have hedge :
      (turanNumber n 2 : ℝ) - weakStabilityDelta 2 * (n : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) := by
    have htail :
        ((1 : ℕ) : ℝ) * (n : ℝ) / ((2 : ℕ) : ℝ) * (1 + 1 / ((2 : ℕ) : ℝ) ^ 3) ≤
          ((2 : ℕ) : ℝ) ^ (-61 : ℤ) * (n : ℝ) ^ 2 := by
      rw [hn]; norm_num
    rw [weakStabilityDelta_def]
    refine (sub_le_sub_left htail _).trans (hedge_m.trans_eq ?_)
    convert (congrArg ((↑) : ℕ → ℝ) (card_edgeFinset_cprGraphOnFin hr2 x y m hcard_m)).symm
  have hedge_card :
      (turanNumber (Fintype.card (Fin n)) 2 : ℝ) -
        weakStabilityDelta 2 * (Fintype.card (Fin n) : ℝ) ^ 2 ≤
        (G.edgeFinset.card : ℝ) := by
    simpa only [Fintype.card_fin] using hedge
  obtain ⟨GStar0, _, ⟨x', y', m', hptg', ⟨hiso0⟩⟩, he0, hd0⟩ :=
    exists_pentagonalTuranGraph_of_edgeFinset_ge G hr2 hcf hedge_card
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    Equiv.cast (congrArg Fin (Fintype.card_fin n).symm)
  let GStar : SimpleGraph (Fin n) := GStar0.comap e
  let hiso : GStar ≃g GStar0 := ⟨e, Iff.rfl⟩
  have hptg : IsPentagonalTuranGraph 2 GStar := ⟨x', y', m', hptg', ⟨hiso.trans hiso0⟩⟩
  have he : G.edgeFinset.card ≤ GStar.edgeFinset.card := by
    convert he0.trans_eq hiso.card_edgeFinset_eq.symm
  have hd : G.partiteDist 2 ≤ GStar.partiteDist 2 :=
    hd0.trans_eq (partiteDist_eq_of_iso hiso 2).symm
  exact ⟨n, G, inferInstance, hcf, hncol, hedge, GStar, inferInstance, hptg, he,
    hdist_ge.trans hd⟩

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private def witnessAdjAux (p q : Fin 2 × Fin 32) : Prop :=
  if p.1 = 0 ∧ q.1 = 0 then
    (p.2.1 = 0 ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ 6) ∨ (q.2.1 = 0 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ 6)
  else if p.1 = 0 ∧ q.1 = 1 then
    if p.2.1 = 0 then (1 ≤ q.2.1 ∧ q.2.1 ≤ 6)
    else if p.2.1 ≤ 6 then (q.2.1 = 0 ∨ 7 ≤ q.2.1)
    else True
  else if p.1 = 1 ∧ q.1 = 0 then
    if q.2.1 = 0 then (1 ≤ p.2.1 ∧ p.2.1 ≤ 6)
    else if q.2.1 ≤ 6 then (p.2.1 = 0 ∨ 7 ≤ p.2.1)
    else True
  else False

private def witnessGraph : SimpleGraph (Fin 2 × Fin 32) where
  Adj := witnessAdjAux
  symm := ⟨by
    intro p q h
    dsimp [witnessAdjAux] at h ⊢
    rcases fin_two_cases p.1 with hp | hp <;>
      rcases fin_two_cases q.1 with hq | hq <;>
      simp [hp, hq] at h ⊢ <;> tauto⟩
  loopless := ⟨by
    intro p h
    dsimp [witnessAdjAux] at h
    rcases fin_two_cases p.1 with hp | hp
    · simp [hp] at h; omega
    · simp [hp] at h⟩

private instance instDecidableRelWitnessGraphAdj : DecidableRel witnessGraph.Adj := fun p q ↦ by
  dsimp [witnessGraph, witnessAdjAux]
  infer_instance

/-- Concrete intended-domain non-vacuity check on a `64`-vertex `K_3`-free non-bipartite graph
inhabiting `PartiteMatchingPartition G 2` (`k = 1`, `Δ = 6`, `κ = ![25, 26]`) and
exercising `candidateGraph_edgeFinset_ge_and_partiteDist_ge`. -/
theorem nonvacuity_partiteMatching_witness :
    ∃ (G : SimpleGraph (Fin 2 × Fin 32)) (_ : DecidableRel G.Adj),
      G.CliqueFree 3 ∧
      ¬ G.Colorable 2 ∧
      ∃ (D : PartiteMatchingPartition G 2)
        (_ : DecidableRel (candidateGraph D (by decide : 2 ≤ 2)).Adj),
        kCard D = 1 ∧ D.Δ = 6 ∧
        G.edgeFinset.card ≤ (candidateGraph D (by decide : 2 ≤ 2)).edgeFinset.card ∧
        G.partiteDist 2 ≤ (candidateGraph D (by decide : 2 ≤ 2)).partiteDist 2 := by
  have hcf : witnessGraph.CliqueFree 3 := by
    intro C hC
    have hcard : C.card = 3 := hC.2
    have hex_same : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ a.1 = b.1 := by
      by_contra hno
      push Not at hno
      have hinj : Set.InjOn Prod.fst (C : Set (Fin 2 × Fin 32)) := fun a ha b hb heq ↦ by
        by_contra hne
        exact hno a ha b hb hne heq
      have hle := Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) hinj
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨a, ha, b, hb, hab, hfst⟩ := hex_same
    have h0 : a.1 = 0 ∧ b.1 = 0 := by
      have hadj := hC.1 ha hb hab
      rcases fin_two_cases a.1 with ha0 | ha1
      · exact ⟨ha0, hfst ▸ ha0⟩
      · have hb1 : b.1 = 1 := hfst ▸ ha1
        simp [witnessGraph, witnessAdjAux, ha1, hb1] at hadj
    obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ C, c ≠ a ∧ c ≠ b := by
      have h2 : ((C.erase a).erase b).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
          Finset.card_erase_of_mem ha]
        omega
      obtain ⟨c, hc⟩ := h2
      exact ⟨c, (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1, (Finset.mem_erase.mp hc).1⟩
    have hadj_ab := hC.1 ha hb hab
    have hadj_ca := hC.1 hc ha hca
    have hadj_cb := hC.1 hc hb hcb
    simp only [witnessGraph, witnessAdjAux, h0.1, h0.2, and_self, ↓reduceIte] at hadj_ab
    have hcase : ∀ x y : Fin 2 × Fin 32, x.1 = 0 → y.1 = 0 →
        x.2.1 = 0 → 1 ≤ y.2.1 → y.2.1 ≤ 6 →
        witnessGraph.Adj c x → witnessGraph.Adj c y → False := by
      intro x y hx0 hy0 hx2 hy_lo hy_hi hcx hcy
      rcases fin_two_cases c.1 with hc0 | hc1
      · simp only [witnessGraph, witnessAdjAux, hc0, hx0, hy0, and_self, ↓reduceIte] at hcx hcy
        omega
      · have hy_ne0 : y.2.1 ≠ 0 := by omega
        simp [witnessGraph, witnessAdjAux, hc1, hx0, hx2] at hcx
        simp [witnessGraph, witnessAdjAux, hc1, hy0, hy_ne0, hy_hi] at hcy
        omega
    rcases hadj_ab with ⟨ha0, hb_lo, hb_hi⟩ | ⟨hb0, ha_lo, ha_hi⟩
    · exact hcase a b h0.1 h0.2 ha0 hb_lo hb_hi hadj_ca hadj_cb
    · exact hcase b a h0.2 h0.1 hb0 ha_lo ha_hi hadj_cb hadj_ca
  have hncol : ¬ witnessGraph.Colorable 2 := by
    rintro ⟨C⟩
    let v0 : Fin 2 × Fin 32 := (0, ⟨0, by decide⟩)
    let v1 : Fin 2 × Fin 32 := (0, ⟨1, by decide⟩)
    let v2 : Fin 2 × Fin 32 := (1, ⟨7, by decide⟩)
    let v3 : Fin 2 × Fin 32 := (0, ⟨7, by decide⟩)
    let v4 : Fin 2 × Fin 32 := (1, ⟨1, by decide⟩)
    have h01 : C v0 ≠ C v1 := C.valid (by simp [witnessGraph, witnessAdjAux, v0, v1])
    have h12 : C v1 ≠ C v2 := C.valid (by simp [witnessGraph, witnessAdjAux, v1, v2])
    have h23 : C v2 ≠ C v3 := C.valid (by simp [witnessGraph, witnessAdjAux, v2, v3])
    have h34 : C v3 ≠ C v4 := C.valid (by simp [witnessGraph, witnessAdjAux, v3, v4])
    have h40 : C v4 ≠ C v0 := C.valid (by simp [witnessGraph, witnessAdjAux, v4, v0])
    rcases fin_two_cases (C v0) with hc0 | hc0 <;>
      rcases fin_two_cases (C v1) with hc1 | hc1 <;>
      rcases fin_two_cases (C v2) with hc2 | hc2 <;>
      rcases fin_two_cases (C v3) with hc3 | hc3 <;>
      rcases fin_two_cases (C v4) with hc4 | hc4 <;>
      simp_all
  let VPart : Fin 2 → Finset (Fin 2 × Fin 32) := fun i ↦ Finset.univ.filter fun p ↦ p.1 = i
  let P : Fin 2 → Finset (Fin 2 × Fin 32) := fun i ↦
    Finset.univ.filter fun p ↦ p.1 = i ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ 6
  let u : Fin 2 × Fin 32 := (0, ⟨0, by decide⟩)
  let e0 : Sym2 (Fin 2 × Fin 32) := s(u, (0, ⟨1, by decide⟩))
  let M : Finset (Sym2 (Fin 2 × Fin 32)) := {e0}
  have hV_disj : Pairwise fun i j ↦ Disjoint (VPart i) (VPart j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    exact hij ((Finset.mem_filter.mp hpi).2.symm.trans (Finset.mem_filter.mp hpj).2)
  have hV_cov : (Finset.univ : Finset (Fin 2)).biUnion VPart = Finset.univ := by
    ext p
    simp [VPart]
  have hP_sub : ∀ i : Fin 2, P i ⊆ witnessGraph.neighborFinset u ∩ VPart i := by
    intro i p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Finset.mem_inter.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.1⟩⟩
    rw [witnessGraph.mem_neighborFinset]
    rcases fin_two_cases i with rfl | rfl <;>
      simp [witnessGraph, witnessAdjAux, u, hp.1, hp.2.1, hp.2.2]
  have hP_card : ∀ i : Fin 2, (P i).card = 6 := by
    intro i
    have hbij : (P i).card = (Finset.Icc 1 6).card := by
      refine Finset.card_bij (fun p _ ↦ p.2.1)
        (fun p hp ↦ by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact Finset.mem_Icc.mpr hp.2)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext (hp₁.1.trans hp₂.1.symm) (Fin.ext heq))
        (fun k hk ↦ by
          have hk' := Finset.mem_Icc.mp hk
          exact ⟨(i, ⟨k, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hk'.1, hk'.2⟩, rfl⟩)
    rw [hbij]
    decide
  have hM_match : witnessGraph.IsMatchingSet (M : Set (Sym2 (Fin 2 × Fin 32))) := by
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_singleton, M] at he
      subst he
      exact witnessGraph.mem_edgeSet.mpr (by simp [witnessGraph, witnessAdjAux, u])
    · simp only [Finset.mem_coe, Finset.mem_singleton, M] at he₁ he₂
      exact (hne (he₁.trans he₂.symm)).elim
  have hM_int : ∀ e ∈ M, ∃ i : Fin 2, ∀ v ∈ e, v ∈ VPart i := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    refine ⟨0, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [VPart, u]
  have hint_card0 : (witnessGraph.induce (VPart 0 : Set (Fin 2 × Fin 32))).edgeFinset.card ≤ 6 := by
    let S6 : Finset (Fin 32) := Finset.univ.filter fun k ↦ 1 ≤ k.1 ∧ k.1 ≤ 6
    let incU : Finset (Sym2 (Fin 2 × Fin 32)) := S6.image fun k ↦ s(u, (0, k))
    have hinj_emb : Function.Injective (Sym2.map (Subtype.val : VPart 0 → Fin 2 × Fin 32)) := by
      intro e₁ e₂ h
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
    have hsub_map :
        (witnessGraph.induce (VPart 0 : Set (Fin 2 × Fin 32))).edgeFinset.map
          ⟨Sym2.map Subtype.val, hinj_emb⟩ ⊆ incU := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      induction e' using Sym2.ind with | _ a b =>
      rw [(witnessGraph.induce (VPart 0 : Set (Fin 2 × Fin 32))).mem_edgeFinset] at he'
      have ha0 : a.1.1 = 0 := (Finset.mem_filter.mp a.2).2
      have hb0 : b.1.1 = 0 := (Finset.mem_filter.mp b.2).2
      change witnessGraph.Adj a.1 b.1 at he'
      simp only [witnessGraph, witnessAdjAux, ha0, hb0, and_self, ↓reduceIte] at he'
      rcases he' with ⟨ha_zero, hb_lo, hb_hi⟩ | ⟨hb_zero, ha_lo, ha_hi⟩
      · have hau : a.1 = u := Prod.ext ha0 (Fin.ext ha_zero)
        have hbw : b.1 = (0, b.1.2) := Prod.ext hb0 rfl
        change s(a.1, b.1) ∈ incU
        rw [hau, hbw]
        exact Finset.mem_image.mpr
          ⟨b.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_lo, hb_hi⟩, rfl⟩
      · have hbu : b.1 = u := Prod.ext hb0 (Fin.ext hb_zero)
        have haw : a.1 = (0, a.1.2) := Prod.ext ha0 rfl
        change s(a.1, b.1) ∈ incU
        rw [hbu, haw, Sym2.eq_swap]
        exact Finset.mem_image.mpr
          ⟨a.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lo, ha_hi⟩, rfl⟩
    calc (witnessGraph.induce (VPart 0 : Set (Fin 2 × Fin 32))).edgeFinset.card
        = ((witnessGraph.induce (VPart 0 : Set (Fin 2 × Fin 32))).edgeFinset.map
            ⟨Sym2.map Subtype.val, hinj_emb⟩).card := (Finset.card_map _).symm
      _ ≤ incU.card := Finset.card_le_card hsub_map
      _ ≤ S6.card := Finset.card_image_le
      _ = 6 := by decide
  have hint_card1 : (witnessGraph.induce (VPart 1 : Set (Fin 2 × Fin 32))).edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with | _ a b =>
    rw [(witnessGraph.induce (VPart 1 : Set (Fin 2 × Fin 32))).mem_edgeFinset] at he
    have ha1 : a.1.1 = 1 := (Finset.mem_filter.mp a.2).2
    have hb1 : b.1.1 = 1 := (Finset.mem_filter.mp b.2).2
    change witnessGraph.Adj a.1 b.1 at he
    simp [witnessGraph, witnessAdjAux, ha1, hb1] at he
  have hκ0_eq : (VPart 0 \ (P 0 ∪ edgeMatchingVerts M)).card = 25 := by
    have heqv : (VPart 0 \ (P 0 ∪ edgeMatchingVerts M)).card = (Finset.Icc 7 31).card := by
      refine Finset.card_bij (fun p _ ↦ p.2.1)
        (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        (fun k hk ↦ ?_)
      · simp only [VPart, P, M, e0, u, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_union, mem_edgeMatchingVerts_iff, Finset.mem_singleton,
          exists_eq_left, Sym2.mem_iff] at hp
        rcases hp with ⟨hp0, hnot⟩
        push Not at hnot
        have hlt : p.2.1 < 32 := p.2.2
        have hne0 : p.2.1 ≠ 0 := fun h ↦ hnot.2.1 (Prod.ext hp0 (Fin.ext h))
        have hne1 : p.2.1 ≠ 1 := fun h ↦ hnot.2.2 (Prod.ext hp0 (Fin.ext h))
        have h7 : 7 ≤ p.2.1 := by
          have h6 : 6 < p.2.1 := hnot.1 hp0 (by omega)
          omega
        exact Finset.mem_Icc.mpr ⟨h7, by omega⟩
      · simp only [VPart, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (hp₁.1.trans hp₂.1.symm) (Fin.ext heq)
      · have hk' := Finset.mem_Icc.mp hk
        refine ⟨(0, ⟨k, by omega⟩), ?_, rfl⟩
        simp only [VPart, P, M, e0, u, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_union, mem_edgeMatchingVerts_iff, Finset.mem_singleton,
          exists_eq_left, Sym2.mem_iff, Prod.ext_iff, Fin.ext_iff]
        omega
    rw [heqv]
    decide
  have hκ1_eq : (VPart 1 \ (P 1 ∪ edgeMatchingVerts M)).card = 26 := by
    have heqv : (VPart 1 \ (P 1 ∪ edgeMatchingVerts M)).card =
        (insert 0 (Finset.Icc 7 31)).card := by
      refine Finset.card_bij (fun p _ ↦ p.2.1)
        (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        (fun k hk ↦ ?_)
      · simp only [VPart, P, M, e0, u, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_union, mem_edgeMatchingVerts_iff, Finset.mem_singleton,
          exists_eq_left, Sym2.mem_iff] at hp
        rcases hp with ⟨hp1, hnot⟩
        push Not at hnot
        have hlt : p.2.1 < 32 := p.2.2
        rw [Finset.mem_insert, Finset.mem_Icc]
        by_cases hz : p.2.1 = 0
        · exact Or.inl hz
        · right
          have h7 : 7 ≤ p.2.1 := by
            have h6 : 6 < p.2.1 := hnot.1 hp1 (by omega)
            omega
          exact ⟨h7, by omega⟩
      · simp only [VPart, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (hp₁.1.trans hp₂.1.symm) (Fin.ext heq)
      · rw [Finset.mem_insert, Finset.mem_Icc] at hk
        have hlt32 : k < 32 := by omega
        refine ⟨(1, ⟨k, hlt32⟩), ?_, rfl⟩
        simp only [VPart, P, M, e0, u, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_union, mem_edgeMatchingVerts_iff, Finset.mem_singleton,
          exists_eq_left, Sym2.mem_iff, Prod.ext_iff, Fin.ext_iff]
        omega
    rw [heqv]
    decide
  let D : PartiteMatchingPartition witnessGraph 2 :=
    { VPart := VPart
      u := u
      P := P
      M := M
      Δ := 6
      hV_disj := hV_disj
      hV_cov := hV_cov
      hP_sub := hP_sub
      hP_card := hP_card
      hM_match := hM_match
      hM_int := hM_int
      hk_pos := by simp [M]
      hΔ_ge := by simp [M]
      he_int_le := by
        rw [Fin.sum_univ_two, hint_card1, add_zero]
        simpa [M] using hint_card0
      hκ_mono := fun i j hij ↦ by
        dsimp only
        rcases fin_two_cases i with rfl | rfl <;>
          rcases fin_two_cases j with rfl | rfl
        · exact le_rfl
        · rw [hκ0_eq, hκ1_eq]; decide
        · exfalso; revert hij; decide
        · exact le_rfl
      hκ_ge := fun i ↦ by
        rcases fin_two_cases i with rfl | rfl
        · rw [hκ0_eq]; decide
        · rw [hκ1_eq]; decide }
  let dCand : DecidableRel (candidateGraph D (Nat.le_refl 2)).Adj := Classical.decRel _
  have hcomp := @candidateGraph_edgeFinset_ge_and_partiteDist_ge _ _ _ witnessGraph
    instDecidableRelWitnessGraphAdj 2 (Nat.le_refl 2) hcf D dCand
  exact ⟨witnessGraph, instDecidableRelWitnessGraphAdj, hcf, hncol, D, dCand,
    by simp [D, kCard_def, M], rfl, hcomp.1, hcomp.2⟩

end ConcludingAndWitnesses

end Papers.arxiv_2004_10685
