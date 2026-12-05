module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Joachim Boeckenhauer, Elisabet
   Burjons, Fabian Frei, Juraj Hromkovic, Henri Lotze, Peter Rossmanith, "Online Simple Knapsack
   with Reservation Costs", arXiv:2009.14043, https://arxiv.org/abs/2009.14043. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_14043.UpperSmall
public import Papers.arxiv_2009_14043.LowerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonrejecting Algorithms, Table 1 Tightness Summary, and Non-Vacuity Witnesses

This module formalizes Section 4 (Theorem 14 `thm:nonrejectinglb`) and the unified Table 1
tightness characterization across all four regimes of `α ∈ (0, 1)`, together with explicit
non-vacuity witnesses, for Boeckenhauer, Burjons, Frei, Hromkovic, Lotze, and Rossmanith,
*Online Simple Knapsack with Reservation Costs* (`arXiv:2009.14043`).

## Main results

* `thm_nonrejectinglb`: for all `0 < α ≤ 1`, no deterministic nonrejecting online algorithm
  achieves competitive ratio strictly less than `2 + α` (`thm:nonrejectinglb`,
  `main.tex:1580-1584`).
* `tight_competitive_ratio`: unified Table 1 tightness summary pairing matching upper and lower
  bounds across `(0, 1/4]`, `[1/4, √2 - 1]`, `[√2 - 1, φ - 1)`, and `[φ - 1, 1)`.
* `exists_nonvacuous_witnesses`: explicit non-degenerate witnesses across all regimes.
-/

public section

namespace Papers.arxiv_2009_14043

/-! ### Section 4: Theorem 14 (`thm:nonrejectinglb`) -/

/-- Theorem 14 (`thm:nonrejectinglb`, `main.tex:1580-1584`): For every `0 < α` (in particular for
`0 < α ≤ 1`), no deterministic nonrejecting online algorithm for `ReserveKP` achieves a
competitive ratio strictly less than `2 + α`. -/
theorem thm_nonrejectinglb {α : ℝ} (hα0 : 0 < α)
    (A : OnlineAlgorithm) (hnr : A.IsNonrejecting) {ρ : ℝ}
    (hcomp : IsCompetitive α A ρ) : 2 + α ≤ ρ := by
  by_contra hlt
  push Not at hlt
  have hρ_pos : 0 < ρ := (isCompetitive_iff.mp hcomp).1
  have h2α : 0 < 2 + α := by linarith
  set s := 1 / (2 + α)
  set t₀ := (1 + α) / (2 + α)
  have hs_pos : 0 < s := div_pos one_pos h2α
  have hst₀ : s + t₀ = 1 := by simp only [s, t₀]; field_simp; ring
  have ht₀_pos : 0 < t₀ := div_pos (by linarith) h2α
  have hs_lt1 : s < 1 := by linarith
  have ht₀_lt1 : t₀ < 1 := by linarith
  have hgap : 0 < 1 - ρ * s := by
    have h1 : (2 + α) * s = 1 := by simp only [s]; field_simp
    nlinarith
  set ε := min ((1 - t₀) / 2) ((1 - ρ * s) / (2 * ρ))
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hgap (by linarith))
  set t := t₀ + ε
  have ht_lt1 : t < 1 := by
    have : ε ≤ (1 - t₀) / 2 := min_le_left _ _
    linarith
  have ht_gt_half : 1 / 2 < t := by
    have : 1 / 2 < t₀ := by simp only [t₀]; rw [div_lt_div_iff₀ (by norm_num) h2α]; linarith
    linarith
  have hst1 : 1 < s + t := by simp only [t]; linarith
  have htt1 : 1 < t + t := by linarith
  have hρ_se : ρ * (s + ε) < 1 := by
    have hle : ε ≤ (1 - ρ * s) / (2 * ρ) := min_le_right _ _
    have h1 : ε * (2 * ρ) ≤ 1 - ρ * s := (le_div_iff₀ (by linarith)).mp hle
    nlinarith only [h1, hρ_pos, hε_pos]
  -- Choose N ≥ 2 with α * (N - 1) * (1 / 2) > 1
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / α)
  let N := N0 + 2
  have hN_ge2 : 2 ≤ N := by omega
  have hNm1_gt : 2 / α < ((N - 1 : ℕ) : ℝ) := by
    have : (N0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N0 < N - 1)
    linarith
  let nrSeq : ℕ → List ℝ := fun n => List.ofFn fun i : Fin n => if i.val = 0 then s else t
  have hnr_len : ∀ n, (nrSeq n).length = n := fun n => List.length_ofFn
  have hnr_get : ∀ (n : ℕ) (i : Fin (nrSeq n).length),
      (nrSeq n)[i] = if i.val = 0 then s else t := by
    intro n i; simp [nrSeq, Fin.getElem_fin]
  have hnr_val : ∀ n, ValidInstance (nrSeq n) := by
    intro n; rw [validInstance_iff]; intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hget := hnr_get n ⟨i, hi⟩
    simp only [Fin.getElem_fin] at hget
    rw [hget]
    split_ifs <;> constructor <;> linarith
  have hnr_take : ∀ m n, m ≤ n → (nrSeq n).take m = nrSeq m := by
    intro m n hmn
    apply List.ext_getElem
    · simp [hnr_len, List.length_take, hmn]
    · intro i hi1 hi2
      have h1 : ((nrSeq n).take m)[i]'hi1 = (nrSeq n)[i]'(by simp [hnr_len] at hi2 ⊢; omega) :=
        List.getElem_take
      have h2 := hnr_get n ⟨i, by simp [hnr_len] at hi2 ⊢; omega⟩
      have h3 := hnr_get m ⟨i, hi2⟩
      simp only [Fin.getElem_fin] at h2 h3
      rw [h1, h2, h3]
  -- Does A ever pack in nrSeq N?
  by_cases hnopack : ∀ i : Fin (nrSeq N).length, A.action (nrSeq N) i ≠ .pack
  · -- Nonrejecting + no pack => reserves ALL items of nrSeq N -> negative gain
    have hall_res : ∀ i : Fin (nrSeq N).length, A.action (nrSeq N) i = .reserve := by
      intro i
      have hnot_pack := hnopack i
      have hnot_rej : A.action (nrSeq N) i ≠ .reject :=
        (OnlineAlgorithm.isNonrejecting_iff.mp hnr) (nrSeq N) (hnr_val N) i (fun j _ => hnopack j)
      cases h : A.action (nrSeq N) i
      · exact absurd h hnot_pack
      · exact absurd h hnot_rej
      · rfl
    have hres_all : A.reservedIndices (nrSeq N) = Finset.univ := by
      ext i; simp [OnlineAlgorithm.mem_reservedIndices, hall_res i]
    have hres_ge : ((N - 1 : ℕ) : ℝ) * (1 / 2) ≤ A.reservedSum (nrSeq N) := by
      rw [OnlineAlgorithm.reservedSum_eq, hres_all, packingSum_eq_sum]
      let Spos : Finset (Fin (nrSeq N).length) := Finset.univ.filter fun i => 0 < i.val
      have hle_tot : ∑ i ∈ Spos, (nrSeq N)[i] ≤ ∑ i : Fin (nrSeq N).length, (nrSeq N)[i] :=
        Finset.sum_le_univ_sum_of_nonneg fun i => (hnr_val N).getElem_nonneg i
      have hcard : Spos.card = N - 1 := by
        have hcomp_s : Spos = Finset.univ.erase ⟨0, by rw [hnr_len]; omega⟩ := by
          ext i
          simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            and_true]
          constructor
          · intro h0 heq; have := congrArg Fin.val heq; simp at this; omega
          · intro hne; by_contra hle; push Not at hle
            exact hne (Fin.ext (by simp; omega))
        rw [hcomp_s, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, hnr_len]
      have hconst : ((N - 1 : ℕ) : ℝ) * (1 / 2) = ∑ _i ∈ Spos, ((1 : ℝ) / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have hsum_le : ∑ _i ∈ Spos, ((1 : ℝ) / 2) ≤ ∑ i ∈ Spos, (nrSeq N)[i] := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_pos : i.val ≠ 0 := Nat.ne_of_gt (Finset.mem_filter.mp hi).2
        rw [hnr_get N i]; simp [hi_pos]; linarith
      linarith
    have hgain_neg : A.gain α (nrSeq N) < 0 := by
      rw [OnlineAlgorithm.gain_eq]
      have hfp := A.finalPackedSum_le_one (hnr_val N)
      have hαN : 1 < α * (((N - 1 : ℕ) : ℝ) * (1 / 2)) := by
        have := mul_lt_mul_of_pos_left hNm1_gt hα0
        have h1 : α * (2 / α) = 2 := by field_simp
        linarith
      nlinarith
    have hopt_pos : 0 < optGain (nrSeq N) := by
      have h0 : 0 < (nrSeq N).length := by rw [hnr_len]; omega
      have hle := getElem_le_optGain (hnr_val N) ⟨0, h0⟩
      rw [hnr_get N ⟨0, h0⟩] at hle; simpa using lt_of_lt_of_le hs_pos hle
    have hc := (isCompetitive_iff.mp hcomp).2 (nrSeq N) (hnr_val N)
    nlinarith
  · -- First pack occurs at some k < N; all j < k must be reserved by nonrejection
    push Not at hnopack
    have hex_min : ∃ k : Fin (nrSeq N).length, A.action (nrSeq N) k = .pack ∧
        ∀ j : Fin (nrSeq N).length, j < k → A.action (nrSeq N) j ≠ .pack := by
      classical
      let Spack : Finset (Fin (nrSeq N).length) :=
        Finset.univ.filter fun i => A.action (nrSeq N) i = .pack
      have hSne : Spack.Nonempty := by
        obtain ⟨i, hi⟩ := hnopack
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      refine ⟨Spack.min' hSne, (Finset.mem_filter.mp (Finset.min'_mem Spack hSne)).2, ?_⟩
      intro j hj hjp
      have hle := Finset.min'_le Spack j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjp⟩)
      exact not_lt_of_ge hle hj
    obtain ⟨k, hk_pack, hlt_not_pack⟩ := hex_min
    have hlt_res : ∀ j : Fin (nrSeq N).length, j < k → A.action (nrSeq N) j = .reserve := by
      intro j hj
      have hnp := hlt_not_pack j hj
      have hnrj : A.action (nrSeq N) j ≠ .reject :=
        (OnlineAlgorithm.isNonrejecting_iff.mp hnr) (nrSeq N) (hnr_val N) j
          (fun r hr => hlt_not_pack r (lt_trans hr hj))
      cases h : A.action (nrSeq N) j
      · exact absurd h hnp
      · exact absurd h hnrj
      · rfl
    have hN_len : (nrSeq N).length = N := hnr_len N
    have hk_lt_N : k.val < N := by have := k.isLt; omega
    -- Adversary appends 1 right after index k
    obtain ⟨xs, hxs_eq⟩ : ∃ xs : List ℝ, xs = nrSeq (k.val + 1) ++ [1] := ⟨_, rfl⟩
    have hxs_len : xs.length = k.val + 2 := by rw [hxs_eq]; simp [hnr_len]
    have hxs_val : ValidInstance xs := by
      rw [hxs_eq, validInstance_iff]; intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact validInstance_iff.mp (hnr_val _) x hx1
      · rw [List.mem_singleton.mp hx2]; norm_num
    have hxs_take : xs.take (k.val + 1) = (nrSeq N).take (k.val + 1) := by
      rw [hxs_eq, List.take_left' (hnr_len _), hnr_take (k.val + 1) N (by omega)]
    have hxs_get_le : ∀ i : Fin xs.length, i.val ≤ k.val →
        xs[i] = if i.val = 0 then s else t := by
      intro i hi
      have hlen1 : (nrSeq (k.val + 1)).length = k.val + 1 := hnr_len _
      have h1 : xs[i] = (nrSeq (k.val + 1))[i.val]'(by omega) := by
        have hlt : i.val < (nrSeq (k.val + 1) ++ [1]).length := by rw [← hxs_eq]; exact i.isLt
        have heq : xs[i] = (nrSeq (k.val + 1) ++ [1])[i.val]'hlt := by
          simp only [Fin.getElem_fin]; congr 1
        rw [heq, List.getElem_append_left (by omega)]
      rw [h1]
      simpa [Fin.getElem_fin] using hnr_get (k.val + 1) ⟨i.val, by omega⟩
    let idxK : Fin xs.length := ⟨k.val, by omega⟩
    let idxLast : Fin xs.length := ⟨k.val + 1, by omega⟩
    have hxs_last : xs[idxLast] = 1 := by
      have hlen1 : (nrSeq (k.val + 1)).length = k.val + 1 := hnr_len _
      have hlt : k.val + 1 < (nrSeq (k.val + 1) ++ [1]).length := by
        rw [← hxs_eq]; exact idxLast.isLt
      have heq : xs[idxLast] = (nrSeq (k.val + 1) ++ [1])[k.val + 1]'hlt := by
        simp only [Fin.getElem_fin, idxLast]; congr 1
      rw [heq, List.getElem_append_right (by omega)]
      simp [hlen1]
    have hpack_k : A.action xs idxK = .pack := by
      have h1 := A.action_eq_of_take_eq hxs_take (i := k.val) (Nat.lt_succ_self k.val)
        (by omega) k.isLt
      exact h1.trans hk_pack
    have hfp_eq : A.finalPackedSum xs = xs[idxK] := by
      refine finalPackedSum_eq_of_packed_incompatible A hxs_val hpack_k fun i hik => ?_
      rw [hxs_get_le idxK le_rfl]
      by_cases hil : i.val ≤ k.val
      · rw [hxs_get_le i hil]
        by_cases hk0 : k.val = 0 <;> by_cases hi0 : i.val = 0
        · exfalso; exact hik (Fin.ext (by dsimp [idxK]; omega))
        · simp [idxK, hk0, hi0]; linarith
        · simp [idxK, hk0, hi0]; linarith
        · simp [idxK, hk0, hi0]; linarith
      · have hieq : i = idxLast := Fin.ext (by have := i.isLt; dsimp [idxLast]; omega)
        rw [hieq, hxs_last]
        split_ifs <;> linarith
    have hopt_ge1 : 1 ≤ optGain xs := by
      have h := getElem_le_optGain hxs_val idxLast
      rwa [hxs_last] at h
    have hc := (isCompetitive_iff.mp hcomp).2 xs hxs_val
    by_cases hk0 : k.val = 0
    · have hfp_s : A.finalPackedSum xs = s := by
        rw [hfp_eq, hxs_get_le idxK le_rfl]; simp [idxK, hk0]
      have hgain_le : A.gain α xs ≤ s := by
        rw [OnlineAlgorithm.gain_eq, hfp_s]
        have := A.reservedSum_nonneg hxs_val
        nlinarith
      nlinarith
    · have hfp_t : A.finalPackedSum xs = t := by
        rw [hfp_eq, hxs_get_le idxK le_rfl]; simp [idxK, hk0]
      have hres0 : A.action xs ⟨0, by omega⟩ = .reserve := by
        have h1 := A.action_eq_of_take_eq hxs_take (i := 0) (by omega) (by omega)
          (by rw [hnr_len]; omega)
        rw [h1]
        exact hlt_res ⟨0, by rw [hnr_len]; omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      have hres_ge : s ≤ A.reservedSum xs := by
        rw [OnlineAlgorithm.reservedSum_eq]
        have hsub : ({⟨0, by omega⟩} : Finset (Fin xs.length)) ⊆ A.reservedIndices xs :=
          Finset.singleton_subset_iff.mpr (OnlineAlgorithm.mem_reservedIndices.mpr hres0)
        have hle := packingSum_le_of_subset hxs_val hsub
        rw [packingSum_singleton, hxs_get_le ⟨0, by omega⟩ (Nat.zero_le _)] at hle
        simpa using hle
      have hgain_le : A.gain α xs ≤ s + ε := by
        rw [OnlineAlgorithm.gain_eq, hfp_t]
        have hcalc : t - α * s = s + ε := by simp only [t, t₀, s]; field_simp; ring
        nlinarith
      nlinarith

/-! ### Unified Table 1 Tightness Summary and Non-Vacuity Witnesses -/

/-- Table 1 (`main.tex:128-140`): Complete tight competitive ratio characterization of `ReserveKP`
across all four regimes of the reservation cost parameter `α ∈ (0, 1)`.

* `0 < α ≤ 1/4`: optimal competitive ratio is `2` (Algorithm 1 + Theorem 12).
* `1/4 ≤ α ≤ √2 - 1`: optimal competitive ratio is `(1 + √(5 - 4α)) / (2(1 - α))` (Algorithm 1
  + Theorem 13(a)).
* `√2 - 1 ≤ α < φ - 1`: optimal competitive ratio is `2 + α` (Algorithm 2 + Theorem 13(b),
  achieved by a nonrejecting algorithm).
* `φ - 1 ≤ α < 1`: optimal competitive ratio is `1 / (1 - α)` (Algorithm 3 + Theorem 13(c),
  achieved by a nonrejecting algorithm). -/
theorem tight_competitive_ratio {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (α ≤ 1 / 4 →
      IsCompetitive α (algTiny α) 2 ∧ ∀ A ρ, IsCompetitive α A ρ → 2 ≤ ρ) ∧
    (1 / 4 ≤ α ∧ α ≤ Real.sqrt 2 - 1 →
      IsCompetitive α (algTiny α) ((1 + Real.sqrt (5 - 4 * α)) / (2 * (1 - α))) ∧
      ∀ A ρ, IsCompetitive α A ρ → (1 + Real.sqrt (5 - 4 * α)) / (2 * (1 - α)) ≤ ρ) ∧
    (Real.sqrt 2 - 1 ≤ α ∧ α < Real.goldenRatio - 1 →
      IsCompetitive α (algMedium α) (2 + α) ∧ (algMedium α).IsNonrejecting ∧
      ∀ A ρ, IsCompetitive α A ρ → 2 + α ≤ ρ) ∧
    (Real.goldenRatio - 1 ≤ α →
      IsCompetitive α (algLarge α) (1 / (1 - α)) ∧ (algLarge α).IsNonrejecting ∧
      ∀ A ρ, IsCompetitive α A ρ → 1 / (1 - α) ≤ ρ) := by
  refine ⟨fun h1 => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun h1 => ?_⟩
  · have hcomp := algTiny_competitive hα0 hα1
    rw [tinyRatio_eq_two hα1 h1] at hcomp
    exact ⟨hcomp, fun A _ hc => thm_lb_smallalpha hα0 A hc⟩
  · have hcomp := algTiny_competitive hα0 hα1
    rw [tinyRatio_eq_quad h1 hα1] at hcomp
    exact ⟨hcomp, fun A _ hc => thm_lb_smallalphabetter_a (by linarith) h2 A hc⟩
  · exact ⟨algMedium_competitive hα0 h2, algMedium_isNonrejecting hα0 h2,
      fun A _ hc => thm_lb_smallalphabetter_b h1 h2.le A hc⟩
  · exact ⟨thm_ublarge h1 hα1, algLarge_isNonrejecting h1 hα1,
      fun A _ hc => thm_lb_smallalphabetter_c h1 hα1 A hc⟩

/-- Non-vacuity witness covering all four regimes (`α = 1/5, 59/144, 1/2, 3/4`), exhibiting
concrete valid instances with positive optimal gain and concrete algorithms satisfying every
hypothesis of our upper, lower, and nonrejecting theorems. -/
theorem exists_nonvacuous_witnesses :
    (∃ xs : List ℝ, ValidInstance xs ∧ 0 < optGain xs) ∧
    (IsCompetitive (1 / 5 : ℝ) (algTiny (1 / 5)) 2) ∧
    (IsCompetitive (59 / 144 : ℝ) (algTiny (59 / 144)) (12 / 5)) ∧
    (IsCompetitive (1 / 2 : ℝ) (algMedium (1 / 2)) (5 / 2) ∧ (algMedium (1 / 2)).IsNonrejecting) ∧
    (IsCompetitive (3 / 4 : ℝ) (algLarge (3 / 4)) 4 ∧ (algLarge (3 / 4)).IsNonrejecting) := by
  have hφ_gt : (1 : ℝ) / 2 < Real.goldenRatio - 1 := half_lt_goldenRatio_sub_one
  have hφ_lt : Real.goldenRatio - 1 < 3 / 4 := by
    have hsq := Real.goldenRatio_sq
    have hpos := Real.goldenRatio_pos
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨[1 / 2, 1 / 3], ?_, ?_⟩
    · rw [validInstance_iff]; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num
    · have h := getElem_le_optGain
        (by rw [validInstance_iff]; intro x hx; simp only [List.mem_cons, List.not_mem_nil,
          or_false] at hx; rcases hx with rfl | rfl <;> norm_num : ValidInstance [1 / 2, 1 / 3])
        ⟨0, by simp⟩
      simp at h; linarith
  · have h := algTiny_competitive (α := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
    rwa [tinyRatio_eq_two (by norm_num) (by norm_num)] at h
  · have h := algTiny_competitive (α := (59 / 144 : ℝ)) (by norm_num) (by norm_num)
    rw [tinyRatio_eq_quad (by norm_num) (by norm_num)] at h
    have hsq : Real.sqrt (5 - 4 * (59 / 144 : ℝ)) = 11 / 6 := by
      rw [show (5 : ℝ) - 4 * (59 / 144) = (11 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq] at h
    rwa [show (1 + (11 : ℝ) / 6) / (2 * (1 - 59 / 144)) = 12 / 5 by norm_num] at h
  · refine ⟨?_, algMedium_isNonrejecting (by norm_num) hφ_gt⟩
    have h := thm_ubsmall (α := (1 / 2 : ℝ)) (by norm_num) le_rfl
    rwa [show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num] at h
  · refine ⟨?_, algLarge_isNonrejecting hφ_lt.le (by norm_num)⟩
    have h := thm_ublarge (α := (3 / 4 : ℝ)) hφ_lt.le (by norm_num)
    rwa [show (1 : ℝ) / (1 - 3 / 4) = 4 by norm_num] at h

end Papers.arxiv_2009_14043
