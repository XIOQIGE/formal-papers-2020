module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, Peter Trifonov, "Window
   Processing of Binary Polarization Kernels", arXiv:2010.07884 (v2),
   https://arxiv.org/abs/2010.07884. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PolarKernel.MaxLogLLR
public import Papers.arxiv_2010_07884.Kernels
public import Papers.arxiv_2010_07884.CommonSubexpressions
public import Papers.arxiv_2010_07884.Improvements
public import Papers.arxiv_2010_07884.Processing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kernel-Coupled Algorithm-3 Operation Counts and CSE Isomorphisms (Section VI)

Kernel-coupled Algorithm-3 operation-count schedule, CSE-cardinality invariance and `+16`-shift
theorems, and `K_{32}` phases `5..10` and `21..26` CSE / Step-2 isomorphisms with `K_{16}` from
Section VI of `arXiv:2010.07884v2`, under standard Lean axioms.

## Main definitions and results

* `twoAdicTable32`, `wpStep2CSEOpCount`, `wpStep1OpCount`, `wpStep3OpCount`, `wpStep4OpCount`,
  `wpActivePhaseOpCount`, `wpPhaseOpCount`.
* `opCount_zero_adds`, `opCount_zero_comps`, `opCount_sum_adds`, `opCount_sum_comps`,
  `twoAdicVal_eq_table32`, `arikanSCOpCount_eq_table32`, `wpPhaseOpCount_of_*`,
  `wpStep2CSEOpCount_eq_five_four`,
  `card_getCSEPairs_{lift5_eq,eq_of_prefix_restrict,shift16_eq}`,
  `kernel32_cse_card_{5_to_10,21_to_26}`,
  `wpStep2CSEOpCount_transMat32_eq_{5_to_10,21_to_26}`,
  `wpCandidatePrefixes_image_subset_of_horizon_succ`,
  `wpCandidatePrefixes_subset_of_horizon_eq`.
-/

public section

open scoped BigOperators Matrix
open Finset Matrix InformationTheory

namespace Papers.arxiv_2010_07884

private lemma padWord_apply {t h : ℕ} (v : Fin h → ZMod 2) (k : Fin (2 ^ t)) :
    padWord t h v k = if hk : k.1 < h then v ⟨k.1, hk⟩ else 0 := rfl

/-! ### 1. OpCount and 2-Adic Valuation Helpers -/

/-- The zero `OpCount` has `0` additions. -/
theorem opCount_zero_adds : (0 : OpCount).adds = 0 := by
  have ha := congrArg OpCount.adds (add_zero (⟨0, 0⟩ : OpCount))
  rw [OpCount.add_adds] at ha; omega

/-- The zero `OpCount` has `0` comparisons. -/
theorem opCount_zero_comps : (0 : OpCount).comps = 0 := by
  have hc := congrArg OpCount.comps (add_zero (⟨0, 0⟩ : OpCount))
  rw [OpCount.add_comps] at hc; omega

/-- Addition count of a finite sum of `OpCount`s equals the sum of addition counts. -/
theorem opCount_sum_adds {ι : Type*} (s : Finset ι) (f : ι → OpCount) :
    (∑ x ∈ s, f x).adds = ∑ x ∈ s, (f x).adds := by
  classical
  induction s using Finset.induction with
  | empty => simp [opCount_zero_adds]
  | insert _ _ ha ih => simp [ha, ih]

/-- Comparison count of a finite sum of `OpCount`s equals the sum of comparison counts. -/
theorem opCount_sum_comps {ι : Type*} (s : Finset ι) (f : ι → OpCount) :
    (∑ x ∈ s, f x).comps = ∑ x ∈ s, (f x).comps := by
  classical
  induction s using Finset.induction with
  | empty => simp [opCount_zero_comps]
  | insert _ _ ha ih => simp [ha, ih]

/-- Explicit lookup table for `twoAdicVal` on positive integers `< 32`. -/
def twoAdicTable32 : ℕ → ℕ
  | 2 | 6 | 10 | 14 | 18 | 22 | 26 | 30 => 1
  | 4 | 12 | 20 | 28 => 2
  | 8 | 24 => 3
  | 16 => 4
  | _ => 0

private lemma twoAdicVal_eq_of_dvd_not_dvd {n q : ℕ} (hn : n ≠ 0) (hd : 2 ^ q ∣ n)
    (hnd : ¬ 2 ^ (q + 1) ∣ n) : twoAdicVal n = q := by
  by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact not_two_pow_succ_twoAdicVal_dvd hn (dvd_trans (Nat.pow_dvd_pow 2 hlt) hd)
  · exact hnd (dvd_trans (Nat.pow_dvd_pow 2 hgt) (two_pow_twoAdicVal_dvd n))

/-- Exact agreement of `twoAdicVal` with `twoAdicTable32` for `0 < n < 32`. -/
theorem twoAdicVal_eq_table32 : ∀ n, 0 < n → n < 32 → twoAdicVal n = twoAdicTable32 n := by
  have hdiv : ∀ k < 32, 0 < k →
      2 ^ twoAdicTable32 k ∣ k ∧ ¬ 2 ^ (twoAdicTable32 k + 1) ∣ k := by decide
  intro n hn0 hn
  exact twoAdicVal_eq_of_dvd_not_dvd (Nat.ne_of_gt hn0) (hdiv n hn hn0).1 (hdiv n hn hn0).2

/-- Evaluation of `arikanSCOpCount` via `twoAdicTable32` when `2 ^ t ≤ 32`. -/
theorem arikanSCOpCount_eq_table32 {t : ℕ} (ht : 2 ^ t ≤ 32) (φ : Fin (2 ^ t)) :
    arikanSCOpCount t φ.1 = if φ.1 = 0 then ⟨0, 2 ^ t - 1⟩
      else ⟨2 ^ twoAdicTable32 φ.1, 2 ^ twoAdicTable32 φ.1 - 1⟩ := by
  rw [arikanSCOpCount_def]; split_ifs with h0; · rfl
  rw [twoAdicVal_eq_table32 φ.1 (Nat.pos_of_ne_zero h0) (lt_of_lt_of_le φ.isLt ht)]

/-! ### 2. Kernel-Coupled Algorithm-3 Operation-Count Schedule -/

/-- Step 2 (CSE bottom-up LLR evaluation) `(adds, comps)` count for phase `φ` of `T`. -/
@[expose] def wpStep2CSEOpCount {t : ℕ}
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t)) : OpCount :=
  ∑ lay ∈ (Finset.Icc (t - twoAdicVal (windowHorizon T φ)) t).attach,
    let h := windowHorizon T φ
    let cnt := (getCSEPairs t h (wpCandidatePrefixes T φ 0)
      ⟨lay.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp lay.2).2⟩).card
    if (h / 2 ^ (t - lay.1)) % 2 = 0 then ⟨0, cnt⟩ else ⟨cnt, 0⟩

/-- Step 1 (prefix path score extension) `(adds, comps)` count for phase `φ` of `T`.

The single-array FHT / dyadic block-jump shortcut branches (`B1 = h - hPrev`,
`B2 = h - (hPrev + 1)`) model the fixed-prefix setting in which no free window variables lie
strictly below `hPrev` (`∀ k ∈ D, hPrev < k`). This holds at every phase of `K_{16}` and `K_{32}`
(Tables II and IV); on kernels with free variables below `hPrev` (such as `K'_{16}` at phase `4`,
where `3 ∈ D_4` lies below `h_3 = 4`), the unguarded branch would count only a single FHT pass
rather than scaling by the number of distinct prefixes below `hPrev`. -/
@[expose] def wpStep1OpCount {t : ℕ}
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t)) : OpCount :=
  let h := windowHorizon T φ; let D := decodingWindow T φ
  if 0 < φ.1 then
    let hPrev := windowHorizon T ⟨φ.1 - 1, by omega⟩
    if hPrev + 1 < h then
      let B1 := h - hPrev; let q1 := twoAdicVal B1
      let B2 := h - (hPrev + 1); let q2 := twoAdicVal B2
      if B1 = 2 ^ q1 ∧ 0 < q1 ∧ B1 ∣ hPrev ∧ hPrev ∉ D ∧
          ∀ k ∈ Finset.Ico (hPrev + 1) h, k ∈ D then ⟨q1 * B1, 0⟩
      else if B2 = 2 ^ q2 ∧ 0 < q2 ∧ B2 ∣ (hPrev + 1) ∧
          ∀ k ∈ Finset.Ico (hPrev + 1) h, k ∈ D then ⟨2 ^ B2 - 1, 0⟩
      else ⟨B2 * 2 ^ (D.card + 1), 0⟩
    else 0
  else if 0 < h then ⟨h * 2 ^ (D.card + 1), 0⟩ else 0

/-- Step 3 (final-bit path-score update) `(adds, comps)` count for phase `φ` of `T`. -/
@[expose] def wpStep3OpCount {t : ℕ}
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t)) : OpCount :=
  ⟨2 ^ (decodingWindow T φ).card, 0⟩

/-- Step 4 (branch maximum computation) `(adds, comps)` count for phase `φ` of `T`.

As in `wpStep1OpCount`, the FHT / block-jump argmax shortcut branches assume no free window
variables strictly below `hPrev` (`∀ k ∈ D, hPrev < k`), which holds for all phases of `K_{16}`
and `K_{32}` (Tables II and IV) but does not scale for kernels with free bits below `hPrev` (such
as `K'_{16}` at phase `4`, where `3 ∈ D_4` lies below `h_3 = 4`). -/
@[expose] def wpStep4OpCount {t : ℕ}
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t)) : OpCount :=
  let D := decodingWindow T φ; let d := D.card; let h := windowHorizon T φ
  if ∃ h1 : φ.1 + 1 < 2 ^ t, windowHorizon T ⟨φ.1 + 1, h1⟩ = h then ⟨0, 2 ^ (d + 1) - 2⟩
  else if 0 < φ.1 then
    let hPrev := windowHorizon T ⟨φ.1 - 1, by omega⟩
    if h = hPrev + 1 then ⟨0, 2 ^ d - 1⟩
    else if hPrev + 1 < h then
      let B1 := h - hPrev; let q1 := twoAdicVal B1
      let B2 := h - (hPrev + 1); let q2 := twoAdicVal B2
      if B1 = 2 ^ q1 ∧ 0 < q1 ∧ B1 ∣ hPrev ∧ hPrev ∉ D ∧
          ∀ k ∈ Finset.Ico (hPrev + 1) h, k ∈ D then ⟨0, (B1 - 1) + (2 ^ d - 1)⟩
      else if B2 = 2 ^ q2 ∧ 0 < q2 ∧ B2 ∣ (hPrev + 1) ∧
          ∀ k ∈ Finset.Ico (hPrev + 1) h, k ∈ D then ⟨0, 2 ^ d - 1⟩
      else ⟨0, 2 ^ (d + 1) - 2⟩
    else ⟨0, 2 ^ (d + 1) - 2⟩
  else ⟨0, 2 ^ (d + 1) - 2⟩

/-- Full Algorithm 3 active-phase `(adds, comps)` count for phase `φ` of `T`. -/
@[expose] def wpActivePhaseOpCount {t : ℕ}
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t)) : OpCount :=
  if (decodingWindow T φ).Nonempty ∧
      (0 < φ.1 → windowHorizon T φ ≠ windowHorizon T ⟨φ.1 - 1, by omega⟩) then
    wpStep1OpCount T φ + wpStep2CSEOpCount T φ + wpStep3OpCount T φ +
      wpStep4OpCount T φ + ⟨1, 0⟩
  else 0

/-- Complete per-phase `(adds, comps)` schedule for Algorithm 3 on `T`. -/
@[expose] def wpPhaseOpCount {t : ℕ}
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t)) : OpCount :=
  if 0 < φ.1 ∧ windowHorizon T φ = windowHorizon T ⟨φ.1 - 1, by omega⟩ then ⟨1, 0⟩
  else if decodingWindow T φ = ∅ then arikanSCOpCount t φ.1
  else wpActivePhaseOpCount T φ

/-- On constant-horizon tail phases (`0 < φ` and `h_φ = h_{φ - 1}`), `wpPhaseOpCount = ⟨1, 0⟩`. -/
theorem wpPhaseOpCount_of_horizon_eq_prev {t : ℕ}
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t)) (h0 : 0 < φ.1)
    (heq : windowHorizon T φ = windowHorizon T ⟨φ.1 - 1, by omega⟩) :
    wpPhaseOpCount T φ = ⟨1, 0⟩ := by
  rw [wpPhaseOpCount, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0, heq⟩ h]

/-- On empty-window strictly-increasing-horizon phases, `wpPhaseOpCount = arikanSCOpCount`. -/
theorem wpPhaseOpCount_of_empty_window {t : ℕ}
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t))
    (hprev : 0 < φ.1 → windowHorizon T φ ≠ windowHorizon T ⟨φ.1 - 1, by omega⟩)
    (hempty : decodingWindow T φ = ∅) : wpPhaseOpCount T φ = arikanSCOpCount t φ.1 := by
  rw [wpPhaseOpCount, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (hprev h.1),
    ite_eq_left_iff.mpr fun h ↦ absurd hempty h]

/-- On active phases (`D_φ` nonempty and `h_φ ≠ h_{φ - 1}`), `wpPhaseOpCount` sums Steps 1--5. -/
theorem wpPhaseOpCount_of_active {t : ℕ}
    (T : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)) (φ : Fin (2 ^ t))
    (hprev : 0 < φ.1 → windowHorizon T φ ≠ windowHorizon T ⟨φ.1 - 1, by omega⟩)
    (hne : (decodingWindow T φ).Nonempty) :
    wpPhaseOpCount T φ = wpStep1OpCount T φ + wpStep2CSEOpCount T φ +
      wpStep3OpCount T φ + wpStep4OpCount T φ + ⟨1, 0⟩ := by
  rw [wpPhaseOpCount, wpActivePhaseOpCount,
    ite_eq_right_iff.mpr fun h ↦ absurd h.2 (hprev h.1),
    ite_eq_right_iff.mpr fun h ↦ absurd h hne.ne_empty,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hne, hprev⟩ h]

private lemma twoAdicVal_le_three_of_lt16 {h : ℕ} (hpos : 0 < h) (hlt : h < 16) :
    twoAdicVal h ≤ 3 := by
  by_contra hge
  have := Nat.le_of_dvd hpos (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 4 ≤ twoAdicVal h))
    (two_pow_twoAdicVal_dvd h))
  omega

private lemma twoAdicVal_add_16 {h : ℕ} (hpos : 0 < h) (hlt : h < 16) :
    twoAdicVal (16 + h) = twoAdicVal h := by
  have hq3 := twoAdicVal_le_three_of_lt16 hpos hlt
  refine twoAdicVal_eq_of_dvd_not_dvd (by omega)
    (dvd_add (Nat.pow_dvd_pow 2 (by omega : twoAdicVal h ≤ 4)) (two_pow_twoAdicVal_dvd h))
    fun hc ↦ not_two_pow_succ_twoAdicVal_dvd (Nat.ne_of_gt hpos)
      ((Nat.dvd_add_right (Nat.pow_dvd_pow 2 (by omega : twoAdicVal h + 1 ≤ 4))).mp hc)

/-- General `(t = 5)` vs `(t = 4)` Step 2 CSE operation-count invariance. -/
theorem wpStep2CSEOpCount_eq_five_four
    (T₃₂ : Matrix (Fin (2 ^ 5)) (Fin (2 ^ 5)) (ZMod 2)) (φ₃₂ : Fin (2 ^ 5))
    (T₁₆ : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) (ZMod 2)) (φ₁₆ : Fin (2 ^ 4))
    (hpos : 0 < windowHorizon T₁₆ φ₁₆) (hlt : windowHorizon T₁₆ φ₁₆ < 16)
    (hhor : windowHorizon T₃₂ φ₃₂ = windowHorizon T₁₆ φ₁₆ ∨
      windowHorizon T₃₂ φ₃₂ = 16 + windowHorizon T₁₆ φ₁₆)
    (hcard : ∀ lay : Fin 5,
      (getCSEPairs 5 (windowHorizon T₃₂ φ₃₂) (wpCandidatePrefixes T₃₂ φ₃₂ 0)
        ⟨lay.1 + 1, by omega⟩).card =
      (getCSEPairs 4 (windowHorizon T₁₆ φ₁₆) (wpCandidatePrefixes T₁₆ φ₁₆ 0) lay).card) :
    wpStep2CSEOpCount T₃₂ φ₃₂ = wpStep2CSEOpCount T₁₆ φ₁₆ := by
  set h₃₂ := windowHorizon T₃₂ φ₃₂; set h₁₆ := windowHorizon T₁₆ φ₁₆
  have hle3 : twoAdicVal h₁₆ ≤ 3 := twoAdicVal_le_three_of_lt16 hpos hlt
  have hval : twoAdicVal h₃₂ = twoAdicVal h₁₆ := by
    rcases hhor with heq | heq <;> [rw [heq]; rw [heq, twoAdicVal_add_16 hpos hlt]]
  dsimp only [wpStep2CSEOpCount]; symm
  refine Finset.sum_bij
    (fun lay _ ↦ ⟨lay.1 + 1, Finset.mem_Icc.mpr
      ⟨le_trans (by change 5 - twoAdicVal h₃₂ ≤ (4 - twoAdicVal h₁₆) + 1; rw [hval]; omega)
        (Nat.add_le_add_right (show 4 - twoAdicVal h₁₆ ≤ lay.1 from (Finset.mem_Icc.mp lay.2).1)
          1), Nat.succ_le_succ (Finset.mem_Icc.mp lay.2).2⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Nat.succ.inj (congrArg Subtype.val h)))
    (fun b _ ↦ ⟨⟨b.1 - 1, Finset.mem_Icc.mpr
      ⟨le_trans (by change 4 - twoAdicVal h₁₆ ≤ (5 - twoAdicVal h₃₂) - 1; rw [hval]; omega)
        (Nat.sub_le_sub_right (Finset.mem_Icc.mp b.2).1 1),
        Nat.sub_le_sub_right (Finset.mem_Icc.mp b.2).2 1⟩⟩,
      Finset.mem_attach _ _, Subtype.ext (by
        have hlo : 1 ≤ b.1 := le_trans (by change 1 ≤ 5 - twoAdicVal h₃₂; rw [hval]; omega)
          (Finset.mem_Icc.mp b.2).1
        dsimp; omega)⟩)
    fun lay _ ↦ ?_
  have hlo : 1 ≤ lay.1 :=
    le_trans (by omega : 1 ≤ 4 - twoAdicVal h₁₆) (Finset.mem_Icc.mp lay.2).1
  have hhi : lay.1 ≤ 4 := (Finset.mem_Icc.mp lay.2).2
  have hc := hcard ⟨lay.1, Nat.lt_succ_of_le hhi⟩
  have hpar : (h₃₂ / 2 ^ (5 - (lay.1 + 1))) % 2 = (h₁₆ / 2 ^ (4 - lay.1)) % 2 := by
    rw [show 5 - (lay.1 + 1) = 4 - lay.1 by omega]; rcases hhor with heq | heq
    · rw [heq]
    · obtain ⟨m, hm⟩ : 2 * 2 ^ (4 - lay.1) ∣ 16 := by
        rw [← pow_succ']
        exact show 2 ^ (4 - lay.1 + 1) ∣ 2 ^ 4 from Nat.pow_dvd_pow 2 (by omega)
      rw [heq, hm, show 2 * 2 ^ (4 - lay.1) * m = 2 ^ (4 - lay.1) * (2 * m) by ring,
        Nat.mul_add_div Nat.one_le_two_pow, Nat.mul_add_mod]
  change (if (h₁₆ / 2 ^ (4 - lay.1)) % 2 = 0 then (⟨0, _⟩ : OpCount) else ⟨_, 0⟩) =
    if (h₃₂ / 2 ^ (5 - (lay.1 + 1))) % 2 = 0 then (⟨0, _⟩ : OpCount) else ⟨_, 0⟩
  rw [hpar]; split_ifs
  · exact congrArg (OpCount.mk 0) hc.symm
  · exact congrArg (OpCount.mk · 0) hc.symm

/-! ### 3. General CSE-Cardinality Invariance and +16-Shift Theorems -/

private lemma card_getCSEPairs_castHorizon {t h₁ h₂ : ℕ} (hh : h₁ = h₂)
    (Z₁ : Finset (Fin h₁ → ZMod 2)) (Z₂ : Finset (Fin h₂ → ZMod 2))
    (hZ : ∀ v : Fin h₂ → ZMod 2, v ∈ Z₂ ↔ (fun k : Fin h₁ ↦ v ⟨k.1, hh ▸ k.2⟩) ∈ Z₁)
    (lay : Fin (t + 1)) : (getCSEPairs t h₁ Z₁ lay).card = (getCSEPairs t h₂ Z₂ lay).card := by
  subst hh; congr 1; congr 1; ext v; exact (hZ v).symm

private lemma div_two_pow_le_two_pow {t lay h : ℕ} (hlay : lay ≤ t) (hh : h ≤ 2 ^ t) :
    h / 2 ^ (t - lay) ≤ 2 ^ lay := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.one_le_two_pow (n := t - lay))
  calc 2 ^ (t - lay) * (h / 2 ^ (t - lay)) ≤ h := Nat.mul_div_le _ _
    _ ≤ 2 ^ t := hh
    _ = 2 ^ (t - lay) * 2 ^ lay := by rw [← pow_add, Nat.sub_add_cancel hlay]

private lemma cseBlock_add_lt_h {h M : ℕ} (i : Fin (h / M)) (k : Fin M) : M * i.1 + k.1 < h := by
  have hk := k.isLt; have h1 : M * (i.1 + 1) ≤ M * (h / M) := Nat.mul_le_mul_left _ i.isLt
  have h2 := Nat.mul_div_le h M; rw [Nat.mul_add, mul_one] at h1; omega

private lemma csePartialSum_congr_t {t₁ t₂ lay₁ lay₂ h : ℕ}
    (hl₁ : lay₁ ≤ t₁) (hl₂ : lay₂ ≤ t₂) (hh₁ : h ≤ 2 ^ t₁) (hh₂ : h ≤ 2 ^ t₂)
    (hsub : t₁ - lay₁ = t₂ - lay₂) (v : Fin h → ZMod 2)
    (β₁ : Fin (2 ^ (t₁ - lay₁))) (β₂ : Fin (2 ^ (t₂ - lay₂))) (hβ : β₁.1 = β₂.1)
    (i₁ : Fin (h / 2 ^ (t₁ - lay₁))) (i₂ : Fin (h / 2 ^ (t₂ - lay₂))) (hi : i₁.1 = i₂.1) :
    csePartialSum t₁ lay₁ (h / 2 ^ (t₁ - lay₁)) (padWord t₁ h v) β₁ i₁ =
      csePartialSum t₂ lay₂ (h / 2 ^ (t₂ - lay₂)) (padWord t₂ h v) β₂ i₂ := by
  rw [csePartialSum_apply hl₁ (div_two_pow_le_two_pow hl₁ hh₁),
    csePartialSum_apply hl₂ (div_two_pow_le_two_pow hl₂ hh₂)]
  simp only [Matrix.vecMul, dotProduct, padWord_apply, cseBlock_add_lt_h, ↓reduceDIte]
  have hm : ∀ (m₁ m₂ : ℕ) (_ : m₁ = m₂) (a₁ : Fin (2 ^ m₁)) (a₂ : Fin (2 ^ m₂)) (_ : a₁.1 = a₂.1)
      (j₁ : Fin (h / 2 ^ m₁)) (j₂ : Fin (h / 2 ^ m₂)) (_ : j₁.1 = j₂.1)
      (h₁ : ∀ k : Fin (2 ^ m₁), 2 ^ m₁ * j₁.1 + k.1 < h)
      (h₂ : ∀ k : Fin (2 ^ m₂), 2 ^ m₂ * j₂.1 + k.1 < h),
      (∑ k : Fin (2 ^ m₁), v ⟨2 ^ m₁ * j₁.1 + k.1, h₁ k⟩ * polarTransformMatrix m₁ k a₁) =
        ∑ k : Fin (2 ^ m₂), v ⟨2 ^ m₂ * j₂.1 + k.1, h₂ k⟩ * polarTransformMatrix m₂ k a₂ := by
    rintro m₁ _ rfl a₁ a₂ ha j₁ j₂ hj _ _; obtain rfl := Fin.ext ha; obtain rfl := Fin.ext hj; rfl
  exact hm _ _ hsub β₁ β₂ hβ i₁ i₂ hi _ _

/-- Lifting layer `lay : Fin 5` at `t = 4` to `lay + 1 : Fin 6` at `t = 5` preserves
`getCSEPairs` cardinality for `h ≤ 2 ^ 4`. -/
theorem card_getCSEPairs_lift5_eq (h : ℕ) (hh : h ≤ 2 ^ 4)
    (Z : Finset (Fin h → ZMod 2)) (lay : Fin 5) :
    (getCSEPairs 5 h Z ⟨lay.1 + 1, by omega⟩).card = (getCSEPairs 4 h Z lay).card := by
  have hh5 : h ≤ 2 ^ 5 := le_trans hh (by decide)
  have hsub : 5 - (lay.1 + 1) = 4 - lay.1 := by omega
  have hdiv : h / 2 ^ (5 - (lay.1 + 1)) = h / 2 ^ (4 - lay.1) := congrArg (h / 2 ^ ·) hsub
  have hpow : 2 ^ (5 - (lay.1 + 1)) = 2 ^ (4 - lay.1) := congrArg (2 ^ ·) hsub
  let e : CSEPair 5 h (lay.1 + 1) ≃ CSEPair 4 h lay.1 :=
    { toFun := fun p ↦ ⟨fun i ↦ p.partialVec ⟨i.1, Nat.lt_of_lt_of_eq i.2 hdiv.symm⟩,
        ⟨p.strideOffset.1, Nat.lt_of_lt_of_eq p.strideOffset.2 hpow⟩⟩
      invFun := fun q ↦ ⟨fun i ↦ q.partialVec ⟨i.1, Nat.lt_of_lt_of_eq i.2 hdiv⟩,
        ⟨q.strideOffset.1, Nat.lt_of_lt_of_eq q.strideOffset.2 hpow.symm⟩⟩
      left_inv := fun _ ↦ CSEPair.ext rfl (Fin.ext rfl)
      right_inv := fun _ ↦ CSEPair.ext rfl (Fin.ext rfl) }
  have himg : (getCSEPairs 5 h Z ⟨lay.1 + 1, by omega⟩).map e.toEmbedding =
      getCSEPairs 4 h Z lay := by
    ext q; rw [Finset.mem_map, mem_getCSEPairs_iff hh Z lay q]; constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨v, hv, hpv⟩ := (mem_getCSEPairs_iff hh5 Z ⟨lay.1 + 1, by omega⟩ p).mp hp
      refine ⟨v, hv, funext fun i ↦ ?_⟩
      change p.partialVec ⟨i.1, Nat.lt_of_lt_of_eq i.2 hdiv.symm⟩ = _
      rw [hpv]; exact csePartialSum_congr_t (by omega) (by omega) hh5 hh hsub v p.strideOffset
        ⟨p.strideOffset.1, Nat.lt_of_lt_of_eq p.strideOffset.2 hpow⟩ rfl _ i rfl
    · rintro ⟨v, hv, hqv⟩
      refine ⟨e.symm q, (mem_getCSEPairs_iff hh5 Z ⟨lay.1 + 1, by omega⟩ _).mpr
        ⟨v, hv, funext fun i ↦ ?_⟩, e.apply_symm_apply q⟩
      change q.partialVec ⟨i.1, Nat.lt_of_lt_of_eq i.2 hdiv⟩ = _; rw [hqv]
      exact (csePartialSum_congr_t (by omega) (by omega) hh5 hh hsub v
        ⟨q.strideOffset.1, Nat.lt_of_lt_of_eq q.strideOffset.2 hpow.symm⟩
        q.strideOffset rfl i _ rfl).symm
  rw [← himg, Finset.card_map]

/-- Prefix-restriction invariance of `getCSEPairs` cardinality onto coordinates `< m`. -/
theorem card_getCSEPairs_eq_of_prefix_restrict {t h m : ℕ} (hh : h ≤ 2 ^ t)
    (lay : Fin (t + 1)) (hm : 2 ^ (t - lay.1) * (h / 2 ^ (t - lay.1)) ≤ m)
    (Z₁ Z₂ : Finset (Fin h → ZMod 2))
    (h12 : ∀ v ∈ Z₁, ∃ w ∈ Z₂, ∀ k : Fin h, k.1 < m → v k = w k)
    (h21 : ∀ w ∈ Z₂, ∃ v ∈ Z₁, ∀ k : Fin h, k.1 < m → v k = w k) :
    (getCSEPairs t h Z₁ lay).card = (getCSEPairs t h Z₂ lay).card := by
  have hlay : lay.1 ≤ t := Nat.lt_succ_iff.mp lay.isLt
  have hcs : ∀ v w : Fin h → ZMod 2, (∀ k : Fin h, k.1 < m → v k = w k) →
      ∀ β : Fin (2 ^ (t - lay.1)),
        csePartialSum t lay.1 (h / 2 ^ (t - lay.1)) (padWord t h v) β =
          csePartialSum t lay.1 (h / 2 ^ (t - lay.1)) (padWord t h w) β := fun v w hvw β ↦ by
    ext i; rw [csePartialSum_apply hlay (div_two_pow_le_two_pow hlay hh),
      csePartialSum_apply hlay (div_two_pow_le_two_pow hlay hh)]; congr 1; funext k
    have h1 : 2 ^ (t - lay.1) * (i.1 + 1) ≤ 2 ^ (t - lay.1) * (h / 2 ^ (t - lay.1)) :=
      Nat.mul_le_mul_left _ i.isLt
    have hlt_m : 2 ^ (t - lay.1) * i.1 + k.1 < m := by
      have := k.isLt; rw [Nat.mul_add, mul_one] at h1; omega
    simp only [padWord_apply, cseBlock_add_lt_h i k, ↓reduceDIte]
    exact hvw ⟨2 ^ (t - lay.1) * i.1 + k.1, cseBlock_add_lt_h i k⟩ hlt_m
  congr 1; ext p; rw [mem_getCSEPairs_iff hh Z₁ lay p, mem_getCSEPairs_iff hh Z₂ lay p]; constructor
  · rintro ⟨v, hv, hp⟩; obtain ⟨w, hw, hvw⟩ := h12 v hv; exact ⟨w, hw, hp.trans (hcs v w hvw _)⟩
  · rintro ⟨w, hw, hp⟩; obtain ⟨v, hv, hvw⟩ := h21 w hw
    exact ⟨v, hv, hp.trans (hcs v w hvw _).symm⟩

private lemma shift16_mul_eq (lay : Fin 5) : 2 ^ (5 - (lay.1 + 1)) * 2 ^ lay.1 = 16 := by
  rw [← pow_add, show 5 - (lay.1 + 1) + lay.1 = 4 by omega]; norm_num

private lemma shift16_div_eq (h : ℕ) (lay : Fin 5) :
    (16 + h) / 2 ^ (5 - (lay.1 + 1)) = 2 ^ lay.1 + h / 2 ^ (5 - (lay.1 + 1)) := by
  conv_lhs => rw [← shift16_mul_eq lay]; exact Nat.mul_add_div Nat.one_le_two_pow (2 ^ lay.1) h

private lemma csePartialSum_shift16_lt {h : ℕ} (hh : h < 16) (lay : Fin 5)
    {v : Fin (16 + h) → ZMod 2} (hv : ∀ k : Fin (16 + h), k.1 < 16 → v k = 0)
    (β : Fin (2 ^ (5 - (lay.1 + 1)))) (i : Fin ((16 + h) / 2 ^ (5 - (lay.1 + 1))))
    (hi : i.1 < 2 ^ lay.1) :
    csePartialSum 5 (lay.1 + 1) ((16 + h) / 2 ^ (5 - (lay.1 + 1))) (padWord 5 (16 + h) v) β i =
      0 := by
  let M := 2 ^ (5 - (lay.1 + 1))
  rw [csePartialSum_apply (by omega) (div_two_pow_le_two_pow (by omega) (by omega)),
    Matrix.vecMul, dotProduct]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk := k.isLt; have h1 : M * (i.1 + 1) ≤ M * 2 ^ lay.1 := Nat.mul_le_mul_left M hi
  rw [Nat.mul_add, mul_one, shift16_mul_eq lay] at h1
  have hlt16 : M * i.1 + k.1 < 16 := by omega
  have hlt_len : M * i.1 + k.1 < 16 + h := by omega
  change padWord 5 (16 + h) v ⟨M * i.1 + k.1, by omega⟩ * _ = 0
  simp only [padWord_apply, hlt_len, ↓reduceDIte, hv ⟨M * i.1 + k.1, hlt_len⟩ hlt16, zero_mul]

private lemma csePartialSum_shift16_ge {h : ℕ} (hh : h < 16) (lay : Fin 5)
    (v : Fin (16 + h) → ZMod 2) (β : Fin (2 ^ (5 - (lay.1 + 1))))
    (i : Fin ((16 + h) / 2 ^ (5 - (lay.1 + 1)))) (hi : 2 ^ lay.1 ≤ i.1) :
    let q := 2 ^ lay.1; let M := 2 ^ (5 - (lay.1 + 1))
    let w : Fin h → ZMod 2 := fun k ↦ v ⟨16 + k.1, by omega⟩
    csePartialSum 5 (lay.1 + 1) ((16 + h) / M) (padWord 5 (16 + h) v) β i =
      csePartialSum 5 (lay.1 + 1) (h / M) (padWord 5 h w) β
        ⟨i.1 - q, by
          dsimp only [q, M]
          have hi' := lt_of_lt_of_eq i.isLt (shift16_div_eq h lay)
          omega⟩ := by
  intro q M w
  rw [csePartialSum_apply (by omega) (div_two_pow_le_two_pow (by omega) (by omega)),
    csePartialSum_apply (by omega) (div_two_pow_le_two_pow (by omega) (by omega))]
  congr 1; funext k
  have hlt_h := cseBlock_add_lt_h (⟨i.1 - q, by
    have hi' : i.1 < q + h / M := lt_of_lt_of_eq i.isLt (shift16_div_eq h lay); omega⟩ :
    Fin (h / M)) k
  have hlt_len : M * i.1 + k.1 < 16 + h := by
    have hk := k.isLt; have h1 : M * (i.1 + 1) ≤ M * ((16 + h) / M) := Nat.mul_le_mul_left M i.isLt
    have h2 := Nat.mul_div_le (16 + h) M; rw [Nat.mul_add, mul_one] at h1; omega
  have hidx_eq : M * i.1 + k.1 = 16 + (M * (i.1 - q) + k.1) := by
    rw [show M * i.1 = M * q + M * (i.1 - q) by rw [← Nat.mul_add, Nat.add_sub_cancel' hi],
      shift16_mul_eq lay]; ring
  rw [padWord_apply, padWord_apply, dite_eq_left hlt_len, dite_eq_left hlt_h]
  exact congrArg v (Fin.ext hidx_eq)

private lemma card_getCSEPairs_const_zero {t h : ℕ} (hh : h ≤ 2 ^ t)
    {Z : Finset (Fin h → ZMod 2)} (hne : Z.Nonempty) (lay : Fin (t + 1))
    (hz : ∀ v ∈ Z, ∀ β : Fin (2 ^ (t - lay.1)),
      csePartialSum t lay.1 (h / 2 ^ (t - lay.1)) (padWord t h v) β = 0) :
    (getCSEPairs t h Z lay).card = 2 ^ (t - lay.1) := by
  obtain ⟨v₀, hv₀⟩ := hne
  have heq : getCSEPairs t h Z lay = Finset.univ.image (fun β ↦ ⟨0, β⟩) := by
    ext p; rw [mem_getCSEPairs_iff hh Z lay p, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]; constructor
    · rintro ⟨v, hv, hp⟩; exact ⟨p.strideOffset, CSEPair.ext (hp.trans (hz v hv _)).symm rfl⟩
    · rintro ⟨β, rfl⟩; exact ⟨v₀, hv₀, (hz v₀ hv₀ β).symm⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg CSEPair.strideOffset h)]; simp

/-- `+16`-shift invariance of CSE pair counts across all layers `lay : Fin 5`. -/
theorem card_getCSEPairs_shift16_eq {h : ℕ} (hh : h < 16)
    (Z₁ : Finset (Fin (16 + h) → ZMod 2)) (Z₂ : Finset (Fin h → ZMod 2))
    (hne : Z₁.Nonempty) (hzero : ∀ v ∈ Z₁, ∀ k : Fin (16 + h), k.1 < 16 → v k = 0)
    (himg : Z₁.image (fun v k ↦ v ⟨16 + k.1, by omega⟩) = Z₂) (lay : Fin 5) :
    (getCSEPairs 5 (16 + h) Z₁ ⟨lay.1 + 1, by omega⟩).card =
      (getCSEPairs 5 h Z₂ ⟨lay.1 + 1, by omega⟩).card := by
  have hh5 : 16 + h ≤ 2 ^ 5 := by omega
  have hhh5 : h ≤ 2 ^ 5 := by omega
  let M := 2 ^ (5 - (lay.1 + 1)); let q := 2 ^ lay.1; have hdiv := shift16_div_eq h lay
  have hbd : ∀ i : Fin (h / M), q + i.1 < (16 + h) / M :=
    fun i ↦ lt_of_lt_of_eq (Nat.add_lt_add_left i.isLt q) hdiv.symm
  by_cases hlay0 : lay.1 = 0
  · have hM16 : M = 16 := by dsimp [M]; rw [hlay0]; decide
    have hq1 : q = 1 := by dsimp [q]; rw [hlay0]; decide
    have hdiv2 : h / M = 0 := hM16 ▸ Nat.div_eq_of_lt hh
    have hdiv1 : (16 + h) / M = 1 := by rw [hdiv]; change q + h / M = 1; rw [hq1, hdiv2]
    rw [card_getCSEPairs_const_zero hh5 hne _ (fun v hv β ↦ funext fun i ↦
        csePartialSum_shift16_lt hh lay (hzero v hv) β i
          (by have := lt_of_lt_of_eq i.isLt hdiv1; change _ < q; rw [hq1]; exact this)),
      card_getCSEPairs_const_zero hhh5 (himg ▸ hne.image _) _ (fun _ _ _ ↦ funext fun i ↦ by
        have := lt_of_lt_of_eq i.isLt hdiv2; omega)]
  · refine Finset.card_bij (fun p _ ↦ ⟨fun i ↦ p.partialVec ⟨q + i.1, hbd i⟩, p.strideOffset⟩)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun r hr ↦ ?_)
    · obtain ⟨v, hv, hpv⟩ := (mem_getCSEPairs_iff hh5 Z₁ ⟨lay.1 + 1, by omega⟩ p).mp hp
      refine (mem_getCSEPairs_iff hhh5 Z₂ ⟨lay.1 + 1, by omega⟩ _).mpr ⟨fun k ↦ v ⟨16 +
        k.1, by omega⟩,
        himg ▸ Finset.mem_image_of_mem _ hv, funext fun i ↦ ?_⟩
      change p.partialVec ⟨q + i.1, _⟩ = _
      rw [hpv, csePartialSum_shift16_ge hh lay v p.strideOffset ⟨q + i.1, hbd i⟩
        (Nat.le_add_right q i.1)]
      congr 1; exact Fin.ext (by dsimp; omega)
    · obtain ⟨v₁, hv₁, hpv₁⟩ := (mem_getCSEPairs_iff hh5 Z₁ ⟨lay.1 + 1, by omega⟩ p₁).mp hp₁
      obtain ⟨v₂, hv₂, hpv₂⟩ := (mem_getCSEPairs_iff hh5 Z₁ ⟨lay.1 + 1, by omega⟩ p₂).mp hp₂
      refine CSEPair.ext (funext fun i ↦ ?_) (CSEPair.mk.inj heq).2
      rcases lt_or_ge i.1 q with hiq | hiq
      · rw [hpv₁, hpv₂, csePartialSum_shift16_lt hh lay (hzero v₁ hv₁) p₁.strideOffset i hiq,
          csePartialSum_shift16_lt hh lay (hzero v₂ hv₂) p₂.strideOffset i hiq]
      · have hi' := lt_of_lt_of_eq i.isLt hdiv
        have hisub : i.1 - q < h / M := by dsimp [q, M] at hi' ⊢; omega
        have hcongr := congrFun (CSEPair.mk.inj heq).1 ⟨i.1 - q, hisub⟩
        dsimp at hcongr; rwa [show (⟨q + (i.1 - q), hbd ⟨i.1 - q, hisub⟩⟩ :
          Fin ((16 + h) / M)) = i from Fin.ext (Nat.add_sub_cancel' hiq)] at hcongr
    · obtain ⟨w, hw, hrw⟩ := (mem_getCSEPairs_iff hhh5 Z₂ ⟨lay.1 + 1, by omega⟩ r).mp hr
      rw [← himg, Finset.mem_image] at hw; obtain ⟨v, hv, rfl⟩ := hw
      let p : CSEPair 5 (16 + h) (lay.1 + 1) :=
        ⟨csePartialSum 5 (lay.1 + 1) ((16 + h) / M) (padWord 5 (16 + h) v) r.strideOffset,
          r.strideOffset⟩
      refine ⟨p, (mem_getCSEPairs_iff hh5 Z₁ ⟨lay.1 + 1, by omega⟩ p).mpr ⟨v, hv, rfl⟩,
        CSEPair.ext (funext fun i ↦ ?_) rfl⟩
      change p.partialVec ⟨q + i.1, _⟩ = r.partialVec i; dsimp only [p]
      rw [csePartialSum_shift16_ge hh lay v r.strideOffset ⟨q + i.1, hbd i⟩
        (Nat.le_add_right q i.1), hrw]
      congr 1; exact Fin.ext (by dsimp; omega)

/-! ### 4. K_{32} Phases 5..10 and 21..26 CSE and Step 2 Isomorphisms -/

private lemma transMat16_hor (φ : Fin 16) : windowHorizon transMat16 φ = (table16Spec φ).2.1 :=
  congrArg (·.2.1) (kernel16_table_spec φ)

private lemma transMat32_hor (φ : Fin 32) : windowHorizon transMat32 φ = (table32Spec φ).2.1 :=
  congrArg (·.2.1) (kernel32_table_spec φ)

private lemma wpPath_sum_eq_vecMul {l h : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (hh : h + 1 ≤ l) (w : Fin (h + 1) → ZMod 2) (ψ : Fin l) :
    (∑ s : Fin (h + 1), w s * T ⟨s.1, Nat.lt_of_lt_of_le s.2 hh⟩ ψ) =
      ((fun s : Fin l ↦ if hs : s.1 < h + 1 then w ⟨s.1, hs⟩ else 0) ᵥ* T) ψ := by
  let wExt : Fin l → ZMod 2 := fun s ↦ if hs : s.1 < h + 1 then w ⟨s.1, hs⟩ else 0
  have hsub : ∀ s ∈ (Finset.univ : Finset (Fin l)),
      s ∉ Finset.univ.image (fun t : Fin (h + 1) ↦ ⟨t.1, Nat.lt_of_lt_of_le t.2 hh⟩) →
      wExt s * T s ψ = 0 := fun s _ hs ↦ by
    have hge : h + 1 ≤ s.1 := by_contra fun hlt ↦
      hs (Finset.mem_image.mpr ⟨⟨s.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp only [wExt, not_lt.mpr hge, ↓reduceDIte, zero_mul]
  rw [Matrix.vecMul, dotProduct, ← Finset.sum_subset (Finset.subset_univ _) hsub,
    Finset.sum_image (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))]
  exact Finset.sum_congr rfl fun s _ ↦ by simp only [wExt, s.2, ↓reduceDIte]

private def mkPref7 (c : ZMod 2) (x : Fin 3 → ZMod 2) (k : Fin 10) : ZMod 2 :=
  if k.1 = 5 then x 0 else if k.1 = 6 then x 1
  else if k.1 = 7 then x 2 else if k.1 = 9 then c * x 0 + x 1 else 0

private lemma sum_fin11_transMat16 (w : Fin 11 → ZMod 2) (ψ : Fin 16) (hψ : ψ.1 < 10) :
    (∑ s : Fin 11, w s * transMat16 ⟨s.1, by omega⟩ ψ) =
      match ψ.1 with
      | 0 => w 0 | 1 => w 1 | 2 => w 2 | 3 => w 3 | 4 => w 4
      | 5 => w 8 | 6 => w 6 + w 9 | 7 => w 5 + w 6 + w 10 | 8 => w 5 | _ => w 6 := by
  rw [wpPath_sum_eq_vecMul transMat16 (by decide : 10 + 1 ≤ 16) w ψ, vecMul_transMat16_apply]
  fin_cases ψ <;> dsimp only at hψ <;> first | omega | rfl

private lemma sum_fin11_transMat32 (w : Fin 11 → ZMod 2) (ψ : Fin 32) (hψ : ψ.1 < 10) :
    (∑ s : Fin 11, w s * transMat32 ⟨s.1, by omega⟩ ψ) =
      match ψ.1 with
      | 0 => w 0 | 1 => w 1 | 2 => w 2 | 3 => w 3 | 4 => w 4
      | 5 => w 8 | 6 => w 5 + w 6 + w 9 | 7 => w 5 + w 10 | 8 => w 5 | _ => w 6 := by
  rw [wpPath_sum_eq_vecMul transMat32 (by decide : 10 + 1 ≤ 32) w ψ, vecMul_transMat32_apply]
  fin_cases ψ <;> dsimp only at hψ <;> first | omega | rfl

private lemma cast_sum_fin11 {l h : ℕ} (hh : h = 10) (hl : 11 ≤ l)
    (T : Matrix (Fin l) (Fin l) (ZMod 2)) (w : Fin 11 → ZMod 2) (ψ : Fin l) :
    (∑ s : Fin (h + 1), w ⟨s.1, by omega⟩ * T ⟨s.1, by omega⟩ ψ) =
      ∑ s : Fin 11, w s * T ⟨s.1, by omega⟩ ψ := by subst hh; rfl

private lemma wpCandidatePrefixes_phase7_8_gen {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    (hl : 11 ≤ l) (φ : Fin l) (hφ : φ.1 = 7 ∨ φ.1 = 8) (hhor : windowHorizon T φ = 10)
    (c : ZMod 2)
    (hT : ∀ (w : Fin 11 → ZMod 2) (ψ : Fin l), ψ.1 < 8 →
      (∑ s : Fin 11, w s * T ⟨s.1, by omega⟩ ψ) =
        match ψ.1 with
        | 0 => w 0 | 1 => w 1 | 2 => w 2 | 3 => w 3 | 4 => w 4
        | 5 => w 8 | 6 => c * w 5 + w 6 + w 9 | _ => w 5 + (1 - c) * w 6 + w 10) :
    ∀ v : Fin 10 → ZMod 2, v ∈ Finset.univ.image (mkPref7 c) ↔
      (fun k : Fin (windowHorizon T φ) ↦ v ⟨k.1, hhor ▸ k.2⟩) ∈ wpCandidatePrefixes T φ 0 := by
  intro v; constructor
  · intro hv; rw [Finset.mem_image] at hv
    obtain ⟨x, -, rfl⟩ := hv
    rw [mem_wpCandidatePrefixes_iff]
    let w11 : Fin 11 → ZMod 2 :=
      fun s ↦ if hs : s.1 < 10 then mkPref7 c x ⟨s.1, hs⟩ else (1 - c) * x 1 + x 0
    refine ⟨fun s ↦ w11 ⟨s.1, Nat.lt_of_lt_of_eq s.2 (congrArg (· + 1) hhor)⟩, ?_,
      funext fun k ↦ by simp [w11, show k.1 < 10 from Nat.lt_of_lt_of_eq k.2 hhor]⟩
    rw [mem_wpPathFinset_iff]; intro ψ hψ
    have hψ8 : ψ.1 < 8 := by rcases hφ with h | h <;> omega
    change _ = (0 : ZMod 2); rw [cast_sum_fin11 hhor hl T w11, hT _ ψ hψ8]
    have h6 : ∀ c a b : ZMod 2, c * a + b + (c * a + b) = 0 := by decide
    have h7 : ∀ c a b : ZMod 2, a + (1 - c) * b + ((1 - c) * b + a) = 0 := by decide
    rcases (by omega : ψ.1 = 0 ∨ ψ.1 = 1 ∨ ψ.1 = 2 ∨ ψ.1 = 3 ∨ ψ.1 = 4 ∨ ψ.1 = 5 ∨ ψ.1 = 6 ∨
      ψ.1 = 7) with h | h | h | h | h | h | h | h <;> simp [h, w11, mkPref7, h6, h7]
  · intro hv; obtain ⟨w, hw, hw_eq⟩ := (mem_wpCandidatePrefixes_iff _ _ _ _).mp hv
    rw [mem_wpPathFinset_iff] at hw
    let w11 : Fin 11 → ZMod 2 :=
      fun s ↦ w ⟨s.1, Nat.lt_of_lt_of_eq s.2 (congrArg (· + 1) hhor.symm)⟩
    let g := fun ψ : Fin 7 ↦ (hT w11 ⟨ψ.1, by omega⟩ (lt_trans ψ.2 (by decide))).symm.trans
      ((cast_sum_fin11 hhor hl T w11 ⟨ψ.1, by omega⟩).symm.trans
        (hw ⟨ψ.1, by omega⟩ (by dsimp only; rcases hφ with h | h <;> omega)))
    have h0 : w11 0 = 0 := g 0; have h1 : w11 1 = 0 := g 1; have h2 : w11 2 = 0 := g 2
    have h3 : w11 3 = 0 := g 3; have h4 : w11 4 = 0 := g 4; have h8 : w11 8 = 0 := g 5
    have h9 : w11 9 = c * w11 5 + w11 6 :=
      (by decide : ∀ u v d : ZMod 2, u + v + d = 0 → d = u + v) _ _ _ (g 6)
    refine Finset.mem_image.mpr ⟨![w11 5, w11 6, w11 7], Finset.mem_univ _, funext fun j ↦ ?_⟩
    have hj : w11 ⟨j.1, by omega⟩ = v j := (congrArg w (Fin.ext rfl)).trans
      ((congrFun hw_eq ⟨j.1, hhor.symm ▸ j.2⟩).trans (congrArg v (Fin.ext rfl)))
    rw [← hj]; fin_cases j <;> simp [mkPref7, h0, h1, h2, h3, h4, h8, h9]

private lemma getCSEPairs_phase7_card_param (c : ZMod 2) :
    (getCSEPairs 4 10 (Finset.univ.image (mkPref7 c)) ⟨3, by decide⟩).card = 16 := by
  have hsum : ∀ (a : Fin 3 → ZMod 2) (b : Fin 2) (i : Fin (10 / 2 ^ (4 - 3))),
      csePartialSum 4 3 (10 / 2 ^ (4 - 3)) (padWord 4 10 (mkPref7 c a)) b i =
        padWord 4 10 (mkPref7 c a) ⟨2 * i.1, by omega⟩ * polarTransformMatrix 1 0 b +
        padWord 4 10 (mkPref7 c a) ⟨2 * i.1 + 1, by omega⟩ * polarTransformMatrix 1 1 b :=
    fun a b i ↦ by
      rw [csePartialSum_apply (by decide) (by decide), Matrix.vecMul, dotProduct]
      change ∑ k : Fin 2, _ = _; rw [Fin.sum_univ_two]; rfl
  have hc : ∀ (a : Fin 3 → ZMod 2) (b : Fin 2),
      csePartialSum 4 3 (10 / 2 ^ (4 - 3)) (padWord 4 10 (mkPref7 c a)) b ⟨2, by decide⟩ = a 0 ∧
      csePartialSum 4 3 (10 / 2 ^ (4 - 3)) (padWord 4 10 (mkPref7 c a)) b ⟨3, by decide⟩ =
        (if b = 0 then a 1 + a 2 else a 2) ∧
      csePartialSum 4 3 (10 / 2 ^ (4 - 3)) (padWord 4 10 (mkPref7 c a)) b ⟨4, by decide⟩ =
        c * a 0 + a 1 := fun a b ↦ by
    simp only [hsum, padWord_apply, mkPref7, polarTransformMatrix_one_eq_arikanKernel,
      arikanKernel_apply]; fin_cases b <;> simp
  let φP : (Fin 3 → ZMod 2) × Fin 2 → CSEPair 4 10 3 := fun p ↦
    ⟨csePartialSum 4 3 (10 / 2 ^ (4 - 3)) (padWord 4 10 (mkPref7 c p.1)) p.2, p.2⟩
  have himg : getCSEPairs 4 10 (Finset.univ.image (mkPref7 c)) ⟨3, by decide⟩ =
      Finset.univ.image φP := by
    ext q; rw [mem_getCSEPairs_iff (by decide), Finset.mem_image]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨v, ⟨x, rfl⟩, hq⟩; exact ⟨(x, q.strideOffset), CSEPair.ext hq.symm rfl⟩
    · rintro ⟨⟨x, β⟩, rfl⟩; exact ⟨mkPref7 c x, ⟨x, rfl⟩, rfl⟩
  have hinj : Function.Injective φP := by
    rintro ⟨x, β⟩ ⟨y, γ⟩ heq; obtain rfl : β = γ := congrArg CSEPair.strideOffset heq
    have hv := congrArg CSEPair.partialVec heq
    have hx0 := (hc x β).1.symm.trans ((congrFun hv ⟨2, by decide⟩).trans (hc y β).1)
    have hx1 := (hc x β).2.1.symm.trans ((congrFun hv ⟨3, by decide⟩).trans (hc y β).2.1)
    have hc1 := (hc x β).2.2.symm.trans ((congrFun hv ⟨4, by decide⟩).trans (hc y β).2.2)
    have hadd : ∀ u a b : ZMod 2, u + a = u + b → a = b := by decide
    have hx2 : x 1 = y 1 := by rw [hx0] at hc1; exact hadd (c * y 0) _ _ hc1
    have hx3 : x 2 = y 2 := by
      fin_cases β
      · exact hadd (y 1) _ _ (hx2 ▸ hx1)
      · exact hx1
    exact Prod.ext (funext fun k ↦ by fin_cases k <;> assumption) rfl
  rw [himg, Finset.card_image_of_injective _ hinj]; simp [Fintype.card_pi, ZMod.card]

private lemma getCSEPairs_phase7_top_card (c : ZMod 2) :
    (getCSEPairs 4 10 (Finset.univ.image (mkPref7 c)) ⟨4, Nat.lt_succ_self 4⟩).card = 8 := by
  rw [getCSEPairs_top, Finset.card_image_of_injective _ (fun v₁ v₂ hv ↦
    funext fun k ↦ congrFun (congrArg CSEPair.partialVec hv) ⟨k.1, by simp [k.2]⟩),
    Finset.card_image_of_injective _ (fun x y hxy ↦ funext fun k ↦ by
      fin_cases k <;> [exact congrFun hxy ⟨5, by decide⟩;
        exact congrFun hxy ⟨6, by decide⟩; exact congrFun hxy ⟨7, by decide⟩])]
  simp [Fintype.card_pi, ZMod.card]

private lemma kernel32_cse_card_phase7_8 (φ₁ : Fin 32) (φ₂ : Fin 16)
    (hφ₁ : φ₁ = 7 ∨ φ₁ = 8) (hφ₂ : φ₂ = 7 ∨ φ₂ = 8)
    (h32 : windowHorizon transMat32 φ₁ = 10) (h16 : windowHorizon transMat16 φ₂ = 10)
    (lay : Fin 5) :
    (getCSEPairs 5 (windowHorizon transMat32 φ₁) (wpCandidatePrefixes transMat32 φ₁ 0)
      ⟨lay.1 + 1, by omega⟩).card =
    (getCSEPairs 4 (windowHorizon transMat16 φ₂)
      (wpCandidatePrefixes transMat16 φ₂ 0) lay).card := by
  have hc32 : (getCSEPairs 5 (windowHorizon transMat32 φ₁) (wpCandidatePrefixes transMat32 φ₁ 0)
      ⟨lay.1 + 1, by omega⟩).card =
        (getCSEPairs 4 10 (Finset.univ.image (mkPref7 1)) lay).card := by
    rw [← card_getCSEPairs_lift5_eq 10 (by decide) _ lay]
    refine card_getCSEPairs_castHorizon h32 _ _ (wpCandidatePrefixes_phase7_8_gen transMat32
      (by decide) φ₁ (by rcases hφ₁ with rfl | rfl <;> simp) h32 1 fun w ψ hψ ↦ by
        rw [sum_fin11_transMat32 w ψ (lt_trans hψ (by decide))]
        fin_cases ψ <;> dsimp only at hψ ⊢ <;> first | omega | simp) ⟨lay.1 + 1, by omega⟩
  have hc16 : (getCSEPairs 4 (windowHorizon transMat16 φ₂) (wpCandidatePrefixes transMat16 φ₂ 0)
      lay).card = (getCSEPairs 4 10 (Finset.univ.image (mkPref7 0)) lay).card :=
    card_getCSEPairs_castHorizon h16 _ _ (wpCandidatePrefixes_phase7_8_gen transMat16
      (by decide) φ₂ (by rcases hφ₂ with rfl | rfl <;> simp) h16 0 fun w ψ hψ ↦ by
        rw [sum_fin11_transMat16 w ψ (lt_trans hψ (by decide))]
        fin_cases ψ <;> dsimp only at hψ ⊢ <;> first | omega | simp) lay
  have h012 : ∀ l : Fin 5, l.1 ≤ 2 →
      (getCSEPairs 4 10 (Finset.univ.image (mkPref7 1)) l).card =
        (getCSEPairs 4 10 (Finset.univ.image (mkPref7 0)) l).card := fun l hl ↦
    card_getCSEPairs_eq_of_prefix_restrict (m := 8) (by decide) l
      (by fin_cases l <;> dsimp only at hl ⊢ <;> omega) _ _
      (fun _ hv ↦ let ⟨x, _, hx⟩ := Finset.mem_image.mp hv; ⟨mkPref7 0 x,
        Finset.mem_image_of_mem _ (Finset.mem_univ _), fun k hk ↦ by
          rw [← hx]; simp [mkPref7, show k.1 ≠ 9 by omega]⟩)
      (fun _ hw ↦ let ⟨x, _, hx⟩ := Finset.mem_image.mp hw; ⟨mkPref7 1 x,
        Finset.mem_image_of_mem _ (Finset.mem_univ _), fun k hk ↦ by
          rw [← hx]; simp [mkPref7, show k.1 ≠ 9 by omega]⟩)
  rw [hc32, hc16]; fin_cases lay
  · exact h012 0 (by decide)
  · exact h012 1 (by decide)
  · exact h012 2 (by decide)
  · rw [getCSEPairs_phase7_card_param 1, getCSEPairs_phase7_card_param 0]
  · rw [getCSEPairs_phase7_top_card 1, getCSEPairs_phase7_top_card 0]

private lemma sum_fin11_16_eq_32 (w : Fin 11 → ZMod 2) (h5 : w 5 = 0)
    (ψ : Fin 32) (hψ : ψ.1 < 10) (h7 : ψ.1 ≠ 7) :
    (∑ s : Fin 11, (if s.1 < 10 then w s else 0) * transMat32 ⟨s.1, by omega⟩ ψ) =
      ∑ s : Fin 11, w s * transMat16 ⟨s.1, by omega⟩ ⟨ψ.1, by omega⟩ := by
  rw [sum_fin11_transMat32 _ ψ hψ, sum_fin11_transMat16 _ ⟨ψ.1, by omega⟩ hψ]
  fin_cases ψ <;> dsimp only at hψ h7 ⊢ <;> first | omega | simp_all

private lemma sum_fin11_32_eq_16 (w : Fin 11 → ZMod 2) (h5 : w 5 = 0)
    (ψ : Fin 16) (hψ : ψ.1 < 10) (h7 : ψ.1 ≠ 7) :
    (∑ s : Fin 11, (if s.1 < 10 then w s else w 6) * transMat16 ⟨s.1, by omega⟩ ψ) =
      ∑ s : Fin 11, w s * transMat32 ⟨s.1, by omega⟩ ⟨ψ.1, by omega⟩ := by
  rw [sum_fin11_transMat16 _ ψ hψ, sum_fin11_transMat32 _ ⟨ψ.1, by omega⟩ hψ]
  fin_cases ψ <;> dsimp only at hψ h7 ⊢ <;> first | omega | simp_all

private lemma wpCandidatePrefixes_phase9_10_eq (φ₁ : Fin 32) (φ₂ : Fin 16)
    (hφ₁ : φ₁ = 9 ∨ φ₁ = 10) (hφ₂ : φ₂.1 = φ₁.1)
    (hhor : windowHorizon transMat32 φ₁ = windowHorizon transMat16 φ₂)
    (h16 : windowHorizon transMat16 φ₂ = 10) :
    ∀ v : Fin (windowHorizon transMat16 φ₂) → ZMod 2,
      v ∈ wpCandidatePrefixes transMat16 φ₂ 0 ↔
        (fun k : Fin (windowHorizon transMat32 φ₁) ↦ v ⟨k.1, hhor ▸ k.2⟩) ∈
          wpCandidatePrefixes transMat32 φ₁ 0 := by
  have h32 : windowHorizon transMat32 φ₁ = 10 := hhor.trans h16
  intro v; constructor
  · intro hv; obtain ⟨w, hw, rfl⟩ := (mem_wpCandidatePrefixes_iff _ _ _ _).mp hv
    rw [mem_wpPathFinset_iff] at hw
    let w11 : Fin 11 → ZMod 2 :=
      fun s ↦ w ⟨s.1, Nat.lt_of_lt_of_eq s.2 (congrArg (· + 1) h16.symm)⟩
    have hc16 : ∀ ψ : Fin 16, ψ.1 < φ₂.1 →
        (∑ s : Fin 11, w11 s * transMat16 ⟨s.1, by omega⟩ ψ) = 0 :=
      fun ψ hψ ↦ (cast_sum_fin11 h16 (by decide) transMat16 w11 ψ).symm.trans (hw ψ hψ)
    have he5 : w11 5 = 0 := (sum_fin11_transMat16 w11 8 (by decide)).symm.trans
      (hc16 8 (by rcases hφ₁ with rfl | rfl <;> omega))
    let w' : Fin 11 → ZMod 2 := fun s ↦ if s.1 < 10 then w11 s else 0
    refine (mem_wpCandidatePrefixes_iff _ _ _ _).mpr ⟨fun s ↦
      w' ⟨s.1, Nat.lt_of_lt_of_eq s.2 (congrArg (· + 1) h32)⟩, ?_,
      funext fun k ↦ by simp [w', w11, show k.1 < 10 from Nat.lt_of_lt_of_eq k.2 h32]⟩
    rw [mem_wpPathFinset_iff]; intro ψ hψ
    have hψ10 : ψ.1 < 10 := by rcases hφ₁ with rfl | rfl <;> omega
    change _ = (0 : ZMod 2); rw [cast_sum_fin11 h32 (by decide) transMat32 w']
    by_cases h7 : ψ.1 = 7
    · rw [sum_fin11_transMat32 _ ψ hψ10, h7]; simp [w', he5]
    · dsimp only [w']; rw [sum_fin11_16_eq_32 w11 he5 ψ hψ10 h7]
      exact hc16 ⟨ψ.1, by omega⟩ (by dsimp; rw [hφ₂]; exact hψ)
  · intro hv; obtain ⟨w', hw', hw'_eq⟩ := (mem_wpCandidatePrefixes_iff _ _ _ _).mp hv
    rw [mem_wpPathFinset_iff] at hw'
    let w11 : Fin 11 → ZMod 2 :=
      fun s ↦ w' ⟨s.1, Nat.lt_of_lt_of_eq s.2 (congrArg (· + 1) h32.symm)⟩
    have hc32 : ∀ ψ : Fin 32, ψ.1 < φ₁.1 →
        (∑ s : Fin 11, w11 s * transMat32 ⟨s.1, by omega⟩ ψ) = 0 :=
      fun ψ hψ ↦ (cast_sum_fin11 h32 (by decide) transMat32 w11 ψ).symm.trans (hw' ψ hψ)
    have he5 : w11 5 = 0 := (sum_fin11_transMat32 w11 8 (by decide)).symm.trans
      (hc32 8 (by rcases hφ₁ with rfl | rfl <;> omega))
    let w : Fin 11 → ZMod 2 := fun s ↦ if s.1 < 10 then w11 s else w11 6
    refine (mem_wpCandidatePrefixes_iff _ _ _ _).mpr ⟨fun s ↦
      w ⟨s.1, Nat.lt_of_lt_of_eq s.2 (congrArg (· + 1) h16)⟩, ?_, funext fun k ↦ ?_⟩
    · rw [mem_wpPathFinset_iff]; intro ψ hψ
      have hψ10 : ψ.1 < 10 := by rcases hφ₁ with rfl | rfl <;> omega
      change _ = (0 : ZMod 2); rw [cast_sum_fin11 h16 (by decide) transMat16 w]
      by_cases h7 : ψ.1 = 7
      · rw [sum_fin11_transMat16 _ ψ hψ10, h7]; simp [w, he5, CharTwo.add_self_eq_zero]
      · dsimp only [w]; rw [sum_fin11_32_eq_16 w11 he5 ψ hψ10 h7]
        exact hc32 ⟨ψ.1, by omega⟩ (by dsimp; rw [← hφ₂]; exact hψ)
    · have hkc : k.castSucc.1 < 10 := Nat.lt_of_lt_of_eq k.2 h16
      dsimp only [w, w11]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hkc h]
      exact (congrArg w' (Fin.ext rfl)).trans
        ((congrFun hw'_eq ⟨k.1, Nat.lt_of_lt_of_eq k.2 hhor.symm⟩).trans (congrArg v (Fin.ext rfl)))

private lemma transMat32_eq_transMat16_lt6 :
    ∀ ψ : Fin 16, ψ.1 < 6 → ∀ s : Fin 16, s.1 ≤ 9 →
      transMat32 ⟨s.1, by omega⟩ ⟨ψ.1, by omega⟩ = transMat16 s ψ := by decide

private lemma kernel32_cse_card_eq_lt6 (φ₁ : Fin 32) (φ₂ : Fin 16) (hφ : φ₁.1 = φ₂.1)
    (hhor : windowHorizon transMat32 φ₁ = windowHorizon transMat16 φ₂)
    (hφ6 : φ₂.1 ≤ 6) (hbd : windowHorizon transMat16 φ₂ ≤ 9) (lay : Fin 5) :
    (getCSEPairs 5 (windowHorizon transMat32 φ₁) (wpCandidatePrefixes transMat32 φ₁ 0)
      ⟨lay.1 + 1, by omega⟩).card =
    (getCSEPairs 4 (windowHorizon transMat16 φ₂)
      (wpCandidatePrefixes transMat16 φ₂ 0) lay).card := by
  rw [← card_getCSEPairs_lift5_eq (windowHorizon transMat16 φ₂) (le_trans hbd (by decide)) _ lay]
  refine card_getCSEPairs_castHorizon hhor _ _ (fun v ↦ ?_) ⟨lay.1 + 1, by omega⟩
  simp only [mem_wpCandidatePrefixes_iff, mem_wpPathFinset_iff]; constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun s ↦ w ⟨s.1, Nat.lt_of_lt_of_eq s.2 (congrArg (· + 1) hhor)⟩, fun ψ hψ ↦ ?_, rfl⟩
    have hψ16 : ψ.1 < 16 := lt_trans hψ (by rw [hφ]; exact φ₂.isLt)
    have hw0 : _ = (0 : ZMod 2) := (hw ⟨ψ.1, hψ16⟩ (by dsimp only; rw [← hφ]; exact hψ)).trans rfl
    change _ = (0 : ZMod 2); rw [← Equiv.sum_comp (finCongr (congrArg (· + 1) hhor))] at hw0
    rw [← hw0]; refine Finset.sum_congr rfl fun s _ ↦ congrArg (_ * ·) ?_
    have hs9 : s.1 ≤ 9 := by have := lt_of_lt_of_eq s.isLt (congrArg (· + 1) hhor); omega
    exact transMat32_eq_transMat16_lt6 ⟨ψ.1, hψ16⟩ (by dsimp only; omega) ⟨s.1, by omega⟩ hs9
  · rintro ⟨w, hw, hw_eq⟩
    refine ⟨fun s ↦ w ⟨s.1, Nat.lt_of_lt_of_eq s.2 (congrArg (· + 1) hhor.symm)⟩, fun ψ hψ ↦ ?_,
      funext fun k ↦ congrFun hw_eq ⟨k.1, Nat.lt_of_lt_of_eq k.2 hhor.symm⟩⟩
    have hψ32 : ψ.1 < 32 := lt_trans hψ (by have := φ₂.isLt; omega)
    have hw0 : _ = (0 : ZMod 2) := (hw ⟨ψ.1, hψ32⟩ (by dsimp only; rw [hφ]; exact hψ)).trans rfl
    change _ = (0 : ZMod 2); rw [← Equiv.sum_comp (finCongr (congrArg (· + 1) hhor.symm))] at hw0
    rw [← hw0]; refine Finset.sum_congr rfl fun s _ ↦ congrArg (_ * ·) ?_
    have hs9 : s.1 ≤ 9 := by have := s.isLt; omega
    exact (transMat32_eq_transMat16_lt6 ψ (by omega) ⟨s.1, by omega⟩ hs9).symm

/-- Exact CSE-cardinality isomorphism between phases `5..10` of `K_{32}` and `K_{16}`. -/
theorem kernel32_cse_card_5_to_10 (i : Fin 6) (lay : Fin 5) :
    (getCSEPairs 5 (windowHorizon transMat32 ⟨5 + i.1, by omega⟩)
      (wpCandidatePrefixes transMat32 ⟨5 + i.1, by omega⟩ 0) ⟨lay.1 + 1, by omega⟩).card =
    (getCSEPairs 4 (windowHorizon transMat16 ⟨5 + i.1, by omega⟩)
      (wpCandidatePrefixes transMat16 ⟨5 + i.1, by omega⟩ 0) lay).card := by
  have h910 : ∀ (φ₁ : Fin 32) (φ₂ : Fin 16), (φ₁ = 9 ∨ φ₁ = 10) → φ₂.1 = φ₁.1 →
      windowHorizon transMat32 φ₁ = windowHorizon transMat16 φ₂ →
      windowHorizon transMat16 φ₂ = 10 →
      (getCSEPairs 5 (windowHorizon transMat32 φ₁)
        (wpCandidatePrefixes transMat32 φ₁ 0) ⟨lay.1 + 1, by omega⟩).card =
      (getCSEPairs 4 (windowHorizon transMat16 φ₂)
        (wpCandidatePrefixes transMat16 φ₂ 0) lay).card := fun φ₁ φ₂ h1 h2 hhor h16 ↦ by
    rw [← card_getCSEPairs_lift5_eq (windowHorizon transMat16 φ₂) (by rw [h16]; decide) _ lay]
    exact card_getCSEPairs_castHorizon hhor _ _
      (wpCandidatePrefixes_phase9_10_eq φ₁ φ₂ h1 h2 hhor h16) ⟨lay.1 + 1, by omega⟩
  fin_cases i <;> dsimp only
  · exact kernel32_cse_card_eq_lt6 5 5 rfl (by rw [transMat32_hor 5, transMat16_hor 5]; rfl)
      (by decide) (by rw [transMat16_hor 5]; decide) lay
  · exact kernel32_cse_card_eq_lt6 6 6 rfl (by rw [transMat32_hor 6, transMat16_hor 6]; rfl)
      (by decide) (by rw [transMat16_hor 6]; decide) lay
  · exact kernel32_cse_card_phase7_8 7 7 (Or.inl rfl) (Or.inl rfl)
      (transMat32_hor 7) (transMat16_hor 7) lay
  · exact kernel32_cse_card_phase7_8 8 8 (Or.inr rfl) (Or.inr rfl)
      (transMat32_hor 8) (transMat16_hor 8) lay
  · exact h910 9 9 (Or.inl rfl) rfl (by rw [transMat32_hor 9, transMat16_hor 9]; rfl)
      (transMat16_hor 9)
  · exact h910 10 10 (Or.inr rfl) rfl (by rw [transMat32_hor 10, transMat16_hor 10]; rfl)
      (transMat16_hor 10)

private lemma kernel32_prefix21_zero {u : Fin 32 → ZMod 2}
    (hc : ∀ ψ : Fin 32, ψ.1 < 21 → kernel32Expr u ψ = 0) :
    ∀ m : Fin 21, u ⟨m.1, by omega⟩ = 0 := by
  have c0 : u 0 = 0 := hc 0 (by decide); have c1 : u 1 = 0 := hc 1 (by decide)
  have c2 : u 2 = 0 := hc 2 (by decide); have c3 : u 3 = 0 := hc 3 (by decide)
  have c4 : u 4 = 0 := hc 4 (by decide); have c5 : u 5 = 0 := hc 8 (by decide)
  have c6 : u 6 = 0 := hc 9 (by decide); have c7 : u 7 = 0 := hc 10 (by decide)
  have c8 : u 8 = 0 := hc 5 (by decide); have c11 : u 11 = 0 := hc 11 (by decide)
  have c12 : u 12 = 0 := hc 14 (by decide); have c13 : u 13 = 0 := hc 15 (by decide)
  have c14 : u 14 = 0 := hc 18 (by decide); have c15 : u 15 = 0 := hc 19 (by decide)
  have c16 : u 16 = 0 := hc 12 (by decide); have c18 : u 18 = 0 := hc 16 (by decide)
  have c20 : u 20 = 0 := hc 20 (by decide)
  have c9 : u 9 = 0 := by
    have h := hc 6 (by decide); change u 5 + u 6 + u 9 =
      0 at h; rwa [c5, c6, zero_add, zero_add] at h
  have c10 : u 10 = 0 := by
    have h := hc 7 (by decide); change u 5 + u 10 = 0 at h; rwa [c5, zero_add] at h
  have c17 : u 17 = 0 := by
    have h := hc 13 (by decide); change u 12 + u 17 = 0 at h; rwa [c12, zero_add] at h
  have c19 : u 19 = 0 := by
    have h := hc 17 (by decide); change u 14 + u 19 = 0 at h; rwa [c14, zero_add] at h
  intro m; fin_cases m <;> assumption

private lemma transMat32_col_supp_lt21 :
    ∀ (ψ : Fin 21) (s : Fin 11), transMat32 ⟨21 + s.1, by omega⟩ ⟨ψ.1, by omega⟩ = 0 := by decide

private lemma transMat32_col_supp_lt5 :
    ∀ (ψ : Fin 5) (s : Fin 32),
      transMat32 s ⟨ψ.1, by omega⟩ = if s.1 = ψ.1 then 1 else 0 := by decide

private lemma transMat32_col_shift16_lt16 :
    ∀ (j : Fin 6) (s : Fin 16), transMat32 ⟨s.1, by omega⟩ ⟨21 + j.1, by omega⟩ = 0 := by decide

private lemma transMat32_col_shift16_ge16 :
    ∀ (j : Fin 6) (s : Fin 11),
      transMat32 ⟨16 + s.1, by omega⟩ ⟨21 + j.1, by omega⟩ =
        transMat32 ⟨s.1, by omega⟩ ⟨5 + j.1, by omega⟩ := by decide

private lemma sum_shift16_split_col {h₁ h₂ : ℕ} (hh : h₁ = 16 + h₂) (w : Fin (h₁ + 1) → ZMod 2)
    (ψ : Fin 32) (hlt1 : h₁ + 1 ≤ 32) :
    (∑ s : Fin (h₁ + 1), w s * transMat32 ⟨s.1, by omega⟩ ψ) =
      (∑ s : Fin 16, w ⟨s.1, by omega⟩ * transMat32 ⟨s.1, by omega⟩ ψ) +
      ∑ s : Fin (h₂ + 1), w ⟨16 + s.1, by omega⟩ * transMat32 ⟨16 + s.1, by omega⟩ ψ := by
  rw [← Equiv.sum_comp (finCongr (by omega : 16 + (h₂ + 1) = h₁ + 1)), Fin.sum_univ_add]; rfl

private lemma wpPath_lt5_zero {h : ℕ} (hh : 5 ≤ h) (hh32 : h + 1 ≤ 32)
    {w : Fin (h + 1) → ZMod 2}
    (hw : ∀ ψ : Fin 32, ψ.1 < 5 → (∑ s : Fin (h + 1), w s * transMat32 ⟨s.1, by omega⟩ ψ) = 0)
    (m : Fin 5) : w ⟨m.1, by omega⟩ = 0 := by
  have h0 := hw ⟨m.1, by omega⟩ m.2
  rw [Finset.sum_eq_single ⟨m.1, by omega⟩] at h0
  · simpa [transMat32_col_supp_lt5 m ⟨m.1, by omega⟩] using h0
  · intro s _ hs; rw [transMat32_col_supp_lt5 m ⟨s.1, by omega⟩,
      ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hs), mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Exact CSE-cardinality isomorphism between phases `21..26` of `K_{32}` and `K_{16}`. -/
theorem kernel32_cse_card_21_to_26 (i : Fin 6) (lay : Fin 5) :
    (getCSEPairs 5 (windowHorizon transMat32 ⟨21 + i.1, by omega⟩)
      (wpCandidatePrefixes transMat32 ⟨21 + i.1, by omega⟩ 0) ⟨lay.1 + 1, by omega⟩).card =
    (getCSEPairs 4 (windowHorizon transMat16 ⟨5 + i.1, by omega⟩)
      (wpCandidatePrefixes transMat16 ⟨5 + i.1, by omega⟩ 0) lay).card := by
  rw [← kernel32_cse_card_5_to_10 i lay]
  let φ₁ : Fin 32 := ⟨21 + i.1, by omega⟩; let φ₂ : Fin 32 := ⟨5 + i.1, by omega⟩
  let h₂ := windowHorizon transMat32 φ₂
  have hlt1 := windowHorizon_lt (by decide) transMat32 φ₁
  have hlt2 := windowHorizon_lt (by decide) transMat32 φ₂
  have hh₂ : 5 ≤ h₂ ∧ h₂ ≤ 10 := by
    change 5 ≤ windowHorizon transMat32 ⟨5 + i.1, by omega⟩ ∧
      windowHorizon transMat32 ⟨5 + i.1, by omega⟩ ≤ 10
    rw [transMat32_hor]; fin_cases i <;> decide
  have hhor : windowHorizon transMat32 φ₁ = 16 + h₂ := by
    change windowHorizon transMat32 ⟨21 + i.1, by omega⟩ =
      16 + windowHorizon transMat32 ⟨5 + i.1, by omega⟩
    rw [transMat32_hor, transMat32_hor]; fin_cases i <;> rfl
  let Z₁ : Finset (Fin (16 + h₂) → ZMod 2) :=
    (wpCandidatePrefixes transMat32 φ₁ 0).image fun v k ↦ v ⟨k.1, Nat.lt_of_lt_of_eq k.2 hhor.symm⟩
  have hcast : (getCSEPairs 5 (windowHorizon transMat32 φ₁) (wpCandidatePrefixes transMat32 φ₁ 0)
      ⟨lay.1 + 1, by omega⟩).card = (getCSEPairs 5 (16 + h₂) Z₁ ⟨lay.1 + 1, by omega⟩).card := by
    refine card_getCSEPairs_castHorizon hhor _ Z₁ (fun v ↦ ?_) ⟨lay.1 + 1, by omega⟩
    simp only [Z₁, Finset.mem_image]
    exact ⟨fun ⟨w, hw, hw_eq⟩ ↦ by rwa [show (fun k ↦ v ⟨k.1, Nat.lt_of_lt_of_eq k.2 hhor⟩) = w from
        funext fun k ↦ (congrFun hw_eq ⟨k.1, Nat.lt_of_lt_of_eq k.2 hhor⟩).symm],
      fun hv ↦ ⟨fun k ↦ v ⟨k.1, Nat.lt_of_lt_of_eq k.2 hhor⟩, hv, rfl⟩⟩
  rw [hcast]
  have hne : Z₁.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, (mem_wpCandidatePrefixes_iff _ _ _ _).mpr
    ⟨0, (mem_wpPathFinset_iff _ _ _ _).mpr fun _ _ ↦ by simp, rfl⟩, rfl⟩⟩
  have hz_wp : ∀ {w : Fin (windowHorizon transMat32 φ₁ + 1) → ZMod 2},
      w ∈ wpPathFinset transMat32 φ₁ 0 → ∀ m : Fin 21, w ⟨m.1, by omega⟩ = 0 := fun {w} hw m ↦ by
    rw [mem_wpPathFinset_iff] at hw
    let wExt : Fin 32 → ZMod 2 :=
      fun s ↦ if hs : s.1 < windowHorizon transMat32 φ₁ + 1 then w ⟨s.1, hs⟩ else 0
    have hc : ∀ ψ : Fin 32, ψ.1 < 21 → kernel32Expr wExt ψ = 0 := fun ψ hψ ↦ by
      rw [← vecMul_transMat32_apply, ← wpPath_sum_eq_vecMul transMat32 hlt1 w ψ]
      exact hw ψ (lt_of_lt_of_le hψ (by dsimp [φ₁]; omega))
    have hwk : w ⟨m.1, by omega⟩ = wExt ⟨m.1, by omega⟩ := by
      simp only [wExt, show m.1 < windowHorizon transMat32 φ₁ + 1 by omega, ↓reduceDIte]
    exact hwk.trans (kernel32_prefix21_zero hc m)
  have hzero : ∀ v ∈ Z₁, ∀ k : Fin (16 + h₂), k.1 < 16 → v k = 0 := fun v hv k hk ↦ by
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w, hw, rfl⟩ := (mem_wpCandidatePrefixes_iff _ _ _ _).mp hv'
    exact hz_wp hw ⟨k.1, by omega⟩
  have himg : Z₁.image (fun v k ↦ v ⟨16 + k.1, by omega⟩) =
      wpCandidatePrefixes transMat32 φ₂ 0 := by
    ext u; simp only [Z₁, Finset.mem_image, mem_wpCandidatePrefixes_iff, mem_wpPathFinset_iff]
    constructor
    · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      have hw' : w ∈ wpPathFinset transMat32 φ₁ 0 := (mem_wpPathFinset_iff _ _ _ _).mpr hw
      refine ⟨fun s ↦ w ⟨16 + s.1, by have := s.isLt; omega⟩, fun ψ hψ ↦ ?_, rfl⟩
      change _ = (0 : ZMod 2); rcases Nat.lt_or_ge ψ.1 5 with hψ5 | hψ5
      · rw [Finset.sum_eq_single ⟨ψ.1, by omega⟩]
        · dsimp only; rw [hz_wp hw' ⟨16 + ψ.1, by omega⟩, zero_mul]
        · intro s _ hs; rw [transMat32_col_supp_lt5 ⟨ψ.1, hψ5⟩ ⟨s.1, Nat.lt_of_lt_of_le s.2 hlt2⟩,
            ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hs), mul_zero]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      · change ψ.1 < 5 + i.1 at hψ; let j : Fin 6 := ⟨ψ.1 - 5, by omega⟩
        have hw16 : _ = (0 : ZMod 2) :=
          (hw ⟨21 + j.1, by omega⟩ (by dsimp [φ₁, j]; omega)).trans rfl
        have hsplit := sum_shift16_split_col hhor w ⟨21 + j.1, by omega⟩ hlt1
        rw [hw16, Finset.sum_eq_zero (fun s _ ↦ by rw [transMat32_col_shift16_lt16 j s, mul_zero]),
          zero_add] at hsplit
        refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) hsplit.symm
        have hcol : transMat32 ⟨s.1, by have := s.isLt; omega⟩ ψ =
            transMat32 ⟨16 + s.1, by have := s.isLt; omega⟩ ⟨21 + j.1, by omega⟩ := by
          rw [transMat32_col_shift16_ge16 j ⟨s.1, by have := s.isLt; omega⟩]
          congr 1; exact Fin.ext (by dsimp [j]; omega)
        dsimp only; rw [hcol]
    · rintro ⟨w', hw', rfl⟩
      let w : Fin (windowHorizon transMat32 φ₁ + 1) → ZMod 2 :=
        fun s ↦ if hs : s.1 < 16 then 0 else w' ⟨s.1 - 16, by have := s.isLt; omega⟩
      have hw_mem : ∀ ψ : Fin 32, ψ.1 < φ₁.1 →
          (∑ s : Fin (windowHorizon transMat32 φ₁ + 1),
            w s * transMat32 ⟨s.1, Nat.lt_of_lt_of_le s.2 hlt1⟩ ψ) = 0 := fun ψ hψ ↦ by
        rw [sum_shift16_split_col hhor w ψ hlt1,
          Finset.sum_eq_zero (fun s _ ↦ by simp [w, s.isLt]), zero_add]
        rcases Nat.lt_or_ge ψ.1 21 with hψ21 | hψ21
        · refine Finset.sum_eq_zero fun s _ ↦ ?_
          rcases Nat.lt_or_ge s.1 5 with hs5 | hs5
          · have hw'0 := wpPath_lt5_zero hh₂.1 hlt2
              (fun ψ' hψ' ↦ (hw' ψ' (by dsimp [φ₂]; omega)).trans rfl) ⟨s.1, hs5⟩
            simp only [w, show ¬ (16 + s.1 < 16) by omega, ↓reduceDIte,
              show (⟨16 + s.1 - 16, by have := s.isLt; omega⟩ : Fin (h₂ + 1)) = ⟨s.1, by omega⟩ from
                Fin.ext (by dsimp; omega), hw'0, zero_mul]
          · have hcol := transMat32_col_supp_lt21 ⟨ψ.1, hψ21⟩ ⟨s.1 - 5, by have := s.isLt; omega⟩
            rw [show (⟨16 + s.1, by have := s.isLt; omega⟩ : Fin 32) =
              ⟨21 + (s.1 - 5), by have := s.isLt; omega⟩ from Fin.ext (by dsimp; omega), hcol,
              mul_zero]
        · change ψ.1 < 21 + i.1 at hψ; let j : Fin 6 := ⟨ψ.1 - 21, by omega⟩
          have hw'0 : _ = (0 : ZMod 2) :=
            (hw' ⟨5 + j.1, by omega⟩ (by dsimp [φ₂, j]; omega)).trans rfl
          rw [← hw'0]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [w, show ¬ (16 + s.1 < 16) by omega, ↓reduceDIte]
          have hcol : transMat32 ⟨16 + s.1, by have := s.isLt; omega⟩ ψ =
              transMat32 ⟨s.1, by have := s.isLt; omega⟩ ⟨5 + j.1, by omega⟩ := by
            rw [← transMat32_col_shift16_ge16 j ⟨s.1, by have := s.isLt; omega⟩]
            congr 2; exact Fin.ext (by dsimp [j]; omega)
          rw [hcol, show (⟨16 + s.1 - 16, by have := s.isLt; omega⟩ : Fin (h₂ + 1)) =
            s from Fin.ext (by dsimp; omega)]
      exact ⟨fun k ↦ w ⟨k.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_eq k.2 hhor.symm)⟩,
        ⟨fun k ↦ w k.castSucc, ⟨w, hw_mem, rfl⟩, rfl⟩, funext fun k ↦ by simp [w]; rfl⟩
  exact card_getCSEPairs_shift16_eq (by omega : h₂ < 16) Z₁ (wpCandidatePrefixes transMat32 φ₂ 0)
    hne hzero himg lay

private lemma transMat16_hor_5_to_10_bd (i : Fin 6) :
    0 < windowHorizon transMat16 ⟨5 + i.1, by omega⟩ ∧
      windowHorizon transMat16 ⟨5 + i.1, by omega⟩ < 16 := by
  rw [transMat16_hor]; fin_cases i <;> decide

/-- Step 2 CSE `(adds, comps)` counts of `K_{32}` at `5..10` coincide with `K_{16}` at `5..10`. -/
theorem wpStep2CSEOpCount_transMat32_eq_5_to_10 (i : Fin 6) :
    wpStep2CSEOpCount (t := 5) transMat32 ⟨5 + i.1, by omega⟩ =
      wpStep2CSEOpCount (t := 4) transMat16 ⟨5 + i.1, by omega⟩ := by
  have hbd := transMat16_hor_5_to_10_bd i
  have hhor : windowHorizon transMat32 ⟨5 + i.1, by omega⟩ =
      windowHorizon transMat16 ⟨5 + i.1, by omega⟩ := by
    rw [transMat32_hor, transMat16_hor]; fin_cases i <;> rfl
  exact wpStep2CSEOpCount_eq_five_four transMat32 ⟨5 + i.1, by omega⟩
    transMat16 ⟨5 + i.1, by omega⟩ hbd.1 hbd.2 (Or.inl hhor) (kernel32_cse_card_5_to_10 i)

/-- Step 2 CSE `(adds, comps)` counts of `K_{32}` at `21..26` coincide with `K_{16}` at `5..10`.
-/
theorem wpStep2CSEOpCount_transMat32_eq_21_to_26 (i : Fin 6) :
    wpStep2CSEOpCount (t := 5) transMat32 ⟨21 + i.1, by omega⟩ =
      wpStep2CSEOpCount (t := 4) transMat16 ⟨5 + i.1, by omega⟩ := by
  have hbd := transMat16_hor_5_to_10_bd i
  have hhor : windowHorizon transMat32 ⟨21 + i.1, by omega⟩ =
      16 + windowHorizon transMat16 ⟨5 + i.1, by omega⟩ := by
    rw [transMat32_hor, transMat16_hor]; fin_cases i <;> rfl
  exact wpStep2CSEOpCount_eq_five_four transMat32 ⟨21 + i.1, by omega⟩
    transMat16 ⟨5 + i.1, by omega⟩ hbd.1 hbd.2 (Or.inr hhor) (kernel32_cse_card_21_to_26 i)

/-! ### 5. Non-Increasing Horizon Candidate-Prefix Inclusions -/

private lemma matrix_apply_eq_zero_of_horizon_lt {l : ℕ} (T : Matrix (Fin l) (Fin l) (ZMod 2))
    {ψ s : Fin l} (h : windowHorizon T ψ < s.1) : T s ψ = 0 := by
  by_contra hne
  have h1 : s.1 ≤ tauIndex T ψ := by
    rw [tauIndex_def]
    exact Finset.le_sup (f := Fin.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne⟩)
  have h2 := tauIndex_le_windowHorizon T ψ; omega

/-- When $h_{\phi+1} = h_\phi + 1$ (non-increasing window size $|\mathcal{D}_{\phi+1}| =
|\mathcal{D}_\phi|$), restricting `wpCandidatePrefixes T (φ + 1) (Fin.snoc uPrev uHat)` to the
first $h_\phi$ coordinates embeds into `wpCandidatePrefixes T φ uPrev`. -/
theorem wpCandidatePrefixes_image_subset_of_horizon_succ {l : ℕ}
    (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) (hφ1 : φ.1 + 1 < l)
    (hhor : windowHorizon T ⟨φ.1 + 1, hφ1⟩ = windowHorizon T φ + 1)
    (uPrev : Fin φ.1 → ZMod 2) (uHat : ZMod 2) :
    ((wpCandidatePrefixes T ⟨φ.1 + 1, hφ1⟩ (Fin.snoc uPrev uHat)).image
        (fun v' (i : Fin (windowHorizon T φ)) ↦
          v' ⟨i.1, by rw [hhor]; exact Nat.lt_succ_of_lt i.2⟩)) ⊆
      wpCandidatePrefixes T φ uPrev := by
  intro vInit hvInit
  obtain ⟨vInit', hvInit', rfl⟩ := Finset.mem_image.mp hvInit
  obtain ⟨w, hw, rfl⟩ := (mem_wpCandidatePrefixes_iff _ _ _ _).mp hvInit'
  rw [mem_wpPathFinset_iff] at hw
  refine (mem_wpCandidatePrefixes_iff _ _ _ _).mpr ⟨fun s ↦
    w ⟨s.1, by rw [hhor]; exact Nat.lt_succ_of_lt s.2⟩, ?_, funext fun i ↦ rfl⟩
  rw [mem_wpPathFinset_iff]; intro ψ hψ
  let φ' : Fin l := ⟨φ.1 + 1, hφ1⟩
  have hwψ := hw ψ (lt_trans hψ (Nat.lt_succ_self φ.1))
  have hsnoc : (Fin.snoc uPrev uHat : Fin φ'.1 → ZMod 2)
      ⟨ψ.1, lt_trans hψ (Nat.lt_succ_self φ.1)⟩ = uPrev ⟨ψ.1, hψ⟩ := by
    change @Fin.snoc φ.1 (fun _ ↦ ZMod 2) uPrev uHat
      (⟨ψ.1, hψ⟩ : Fin φ.1).castSucc = uPrev ⟨ψ.1, hψ⟩
    exact Fin.snoc_castSucc (α := fun _ ↦ ZMod 2) uHat uPrev ⟨ψ.1, hψ⟩
  rw [hsnoc] at hwψ
  let e : Fin (windowHorizon T φ' + 1) ≃ Fin (windowHorizon T φ + 1 + 1) :=
    finCongr (congrArg (· + 1) hhor)
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc] at hwψ
  have hlast : w (e.symm (Fin.last (windowHorizon T φ + 1))) *
      T ⟨(e.symm (Fin.last (windowHorizon T φ + 1))).1,
        Nat.lt_of_lt_of_le (e.symm (Fin.last (windowHorizon T φ + 1))).2
          (windowHorizon_lt (Fin.pos φ') T φ')⟩ ψ = 0 := by
    have hgt : windowHorizon T ψ < (e.symm (Fin.last (windowHorizon T φ + 1))).1 := by
      have hmono := windowHorizon_mono T (le_of_lt (show ψ < φ from hψ))
      change windowHorizon T ψ < windowHorizon T φ + 1; omega
    rw [matrix_apply_eq_zero_of_horizon_lt T hgt, mul_zero]
  rw [hlast, add_zero] at hwψ
  exact (Finset.sum_congr rfl fun s _ ↦ rfl).trans hwψ

/-- When $h_{\phi+1} = h_\phi$ (shrinking window $|\mathcal{D}_{\phi+1}| =
|\mathcal{D}_\phi| - 1$), `wpCandidatePrefixes T (φ + 1) (Fin.snoc uPrev uHat)` embeds into
`wpCandidatePrefixes T φ uPrev` along `hhor`. -/
theorem wpCandidatePrefixes_subset_of_horizon_eq {l : ℕ}
    (T : Matrix (Fin l) (Fin l) (ZMod 2)) (φ : Fin l) (hφ1 : φ.1 + 1 < l)
    (hhor : windowHorizon T ⟨φ.1 + 1, hφ1⟩ = windowHorizon T φ)
    (uPrev : Fin φ.1 → ZMod 2) (uHat : ZMod 2) :
    ((wpCandidatePrefixes T ⟨φ.1 + 1, hφ1⟩ (Fin.snoc uPrev uHat)).image
        (fun v' (i : Fin (windowHorizon T φ)) ↦ v' ⟨i.1, hhor.symm ▸ i.2⟩)) ⊆
      wpCandidatePrefixes T φ uPrev := by
  intro vInit hvInit
  obtain ⟨vInit', hvInit', rfl⟩ := Finset.mem_image.mp hvInit
  obtain ⟨w, hw, rfl⟩ := (mem_wpCandidatePrefixes_iff _ _ _ _).mp hvInit'
  have hsub := wpPathFinset_subset_of_eq_horizon T (show φ ≤ ⟨φ.1 + 1, hφ1⟩ from Nat.le_succ _)
    hhor uPrev (Fin.snoc uPrev uHat) fun k ↦ by
      have heq : (⟨k.1, lt_of_lt_of_le k.2 (Nat.le_succ _)⟩ : Fin (φ.1 + 1)) = k.castSucc :=
        Fin.ext rfl
      rw [heq]; simp [Fin.snoc_castSucc]
  exact (mem_wpCandidatePrefixes_iff _ _ _ _).mpr
    ⟨castHorizonPath hhor w, hsub (Finset.mem_map_of_mem _ hw),
      funext fun i ↦ castHorizonPath_apply hhor w i.castSucc⟩

end Papers.arxiv_2010_07884

end
