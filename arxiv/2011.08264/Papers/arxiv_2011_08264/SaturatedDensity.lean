module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Spectra of locally
   matrix algebras", arXiv:2011.08264, https://arxiv.org/abs/2011.08264. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08264.SpectrumSaturated

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.PNat.Prime

/-!
# Infinite-Type Saturation, Multiplicity Ratios, and Asymptotic Density

This module formalizes the first part of Section 3 (`Classification of saturated subsets of ℕSN`)
from Oksana Bezushchak, *Spectra of locally matrix algebras* (`arXiv:2011.08264`):

* **Infinite-type saturation** (`lem_II_1_2_new`, `lem_II_1_2_new_finiteExponents`,
  `lem_II_1_3_new_part1`, `lem_II_1_3_new_part2`): constancy of `multBound S s b = ⊤`, finite
  prime exponents for finite-type saturated sets, and full characterization `S = satInftySet s`.
* **Finite-type multiplicity bounds and asymptotic density** (`mem_sat_mul_divNat_iff`,
  `le_multBoundNat`, `multBoundNat_dvd_le`, `multBoundNat_div_eq`, `multBoundNat_ratio_bounds`,
  `satDensity`, `multBoundNat_ratio_le_satDensity`, `satDensity_le_ratio_add`,
  `neBot_atTop_inf_omegaSet`, `lem_II_1_4_new`, `lem_II_1_5_new`, `not_lem_II_1_5_new_literal`,
  `lem_II_1_6_new`): inequalities `(Big_frac_1)`–`(Big_frac_4)`, existence and scaling of the
  inverse Dixmier–Baranov density `satDensity S s`, and constancy of exact attainment on
  `Ω(s) ∩ vℕ`.
* **Finite-exponent membership criteria** (`ratMul_eq_iff_of_finiteExponents`,
  `mem_satClosedSet_iff_le_of_finiteExponents`, `mem_satOpenSet_iff_lt_of_finiteExponents`).

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2011.08264`, Section 3):
  * `\label{Lem_II.1.2_new}` (`main.tex:200–207`) — `lem_II_1_2_new`,
    `lem_II_1_2_new_finiteExponents`.
  * `\label{Lem_II.1.3_new}` (`main.tex:214–223`) — `lem_II_1_3_new_part1`,
    `lem_II_1_3_new_part2`.
  * Equations `\label{Big_frac_1}`–`\label{Big_frac_4}` (`main.tex:225–236`) —
    `mem_sat_mul_divNat_iff`, `le_multBoundNat`, `multBoundNat_dvd_le`, `multBoundNat_div_eq`,
    `multBoundNat_ratio_bounds`.
  * `\label{Lem_II.1.4_new}` (`main.tex:239–251`) — `satDensity`, `lem_II_1_4_new`.
  * `\label{Lem_II.1.5_new}` (`main.tex:255–262`) — `lem_II_1_5_new`,
    `not_lem_II_1_5_new_literal`.
  * `\label{Lem_II.1.6_new}` (`main.tex:275–279`) — `lem_II_1_6_new`.

## Formalization Notes

* `\label{Lem_II.1.5_new}` (`main.tex:255`): the literal statement writes `r(s') = (a / b) * r(s)`
  for `s' = (a / b) * s`, inverting the scaling factor; the paper's own proof
  (`main.tex:258–262`) and its application (`main.tex:294`) prove and use
  `r(s') = (b / a) * r(s)` (`lem_II_1_5_new`), while `not_lem_II_1_5_new_literal` disproves
  the literal `(a / b)` formula.
-/

public section

namespace Papers.arxiv_2011_08264

open TauCeti (Supernatural)
open TauCeti.Supernatural

section InfiniteType

private theorem ofNat_primePower_eq_zero_of_ne {p q : Nat.Primes} (hqp : q ≠ p) (m : ℕ) :
    ofNat ⟨(p : ℕ) ^ m, pow_pos (Nat.Prime.pos p.2) m⟩ q = 0 := by
  let pm : ℕ+ := ⟨(p : ℕ) ^ m, pow_pos (Nat.Prime.pos p.2) m⟩
  have hndvd : ¬ (q : ℕ) ∣ (pm : ℕ) := fun hdvd ↦
    hqp (Subtype.ext (((Nat.dvd_prime p.2).mp (Nat.Prime.dvd_of_dvd_pow q.2 hdvd)).resolve_left
      (Nat.Prime.ne_one q.2)))
  change ofNat pm q = 0
  rw [ofNat_apply_eq_factorization pm q, Nat.factorization_eq_zero_of_not_dvd hndvd,
    Nat.cast_zero]

private theorem divNat_eq_ofNat_mul_divNat {s : Supernatural} {b c q : ℕ+}
    (hc : c ∈ omegaSet s) (hbc : b * q = c) :
    divNat s b = ofNat q * divNat s c := by
  have hb : b ∈ omegaSet s := mem_omegaSet_of_dvd ⟨q, hbc.symm⟩ hc
  apply ofNat_mul_left_cancel b
  rw [ofNat_mul_divNat hb, ← mul_assoc, ← ofNat_mul, hbc, ofNat_mul_divNat hc]

private theorem mem_sat_mul_divNat_of_le {S : Set Supernatural} (hS : IsSaturated S)
    {s : Supernatural} (hs : s ∈ S) {b : ℕ+} (hb : b ∈ omegaSet s) {i n : ℕ+}
    (hin : i ≤ n) (hn : ofNat n * divNat s b ∈ S) : ofNat i * divNat s b ∈ S := by
  have hdiv : divNat s b ∈ S := hS.2.2.1 (divNat s b) s hs ⟨b, hb, ofNat_mul_divNat hb⟩
  exact hS.2.2.2 (divNat s b) hdiv n hn i hin

private theorem multBound_eq_top_iff {S : Set Supernatural} (hS : IsSaturated S)
    {s : Supernatural} (hs : s ∈ S) {b : ℕ+} (hb : b ∈ omegaSet s) :
    multBound S s b = ⊤ ↔ ∀ i : ℕ+, ofNat i * divNat s b ∈ S := by
  refine ⟨fun htop i ↦ ?_, fun hall ↦ ?_⟩
  · have hnot : ¬ ∀ j : ℕ+, ofNat j * divNat s b ∈ S → (j : ℕ) ≤ (i : ℕ) := by
      intro hle
      have hm_le : multBound S s b ≤ ((i : ℕ) : ℕ∞) := by
        rw [multBound_def]
        exact iSup₂_le fun j hj ↦ Nat.cast_le.mpr (hle j hj)
      rw [htop] at hm_le
      exact ENat.natCast_ne_top (i : ℕ) (top_unique hm_le)
    push Not at hnot
    rcases hnot with ⟨j, hj, hij⟩
    exact mem_sat_mul_divNat_of_le hS hs hb hij.le hj
  · cases hval : multBound S s b with
    | top => rfl
    | coe m =>
        let k : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
        have hle : ((k : ℕ) : ℕ∞) ≤ multBound S s b := by
          rw [multBound_def]
          exact le_iSup₂_of_le k (hall k) le_rfl
        rw [hval] at hle
        exact absurd (Nat.cast_le.mp hle) (Nat.not_succ_le_self m)

/-- **Lemma `Lem_II.1.2_new`** (`main.tex:200`): If `S` is saturated and `multBound S s₀ b₀ = ⊤`
for some `s₀ ∈ S` and `b₀ ∈ Ω(s₀)`, then `multBound S s b = ⊤` for every `s ∈ S` and
`b ∈ Ω(s)`. -/
theorem lem_II_1_2_new {S : Set Supernatural} (hS : IsSaturated S) {s₀ : Supernatural}
    (hs₀ : s₀ ∈ S) {b₀ : ℕ+} (hb₀ : b₀ ∈ omegaSet s₀) (hr₀ : multBound S s₀ b₀ = ⊤) :
    ∀ s ∈ S, ∀ b ∈ omegaSet s, multBound S s b = ⊤ := by
  have hall₀ : ∀ i : ℕ+, ofNat i * divNat s₀ b₀ ∈ S :=
    (multBound_eq_top_iff hS hs₀ hb₀).mp hr₀
  have hsame : ∀ b ∈ omegaSet s₀, multBound S s₀ b = ⊤ := by
    intro b hb
    let c : ℕ+ := PNat.lcm b₀ b
    have hc : c ∈ omegaSet s₀ := lcm_mem_omegaSet hb₀ hb
    obtain ⟨q₀, hq₀⟩ := PNat.dvd_lcm_left b₀ b
    obtain ⟨q, hq⟩ := PNat.dvd_lcm_right b₀ b
    have hdiv₀ : divNat s₀ b₀ = ofNat q₀ * divNat s₀ c :=
      divNat_eq_ofNat_mul_divNat hc hq₀.symm
    have hdivb : divNat s₀ b = ofNat q * divNat s₀ c :=
      divNat_eq_ofNat_mul_divNat hc hq.symm
    have hc_top : multBound S s₀ c = ⊤ := by
      rw [multBound_eq_top_iff hS hs₀ hc]
      intro i
      have hiq : ofNat (i * q₀) * divNat s₀ c ∈ S := by
        rw [ofNat_mul, mul_assoc, ← hdiv₀]
        exact hall₀ i
      have hile : i ≤ i * q₀ := show (i : ℕ) ≤ (i * q₀ : ℕ+) from
        Nat.le_mul_of_pos_right _ q₀.pos
      exact mem_sat_mul_divNat_of_le hS hs₀ hc hile hiq
    rw [multBound_eq_top_iff hS hs₀ hb]
    intro i
    rw [hdivb, ← mul_assoc, ← ofNat_mul]
    exact (multBound_eq_top_iff hS hs₀ hc).mp hc_top (i * q)
  intro s hs b hb
  obtain ⟨a, d, _, hd, rfl⟩ := rationallyConnected_iff_reduced.mp (hS.2.1 s₀ hs₀ s hs)
  have hred : ∃ a' b' : ℕ+, d * b' ∈ omegaSet s₀ ∧
      divNat (ratMul a d s₀) b = ratMul a' (d * b') s₀ :=
    ⟨_, _, divNat_ratMul_eq hd hb⟩
  obtain ⟨a', b', hdb', hdiv⟩ := hred
  rw [multBound_eq_top_iff hS hs hb]
  intro i
  rw [hdiv, ratMul_def, ← mul_assoc, ← ofNat_mul]
  exact (multBound_eq_top_iff hS hs₀ hdb').mp (hsame _ hdb') _

/-- Corollary of `Lem_II.1.2_new` (`main.tex:209`): Every `s ∈ S` in a finite-type saturated
set `S` has finite prime exponents (`s p ≠ ⊤` for all primes `p`). -/
theorem lem_II_1_2_new_finiteExponents {S : Set Supernatural} (hS : IsSaturated S)
    (hfin : IsFiniteType S) : ∀ s ∈ S, ∀ p : Nat.Primes, s p ≠ ⊤ := by
  intro s hs p hp
  have hall : ∀ i : ℕ+, ofNat i * divNat s 1 ∈ S := by
    intro i
    let n : ℕ+ := ⟨(p : ℕ) ^ (i : ℕ), pow_pos (Nat.Prime.pos p.2) _⟩
    have hns : ofNat n * s = s := by
      ext q
      rw [Supernatural.mul_apply]
      by_cases hqp : q = p
      · subst hqp; rw [hp, add_top]
      · rw [ofNat_primePower_eq_zero_of_ne hqp, zero_add]
    have hin : i ≤ n := (Nat.lt_pow_self (Nat.Prime.one_lt p.2) (n := (i : ℕ))).le
    rw [divNat_one]
    exact hS.2.2.2 s hs n (by rwa [hns]) i hin
  have htop : multBound S s 1 = ⊤ :=
    (multBound_eq_top_iff hS hs (one_mem_omegaSet s)).mpr hall
  exact hfin s hs 1 (one_mem_omegaSet s) htop

/-- **Lemma `Lem_II.1.3_new` (1)** (`main.tex:214`): For any Steinitz number `s₀`, the set
`satInftySet s₀` is a saturated set of infinite type. -/
theorem lem_II_1_3_new_part1 (s₀ : Supernatural) :
    IsSaturated (satInftySet s₀) ∧ IsInfiniteType (satInftySet s₀) := by
  have hsat := isSaturated_satInftySet s₀
  refine ⟨hsat, s₀, ?_, 1, one_mem_omegaSet s₀, ?_⟩
  · exact ⟨1, 1, one_mem_omegaSet s₀, (ratMul_one_one s₀).symm⟩
  · rw [multBound_eq_top_iff hsat ⟨1, 1, one_mem_omegaSet s₀, (ratMul_one_one s₀).symm⟩
      (one_mem_omegaSet s₀)]
    intro i
    rw [divNat_one]
    exact ⟨i, 1, one_mem_omegaSet s₀, (ratMul_one_right i s₀).symm⟩

/-- **Lemma `Lem_II.1.3_new` (2)** (`main.tex:216`): If `S` is a saturated set of infinite type,
then `S = satInftySet s` for every `s ∈ S`. -/
theorem lem_II_1_3_new_part2 {S : Set Supernatural} (hS : IsSaturated S)
    (hinf : IsInfiniteType S) : ∀ s ∈ S, S = satInftySet s := by
  intro s hs
  obtain ⟨s₀, hs₀, b₀, hb₀, hr₀⟩ := hinf
  have htop := lem_II_1_2_new hS hs₀ hb₀ hr₀
  ext t
  refine ⟨fun ht ↦ mem_satInftySet_iff_rationallyConnected.mpr (hS.2.1 s hs t ht), ?_⟩
  rintro ⟨a, b, hb, rfl⟩
  rw [ratMul_def]
  exact (multBound_eq_top_iff hS hs hb).mp (htop s hs b hb) a

end InfiniteType

section MultiplicityRatioBounds

private theorem multBoundNat_cast_eq {S : Set Supernatural} (hfin : IsFiniteType S)
    {s : Supernatural} (hs : s ∈ S) {b : ℕ+} (hb : b ∈ omegaSet s) :
    ((multBoundNat S s b : ℕ) : ℕ∞) = multBound S s b := by
  rw [multBoundNat_def, ENat.natCast_toNat (hfin s hs b hb)]

/-- For a finite-type saturated set `S`, `s ∈ S`, and `b ∈ Ω(s)`, a positive multiple
`ofNat i * divNat s b` lies in `S` if and only if `i ≤ multBoundNat S s b`. -/
theorem mem_sat_mul_divNat_iff {S : Set Supernatural} (hS : IsSaturated S)
    (hfin : IsFiniteType S) {s : Supernatural} (hs : s ∈ S) {b : ℕ+} (hb : b ∈ omegaSet s)
    {i : ℕ+} : ofNat i * divNat s b ∈ S ↔ (i : ℕ) ≤ multBoundNat S s b := by
  refine ⟨fun hi ↦ ?_, fun hle ↦ ?_⟩
  · have h1 : ((i : ℕ) : ℕ∞) ≤ multBound S s b := by
      rw [multBound_def]
      exact le_iSup₂_of_le i hi le_rfl
    rw [← multBoundNat_cast_eq hfin hs hb] at h1
    exact Nat.cast_le.mp h1
  · have hnot : ¬ ∀ j : ℕ+, ofNat j * divNat s b ∈ S → (j : ℕ) < (i : ℕ) := by
      intro hlt
      have hm_le : multBound S s b ≤ ((i - 1 : ℕ) : ℕ∞) := by
        rw [multBound_def]
        exact iSup₂_le fun j hj ↦ Nat.cast_le.mpr (Nat.le_pred_of_lt (hlt j hj))
      rw [← multBoundNat_cast_eq hfin hs hb] at hm_le
      have h1 := Nat.cast_le.mp hm_le
      have hi1 : 1 ≤ (i : ℕ) := i.pos
      omega
    push Not at hnot
    rcases hnot with ⟨j, hj, hij⟩
    exact mem_sat_mul_divNat_of_le hS hs hb hij hj

/-- For a finite-type saturated set `S`, `s ∈ S`, and `b ∈ Ω(s)`,
`b ≤ multBoundNat S s b`. -/
theorem le_multBoundNat {S : Set Supernatural} (hS : IsSaturated S)
    (hfin : IsFiniteType S) {s : Supernatural} (hs : s ∈ S) {b : ℕ+} (hb : b ∈ omegaSet s) :
    (b : ℕ) ≤ multBoundNat S s b :=
  (mem_sat_mul_divNat_iff hS hfin hs hb).mp (by rwa [ofNat_mul_divNat hb])

private theorem multBoundNat_pos {S : Set Supernatural} (hS : IsSaturated S)
    (hfin : IsFiniteType S) {s : Supernatural} (hs : s ∈ S) {b : ℕ+} (hb : b ∈ omegaSet s) :
    0 < multBoundNat S s b :=
  lt_of_lt_of_le b.pos (le_multBoundNat hS hfin hs hb)

/-- Inequality `(\ref{Big_frac_1})` (`main.tex:226`): For `b, c ∈ Ω(s)` with `b ∣ c`,
`multBoundNat S s b * (c / b) ≤ multBoundNat S s c`. -/
theorem multBoundNat_dvd_le {S : Set Supernatural} (hS : IsSaturated S)
    (hfin : IsFiniteType S) {s : Supernatural} (hs : s ∈ S) {b c : ℕ+}
    (hb : b ∈ omegaSet s) (hc : c ∈ omegaSet s) (hbc : b ∣ c) :
    multBoundNat S s b * ((c : ℕ) / (b : ℕ)) ≤ multBoundNat S s c := by
  let q : ℕ+ := ⟨(c : ℕ) / (b : ℕ), Nat.div_pos (Nat.le_of_dvd c.pos (PNat.dvd_iff.mp hbc))
    b.pos⟩
  have hbq : b * q = c := PNat.eq (Nat.mul_div_cancel' (PNat.dvd_iff.mp hbc))
  have hdiv := divNat_eq_ofNat_mul_divNat hc hbq
  let m : ℕ+ := ⟨multBoundNat S s b, multBoundNat_pos hS hfin hs hb⟩
  have hm_mem : ofNat m * divNat s b ∈ S :=
    (mem_sat_mul_divNat_iff hS hfin hs hb).mpr le_rfl
  have hmq_mem : ofNat (m * q) * divNat s c ∈ S := by
    rw [ofNat_mul, mul_assoc, ← hdiv]
    exact hm_mem
  exact (mem_sat_mul_divNat_iff hS hfin hs hc).mp hmq_mem

/-- Equation `(\ref{Big_frac_3})` (`main.tex:233`): For `b, c ∈ Ω(s)` with `b ∣ c`,
`multBoundNat S s b = multBoundNat S s c / (c / b)`. -/
theorem multBoundNat_div_eq {S : Set Supernatural} (hS : IsSaturated S)
    (hfin : IsFiniteType S) {s : Supernatural} (hs : s ∈ S) {b c : ℕ+}
    (hb : b ∈ omegaSet s) (hc : c ∈ omegaSet s) (hbc : b ∣ c) :
    multBoundNat S s b = multBoundNat S s c / ((c : ℕ) / (b : ℕ)) := by
  let q : ℕ+ := ⟨(c : ℕ) / (b : ℕ), Nat.div_pos (Nat.le_of_dvd c.pos (PNat.dvd_iff.mp hbc))
    b.pos⟩
  have hbq : b * q = c := PNat.eq (Nat.mul_div_cancel' (PNat.dvd_iff.mp hbc))
  have hle₁ : multBoundNat S s b ≤ multBoundNat S s c / (q : ℕ) :=
    (Nat.le_div_iff_mul_le q.pos).mpr (multBoundNat_dvd_le hS hfin hs hb hc hbc)
  have hq_le_c : (q : ℕ) ≤ (c : ℕ) := Nat.div_le_self _ _
  have hk_pos : 0 < multBoundNat S s c / (q : ℕ) :=
    Nat.div_pos (hq_le_c.trans (le_multBoundNat hS hfin hs hc)) q.pos
  let k : ℕ+ := ⟨multBoundNat S s c / (q : ℕ), hk_pos⟩
  have hk_mem : ofNat k * divNat s b ∈ S := by
    rw [divNat_eq_ofNat_mul_divNat hc hbq, ← mul_assoc, ← ofNat_mul]
    exact (mem_sat_mul_divNat_iff hS hfin hs hc).mpr (Nat.div_mul_le_self _ _)
  have hle₂ : (k : ℕ) ≤ multBoundNat S s b :=
    (mem_sat_mul_divNat_iff hS hfin hs hb).mp hk_mem
  exact Nat.le_antisymm hle₁ hle₂

/-- Inequalities `(\ref{Big_frac_4})` (`main.tex:236`): For `b, c ∈ Ω(s)` with `b ∣ c`,
`r_s(b) / b ≤ r_s(c) / c < r_s(b) / b + 1 / b`. -/
theorem multBoundNat_ratio_bounds {S : Set Supernatural} (hS : IsSaturated S)
    (hfin : IsFiniteType S) {s : Supernatural} (hs : s ∈ S) {b c : ℕ+}
    (hb : b ∈ omegaSet s) (hc : c ∈ omegaSet s) (hbc : b ∣ c) :
    (multBoundNat S s b : ℝ) / ((b : ℕ) : ℝ) ≤ (multBoundNat S s c : ℝ) / ((c : ℕ) : ℝ) ∧
      (multBoundNat S s c : ℝ) / ((c : ℕ) : ℝ) <
        (multBoundNat S s b : ℝ) / ((b : ℕ) : ℝ) + 1 / ((b : ℕ) : ℝ) := by
  let q : ℕ := (c : ℕ) / (b : ℕ)
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd c.pos (PNat.dvd_iff.mp hbc)) b.pos
  have hbc_nat : (b : ℕ) * q = (c : ℕ) := Nat.mul_div_cancel' (PNat.dvd_iff.mp hbc)
  have h1_nat : multBoundNat S s b * q ≤ multBoundNat S s c :=
    multBoundNat_dvd_le hS hfin hs hb hc hbc
  have h2_nat : multBoundNat S s c < (multBoundNat S s b + 1) * q := by
    rw [multBoundNat_div_eq hS hfin hs hb hc hbc, add_mul, one_mul]
    exact Nat.lt_div_mul_add hq_pos
  have hb_pos : (0 : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_pos.mpr b.pos
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hc_real : ((c : ℕ) : ℝ) = ((b : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hbc_nat.symm
  have h1_real : (multBoundNat S s b : ℝ) * (q : ℝ) ≤ (multBoundNat S s c : ℝ) := by
    exact_mod_cast h1_nat
  have h2_real : (multBoundNat S s c : ℝ) < ((multBoundNat S s b : ℝ) + 1) * (q : ℝ) := by
    exact_mod_cast h2_nat
  refine ⟨?_, ?_⟩
  · rw [hc_real, div_le_div_iff₀ hb_pos (mul_pos hb_pos hq_rpos)]
    linarith [mul_le_mul_of_nonneg_right h1_real hb_pos.le]
  · rw [hc_real, ← add_div, div_lt_div_iff₀ (mul_pos hb_pos hq_rpos) hb_pos]
    linarith [mul_lt_mul_of_pos_right h2_real hb_pos]

end MultiplicityRatioBounds

section DensityAndInvariants

/-- The inverse Dixmier–Baranov density invariant
`r_S(s) = sup { r_s(b) / b | b ∈ Ω(s) }` of a saturated set `S` at `s`. -/
@[expose] noncomputable def satDensity (S : Set Supernatural) (s : Supernatural) : ℝ :=
  sSup { x : ℝ | ∃ b ∈ omegaSet s, x = (multBoundNat S s b : ℝ) / ((b : ℕ) : ℝ) }

/-- Definitional unfolding of `satDensity`. -/
theorem satDensity_def (S : Set Supernatural) (s : Supernatural) :
    satDensity S s =
      sSup { x : ℝ | ∃ b ∈ omegaSet s, x = (multBoundNat S s b : ℝ) / ((b : ℕ) : ℝ) } := rfl

private theorem satDensity_bddAbove {S : Set Supernatural} (hS : IsSaturated S)
    (hfin : IsFiniteType S) {s : Supernatural} (hs : s ∈ S) {b₀ : ℕ+}
    (hb₀ : b₀ ∈ omegaSet s) :
    BddAbove { x : ℝ | ∃ b ∈ omegaSet s, x = (multBoundNat S s b : ℝ) / ((b : ℕ) : ℝ) } := by
  refine ⟨(multBoundNat S s b₀ : ℝ) / ((b₀ : ℕ) : ℝ) + 1 / ((b₀ : ℕ) : ℝ), ?_⟩
  rintro x ⟨b, hb, rfl⟩
  let c : ℕ+ := PNat.lcm b b₀
  have hc : c ∈ omegaSet s := lcm_mem_omegaSet hb hb₀
  have h1 := (multBoundNat_ratio_bounds hS hfin hs hb hc (PNat.dvd_lcm_left b b₀)).1
  have h2 := (multBoundNat_ratio_bounds hS hfin hs hb₀ hc (PNat.dvd_lcm_right b b₀)).2
  exact h1.trans h2.le

/-- For a finite-type saturated set `S`, `s ∈ S`, and `b ∈ Ω(s)`,
`r_s(b) / b ≤ satDensity S s`. -/
theorem multBoundNat_ratio_le_satDensity {S : Set Supernatural} (hS : IsSaturated S)
    (hfin : IsFiniteType S) {s : Supernatural} (hs : s ∈ S) {b : ℕ+} (hb : b ∈ omegaSet s) :
    (multBoundNat S s b : ℝ) / ((b : ℕ) : ℝ) ≤ satDensity S s :=
  le_csSup (satDensity_bddAbove hS hfin hs hb) ⟨b, hb, rfl⟩

/-- For a finite-type saturated set `S`, `s ∈ S`, and `b ∈ Ω(s)`,
`satDensity S s ≤ r_s(b) / b + 1 / b`. -/
theorem satDensity_le_ratio_add {S : Set Supernatural} (hS : IsSaturated S)
    (hfin : IsFiniteType S) {s : Supernatural} (hs : s ∈ S) {b : ℕ+} (hb : b ∈ omegaSet s) :
    satDensity S s ≤ (multBoundNat S s b : ℝ) / ((b : ℕ) : ℝ) + 1 / ((b : ℕ) : ℝ) := by
  have hne :
      { x : ℝ | ∃ d ∈ omegaSet s, x = (multBoundNat S s d : ℝ) / ((d : ℕ) : ℝ) }.Nonempty :=
    ⟨_, 1, one_mem_omegaSet s, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨d, hd, rfl⟩
  let c : ℕ+ := PNat.lcm d b
  have hc : c ∈ omegaSet s := lcm_mem_omegaSet hd hb
  have h1 := (multBoundNat_ratio_bounds hS hfin hs hd hc (PNat.dvd_lcm_left d b)).1
  have h2 := (multBoundNat_ratio_bounds hS hfin hs hb hc (PNat.dvd_lcm_right d b)).2
  exact h1.trans h2.le

/-- When `¬ s.IsNatural`, the filter `atTop ⊓ 𝓟 (omegaSet s)` on `ℕ+` is nontrivial. -/
theorem neBot_atTop_inf_omegaSet {s : Supernatural} (hs : ¬ s.IsNatural) :
    (Filter.atTop ⊓ Filter.principal (omegaSet s)).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hU
  obtain ⟨b, hb_mem, hb_gt⟩ := omegaSet_unbounded_of_not_isNatural hs (M : ℕ)
  exact ⟨b, hM b (show (M : ℕ) ≤ (b : ℕ) from hb_gt.le), hb_mem⟩

private theorem tendsto_pnat_coe_atTop :
    Filter.Tendsto (fun b : ℕ+ ↦ (b : ℕ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro n
  refine ⟨⟨max n 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)⟩, fun b hb ↦ ?_⟩
  exact (le_max_left n 1).trans hb

private theorem tendsto_one_div_pnat_zero :
    Filter.Tendsto (fun b : ℕ+ ↦ (1 : ℝ) / ((b : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
  (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp tendsto_pnat_coe_atTop

/-- **Lemma `Lem_II.1.4_new`** (`main.tex:239`): For a finite-type saturated set `S` and an
infinite Steinitz number `s ∈ S`, `1 ≤ satDensity S s`, the filter `atTop ⊓ 𝓟 (Ω(s))` is
nontrivial, and `multBoundNat S s b / b` converges to `satDensity S s` along `atTop ⊓ 𝓟 (Ω(s))`.
-/
theorem lem_II_1_4_new {S : Set Supernatural} (hS : IsSaturated S) (hfin : IsFiniteType S)
    {s : Supernatural} (hs : s ∈ S) (hs_inf : ¬ s.IsNatural) :
    1 ≤ satDensity S s ∧ (Filter.atTop ⊓ Filter.principal (omegaSet s)).NeBot ∧
      Filter.Tendsto (fun b : ℕ+ ↦ (multBoundNat S s b : ℝ) / ((b : ℕ) : ℝ))
        (Filter.atTop ⊓ Filter.principal (omegaSet s)) (nhds (satDensity S s)) := by
  refine ⟨?_, neBot_atTop_inf_omegaSet hs_inf, ?_⟩
  · have h1 : (1 : ℝ) ≤ (multBoundNat S s 1 : ℝ) / ((1 : ℕ+) : ℕ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (le_multBoundNat hS hfin hs (one_mem_omegaSet s))
    exact h1.trans (multBoundNat_ratio_le_satDensity hS hfin hs (one_mem_omegaSet s))
  · have hlow : Filter.Tendsto (fun b : ℕ+ ↦ satDensity S s - 1 / ((b : ℕ) : ℝ))
        (Filter.atTop ⊓ Filter.principal (omegaSet s)) (nhds (satDensity S s)) := by
      have ht := (tendsto_const_nhds (x := satDensity S s)).sub tendsto_one_div_pnat_zero
      rw [sub_zero] at ht
      exact ht.mono_left inf_le_left
    have hhigh : Filter.Tendsto (fun _ : ℕ+ ↦ satDensity S s)
        (Filter.atTop ⊓ Filter.principal (omegaSet s)) (nhds (satDensity S s)) :=
      tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self (omegaSet s))] with b hb
      linarith [satDensity_le_ratio_add hS hfin hs hb]
    · filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self (omegaSet s))] with b hb
      exact multBoundNat_ratio_le_satDensity hS hfin hs hb

private theorem satDensity_ofNat_mul {S : Set Supernatural} (hS : IsSaturated S)
    (hfin : IsFiniteType S) {s : Supernatural} (hs : s ∈ S) (hs_inf : ¬ s.IsNatural)
    (m : ℕ+) (hms : ofNat m * s ∈ S) :
    ((m : ℕ) : ℝ) * satDensity S (ofNat m * s) = satDensity S s := by
  have hms_inf : ¬ (ofNat m * s).IsNatural := by
    rw [← ratMul_one_right m s]
    exact (isNatural_ratMul_iff (one_mem_omegaSet s)).not.mpr hs_inf
  have hsub : omegaSet s ⊆ omegaSet (ofNat m * s) := fun b hb p ↦ by
    rw [Supernatural.mul_apply]
    exact (le_iff.mp hb p).trans le_add_self
  have hdiv : ∀ b ∈ omegaSet s, divNat (ofNat m * s) b = ofNat m * divNat s b := by
    intro b hb
    symm
    rw [eq_divNat_iff (hsub hb), mul_left_comm, ofNat_mul_divNat hb]
  have ⟨_, hne_s, hlim_s⟩ := lem_II_1_4_new hS hfin hs hs_inf
  have hlim_ms := (lem_II_1_4_new hS hfin hms hms_inf).2.2.mono_left
    (inf_le_inf_left Filter.atTop (Filter.principal_mono.mpr hsub))
  have hm_lim : Filter.Tendsto
      (fun b : ℕ+ ↦ ((m : ℕ) : ℝ) * ((multBoundNat S (ofNat m * s) b : ℝ) / ((b : ℕ) : ℝ)))
      (Filter.atTop ⊓ Filter.principal (omegaSet s))
      (nhds (((m : ℕ) : ℝ) * satDensity S (ofNat m * s))) :=
    tendsto_const_nhds.mul hlim_ms
  have hle₁ : ((m : ℕ) : ℝ) * satDensity S (ofNat m * s) ≤ satDensity S s := by
    refine le_of_tendsto_of_tendsto hm_lim hlim_s ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self (omegaSet s))] with b hb
    have hb' : b ∈ omegaSet (ofNat m * s) := hsub hb
    let rmb : ℕ+ := ⟨multBoundNat S (ofNat m * s) b, multBoundNat_pos hS hfin hms hb'⟩
    have hrmb_mem : ofNat (rmb * m) * divNat s b ∈ S := by
      rw [ofNat_mul, mul_assoc, ← hdiv b hb]
      exact (mem_sat_mul_divNat_iff hS hfin hms hb').mpr le_rfl
    have hnat : multBoundNat S (ofNat m * s) b * (m : ℕ) ≤ multBoundNat S s b :=
      (mem_sat_mul_divNat_iff hS hfin hs hb).mp hrmb_mem
    have hreal : ((m : ℕ) : ℝ) * (multBoundNat S (ofNat m * s) b : ℝ) ≤
        (multBoundNat S s b : ℝ) := by
      exact_mod_cast (mul_comm (m : ℕ) _ ▸ hnat)
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hreal (Nat.cast_nonneg _)
  have hsub_lim : Filter.Tendsto
      (fun b : ℕ+ ↦
        (multBoundNat S s b : ℝ) / ((b : ℕ) : ℝ) - ((m : ℕ) : ℝ) * (1 / ((b : ℕ) : ℝ)))
      (Filter.atTop ⊓ Filter.principal (omegaSet s)) (nhds (satDensity S s)) := by
    have ht := hlim_s.sub
      ((tendsto_const_nhds (x := ((m : ℕ) : ℝ))).mul
        (tendsto_one_div_pnat_zero.mono_left inf_le_left))
    simpa only [mul_zero, sub_zero] using ht
  have hle₂ : satDensity S s ≤ ((m : ℕ) : ℝ) * satDensity S (ofNat m * s) := by
    refine le_of_tendsto_of_tendsto hsub_lim hm_lim ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self (omegaSet s))] with b hb
    have hb' : b ∈ omegaSet (ofNat m * s) := hsub hb
    have hdiv_le : multBoundNat S s b / (m : ℕ) ≤ multBoundNat S (ofNat m * s) b := by
      by_cases h0 : multBoundNat S s b / (m : ℕ) = 0
      · rw [h0]; exact Nat.zero_le _
      · let k : ℕ+ := ⟨multBoundNat S s b / (m : ℕ), Nat.pos_of_ne_zero h0⟩
        have hk_mem : ofNat k * divNat (ofNat m * s) b ∈ S := by
          rw [hdiv b hb, ← mul_assoc, ← ofNat_mul]
          exact (mem_sat_mul_divNat_iff hS hfin hs hb).mpr (Nat.div_mul_le_self _ _)
        exact (mem_sat_mul_divNat_iff hS hfin hms hb').mp hk_mem
    have hlt_nat : multBoundNat S s b < (multBoundNat S s b / (m : ℕ) + 1) * (m : ℕ) := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add m.pos
    have h1 : (multBoundNat S s b : ℝ) ≤
        ((multBoundNat S (ofNat m * s) b : ℝ) + 1) * ((m : ℕ) : ℝ) := by
      have hle' : multBoundNat S s b ≤ (multBoundNat S (ofNat m * s) b + 1) * (m : ℕ) :=
        hlt_nat.le.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hdiv_le 1))
      exact_mod_cast hle'
    have hb_pos : (0 : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_pos.mpr b.pos
    have h2 : (multBoundNat S s b : ℝ) - ((m : ℕ) : ℝ) ≤
        ((m : ℕ) : ℝ) * (multBoundNat S (ofNat m * s) b : ℝ) := by
      linarith
    have h3 := div_le_div_of_nonneg_right h2 hb_pos.le
    linarith [show (multBoundNat S s b : ℝ) / ((b : ℕ) : ℝ) -
        ((m : ℕ) : ℝ) * (1 / ((b : ℕ) : ℝ)) =
        ((multBoundNat S s b : ℝ) - ((m : ℕ) : ℝ)) / ((b : ℕ) : ℝ) by ring,
      show ((m : ℕ) : ℝ) * ((multBoundNat S (ofNat m * s) b : ℝ) / ((b : ℕ) : ℝ)) =
        ((m : ℕ) : ℝ) * (multBoundNat S (ofNat m * s) b : ℝ) / ((b : ℕ) : ℝ) by ring, h3]
  exact le_antisymm hle₁ hle₂

/-- **Lemma `Lem_II.1.5_new` (sharp repair)** (`main.tex:255–262`): For a finite-type saturated
set `S` and infinite Steinitz numbers `s, s' ∈ S` with `s' = ratMul a b s` (`b ∈ Ω(s)`),
`satDensity S s' = (b / a) * satDensity S s`. (This matches the paper's proof
`main.tex:258–262` and usage `main.tex:294`, repairing the `(a / b)` typo in `main.tex:255`.) -/
theorem lem_II_1_5_new {S : Set Supernatural} (hS : IsSaturated S) (hfin : IsFiniteType S)
    {s s' : Supernatural} (hs : s ∈ S) (hs' : s' ∈ S) (hs_inf : ¬ s.IsNatural)
    {a b : ℕ+} (hb : b ∈ omegaSet s) (hs'eq : s' = ratMul a b s) :
    satDensity S s' = (((b : ℕ) : ℝ) / ((a : ℕ) : ℝ)) * satDensity S s := by
  let t : Supernatural := divNat s b
  have ht : t ∈ S := hS.2.2.1 t s hs ⟨b, hb, ofNat_mul_divNat hb⟩
  have ht_inf : ¬ t.IsNatural := by
    dsimp only [t]
    rw [← ratMul_one_left b s, isNatural_ratMul_iff hb]
    exact hs_inf
  have hb_mul : ofNat b * t = s := ofNat_mul_divNat hb
  have ha_mul : ofNat a * t = s' := by rw [hs'eq, ratMul_def]
  have h1 := satDensity_ofNat_mul hS hfin ht ht_inf b (hb_mul ▸ hs)
  have h2 := satDensity_ofNat_mul hS hfin ht ht_inf a (ha_mul ▸ hs')
  rw [hb_mul] at h1
  rw [ha_mul] at h2
  have ha_ne : ((a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.ne_zero
  rw [← h1] at h2
  field_simp [ha_ne]
  linarith [h2]

/-- When all prime exponents of `s` are finite, `ratMul a₁ b₁ s = ratMul a₂ b₂ s` with
`b₁, b₂ ∈ Ω(s)` holds if and only if `a₁ * b₂ = a₂ * b₁`. -/
theorem ratMul_eq_iff_of_finiteExponents {s : Supernatural} (hs_fin : ∀ p, s p ≠ ⊤)
    {a₁ b₁ a₂ b₂ : ℕ+} (hb₁ : b₁ ∈ omegaSet s) (hb₂ : b₂ ∈ omegaSet s) :
    ratMul a₁ b₁ s = ratMul a₂ b₂ s ↔ a₁ * b₂ = a₂ * b₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply ofNat_mul_right_cancel hs_fin
    have h1 := congrArg (fun u ↦ ofNat (b₁ * b₂) * u) h
    have hl : ofNat (b₁ * b₂) * ratMul a₁ b₁ s = ofNat (a₁ * b₂) * s := by
      rw [ofNat_mul, mul_comm (ofNat b₁), mul_assoc, ofNat_mul_ratMul hb₁, ← mul_assoc,
        mul_comm (ofNat b₂), ← ofNat_mul]
    have hr : ofNat (b₁ * b₂) * ratMul a₂ b₂ s = ofNat (a₂ * b₁) * s := by
      rw [ofNat_mul, mul_assoc, ofNat_mul_ratMul hb₂, ← mul_assoc, mul_comm (ofNat b₁),
        ← ofNat_mul]
    rwa [hl, hr] at h1
  · apply ofNat_mul_left_cancel (b₁ * b₂)
    calc
      ofNat (b₁ * b₂) * ratMul a₁ b₁ s
          = ofNat (a₁ * b₂) * s := by
            rw [ofNat_mul, mul_comm (ofNat b₁), mul_assoc, ofNat_mul_ratMul hb₁, ← mul_assoc,
              mul_comm (ofNat b₂), ← ofNat_mul]
      _ = ofNat (a₂ * b₁) * s := by rw [h]
      _ = ofNat (b₁ * b₂) * ratMul a₂ b₂ s := by
            symm
            rw [ofNat_mul, mul_assoc, ofNat_mul_ratMul hb₂, ← mul_assoc, mul_comm (ofNat b₁),
              ← ofNat_mul]

/-- When all prime exponents of `s` are finite and `b ∈ Ω(s)`, `ratMul i b s ∈ satClosedSet r s`
holds if and only if `(i : ℝ) ≤ r * (b : ℝ)`. -/
theorem mem_satClosedSet_iff_le_of_finiteExponents {s : Supernatural}
    (hs_fin : ∀ p, s p ≠ ⊤) {r : ℝ} {i b : ℕ+} (hb : b ∈ omegaSet s) :
    ratMul i b s ∈ satClosedSet r s ↔ ((i : ℕ) : ℝ) ≤ r * ((b : ℕ) : ℝ) := by
  refine ⟨?_, fun hi ↦ ⟨i, b, hb, hi, rfl⟩⟩
  rintro ⟨a, c, hc, hac, heq⟩
  have hnat := (ratMul_eq_iff_of_finiteExponents hs_fin hb hc).mp heq
  have hreal : ((i : ℕ) : ℝ) * ((c : ℕ) : ℝ) = ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ) := by
    exact_mod_cast congrArg PNat.val hnat
  have hc_pos : (0 : ℝ) < ((c : ℕ) : ℝ) := Nat.cast_pos.mpr c.pos
  have hb_pos : (0 : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_pos.mpr b.pos
  exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right hac hb_pos.le]) hc_pos

/-- When all prime exponents of `s` are finite and `b ∈ Ω(s)`, `ratMul i b s ∈ satOpenSet r s`
holds if and only if `(i : ℝ) < r * (b : ℝ)`. -/
theorem mem_satOpenSet_iff_lt_of_finiteExponents {s : Supernatural}
    (hs_fin : ∀ p, s p ≠ ⊤) {r : ℝ} {i b : ℕ+} (hb : b ∈ omegaSet s) :
    ratMul i b s ∈ satOpenSet r s ↔ ((i : ℕ) : ℝ) < r * ((b : ℕ) : ℝ) := by
  refine ⟨?_, fun hi ↦ ⟨i, b, hb, hi, rfl⟩⟩
  rintro ⟨a, c, hc, hac, heq⟩
  have hnat := (ratMul_eq_iff_of_finiteExponents hs_fin hb hc).mp heq
  have hreal : ((i : ℕ) : ℝ) * ((c : ℕ) : ℝ) = ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ) := by
    exact_mod_cast congrArg PNat.val hnat
  have hc_pos : (0 : ℝ) < ((c : ℕ) : ℝ) := Nat.cast_pos.mpr c.pos
  have hb_pos : (0 : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_pos.mpr b.pos
  exact lt_of_mul_lt_mul_right (by linarith [mul_lt_mul_of_pos_right hac hb_pos]) hc_pos.le

private theorem isFiniteType_satClosedSet_of_finiteExponents {s : Supernatural}
    (hs_fin : ∀ p, s p ≠ ⊤) {r : ℝ} (hr : 1 ≤ r) :
    IsFiniteType (satClosedSet r s) := by
  rintro t ht c hc
  rcases ht with ⟨a, b, hb, hab, rfl⟩
  have hred : ∃ a' c' : ℕ+, b * c' ∈ omegaSet s ∧
      divNat (ratMul a b s) c = ratMul a' (b * c') s :=
    ⟨_, _, divNat_ratMul_eq hb hc⟩
  obtain ⟨a', c', hbc', hdiv⟩ := hred
  obtain ⟨N, hN⟩ := exists_nat_gt (r * (((b * c' : ℕ+) : ℕ) : ℝ))
  intro htop
  have hsat := isSaturated_satClosedSet hr s
  let i : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
  have himem : ofNat i * divNat (ratMul a b s) c ∈ satClosedSet r s :=
    (multBound_eq_top_iff hsat ⟨a, b, hb, hab, rfl⟩ hc).mp htop i
  have hia : ofNat i * divNat (ratMul a b s) c = ratMul (i * a') (b * c') s := by
    rw [hdiv, ratMul_def, ratMul_def, ofNat_mul, mul_assoc]
  rw [hia, mem_satClosedSet_iff_le_of_finiteExponents hs_fin hbc'] at himem
  have hN_lt : (N : ℝ) < (((i * a' : ℕ+) : ℕ) : ℝ) := by
    have hnat : N < ((i * a' : ℕ+) : ℕ) :=
      lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_mul_of_pos_right _ a'.pos)
    exact_mod_cast hnat
  linarith

/-- Disproof of the literal formula in `\label{Lem_II.1.5_new}` (`main.tex:255`) under standard
Lean axioms: `S = satClosedSet 2 s` for `s = ∏_p p` satisfies `s, ratMul 2 1 s ∈ S`, yet
`satDensity S (ratMul 2 1 s) = 1 ≠ (2 / 1) * 2 = 4`. -/
theorem not_lem_II_1_5_new_literal :
    ¬ ∀ (S : Set Supernatural), IsSaturated S → IsFiniteType S →
      ∀ (s s' : Supernatural), s ∈ S → s' ∈ S → ¬ s.IsNatural → ¬ s'.IsNatural →
        ∀ (a b : ℕ+), b ∈ omegaSet s → s' = ratMul a b s →
          satDensity S s' = (((a : ℕ) : ℝ) / ((b : ℕ) : ℝ)) * satDensity S s := by
  intro h
  let s₀ : Supernatural := ofFun fun _ ↦ 1
  have hs₀_fin : ∀ p, s₀ p ≠ ⊤ := fun p ↦ by
    change (ofFun fun _ ↦ (1 : ℕ∞)) p ≠ ⊤
    rw [ofFun_apply]; exact ENat.one_ne_top
  have hs₀_inf : ¬ s₀.IsNatural := by
    intro hnat
    obtain ⟨m, hm⟩ := isNatural_def.mp hnat
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ((m : ℕ) + 1)
    let q : Nat.Primes := ⟨p, hp_prime⟩
    have hndvd : ¬ p ∣ (m : ℕ) := Nat.not_dvd_of_pos_of_lt m.pos (by omega)
    have h0 : ofNat m q = 0 := by
      rw [ofNat_apply_eq_factorization, Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.cast_zero]
    have h1 : s₀ q = 1 := ofFun_apply _ q
    rw [hm, h1] at h0
    exact one_ne_zero h0
  let S : Set Supernatural := satClosedSet 2 s₀
  have hS : IsSaturated S := isSaturated_satClosedSet (by norm_num : (1 : ℝ) ≤ 2) s₀
  have hfin : IsFiniteType S := isFiniteType_satClosedSet_of_finiteExponents hs₀_fin (by norm_num)
  have hs₀_mem : s₀ ∈ S := ⟨1, 1, one_mem_omegaSet s₀, by norm_num, (ratMul_one_one s₀).symm⟩
  let two : ℕ+ := ⟨2, by decide⟩
  let s' : Supernatural := ratMul two 1 s₀
  have hs'_mem : s' ∈ S := ⟨two, 1, one_mem_omegaSet s₀, by norm_num [two], rfl⟩
  have hs'_inf : ¬ s'.IsNatural := (isNatural_ratMul_iff (one_mem_omegaSet s₀)).not.mpr hs₀_inf
  have hdens₀ : satDensity S s₀ = 2 := by
    have hset : ∀ b ∈ omegaSet s₀, multBoundNat S s₀ b = 2 * (b : ℕ) := by
      intro b hb
      let k : ℕ+ := ⟨2 * (b : ℕ), Nat.mul_pos (by decide) b.pos⟩
      let k1 : ℕ+ := ⟨2 * (b : ℕ) + 1, Nat.succ_pos _⟩
      have hk_real : ((k : ℕ) : ℝ) = 2 * ((b : ℕ) : ℝ) := by
        change ((2 * (b : ℕ) : ℕ) : ℝ) = 2 * ((b : ℕ) : ℝ)
        push_cast; ring
      have hk1_real : ((k1 : ℕ) : ℝ) = 2 * ((b : ℕ) : ℝ) + 1 := by
        change ((2 * (b : ℕ) + 1 : ℕ) : ℝ) = 2 * ((b : ℕ) : ℝ) + 1
        push_cast; ring
      have hle : 2 * (b : ℕ) ≤ multBoundNat S s₀ b := by
        have hm := (mem_sat_mul_divNat_iff hS hfin hs₀_mem hb (i := k)).mp
        have hmem : ofNat k * divNat s₀ b ∈ S := by
          rw [← ratMul_def]
          exact (mem_satClosedSet_iff_le_of_finiteExponents hs₀_fin hb).mpr (by linarith)
        exact hm hmem
      have hlt : multBoundNat S s₀ b < 2 * (b : ℕ) + 1 := by
        by_contra hnot
        have hge : 2 * (b : ℕ) + 1 ≤ multBoundNat S s₀ b := not_lt.mp hnot
        have hm := (mem_sat_mul_divNat_iff hS hfin hs₀_mem hb (i := k1)).mpr hge
        rw [← ratMul_def, mem_satClosedSet_iff_le_of_finiteExponents hs₀_fin hb] at hm
        linarith
      omega
    have hconst : ∀ x ∈ { x : ℝ | ∃ b ∈ omegaSet s₀,
        x = (multBoundNat S s₀ b : ℝ) / ((b : ℕ) : ℝ) }, x = 2 := by
      rintro _ ⟨b, hb, rfl⟩
      rw [hset b hb, Nat.cast_mul]
      have hb_ne : ((b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.ne_zero
      field_simp [hb_ne]; norm_num
    rw [satDensity_def]
    refine le_antisymm (csSup_le ⟨_, 1, one_mem_omegaSet s₀, rfl⟩ fun x hx ↦ (hconst x hx).le) ?_
    exact (hconst _ ⟨1, one_mem_omegaSet s₀, rfl⟩).symm.le.trans
      (le_csSup (satDensity_bddAbove hS hfin hs₀_mem (one_mem_omegaSet s₀))
        ⟨1, one_mem_omegaSet s₀, rfl⟩)
  have hrepair := lem_II_1_5_new hS hfin hs₀_mem hs'_mem hs₀_inf (one_mem_omegaSet s₀) rfl
  have hlit := h S hS hfin s₀ s' hs₀_mem hs'_mem hs₀_inf hs'_inf two 1 (one_mem_omegaSet s₀) rfl
  rw [hdens₀] at hrepair hlit
  norm_num [two] at hrepair hlit
  linarith

/-- **Lemma `Lem_II.1.6_new`** (`main.tex:275`): Suppose `S` is a finite-type saturated set,
`s ∈ S`, and `satDensity S s = u / v`. If `multBoundNat S s b₀ = (u / v) * b₀` for one
`b₀ ∈ Ω(s) ∩ vℕ`, then `multBoundNat S s b = (u / v) * b` for all `b ∈ Ω(s) ∩ vℕ`. -/
theorem lem_II_1_6_new {S : Set Supernatural} (hS : IsSaturated S) (hfin : IsFiniteType S)
    {s : Supernatural} (hs : s ∈ S) {u v : ℕ+}
    (hr : satDensity S s = ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ))
    (hex : ∃ b₀ ∈ omegaSet s, v ∣ b₀ ∧
      (multBoundNat S s b₀ : ℝ) = (((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)) * ((b₀ : ℕ) : ℝ)) :
    ∀ b ∈ omegaSet s, v ∣ b →
      (multBoundNat S s b : ℝ) = (((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)) * ((b : ℕ) : ℝ) := by
  have hstep : ∀ {b c : ℕ+}, b ∈ omegaSet s → c ∈ omegaSet s → v ∣ b → v ∣ c → b ∣ c →
      ((multBoundNat S s b : ℝ) = (((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)) * ((b : ℕ) : ℝ) ↔
       (multBoundNat S s c : ℝ) = (((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)) * ((c : ℕ) : ℝ)) := by
    intro b c hb hc hvb hvc hbc
    have hb_pos : (0 : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_pos.mpr b.pos
    have hc_pos : (0 : ℝ) < ((c : ℕ) : ℝ) := Nat.cast_pos.mpr c.pos
    have hbounds := multBoundNat_ratio_bounds hS hfin hs hb hc hbc
    have hle_c : (multBoundNat S s c : ℝ) / ((c : ℕ) : ℝ) ≤ ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ) :=
      hr ▸ multBoundNat_ratio_le_satDensity hS hfin hs hc
    have hle_b : (multBoundNat S s b : ℝ) / ((b : ℕ) : ℝ) ≤ ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ) :=
      hr ▸ multBoundNat_ratio_le_satDensity hS hfin hs hb
    refine ⟨fun hmb ↦ ?_, fun hmc ↦ ?_⟩
    · have heq_div :
          (multBoundNat S s b : ℝ) / ((b : ℕ) : ℝ) = ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ) := by
        rw [hmb, mul_div_cancel_right₀ _ hb_pos.ne']
      have hdiv_c : (multBoundNat S s c : ℝ) / ((c : ℕ) : ℝ) = ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ) :=
        le_antisymm hle_c (heq_div ▸ hbounds.1)
      exact (div_eq_iff hc_pos.ne').mp hdiv_c
    · have hdiv_c : (multBoundNat S s c : ℝ) / ((c : ℕ) : ℝ) = ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ) := by
        rw [hmc, mul_div_cancel_right₀ _ hc_pos.ne']
      have hlt_b : ((u : ℕ) : ℝ) / ((v : ℕ) : ℝ) * ((b : ℕ) : ℝ) - 1 <
          (multBoundNat S s b : ℝ) := by
        have hlt1 := hbounds.2
        rw [hdiv_c] at hlt1
        have hmul := mul_lt_mul_of_pos_right hlt1 hb_pos
        have h1 : ((multBoundNat S s b : ℝ) / ((b : ℕ) : ℝ) + 1 / ((b : ℕ) : ℝ)) *
            ((b : ℕ) : ℝ) = (multBoundNat S s b : ℝ) + 1 := by
          field_simp [hb_pos.ne']
        linarith
      let k : ℕ := (u : ℕ) * ((b : ℕ) / (v : ℕ))
      have hk_real : (k : ℝ) = (((u : ℕ) : ℝ) / ((v : ℕ) : ℝ)) * ((b : ℕ) : ℝ) := by
        have hbv : (v : ℕ) * ((b : ℕ) / (v : ℕ)) = (b : ℕ) :=
          Nat.mul_div_cancel' (PNat.dvd_iff.mp hvb)
        have hv_ne : ((v : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.ne_zero
        have hb_real : ((b : ℕ) : ℝ) = ((v : ℕ) : ℝ) * (((b : ℕ) / (v : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast hbv.symm
        dsimp only [k]
        rw [Nat.cast_mul, hb_real]
        field_simp [hv_ne]
      have hk_le : multBoundNat S s b ≤ k := by
        refine Nat.cast_le (α := ℝ).mp ?_
        rw [hk_real]
        exact (div_le_iff₀ hb_pos).mp hle_b
      have hk_gt : k - 1 < multBoundNat S s b := by
        by_cases hk0 : k = 0
        · rw [hk0, zero_tsub]; exact multBoundNat_pos hS hfin hs hb
        · refine Nat.cast_lt (α := ℝ).mp ?_
          rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one, hk_real]
          exact hlt_b
      have hnat_eq : multBoundNat S s b = k := by omega
      rw [hnat_eq, hk_real]
  obtain ⟨b₀, hb₀, hvb₀, hmb₀⟩ := hex
  intro b hb hvb
  let c : ℕ+ := PNat.lcm b₀ b
  have hc : c ∈ omegaSet s := lcm_mem_omegaSet hb₀ hb
  have hvc : v ∣ c := dvd_trans hvb₀ (PNat.dvd_lcm_left b₀ b)
  have h1 := (hstep hb₀ hc hvb₀ hvc (PNat.dvd_lcm_left b₀ b)).mp hmb₀
  exact (hstep hb hc hvb hvc (PNat.dvd_lcm_right b₀ b)).mpr h1

end DensityAndInvariants

end Papers.arxiv_2011_08264
