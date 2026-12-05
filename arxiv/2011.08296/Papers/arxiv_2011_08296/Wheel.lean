/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krisztián Dsupin, Szabolcs Tengely,
   "Discrete logarithm problem in some families of sandpile groups", arXiv:2011.08296,
   https://arxiv.org/abs/2011.08296. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WheelGenerators
public import Papers.arxiv_2011_08296.Defs
public import Papers.arxiv_2011_08296.MonodromyDLP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3: Discrete Logarithm Problem in Wheel Graphs

This module formalizes Section 3 (`DLP in wheel graphs`, `L251–406`, Figure 2, Tables 1–2, Biggs's
generators, and the worked example `W_7`) of Dsupin and Tengely,
*Discrete logarithm problem in some families of sandpile groups* (`arXiv:2011.08296`), inside
`namespace Papers.arxiv_2011_08296` under standard Lean axioms.

## Main declarations

1. **Parametric wheel critical group structure & Biggs generators (`L252, L329–338`)**:
   `wheelGraphCriticalGroupEquivOdd`, `wheelGraphCriticalGroupEquivEven`,
   `natCard_wheelGraph_criticalGroup`, `spanningTreeCount_wheelGraph`,
   `natCard_wheelGraph_criticalGroup_of_odd`, `natCard_wheelGraph_criticalGroup_of_even`,
   `not_isAddCyclic_wheelGraph_criticalGroup`, `oddWheel_zsmul_eq_iff_criticalGroupPairing_eq`,
   `oddWheel_nsmul_eq_iff_criticalGroupPairing_eq`.
2. **Table 1 (`n = 3..10`, `L322–328`)**:
   `natCard_wheelGraph_criticalGroup_3` .. `natCard_wheelGraph_criticalGroup_10`,
   `wheelGraph_table1_orders`.
3. **Table 2 (`n = 29, 31, ..., 45`, `L388–405`)**:
   `natCard_wheelGraph_criticalGroup_29` .. `natCard_wheelGraph_criticalGroup_45`,
   `wheelGraph_table2_orders`.
4. **Figure 2 & `W_7` worked example (`L253–320, L338–387`)**:
   `w7_adj_zero_iff`, `w7_adj_succ_iff`, `w7_lapMatrix_submatrix_eq`,
   `w7_isMoorePenroseInverse`, `w7_lapMatrix_pinv_submatrix_eq`, `w7CriticalGroupEquiv`,
   `w7_addSubgroup_closure_gens_eq_top`, `w7_monodromyDot_div1_gen1` ..
   `w7_criticalGroupPairing_div2_gen2`, `w7_diophantine_eq1_iff`, `w7_diophantine_eq2_iff`,
   `w7_criticalGroup_dlp_iff`, `w7Config1`, `w7Config2`, `w7_detStab_fifteen`,
   `w7_sandpile_dlp_iff`.

## Source correspondence

- `DLP_Sandpile_DsupinTengely.tex`, Section 3 (`L251–406`).

## Formalization Notes

None for Section 3.
-/

public section

namespace Papers.arxiv_2011_08296

open Matrix SimpleGraph

/-! ### 1. Parametric Wheel Critical Group Structure & Biggs Generators (`L252, L329–338`) -/

section ParametricWheel

/-- For every odd `n ≥ 3`, `(wheelGraph n).criticalGroup` is isomorphic to
`ZMod (Nat.lucas n) × ZMod (Nat.lucas n)`. -/
noncomputable def wheelGraphCriticalGroupEquivOdd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (wheelGraph n).criticalGroup ≃+ ZMod (Nat.lucas n) × ZMod (Nat.lucas n) :=
  (wheelCriticalGroupEquivCriticalGroup n).symm.trans (wheelCriticalGroupEquivOdd hn hodd)

/-- For every even `n ≥ 3`, `(wheelGraph n).criticalGroup` is isomorphic to
`ZMod (Nat.fib n) × ZMod (5 * Nat.fib n)`. -/
noncomputable def wheelGraphCriticalGroupEquivEven {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    (wheelGraph n).criticalGroup ≃+ ZMod (Nat.fib n) × ZMod (5 * Nat.fib n) :=
  (wheelCriticalGroupEquivCriticalGroup n).symm.trans (wheelCriticalGroupEquivEven hn heven)

/-- For every `n ≥ 3`, the critical group of `wheelGraph n` has order `Nat.lucas (2 * n) - 2`. -/
theorem natCard_wheelGraph_criticalGroup {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (wheelGraph n).criticalGroup = Nat.lucas (2 * n) - 2 := by
  rw [← Nat.card_congr (wheelCriticalGroupEquivCriticalGroup n).toEquiv]
  exact natCard_wheelCriticalGroup hn

/-- For every `n ≥ 3`, the number of spanning trees of `wheelGraph n` equals
`Nat.lucas (2 * n) - 2`. -/
theorem spanningTreeCount_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    (wheelGraph n).spanningTreeCount = Nat.lucas (2 * n) - 2 := by
  rw [← (wheelGraph_connected n).natCard_criticalGroup_eq_spanningTreeCount]
  exact natCard_wheelGraph_criticalGroup hn

/-- For every odd `n ≥ 3`, the critical group of `wheelGraph n` has order `(Nat.lucas n) ^ 2`. -/
theorem natCard_wheelGraph_criticalGroup_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Nat.card (wheelGraph n).criticalGroup = Nat.lucas n ^ 2 := by
  rw [Nat.card_congr (wheelGraphCriticalGroupEquivOdd hn hodd).toEquiv, Nat.card_prod,
    Nat.card_zmod, sq]

/-- For every even `n ≥ 3`, the critical group of `wheelGraph n` has order
`5 * (Nat.fib n) ^ 2`. -/
theorem natCard_wheelGraph_criticalGroup_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    Nat.card (wheelGraph n).criticalGroup = 5 * Nat.fib n ^ 2 := by
  rw [Nat.card_congr (wheelGraphCriticalGroupEquivEven hn heven).toEquiv, Nat.card_prod,
    Nat.card_zmod, Nat.card_zmod]
  ring

/-- For every `n ≥ 3`, `(wheelGraph n).criticalGroup` is not cyclic. -/
theorem not_isAddCyclic_wheelGraph_criticalGroup {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsAddCyclic (wheelGraph n).criticalGroup := by
  rw [← (wheelCriticalGroupEquivCriticalGroup n).isAddCyclic]
  exact not_isAddCyclic_wheelCriticalGroup hn

/-- **Odd-`n` Wheel DLP Reduction (`ℤ`-scalar form, `L329–338`)**: for `r ≥ 1`, let
`g₁ = wheelLiftDegZero (2 * r + 1) (biggsWheelGen r)` and
`g₂ = wheelLiftDegZero (2 * r + 1) (fun j ↦ biggsWheelGen r (j - 1))`. Then
`(x : ℤ) • c₁ = c₂` in `(wheelGraph (2 * r + 1)).criticalGroup` holds if and only if
`(x : ℤ) • ⟨c₁, [g₁]⟩ = ⟨c₂, [g₁]⟩` and `(x : ℤ) • ⟨c₁, [g₂]⟩ = ⟨c₂, [g₂]⟩` in
`AddCircle (1 : ℝ)`. -/
theorem oddWheel_zsmul_eq_iff_criticalGroupPairing_eq {r : ℕ} (hr : 1 ≤ r)
    (c₁ c₂ : (wheelGraph (2 * r + 1)).criticalGroup) (x : ℤ) :
    let hconn := wheelGraph_connected (2 * r + 1)
    let g₁ := wheelLiftDegZero (2 * r + 1) (biggsWheelGen r)
    let g₂ := wheelLiftDegZero (2 * r + 1) (fun j ↦ biggsWheelGen r (j - 1))
    x • c₁ = c₂ ↔
      x • criticalGroupPairing hconn c₁ (hconn.toCriticalGroup g₁) =
          criticalGroupPairing hconn c₂ (hconn.toCriticalGroup g₁) ∧
        x • criticalGroupPairing hconn c₁ (hconn.toCriticalGroup g₂) =
          criticalGroupPairing hconn c₂ (hconn.toCriticalGroup g₂) := by
  intro hconn g₁ g₂
  let gen : Fin 2 → (wheelGraph (2 * r + 1)).criticalGroup :=
    ![hconn.toCriticalGroup g₁, hconn.toCriticalGroup g₂]
  have hrange : Set.range gen = {hconn.toCriticalGroup g₁, hconn.toCriticalGroup g₂} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, gen]
    tauto
  have hgen : AddSubgroup.closure (Set.range gen) = ⊤ := by
    rw [hrange]
    exact addSubgroup_closure_biggsWheelGen_criticalGroup_eq_top hr
  simpa [gen, Fin.forall_fin_two] using
    zsmul_eq_iff_forall_criticalGroupPairing_eq hconn hgen c₁ c₂ x

/-- **Odd-`n` Wheel DLP Reduction (`ℕ`-scalar form, `L329–338`)**. -/
theorem oddWheel_nsmul_eq_iff_criticalGroupPairing_eq {r : ℕ} (hr : 1 ≤ r)
    (c₁ c₂ : (wheelGraph (2 * r + 1)).criticalGroup) (x : ℕ) :
    let hconn := wheelGraph_connected (2 * r + 1)
    let g₁ := wheelLiftDegZero (2 * r + 1) (biggsWheelGen r)
    let g₂ := wheelLiftDegZero (2 * r + 1) (fun j ↦ biggsWheelGen r (j - 1))
    x • c₁ = c₂ ↔
      (x : ℤ) • criticalGroupPairing hconn c₁ (hconn.toCriticalGroup g₁) =
          criticalGroupPairing hconn c₂ (hconn.toCriticalGroup g₁) ∧
        (x : ℤ) • criticalGroupPairing hconn c₁ (hconn.toCriticalGroup g₂) =
          criticalGroupPairing hconn c₂ (hconn.toCriticalGroup g₂) := by
  simpa [natCast_zsmul] using oddWheel_zsmul_eq_iff_criticalGroupPairing_eq hr c₁ c₂ (x : ℤ)

end ParametricWheel

/-! ### 2. Table 1 (`n = 3..10`, `L322–328`) and Table 2 (`n = 29..45`, `L388–405`) -/

section Tables

private lemma fib_3_eq : Nat.fib 3 = 2 := by decide
private lemma fib_4_eq : Nat.fib 4 = 3 := by decide
private lemma fib_5_eq : Nat.fib 5 = 5 := by decide
private lemma fib_6_eq : Nat.fib 6 = 8 := by decide
private lemma fib_7_eq : Nat.fib 7 = 13 := by decide
private lemma fib_8_eq : Nat.fib 8 = 21 := by decide
private lemma fib_9_eq : Nat.fib 9 = 34 := by decide
private lemma fib_10_eq : Nat.fib 10 = 55 := by decide

private lemma lucas_3_eq : Nat.lucas 3 = 4 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
private lemma lucas_4_eq : Nat.lucas 4 = 7 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, lucas_3_eq]
private lemma lucas_5_eq : Nat.lucas 5 = 11 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, Nat.lucas_add_two, lucas_3_eq, lucas_4_eq]
private lemma lucas_6_eq : Nat.lucas 6 = 18 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, Nat.lucas_add_two, lucas_4_eq, lucas_5_eq]
private lemma lucas_7_eq : Nat.lucas 7 = 29 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, Nat.lucas_add_two, lucas_5_eq, lucas_6_eq]
private lemma lucas_8_eq : Nat.lucas 8 = 47 := by
  rw [show (8 : ℕ) = 6 + 2 from rfl, Nat.lucas_add_two, lucas_6_eq, lucas_7_eq]
private lemma lucas_9_eq : Nat.lucas 9 = 76 := by
  rw [show (9 : ℕ) = 7 + 2 from rfl, Nat.lucas_add_two, lucas_7_eq, lucas_8_eq]

private lemma lucas_14_eq : Nat.lucas 14 = 843 := by
  have h := Nat.lucas_two_mul_intCast 7
  rw [show 2 * 7 = 14 from rfl, lucas_7_eq, (show Odd 7 from ⟨3, rfl⟩).neg_one_pow] at h
  omega
private lemma lucas_16_eq : Nat.lucas 16 = 2207 := by
  have h := Nat.lucas_two_mul_intCast 8
  rw [show 2 * 8 = 16 from rfl, lucas_8_eq, (show Even 8 from ⟨4, rfl⟩).neg_one_pow] at h
  omega
private lemma lucas_15_eq : Nat.lucas 15 = 1364 := by
  have h : Nat.lucas 16 = Nat.lucas 14 + Nat.lucas 15 := Nat.lucas_add_two 14
  rw [lucas_14_eq, lucas_16_eq] at h
  omega
private lemma lucas_28_eq : Nat.lucas 28 = 710647 := by
  have h := Nat.lucas_two_mul_intCast 14
  rw [show 2 * 14 = 28 from rfl, lucas_14_eq, (show Even 14 from ⟨7, rfl⟩).neg_one_pow] at h
  omega
private lemma lucas_30_eq : Nat.lucas 30 = 1860498 := by
  have h := Nat.lucas_two_mul_intCast 15
  rw [show 2 * 15 = 30 from rfl, lucas_15_eq, (show Odd 15 from ⟨7, rfl⟩).neg_one_pow] at h
  omega
private lemma lucas_29_eq : Nat.lucas 29 = 1149851 := by
  have h : Nat.lucas 30 = Nat.lucas 28 + Nat.lucas 29 := Nat.lucas_add_two 28
  rw [lucas_28_eq, lucas_30_eq] at h
  omega
private lemma lucas_31_eq : Nat.lucas 31 = 3010349 := by
  rw [show (31 : ℕ) = 29 + 2 from rfl, Nat.lucas_add_two, lucas_29_eq, lucas_30_eq]
private lemma lucas_32_eq : Nat.lucas 32 = 4870847 := by
  rw [show (32 : ℕ) = 30 + 2 from rfl, Nat.lucas_add_two, lucas_30_eq, lucas_31_eq]
private lemma lucas_33_eq : Nat.lucas 33 = 7881196 := by
  rw [show (33 : ℕ) = 31 + 2 from rfl, Nat.lucas_add_two, lucas_31_eq, lucas_32_eq]
private lemma lucas_34_eq : Nat.lucas 34 = 12752043 := by
  rw [show (34 : ℕ) = 32 + 2 from rfl, Nat.lucas_add_two, lucas_32_eq, lucas_33_eq]
private lemma lucas_35_eq : Nat.lucas 35 = 20633239 := by
  rw [show (35 : ℕ) = 33 + 2 from rfl, Nat.lucas_add_two, lucas_33_eq, lucas_34_eq]
private lemma lucas_36_eq : Nat.lucas 36 = 33385282 := by
  rw [show (36 : ℕ) = 34 + 2 from rfl, Nat.lucas_add_two, lucas_34_eq, lucas_35_eq]
private lemma lucas_37_eq : Nat.lucas 37 = 54018521 := by
  rw [show (37 : ℕ) = 35 + 2 from rfl, Nat.lucas_add_two, lucas_35_eq, lucas_36_eq]
private lemma lucas_38_eq : Nat.lucas 38 = 87403803 := by
  rw [show (38 : ℕ) = 36 + 2 from rfl, Nat.lucas_add_two, lucas_36_eq, lucas_37_eq]
private lemma lucas_39_eq : Nat.lucas 39 = 141422324 := by
  rw [show (39 : ℕ) = 37 + 2 from rfl, Nat.lucas_add_two, lucas_37_eq, lucas_38_eq]
private lemma lucas_40_eq : Nat.lucas 40 = 228826127 := by
  rw [show (40 : ℕ) = 38 + 2 from rfl, Nat.lucas_add_two, lucas_38_eq, lucas_39_eq]
private lemma lucas_41_eq : Nat.lucas 41 = 370248451 := by
  rw [show (41 : ℕ) = 39 + 2 from rfl, Nat.lucas_add_two, lucas_39_eq, lucas_40_eq]
private lemma lucas_42_eq : Nat.lucas 42 = 599074578 := by
  rw [show (42 : ℕ) = 40 + 2 from rfl, Nat.lucas_add_two, lucas_40_eq, lucas_41_eq]
private lemma lucas_43_eq : Nat.lucas 43 = 969323029 := by
  rw [show (43 : ℕ) = 41 + 2 from rfl, Nat.lucas_add_two, lucas_41_eq, lucas_42_eq]
private lemma lucas_44_eq : Nat.lucas 44 = 1568397607 := by
  rw [show (44 : ℕ) = 42 + 2 from rfl, Nat.lucas_add_two, lucas_42_eq, lucas_43_eq]
private lemma lucas_45_eq : Nat.lucas 45 = 2537720636 := by
  rw [show (45 : ℕ) = 43 + 2 from rfl, Nat.lucas_add_two, lucas_43_eq, lucas_44_eq]

/-- Table 1 (`n = 3`): `(wheelGraph 3).criticalGroup` has order `16`. -/
theorem natCard_wheelGraph_criticalGroup_3 : Nat.card (wheelGraph 3).criticalGroup = 16 := by
  rw [natCard_wheelGraph_criticalGroup_of_odd (n := 3) (by omega) ⟨1, rfl⟩, lucas_3_eq]
  norm_num

/-- Table 1 (`n = 4`): `(wheelGraph 4).criticalGroup` has order `45`. -/
theorem natCard_wheelGraph_criticalGroup_4 : Nat.card (wheelGraph 4).criticalGroup = 45 := by
  rw [natCard_wheelGraph_criticalGroup_of_even (n := 4) (by omega) ⟨2, rfl⟩, fib_4_eq]
  norm_num

/-- Table 1 (`n = 5`): `(wheelGraph 5).criticalGroup` has order `121`. -/
theorem natCard_wheelGraph_criticalGroup_5 : Nat.card (wheelGraph 5).criticalGroup = 121 := by
  rw [natCard_wheelGraph_criticalGroup_of_odd (n := 5) (by omega) ⟨2, rfl⟩, lucas_5_eq]
  norm_num

/-- Table 1 (`n = 6`): `(wheelGraph 6).criticalGroup` has order `320`. -/
theorem natCard_wheelGraph_criticalGroup_6 : Nat.card (wheelGraph 6).criticalGroup = 320 := by
  rw [natCard_wheelGraph_criticalGroup_of_even (n := 6) (by omega) ⟨3, rfl⟩, fib_6_eq]
  norm_num

/-- Table 1 (`n = 7`): `(wheelGraph 7).criticalGroup` has order `841`. -/
theorem natCard_wheelGraph_criticalGroup_7 : Nat.card (wheelGraph 7).criticalGroup = 841 := by
  rw [natCard_wheelGraph_criticalGroup_of_odd (n := 7) (by omega) ⟨3, rfl⟩, lucas_7_eq]
  norm_num

/-- Table 1 (`n = 8`): `(wheelGraph 8).criticalGroup` has order `2205`. -/
theorem natCard_wheelGraph_criticalGroup_8 : Nat.card (wheelGraph 8).criticalGroup = 2205 := by
  rw [natCard_wheelGraph_criticalGroup_of_even (n := 8) (by omega) ⟨4, rfl⟩, fib_8_eq]
  norm_num

/-- Table 1 (`n = 9`): `(wheelGraph 9).criticalGroup` has order `5776`. -/
theorem natCard_wheelGraph_criticalGroup_9 : Nat.card (wheelGraph 9).criticalGroup = 5776 := by
  rw [natCard_wheelGraph_criticalGroup_of_odd (n := 9) (by omega) ⟨4, rfl⟩, lucas_9_eq]
  norm_num

/-- Table 1 (`n = 10`): `(wheelGraph 10).criticalGroup` has order `15125`. -/
theorem natCard_wheelGraph_criticalGroup_10 : Nat.card (wheelGraph 10).criticalGroup = 15125 := by
  rw [natCard_wheelGraph_criticalGroup_of_even (n := 10) (by omega) ⟨5, rfl⟩, fib_10_eq]
  norm_num

/-- Bundled verification of Table 1 (`n = 3..10`, `L322–328`). -/
theorem wheelGraph_table1_orders (k : Fin 8) :
    Nat.card (wheelGraph (k.1 + 3)).criticalGroup =
      (![16, 45, 121, 320, 841, 2205, 5776, 15125] : Fin 8 → ℕ) k := by
  fin_cases k
  · exact natCard_wheelGraph_criticalGroup_3
  · exact natCard_wheelGraph_criticalGroup_4
  · exact natCard_wheelGraph_criticalGroup_5
  · exact natCard_wheelGraph_criticalGroup_6
  · exact natCard_wheelGraph_criticalGroup_7
  · exact natCard_wheelGraph_criticalGroup_8
  · exact natCard_wheelGraph_criticalGroup_9
  · exact natCard_wheelGraph_criticalGroup_10

/-- Table 2 (`n = 29`): `(wheelGraph 29).criticalGroup` has order `1322157322201`. -/
theorem natCard_wheelGraph_criticalGroup_29 :
    Nat.card (wheelGraph 29).criticalGroup = 1322157322201 := by
  rw [natCard_wheelGraph_criticalGroup_of_odd (n := 29) (by omega) ⟨14, rfl⟩, lucas_29_eq]
  norm_num

/-- Table 2 (`n = 31`): `(wheelGraph 31).criticalGroup` has order `9062201101801`. -/
theorem natCard_wheelGraph_criticalGroup_31 :
    Nat.card (wheelGraph 31).criticalGroup = 9062201101801 := by
  rw [natCard_wheelGraph_criticalGroup_of_odd (n := 31) (by omega) ⟨15, rfl⟩, lucas_31_eq]
  norm_num

/-- Table 2 (`n = 33`): `(wheelGraph 33).criticalGroup` has order `62113250390416`. -/
theorem natCard_wheelGraph_criticalGroup_33 :
    Nat.card (wheelGraph 33).criticalGroup = 62113250390416 := by
  rw [natCard_wheelGraph_criticalGroup_of_odd (n := 33) (by omega) ⟨16, rfl⟩, lucas_33_eq]
  norm_num

/-- Table 2 (`n = 35`): `(wheelGraph 35).criticalGroup` has order `425730551631121`. -/
theorem natCard_wheelGraph_criticalGroup_35 :
    Nat.card (wheelGraph 35).criticalGroup = 425730551631121 := by
  rw [natCard_wheelGraph_criticalGroup_of_odd (n := 35) (by omega) ⟨17, rfl⟩, lucas_35_eq]
  norm_num

/-- Table 2 (`n = 37`): `(wheelGraph 37).criticalGroup` has order `2918000611027441`. -/
theorem natCard_wheelGraph_criticalGroup_37 :
    Nat.card (wheelGraph 37).criticalGroup = 2918000611027441 := by
  rw [natCard_wheelGraph_criticalGroup_of_odd (n := 37) (by omega) ⟨18, rfl⟩, lucas_37_eq]
  norm_num

/-- Table 2 (`n = 39`): `(wheelGraph 39).criticalGroup` has order `20000273725560976`. -/
theorem natCard_wheelGraph_criticalGroup_39 :
    Nat.card (wheelGraph 39).criticalGroup = 20000273725560976 := by
  rw [natCard_wheelGraph_criticalGroup_of_odd (n := 39) (by omega) ⟨19, rfl⟩, lucas_39_eq]
  norm_num

/-- Table 2 (`n = 41`): `(wheelGraph 41).criticalGroup` has order `137083915467899401`. -/
theorem natCard_wheelGraph_criticalGroup_41 :
    Nat.card (wheelGraph 41).criticalGroup = 137083915467899401 := by
  rw [natCard_wheelGraph_criticalGroup_of_odd (n := 41) (by omega) ⟨20, rfl⟩, lucas_41_eq]
  norm_num

/-- Table 2 (`n = 43`): `(wheelGraph 43).criticalGroup` has order `939587134549734841`. -/
theorem natCard_wheelGraph_criticalGroup_43 :
    Nat.card (wheelGraph 43).criticalGroup = 939587134549734841 := by
  rw [natCard_wheelGraph_criticalGroup_of_odd (n := 43) (by omega) ⟨21, rfl⟩, lucas_43_eq]
  norm_num

/-- Table 2 (`n = 45`): `(wheelGraph 45).criticalGroup` has order `6440026026380244496`. -/
theorem natCard_wheelGraph_criticalGroup_45 :
    Nat.card (wheelGraph 45).criticalGroup = 6440026026380244496 := by
  rw [natCard_wheelGraph_criticalGroup_of_odd (n := 45) (by omega) ⟨22, rfl⟩, lucas_45_eq]
  norm_num

/-- Bundled verification of Table 2 (`n = 29, 31, ..., 45`, `L388–405`). -/
theorem wheelGraph_table2_orders (k : Fin 9) :
    Nat.card (wheelGraph (2 * k.1 + 29)).criticalGroup =
      (![1322157322201, 9062201101801, 62113250390416, 425730551631121,
        2918000611027441, 20000273725560976, 137083915467899401,
        939587134549734841, 6440026026380244496] : Fin 9 → ℕ) k := by
  fin_cases k
  · exact natCard_wheelGraph_criticalGroup_29
  · exact natCard_wheelGraph_criticalGroup_31
  · exact natCard_wheelGraph_criticalGroup_33
  · exact natCard_wheelGraph_criticalGroup_35
  · exact natCard_wheelGraph_criticalGroup_37
  · exact natCard_wheelGraph_criticalGroup_39
  · exact natCard_wheelGraph_criticalGroup_41
  · exact natCard_wheelGraph_criticalGroup_43
  · exact natCard_wheelGraph_criticalGroup_45

end Tables

/-! ### 3. Figure 2 & `W_7` Worked Example (`L253–320, L338–387`) -/

section WheelSevenExample

private def w7LapMatrixZ : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![![7, -1, -1, -1, -1, -1, -1, -1],
    ![-1, 3, -1, 0, 0, 0, 0, -1],
    ![-1, -1, 3, -1, 0, 0, 0, 0],
    ![-1, 0, -1, 3, -1, 0, 0, 0],
    ![-1, 0, 0, -1, 3, -1, 0, 0],
    ![-1, 0, 0, 0, -1, 3, -1, 0],
    ![-1, 0, 0, 0, 0, -1, 3, -1],
    ![-1, -1, 0, 0, 0, 0, -1, 3]]

private def w7PinvNumZ : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![![203, -29, -29, -29, -29, -29, -29, -29],
    ![-29, 571, 59, -133, -197, -197, -133, 59],
    ![-29, 59, 571, 59, -133, -197, -197, -133],
    ![-29, -133, 59, 571, 59, -133, -197, -197],
    ![-29, -197, -133, 59, 571, 59, -133, -197],
    ![-29, -197, -197, -133, 59, 571, 59, -133],
    ![-29, -133, -197, -197, -133, 59, 571, 59],
    ![-29, 59, -133, -197, -197, -133, 59, 571]]

private def w7ProjNumZ : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j ↦ if i = j then 7 else -1

/-- Figure 2 adjacency at the hub `0` under `w7IndexEquiv`: `0` is adjacent to `j` iff `j ≠ 0`. -/
theorem w7_adj_zero_iff (j : Fin 8) :
    (wheelGraph 7).Adj (w7IndexEquiv 0) (w7IndexEquiv j) ↔ j ≠ 0 := by
  rw [w7IndexEquiv_zero]
  refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp

/-- Figure 2 adjacency on the rim `1..7` (`j.succ`) under `w7IndexEquiv`. -/
theorem w7_adj_succ_iff (i j : Fin 7) :
    (wheelGraph 7).Adj (w7IndexEquiv i.succ) (w7IndexEquiv j.succ) ↔
      i - j = 1 ∨ j - i = 1 := by
  rw [w7IndexEquiv_succ, w7IndexEquiv_succ, wheelGraph_adj_some_some, cycleGraph_adj]

private lemma wheelGraph7_lapMatrix_int_apply (x y : Option (Fin 7)) :
    (wheelGraph 7).lapMatrix ℤ x y =
      if x = y then match x with | none => 7 | some _ => 3
      else if (wheelGraph 7).Adj x y then -1 else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, ↓reduceIte,
      adjMatrix_apply, (wheelGraph 7).loopless.irrefl, sub_zero]
    cases x with
    | none => simp [wheelGraph_degree_none]
    | some k => simp [wheelGraph_degree_some (by omega : 3 ≤ 7) k]
  · simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, hxy, ↓reduceIte,
      adjMatrix_apply, zero_sub]
    split_ifs <;> simp

private lemma wheelGraph7_lapMatrix_real_eq_map :
    (wheelGraph 7).lapMatrix ℝ = ((wheelGraph 7).lapMatrix ℤ).map (Int.cast : ℤ → ℝ) := by
  ext x y
  simp only [Matrix.map_apply, lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply,
    adjMatrix_apply]
  split_ifs <;> simp

private lemma w7LapMatrix_eq_map_int :
    w7LapMatrix = w7LapMatrixZ.map (Int.cast : ℤ → ℝ) := by
  rw [w7LapMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w7LapMatrixZ]

private lemma w7PinvMatrix_eq_smul_int :
    w7PinvMatrix = (1 / 1856 : ℝ) • w7PinvNumZ.map (Int.cast : ℤ → ℝ) := by
  rw [w7PinvMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [w7PinvNumZ]; norm_num)

/-- Under the Figure 2 vertex labeling `w7IndexEquiv`, the Laplacian matrix of `wheelGraph 7`
equals `w7LapMatrix` (L340–349). -/
theorem w7_lapMatrix_submatrix_eq :
    ((wheelGraph 7).lapMatrix ℝ).submatrix w7IndexEquiv w7IndexEquiv = w7LapMatrix := by
  have hZ : ((wheelGraph 7).lapMatrix ℤ).submatrix w7IndexEquiv w7IndexEquiv = w7LapMatrixZ := by
    ext i j
    rw [Matrix.submatrix_apply, wheelGraph7_lapMatrix_int_apply]
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
    · simp [w7LapMatrixZ]
    · simp only [w7IndexEquiv_zero, w7IndexEquiv_succ, reduceCtorEq, ↓reduceIte,
        wheelGraph_adj_none_some]
      fin_cases b <;> decide
    · simp only [w7IndexEquiv_zero, w7IndexEquiv_succ, reduceCtorEq, ↓reduceIte,
        wheelGraph_adj_some_none]
      fin_cases a <;> decide
    · simp only [w7IndexEquiv_succ, Option.some.injEq, wheelGraph_adj_some_some]
      fin_cases a <;> fin_cases b <;> decide
  rw [wheelGraph7_lapMatrix_real_eq_map, w7LapMatrix_eq_map_int, ← hZ]
  rfl

private lemma w7LapMatrixZ_transpose : w7LapMatrixZᵀ = w7LapMatrixZ := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma w7PinvNumZ_transpose : w7PinvNumZᵀ = w7PinvNumZ := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma w7ProjNumZ_transpose : w7ProjNumZᵀ = w7ProjNumZ := by
  ext i j; simp [w7ProjNumZ, eq_comm]

private lemma w7_lap_mul_pinvZ :
    w7LapMatrixZ * w7PinvNumZ = (232 : ℤ) • w7ProjNumZ := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma w7_pinv_mul_lapZ :
    w7PinvNumZ * w7LapMatrixZ = (232 : ℤ) • w7ProjNumZ := by
  have h := congrArg Matrix.transpose w7_lap_mul_pinvZ
  rwa [Matrix.transpose_mul, w7PinvNumZ_transpose, w7LapMatrixZ_transpose,
    Matrix.transpose_smul, w7ProjNumZ_transpose] at h

private lemma w7LapMatrixZ_col_sum (j : Fin 8) : ∑ k : Fin 8, w7LapMatrixZ k j = 0 := by
  fin_cases j <;> decide

private lemma w7PinvNumZ_col_sum (j : Fin 8) : ∑ k : Fin 8, w7PinvNumZ k j = 0 := by
  fin_cases j <;> decide

private lemma w7ProjNumZ_mul_eq_smul {M : Matrix (Fin 8) (Fin 8) ℤ}
    (hcol : ∀ j : Fin 8, ∑ k : Fin 8, M k j = 0) :
    w7ProjNumZ * M = (8 : ℤ) • M := by
  ext i j
  simp only [Matrix.mul_apply, w7ProjNumZ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hsplit : ∀ k : Fin 8, (if i = k then (7 : ℤ) else -1) * M k j =
      (if i = k then 8 * M k j else 0) - M k j := fun k ↦ by
    split_ifs <;> ring
  simp [hsplit, Finset.sum_sub_distrib, hcol j]

/-- `w7PinvMatrix` is the Moore–Penrose pseudoinverse of `w7LapMatrix` (L353–363). -/
theorem w7_isMoorePenroseInverse : IsMoorePenroseInverse w7LapMatrix w7PinvMatrix := by
  let castZ : Matrix (Fin 8) (Fin 8) ℤ → Matrix (Fin 8) (Fin 8) ℝ :=
    fun A ↦ A.map (Int.cast : ℤ → ℝ)
  have hmapmul : ∀ A B : Matrix (Fin 8) (Fin 8) ℤ, castZ A * castZ B = castZ (A * B) :=
    fun A B ↦ by ext i j; simp [castZ, Matrix.mul_apply]
  have hmapsmul : ∀ (c : ℤ) (A : Matrix (Fin 8) (Fin 8) ℤ),
      castZ (c • A) = (c : ℝ) • castZ A := fun c A ↦ by
    ext i j
    simp only [castZ, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  have hLP : w7LapMatrix * w7PinvMatrix = (1 / 8 : ℝ) • castZ w7ProjNumZ := by
    rw [w7LapMatrix_eq_map_int, w7PinvMatrix_eq_smul_int]
    change castZ w7LapMatrixZ * ((1 / 1856 : ℝ) • castZ w7PinvNumZ) = _
    rw [Matrix.mul_smul, hmapmul, w7_lap_mul_pinvZ, hmapsmul, smul_smul]
    congr 1; norm_num
  have hPL : w7PinvMatrix * w7LapMatrix = (1 / 8 : ℝ) • castZ w7ProjNumZ := by
    rw [w7LapMatrix_eq_map_int, w7PinvMatrix_eq_smul_int]
    change ((1 / 1856 : ℝ) • castZ w7PinvNumZ) * castZ w7LapMatrixZ = _
    rw [Matrix.smul_mul, hmapmul, w7_pinv_mul_lapZ, hmapsmul, smul_smul]
    congr 1; norm_num
  have hJsym : ((1 / 8 : ℝ) • castZ w7ProjNumZ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
    congr 1
    ext i j
    simp [castZ, w7ProjNumZ, eq_comm]
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hLP, w7LapMatrix_eq_map_int]
    change ((1 / 8 : ℝ) • castZ w7ProjNumZ) * castZ w7LapMatrixZ = castZ w7LapMatrixZ
    rw [Matrix.smul_mul, hmapmul, w7ProjNumZ_mul_eq_smul w7LapMatrixZ_col_sum, hmapsmul,
      smul_smul, show (1 / 8 : ℝ) * ((8 : ℤ) : ℝ) = 1 from by norm_num, one_smul]
  · rw [hPL, w7PinvMatrix_eq_smul_int]
    change ((1 / 8 : ℝ) • castZ w7ProjNumZ) * ((1 / 1856 : ℝ) • castZ w7PinvNumZ) =
      (1 / 1856 : ℝ) • castZ w7PinvNumZ
    rw [Matrix.mul_smul, Matrix.smul_mul, hmapmul,
      w7ProjNumZ_mul_eq_smul w7PinvNumZ_col_sum, hmapsmul, smul_smul, smul_smul]
    congr 1; norm_num
  · rw [hLP]; exact hJsym
  · rw [hPL]; exact hJsym

/-- Under `w7IndexEquiv`, the Moore–Penrose pseudoinverse `((wheelGraph 7).lapMatrix ℝ).pinv`
equals `w7PinvMatrix` (L353–363). -/
theorem w7_lapMatrix_pinv_submatrix_eq :
    ((wheelGraph 7).lapMatrix ℝ).pinv.submatrix w7IndexEquiv w7IndexEquiv = w7PinvMatrix := by
  rw [← pinv_submatrix, w7_lapMatrix_submatrix_eq]
  exact pinv_eq_iff_isMoorePenroseInverse.mpr w7_isMoorePenroseInverse

/-- `(wheelGraph 7).criticalGroup` is isomorphic to `ZMod (Nat.lucas 7) × ZMod (Nat.lucas 7)`. -/
noncomputable def w7CriticalGroupEquivLucas :
    (wheelGraph 7).criticalGroup ≃+ ZMod (Nat.lucas 7) × ZMod (Nat.lucas 7) :=
  wheelGraphCriticalGroupEquivOdd (n := 7) (by omega) ⟨3, rfl⟩

/-- `(wheelGraph 7).criticalGroup` is isomorphic to `ZMod 29 × ZMod 29` (L365). -/
noncomputable def w7CriticalGroupEquiv : (wheelGraph 7).criticalGroup ≃+ ZMod 29 × ZMod 29 :=
  lucas_7_eq ▸ w7CriticalGroupEquivLucas

/-- `w7Gen1Rim = (1, 2, 2, 2, 2, 2, 1)` coincides with `adjacentPairWheelGen 7 6`. -/
theorem w7Gen1Rim_eq_adjacentPairWheelGen : w7Gen1Rim = adjacentPairWheelGen 7 6 := by
  ext i
  fin_cases i <;> simp

/-- `w7Gen2Rim = (1, 1, 2, 2, 2, 2, 2)` coincides with `adjacentPairWheelGen 7 0`. -/
theorem w7Gen2Rim_eq_adjacentPairWheelGen : w7Gen2Rim = adjacentPairWheelGen 7 0 := by
  ext i
  fin_cases i <;> simp

/-- Lifting `w7Gen1Rim` via `wheelLiftDegZero 7` produces `w7Gen1Div`. -/
theorem wheelLiftDegZero_w7Gen1Rim : wheelLiftDegZero 7 w7Gen1Rim = w7Gen1Div := by
  apply Subtype.ext; ext x
  cases x with
  | none => simp [Fin.sum_univ_succ]
  | some i => fin_cases i <;> simp

/-- Lifting `w7Gen2Rim` via `wheelLiftDegZero 7` produces `w7Gen2Div`. -/
theorem wheelLiftDegZero_w7Gen2Rim : wheelLiftDegZero 7 w7Gen2Rim = w7Gen2Div := by
  apply Subtype.ext; ext x
  cases x with
  | none => simp [Fin.sum_univ_succ]
  | some i => fin_cases i <;> simp

/-- The divisor classes `[w7Gen1Div]` and `[w7Gen2Div]` generate `(wheelGraph 7).criticalGroup`
(L365–367). -/
theorem w7_addSubgroup_closure_gens_eq_top :
    AddSubgroup.closure
      ({(wheelGraph_connected 7).toCriticalGroup w7Gen1Div,
        (wheelGraph_connected 7).toCriticalGroup w7Gen2Div} :
        Set (wheelGraph 7).criticalGroup) = ⊤ := by
  let φ := wheelCriticalGroupEquivCriticalGroup 7
  have hwg : AddSubgroup.closure
      ({Submodule.Quotient.mk w7Gen1Rim, Submodule.Quotient.mk w7Gen2Rim} :
        Set (wheelCriticalGroup 7)) = ⊤ := by
    rw [w7Gen1Rim_eq_adjacentPairWheelGen, w7Gen2Rim_eq_adjacentPairWheelGen]
    simpa using addSubgroup_closure_adjacentPairWheelGen_eq_top (n := 7) (by omega) ⟨3, rfl⟩ 6
  have himg : ({(wheelGraph_connected 7).toCriticalGroup w7Gen1Div,
      (wheelGraph_connected 7).toCriticalGroup w7Gen2Div} : Set (wheelGraph 7).criticalGroup) =
      φ.toAddMonoidHom '' ({Submodule.Quotient.mk w7Gen1Rim,
        Submodule.Quotient.mk w7Gen2Rim} : Set (wheelCriticalGroup 7)) := by
    ext y
    simp [φ, wheelLiftDegZero_w7Gen1Rim, wheelLiftDegZero_w7Gen2Rim]
  rw [himg, ← AddMonoidHom.map_closure, hwg,
    AddSubgroup.map_top_of_surjective φ.toAddMonoidHom φ.surjective]

private lemma w7_monodromyDot_eq_int (d₁ d₂ : degZeroDivisors (Option (Fin 7)))
    (v₁ v₂ : Fin 8 → ℤ) (hv₁ : ∀ i : Fin 8, d₁.1 (w7IndexEquiv i) = v₁ i)
    (hv₂ : ∀ i : Fin 8, d₂.1 (w7IndexEquiv i) = v₂ i) :
    monodromyDot (wheelGraph 7) d₁.1 d₂.1 = ((v₁ ⬝ᵥ (w7PinvNumZ *ᵥ v₂) : ℤ) : ℝ) / 1856 := by
  rw [monodromyDot_def]
  have h1 : ∀ u v : Option (Fin 7) → ℝ,
      u ⬝ᵥ (((wheelGraph 7).lapMatrix ℝ).pinv *ᵥ v) =
        (u ∘ w7IndexEquiv) ⬝ᵥ
          ((((wheelGraph 7).lapMatrix ℝ).pinv.submatrix w7IndexEquiv w7IndexEquiv) *ᵥ
            (v ∘ w7IndexEquiv)) := fun u v ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
    rw [← w7IndexEquiv.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    exact (w7IndexEquiv.sum_comp _).symm
  rw [h1, w7_lapMatrix_pinv_submatrix_eq, w7PinvMatrix_eq_smul_int]
  have hveq₁ : (fun x ↦ (d₁.1 x : ℝ)) ∘ w7IndexEquiv = fun i ↦ (v₁ i : ℝ) := by
    ext i; simp [hv₁ i]
  have hveq₂ : (fun x ↦ (d₂.1 x : ℝ)) ∘ w7IndexEquiv = fun i ↦ (v₂ i : ℝ) := by
    ext i; simp [hv₂ i]
  rw [hveq₁, hveq₂, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply]
  push_cast
  ring

/-- Exact monodromy dot product `c̄₁ᵀ · P · ḡ₁ = 504 / 29` on `W_7` (L377). -/
theorem w7_monodromyDot_div1_gen1 :
    monodromyDot (wheelGraph 7) w7Div1.1 w7Gen1Div.1 = 504 / 29 := by
  rw [w7_monodromyDot_eq_int w7Div1 w7Gen1Div ![-10, 2, 2, 2, 0, 2, 2, 0]
      ![-12, 1, 2, 2, 2, 2, 2, 1] (fun i ↦ by simp) (fun i ↦ by simp)]
  have hz : (![-10, 2, 2, 2, 0, 2, 2, 0] : Fin 8 → ℤ) ⬝ᵥ
      (w7PinvNumZ *ᵥ (![-12, 1, 2, 2, 2, 2, 2, 1] : Fin 8 → ℤ)) = 32256 := by decide
  rw [hz]
  norm_num

/-- Exact monodromy dot product `c̄₁ᵀ · P · ḡ₂ = 484 / 29` on `W_7` (L378). -/
theorem w7_monodromyDot_div1_gen2 :
    monodromyDot (wheelGraph 7) w7Div1.1 w7Gen2Div.1 = 484 / 29 := by
  rw [w7_monodromyDot_eq_int w7Div1 w7Gen2Div ![-10, 2, 2, 2, 0, 2, 2, 0]
      ![-12, 1, 1, 2, 2, 2, 2, 2] (fun i ↦ by simp) (fun i ↦ by simp)]
  have hz : (![-10, 2, 2, 2, 0, 2, 2, 0] : Fin 8 → ℤ) ⬝ᵥ
      (w7PinvNumZ *ᵥ (![-12, 1, 1, 2, 2, 2, 2, 2] : Fin 8 → ℤ)) = 30976 := by decide
  rw [hz]
  norm_num

/-- Exact monodromy dot product `c̄₂ᵀ · P · ḡ₁ = 600 / 29` on `W_7` (L379). -/
theorem w7_monodromyDot_div2_gen1 :
    monodromyDot (wheelGraph 7) w7Div2.1 w7Gen1Div.1 = 600 / 29 := by
  rw [w7_monodromyDot_eq_int w7Div2 w7Gen1Div ![-12, 2, 2, 2, 1, 2, 2, 1]
      ![-12, 1, 2, 2, 2, 2, 2, 1] (fun i ↦ by simp) (fun i ↦ by simp)]
  have hz : (![-12, 2, 2, 2, 1, 2, 2, 1] : Fin 8 → ℤ) ⬝ᵥ
      (w7PinvNumZ *ᵥ (![-12, 1, 2, 2, 2, 2, 2, 1] : Fin 8 → ℤ)) = 38400 := by decide
  rw [hz]
  norm_num

/-- Exact monodromy dot product `c̄₂ᵀ · P · ḡ₂ = 590 / 29` on `W_7` (L380). -/
theorem w7_monodromyDot_div2_gen2 :
    monodromyDot (wheelGraph 7) w7Div2.1 w7Gen2Div.1 = 590 / 29 := by
  rw [w7_monodromyDot_eq_int w7Div2 w7Gen2Div ![-12, 2, 2, 2, 1, 2, 2, 1]
      ![-12, 1, 1, 2, 2, 2, 2, 2] (fun i ↦ by simp) (fun i ↦ by simp)]
  have hz : (![-12, 2, 2, 2, 1, 2, 2, 1] : Fin 8 → ℤ) ⬝ᵥ
      (w7PinvNumZ *ᵥ (![-12, 1, 1, 2, 2, 2, 2, 2] : Fin 8 → ℤ)) = 37760 := by decide
  rw [hz]
  norm_num

private lemma addCircle_coe_eq_of_sub_int {a b : ℝ} (k : ℤ) (h : a - b = (k : ℝ)) :
    (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff (1 : ℝ)]
  exact ⟨k, by simpa using h.symm⟩

/-- Reduced critical-group pairing `r_{1,1} = 11 / 29` on `W_7` (L377). -/
theorem w7_criticalGroupPairing_div1_gen1 :
    criticalGroupPairing (wheelGraph_connected 7)
        ((wheelGraph_connected 7).toCriticalGroup w7Div1)
        ((wheelGraph_connected 7).toCriticalGroup w7Gen1Div) =
      ((11 / 29 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [criticalGroupPairing_toCriticalGroup, monodromyPairing_def, w7_monodromyDot_div1_gen1]
  exact addCircle_coe_eq_of_sub_int 17 (by norm_num)

/-- Reduced critical-group pairing `r_{2,1} = 20 / 29` on `W_7` (L378). -/
theorem w7_criticalGroupPairing_div1_gen2 :
    criticalGroupPairing (wheelGraph_connected 7)
        ((wheelGraph_connected 7).toCriticalGroup w7Div1)
        ((wheelGraph_connected 7).toCriticalGroup w7Gen2Div) =
      ((20 / 29 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [criticalGroupPairing_toCriticalGroup, monodromyPairing_def, w7_monodromyDot_div1_gen2]
  exact addCircle_coe_eq_of_sub_int 16 (by norm_num)

/-- Reduced critical-group pairing `r_{1,2} = 20 / 29` on `W_7` (L379). -/
theorem w7_criticalGroupPairing_div2_gen1 :
    criticalGroupPairing (wheelGraph_connected 7)
        ((wheelGraph_connected 7).toCriticalGroup w7Div2)
        ((wheelGraph_connected 7).toCriticalGroup w7Gen1Div) =
      ((20 / 29 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [criticalGroupPairing_toCriticalGroup, monodromyPairing_def, w7_monodromyDot_div2_gen1]
  exact addCircle_coe_eq_of_sub_int 20 (by norm_num)

/-- Reduced critical-group pairing `r_{2,2} = 10 / 29` on `W_7` (L380). -/
theorem w7_criticalGroupPairing_div2_gen2 :
    criticalGroupPairing (wheelGraph_connected 7)
        ((wheelGraph_connected 7).toCriticalGroup w7Div2)
        ((wheelGraph_connected 7).toCriticalGroup w7Gen2Div) =
      ((10 / 29 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [criticalGroupPairing_toCriticalGroup, monodromyPairing_def, w7_monodromyDot_div2_gen2]
  exact addCircle_coe_eq_of_sub_int 20 (by norm_num)

/-- First Diophantine equation `20 = 11 * x + 29 * y` has solution iff `x ≡ 15 [ZMOD 29]`
(L384–386). -/
theorem w7_diophantine_eq1_iff (x : ℤ) :
    (∃ y : ℤ, 20 = 11 * x + 29 * y) ↔ x ≡ 15 [ZMOD 29] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨8 * y + 3 * x - 5, by linarith⟩,
    fun ⟨k, hk⟩ ↦ ⟨-5 + 11 * k, by linarith⟩⟩

/-- Second Diophantine equation `10 = 20 * x + 29 * y` has solution iff `x ≡ 15 [ZMOD 29]`
(L384–386). -/
theorem w7_diophantine_eq2_iff (x : ℤ) :
    (∃ y : ℤ, 10 = 20 * x + 29 * y) ↔ x ≡ 15 [ZMOD 29] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨5 - 9 * x - 13 * y, by linarith⟩,
    fun ⟨k, hk⟩ ↦ ⟨-10 + 20 * k, by linarith⟩⟩

/-- **Critical-group DLP solution for `W_7` (`L386`)**:
`x • [w7Div1] = [w7Div2]` in `(wheelGraph 7).criticalGroup` if and only if `x ≡ 15 [ZMOD 29]`. -/
theorem w7_criticalGroup_dlp_iff (x : ℤ) :
    x • (wheelGraph_connected 7).toCriticalGroup w7Div1 =
        (wheelGraph_connected 7).toCriticalGroup w7Div2 ↔
      x ≡ 15 [ZMOD 29] := by
  let gen : Fin 2 → (wheelGraph 7).criticalGroup :=
    ![(wheelGraph_connected 7).toCriticalGroup w7Gen1Div,
      (wheelGraph_connected 7).toCriticalGroup w7Gen2Div]
  have hrange : Set.range gen =
      {(wheelGraph_connected 7).toCriticalGroup w7Gen1Div,
       (wheelGraph_connected 7).toCriticalGroup w7Gen2Div} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, gen]
    tauto
  have hgen : AddSubgroup.closure (Set.range gen) = ⊤ := by
    rw [hrange]
    exact w7_addSubgroup_closure_gens_eq_top
  rw [zsmul_eq_iff_forall_criticalGroupPairing_eq (wheelGraph_connected 7) hgen]
  simp only [gen, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    w7_criticalGroupPairing_div1_gen1, w7_criticalGroupPairing_div2_gen1,
    w7_criticalGroupPairing_div1_gen2, w7_criticalGroupPairing_div2_gen2]
  have h1 : x • ((11 : ℝ) / (29 : ℝ) : AddCircle (1 : ℝ)) =
      ((20 : ℝ) / (29 : ℝ) : AddCircle (1 : ℝ)) ↔ x ≡ 15 [ZMOD 29] := by
    have hdiv := zsmul_div_addCircle_eq_div_iff (a := 11) (b := 20) (m := 29) (by omega) x
    simp only [Nat.cast_ofNat, Int.cast_ofNat] at hdiv
    rw [hdiv, ← w7_diophantine_eq1_iff x]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩, fun ⟨y, hy⟩ ↦ ⟨-y, by linarith⟩⟩
  have h2 : x • ((20 : ℝ) / (29 : ℝ) : AddCircle (1 : ℝ)) =
      ((10 : ℝ) / (29 : ℝ) : AddCircle (1 : ℝ)) ↔ x ≡ 15 [ZMOD 29] := by
    have hdiv := zsmul_div_addCircle_eq_div_iff (a := 20) (b := 10) (m := 29) (by omega) x
    simp only [Nat.cast_ofNat, Int.cast_ofNat] at hdiv
    rw [hdiv, ← w7_diophantine_eq2_iff x]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩, fun ⟨y, hy⟩ ↦ ⟨-y, by linarith⟩⟩
  rw [h1, h2, and_self]

/-- Concrete solution `15 • [w7Div1] = [w7Div2]` in `(wheelGraph 7).criticalGroup` (`L386`). -/
theorem w7_criticalGroup_dlp_fifteen :
    (15 : ℤ) • (wheelGraph_connected 7).toCriticalGroup w7Div1 =
      (wheelGraph_connected 7).toCriticalGroup w7Div2 :=
  (w7_criticalGroup_dlp_iff 15).mpr Int.ModEq.rfl

/-- First rim sandpile configuration `c₁ = (2, 2, 2, 0, 2, 2, 0)` on `W_7` (L369). -/
def w7Config1Rim : Fin 7 → ℕ := ![2, 2, 2, 0, 2, 2, 0]

theorem w7Config1Rim_def : w7Config1Rim = ![2, 2, 2, 0, 2, 2, 0] := by rfl

@[simp, grind =]
theorem w7Config1Rim_apply (i : Fin 7) :
    w7Config1Rim i = (![2, 2, 2, 0, 2, 2, 0] : Fin 7 → ℕ) i := by rfl

/-- Second rim sandpile configuration `c₂ = (2, 2, 2, 1, 2, 2, 1)` on `W_7` (L369). -/
def w7Config2Rim : Fin 7 → ℕ := ![2, 2, 2, 1, 2, 2, 1]

theorem w7Config2Rim_def : w7Config2Rim = ![2, 2, 2, 1, 2, 2, 1] := by rfl

@[simp, grind =]
theorem w7Config2Rim_apply (i : Fin 7) :
    w7Config2Rim i = (![2, 2, 2, 1, 2, 2, 1] : Fin 7 → ℕ) i := by rfl

/-- `w7Config1Rim` is sandpile-stable on `wheelGraph 7`. -/
theorem w7Config1_isSandpileStable : (wheelGraph 7).IsSandpileStable w7Config1Rim := by
  intro i
  rw [wheelGraph_degree_some (by omega) i]
  fin_cases i <;> decide

/-- `w7Config2Rim` is sandpile-stable on `wheelGraph 7`. -/
theorem w7Config2_isSandpileStable : (wheelGraph 7).IsSandpileStable w7Config2Rim := by
  intro i
  rw [wheelGraph_degree_some (by omega) i]
  fin_cases i <;> decide

/-- First stable sandpile configuration `c₁ : (wheelGraph 7).StableSandpile` (L369). -/
def w7Config1 : (wheelGraph 7).StableSandpile :=
  ⟨w7Config1Rim, w7Config1_isSandpileStable⟩

/-- Second stable sandpile configuration `c₂ : (wheelGraph 7).StableSandpile` (L369). -/
def w7Config2 : (wheelGraph 7).StableSandpile :=
  ⟨w7Config2Rim, w7Config2_isSandpileStable⟩

private lemma wheelGraph7_filter_adj_card_le_two (U : Finset (Fin 7)) (u : Fin 7) :
    (U.filter fun w ↦ (wheelGraph 7).Adj (some u) (some w)).card ≤ 2 := by
  have hsub : (U.filter fun w ↦ (wheelGraph 7).Adj (some u) (some w)) ⊆
      (cycleGraph 7).neighborFinset u := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [mem_neighborFinset, ← wheelGraph_adj_some_some]
    exact hw.2
  have hdeg : ((cycleGraph 7).neighborFinset u).card = 2 := by
    rw [card_neighborFinset_eq_degree]
    exact cycleGraph_degree_three_le (n := 4)
  exact (Finset.card_le_card hsub).trans hdeg.le

private lemma wheelGraph7_isDharAllowed_of_two_off_three_six {c : Fin 7 → ℕ}
    (hmain : ∀ u : Fin 7, u ≠ 3 → u ≠ 6 → 2 ≤ c u) :
    (wheelGraph 7).IsDharAllowed c := by
  intro U hU
  by_cases hex : ∃ u ∈ U, u ≠ 3 ∧ u ≠ 6
  · obtain ⟨u, huU, hu3, hu6⟩ := hex
    exact ⟨u, huU, (wheelGraph7_filter_adj_card_le_two U u).trans (hmain u hu3 hu6)⟩
  · push Not at hex
    obtain ⟨u, huU⟩ := hU
    refine ⟨u, huU, ?_⟩
    have hemp : (U.filter fun w ↦ (wheelGraph 7).Adj (some u) (some w)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hwU hadj
      rw [wheelGraph_adj_some_some] at hadj
      have hu36 : u = 3 ∨ u = 6 := by
        by_cases h : u = 3
        · exact Or.inl h
        · exact Or.inr (hex u huU h)
      have hw36 : w = 3 ∨ w = 6 := by
        by_cases h : w = 3
        · exact Or.inl h
        · exact Or.inr (hex w hwU h)
      rcases hu36 with rfl | rfl <;> rcases hw36 with rfl | rfl <;>
        exact (by decide : ¬ (cycleGraph 7).Adj _ _) hadj
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- `w7Config1Rim` is Dhar-allowed on `wheelGraph 7`. -/
theorem w7Config1_isDharAllowed : (wheelGraph 7).IsDharAllowed w7Config1Rim := by
  apply wheelGraph7_isDharAllowed_of_two_off_three_six
  intro u hu3 hu6
  fin_cases u <;> simp_all

/-- Every positive multiple `x • w7Config1Rim` (`1 ≤ x`) is Dhar-allowed on `wheelGraph 7`. -/
theorem w7Config1_nsmul_isDharAllowed {x : ℕ} (hx : 1 ≤ x) :
    (wheelGraph 7).IsDharAllowed (x • w7Config1Rim) :=
  (wheelGraph 7).isDharAllowed_mono w7Config1_isDharAllowed fun u ↦ by
    simpa [Pi.smul_apply, smul_eq_mul] using Nat.le_mul_of_pos_left (w7Config1Rim u) hx

/-- `w7Config2Rim` is Dhar-allowed on `wheelGraph 7`. -/
theorem w7Config2_isDharAllowed : (wheelGraph 7).IsDharAllowed w7Config2Rim := by
  apply wheelGraph7_isDharAllowed_of_two_off_three_six
  intro u hu3 hu6
  fin_cases u <;> simp_all

private lemma sinkLiftDegZero_w7Config1Rim :
    sinkLiftDegZero (fun u ↦ (w7Config1Rim u : ℤ)) = w7Div1 := by
  apply Subtype.ext; ext x
  cases x with
  | none => simp [Fin.sum_univ_succ]
  | some i => fin_cases i <;> simp

private lemma sinkLiftDegZero_w7Config2Rim :
    sinkLiftDegZero (fun u ↦ (w7Config2.1 u : ℤ)) = w7Div2 := by
  change sinkLiftDegZero (fun u ↦ (w7Config2Rim u : ℤ)) = w7Div2
  apply Subtype.ext; ext x
  cases x with
  | none => simp [Fin.sum_univ_succ]
  | some i => fin_cases i <;> simp

/-- **Sandpile stabilization verification for `W_7` (`L369–386`)**:
`15 • c₁` stabilizes via `detStab` to `c₂` in `(wheelGraph 7).StableSandpile`. -/
theorem w7_detStab_fifteen :
    ((wheelGraph 7).detStab (wheelGraph_connected 7) (15 • w7Config1Rim)).1 = w7Config2Rim := by
  have hstab := detStab_eq_of_nsmul_toCriticalGroup_eq (wheelGraph 7) (wheelGraph_connected 7)
    (x := 15) (c₁ := w7Config1Rim) (c₂ := w7Config2)
    (w7Config1_nsmul_isDharAllowed (by omega)) w7Config2_isDharAllowed (by
      rw [sinkLiftDegZero_w7Config1Rim, sinkLiftDegZero_w7Config2Rim, ← natCast_zsmul]
      exact w7_criticalGroup_dlp_fifteen)
  exact congrArg Subtype.val hstab

/-- **Full sandpile DLP equivalence on `W_7` (`L369–386`)**: for any `x : ℕ`, `x • c₁` stabilizes
via `detStab` to `c₂` if and only if `(x : ℤ) ≡ 15 [ZMOD 29]`. -/
theorem w7_sandpile_dlp_iff (x : ℕ) :
    (wheelGraph 7).detStab (wheelGraph_connected 7) (x • w7Config1Rim) = w7Config2 ↔
      (x : ℤ) ≡ 15 [ZMOD 29] := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · have hcrit := nsmul_toCriticalGroup_sinkLift_eq_of_detStab (wheelGraph 7)
      (wheelGraph_connected 7) (congrArg Subtype.val h)
    rw [sinkLiftDegZero_w7Config1Rim, sinkLiftDegZero_w7Config2Rim, ← natCast_zsmul] at hcrit
    exact (w7_criticalGroup_dlp_iff (x : ℤ)).mp hcrit
  · have hx0 : x ≠ 0 := by
      rintro rfl
      have : (0 : ℤ) ≡ 15 [ZMOD 29] := hx
      rw [Int.modEq_iff_dvd] at this
      norm_num at this
    refine detStab_eq_of_nsmul_toCriticalGroup_eq (wheelGraph 7) (wheelGraph_connected 7)
      (w7Config1_nsmul_isDharAllowed (Nat.pos_of_ne_zero hx0)) w7Config2_isDharAllowed ?_
    rw [sinkLiftDegZero_w7Config1Rim, sinkLiftDegZero_w7Config2Rim, ← natCast_zsmul]
    exact (w7_criticalGroup_dlp_iff (x : ℤ)).mpr hx

end WheelSevenExample

end Papers.arxiv_2011_08296
