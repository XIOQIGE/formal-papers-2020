module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Johannes Greiner, Jakub
   Rydval, "Tractable Combinations of Temporal CSPs", arXiv:2012.05682,
   https://arxiv.org/abs/2012.05682, DOI: https://doi.org/10.46298/lmcs-18(2:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05682.MiDichotomy
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Definability Dichotomy for $J$ (`arXiv:2012.05682`, §§5.2–5.4 & Thms 5.1, 1.4)

This module completes Section 5 and Theorem 1.4 of Bodirsky, Greiner, and Rydval (*Tractable
Combinations of Temporal CSPs*, `arXiv:2012.05682`, `LMCS` 18(2:11), 2022):

* **Proposition 5.7 (`thm:mxmi`)**: FO expansions of $(\mathbb{Q}; <)$ preserved by both `opMx`
  and `opMin` are preserved by `opMi`.
* **Proposition 5.8 (`thm:mx`)**: FO expansions of $(\mathbb{Q}; <)$ preserved by `opMx` but not
  `opMi` primitively positively define `relJ`.
* **Lemma 5.9 (`thm:NoLeqMxOrmi`)**: recall of `pp_not_ppDefinable_le_implies_mi_or_mx`.
* **Proposition 5.10 (`thm:min`)**: FO expansions of $(\mathbb{Q}; <)$ preserved by `opMin` but
  neither `opMi` nor `opMx` primitively positively define `relRMinLe`, `relRmi`, and `relJ`.
* **Proposition 5.11 (`thm:pp-new`)**: a temporal relation is preserved by `opPp` iff it is
  primitively positively definable in $(\mathbb{Q}; T_3)$.
* **Theorem 5.1 (`thm:dichotomy`)**: for countable-signature FO expansions of $(\mathbb{Q}; <)$
  preserved by `opPp`, `IsPPDefinable L ℚ relJ ↔ ¬IsStructurePolymorphism L opLl`.
* **Theorem 1.4 (`thm:BinInjOrJ`)**: for countable-signature FO expansions of $(\mathbb{Q}; <)$
  preserved by one of the eight canonical polymorphisms, absence of a binary injective polymorphism
  is equivalent to primitive positive definability of `relJ` or `dualRel relJ` (and the two cases
  are mutually exclusive).
-/

public section

namespace Papers.arxiv_2012_05682

open FirstOrder FirstOrder.Language Cslib.Logic PaperLib.ModelTheory PaperLib.UniversalAlgebra
open PaperLib.Temporal PaperLib.CSP

universe u v

section Section5Mx

private def posAffineOrderIso (a s b : ℚ) (hs : 0 < s) : ℚ ≃o ℚ where
  toFun x := a + s * (x - b)
  invFun y := b + (y - a) / s
  left_inv x := by field_simp [hs.ne']; ring
  right_inv y := by field_simp [hs.ne']; ring
  map_rel_iff' := by
    intro x y
    change a + s * (x - b) ≤ a + s * (y - b) ↔ x ≤ y
    constructor <;> intro h
    · nlinarith
    · nlinarith

private theorem zmod2_or_eq (a b : ZMod 2) :
    (if a = 1 ∨ b = 1 then (1 : ZMod 2) else 0) = a + b + a * b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem zmod2_mul_recover (a b : ZMod 2) :
    (a + b + a * b) + a + b = a * b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Core induction step of Proposition 5.7 (`thm:mxmi`, `LMCS-Revision.tex:1574–1590`) on a single
temporal relation `R : Set (Fin n → ℚ)` preserved by both `opMx` and `opMin`. -/
private theorem isPolymorphism_opMi_of_opMx_and_opMin :
    ∀ (n : ℕ) (R : Set (Fin n → ℚ)),
      IsTemporalRelation R → IsPolymorphism opMx R → IsPolymorphism opMin R →
      IsPolymorphism opMi R := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hR_temp hR_mx hR_min ts hts
    by_cases hn0 : n = 0
    · subst hn0
      have heq : (fun i : Fin 0 => opMi (fun j => ts j i)) = ts 0 := funext fun i => Fin.elim0 i
      rw [heq]; exact hts 0
    let _ : NeZero n := ⟨hn0⟩
    let t₁ : Fin n → ℚ := ts 0
    let t₂ : Fin n → ℚ := ts 1
    have ht₁ : t₁ ∈ R := hts 0
    have ht₂ : t₂ ∈ R := hts 1
    let m : Fin n → ℚ := fun i => opMi ![t₁ i, t₂ i]
    suffices hmR : m ∈ R by
      convert hmR using 1
      ext i; congr 1; ext j; fin_cases j <;> rfl
    -- Step 1: `minIndicator m ∈ {minIndicator x | x ∈ R}`
    have hex_c : ∃ c ∈ R, minIndicator c = minIndicator m := by
      let U : Finset (Fin n) := Finset.univ
      have hU : U.Nonempty := Finset.univ_nonempty
      let _ : Nonempty U := hU.to_subtype
      obtain ⟨W, hW_eq⟩ := exists_submodule_chiZero_of_opMx hR_temp hR_mx U hU
      have hmin_sub : ∀ x : Fin n → ℚ,
          minVal (fun j : U => x j.1) = minVal x := by
        intro x
        apply le_antisymm
        · obtain ⟨i, hi⟩ := exists_eq_minVal x
          exact (minVal_le (fun j : U => x j.1) ⟨i, Finset.mem_univ i⟩).trans_eq hi
        · obtain ⟨j, hj⟩ := exists_eq_minVal (fun j : U => x j.1)
          exact (minVal_le x j.1).trans_eq hj
      have hmemW : ∀ v : U → ZMod 2,
          v ∈ W ↔ v = 0 ∨ ∃ x ∈ R, (fun j : U => minIndicator x j.1) = v := by
        intro v
        have hv : v ∈ (W : Set (U → ZMod 2)) ↔ v ∈ chiZero (coordProj U R) :=
          Set.ext_iff.mp hW_eq v
        rw [SetLike.mem_coe] at hv
        rw [hv]
        simp only [mem_chiZero_iff]
        constructor
        · rintro (rfl | ⟨y, ⟨x, hxR, rfl⟩, hy⟩)
          · exact Or.inl rfl
          · refine Or.inr ⟨x, hxR, ?_⟩
            ext j
            have h1 := congrFun hy j
            simp only [minIndicator_eq_ite, hmin_sub x] at h1 ⊢
            exact h1
        · rintro (rfl | ⟨x, hxR, rfl⟩)
          · exact Or.inl rfl
          · refine Or.inr ⟨fun j : U => x j.1, ⟨x, hxR, rfl⟩, ?_⟩
            ext j
            simp only [minIndicator_eq_ite, hmin_sub x]
      have hW_mul : ∀ u v : U → ZMod 2, u ∈ W → v ∈ W → (fun j => u j * v j) ∈ W := by
        intro u v hu hv
        rcases (hmemW u).mp hu with rfl | ⟨x, hxR, rfl⟩
        · convert W.zero_mem using 1; ext j; simp
        · rcases (hmemW v).mp hv with rfl | ⟨y, hyR, rfl⟩
          · convert W.zero_mem using 1; ext j; simp
          · let αx : ℚ ≃o ℚ := posAffineOrderIso 0 1 (minVal x) zero_lt_one
            let αy : ℚ ≃o ℚ := posAffineOrderIso 0 1 (minVal y) zero_lt_one
            let x' : Fin n → ℚ := αx ∘ x
            let y' : Fin n → ℚ := αy ∘ y
            have hx'R : x' ∈ R := hR_temp.map_orderIso αx hxR
            have hy'R : y' ∈ R := hR_temp.map_orderIso αy hyR
            have hx'_nonneg : ∀ i, 0 ≤ x' i := fun i => by
              change 0 + 1 * (x i - minVal x) ≥ 0; linarith [minVal_le x i]
            have hy'_nonneg : ∀ i, 0 ≤ y' i := fun i => by
              change 0 + 1 * (y i - minVal y) ≥ 0; linarith [minVal_le y i]
            have hx'_zero : ∀ i, x' i = 0 ↔ x i = minVal x := fun i => by
              change 0 + 1 * (x i - minVal x) = 0 ↔ _; constructor <;> intro h <;> linarith
            have hy'_zero : ∀ i, y' i = 0 ↔ y i = minVal y := fun i => by
              change 0 + 1 * (y i - minVal y) = 0 ↔ _; constructor <;> intro h <;> linarith
            let z : Fin n → ℚ := fun i => opMin ![x' i, y' i]
            have hzR : z ∈ R := by
              have hpol := hR_min ![x', y'] (fun j => by fin_cases j <;> assumption)
              convert hpol using 1
              ext i; congr 1
            have hz_val : ∀ i, z i = min (x' i) (y' i) := fun _ => rfl
            have hz_min : minVal z = 0 := by
              apply le_antisymm
              · obtain ⟨i, hi⟩ := exists_eq_minVal x
                have hxi0 : x' i = 0 := (hx'_zero i).mpr hi
                exact (minVal_le z i).trans (by rw [hz_val, hxi0]; exact min_le_left _ _)
              · obtain ⟨i, hi⟩ := exists_eq_minVal z
                rw [← hi, hz_val]
                exact le_min (hx'_nonneg i) (hy'_nonneg i)
            have hz_ind : (fun j : U => minIndicator z j.1) =
                (fun j : U => minIndicator x j.1) + (fun j : U => minIndicator y j.1) +
                (fun j : U => minIndicator x j.1 * minIndicator y j.1) := by
              ext j
              simp only [Pi.add_apply]
              rw [← zmod2_or_eq (minIndicator x j.1) (minIndicator y j.1)]
              simp only [minIndicator_eq_ite, hz_min, hz_val]
              have hiff : min (x' j.1) (y' j.1) = 0 ↔ x j.1 = minVal x ∨ y j.1 = minVal y := by
                rw [← hx'_zero, ← hy'_zero]
                constructor
                · intro h
                  rcases min_choice (x' j.1) (y' j.1) with hmin | hmin
                  · exact Or.inl (hmin ▸ h)
                  · exact Or.inr (hmin ▸ h)
                · rintro (h | h)
                  · exact le_antisymm ((min_le_left _ _).trans_eq h)
                      (le_min (hx'_nonneg _) (hy'_nonneg _))
                  · exact le_antisymm ((min_le_right _ _).trans_eq h)
                      (le_min (hx'_nonneg _) (hy'_nonneg _))
              by_cases h1 : x j.1 = minVal x <;> by_cases h2 : y j.1 = minVal y <;>
                simp [hiff, h1, h2]
            have hzW : (fun j : U => minIndicator z j.1) ∈ W :=
              (hmemW _).mpr (Or.inr ⟨z, hzR, rfl⟩)
            have hadd := W.add_mem (W.add_mem hzW hu) hv
            convert hadd using 1
            ext j
            rw [hz_ind]
            simp only [Pi.add_apply]
            exact (zmod2_mul_recover _ _).symm
      -- Determine `minIndicator m` by cases on `minVal t₁` vs `minVal t₂`
      have hm_le : ∀ i j : Fin n, m i ≤ m j ↔
          min (t₁ i) (t₂ i) < min (t₁ j) (t₂ j) ∨
            (min (t₁ i) (t₂ i) = min (t₁ j) (t₂ j) ∧ miRank ![t₁ i, t₂ i] ≤ miRank ![t₁ j, t₂ j]) :=
        fun i j => by simpa [miPreorder_iff] using opMi_le_iff ![t₁ i, t₂ i] ![t₁ j, t₂ j]
      rcases lt_trichotomy (minVal t₁) (minVal t₂) with hlt | heq | hgt
      · refine ⟨t₁, ht₁, ?_⟩
        obtain ⟨i₀, hi₀⟩ := exists_eq_minVal t₁
        have hm_eq : ∀ i, m i = minVal m ↔ t₁ i = minVal t₁ := by
          intro i
          have hmin_i₀ : min (t₁ i₀) (t₂ i₀) = minVal t₁ := by
            rw [min_eq_left (by linarith [minVal_le t₂ i₀]), hi₀]
          have hlt_i₀ : t₁ i₀ < t₂ i₀ := by linarith [minVal_le t₂ i₀]
          constructor
          · intro hmi
            have hle : m i ≤ m i₀ := hmi.le.trans (minVal_le m i₀)
            rw [hm_le] at hle
            have hmin_le : min (t₁ i) (t₂ i) ≤ minVal t₁ := by
              rcases hle with h | ⟨h, _⟩ <;> linarith [hmin_i₀]
            have ht1_le : t₁ i ≤ minVal t₁ := by
              rcases min_choice (t₁ i) (t₂ i) with hm' | hm'
              · linarith
              · linarith [minVal_le t₂ i]
            exact le_antisymm ht1_le (minVal_le t₁ i)
          · intro hti
            apply le_antisymm _ (minVal_le m i)
            obtain ⟨j, hj⟩ := exists_eq_minVal m
            rw [← hj, hm_le]
            have hmin_i : min (t₁ i) (t₂ i) = minVal t₁ := by
              rw [min_eq_left (by linarith [minVal_le t₂ i]), hti]
            have hmin_j : minVal t₁ ≤ min (t₁ j) (t₂ j) :=
              le_min (minVal_le t₁ j) (by linarith [minVal_le t₂ j])
            rcases lt_or_eq_of_le hmin_j with hlt' | heq'
            · exact Or.inl (by linarith)
            · right
              refine ⟨by linarith, ?_⟩
              have ht1j : t₁ j = minVal t₁ := by
                rcases min_choice (t₁ j) (t₂ j) with hm' | hm'
                · linarith
                · linarith [minVal_le t₂ j]
              have hlt_i : t₁ i < t₂ i := by linarith [minVal_le t₂ i]
              have hlt_j : t₁ j < t₂ j := by linarith [minVal_le t₂ j]
              simp [miRank_eq, hlt_i.ne, hlt_j.ne, hlt_i.not_gt, hlt_j.not_gt]
        ext i; simp only [minIndicator_eq_ite, hm_eq]
      · by_cases hboth : ∃ i₀ : Fin n, t₁ i₀ = minVal t₁ ∧ t₂ i₀ = minVal t₂
        · obtain ⟨i₀, hi₀1, hi₀2⟩ := hboth
          have hm_eq : ∀ i, m i = minVal m ↔ t₁ i = minVal t₁ ∧ t₂ i = minVal t₂ := by
            intro i
            have hmin_i₀ : min (t₁ i₀) (t₂ i₀) = minVal t₁ := by rw [hi₀1, hi₀2, heq, min_self]
            have hrank_i₀ : miRank ![t₁ i₀, t₂ i₀] = 0 := by simp [miRank_eq, hi₀1, hi₀2, heq]
            constructor
            · intro hmi
              have hle : m i ≤ m i₀ := hmi.le.trans (minVal_le m i₀)
              rw [hm_le] at hle
              have hmin_i : min (t₁ i) (t₂ i) ≥ minVal t₁ :=
                le_min (minVal_le t₁ i) (heq ▸ minVal_le t₂ i)
              rcases hle with h | ⟨hmin_eq, hr⟩
              · linarith
              · rw [hrank_i₀] at hr
                have hrank0 : miRank ![t₁ i, t₂ i] = 0 := Nat.le_zero.mp hr
                have hteq : t₁ i = t₂ i := by
                  by_contra hne
                  by_cases hlt : t₂ i < t₁ i <;> simp [miRank_eq, hne, hlt] at hrank0
                have ht1 : t₁ i = minVal t₁ := by
                  have : min (t₁ i) (t₂ i) = t₁ i := by rw [hteq, min_self]
                  linarith
                exact ⟨ht1, by linarith⟩
            · rintro ⟨ht1, ht2⟩
              apply le_antisymm _ (minVal_le m i)
              obtain ⟨j, hj⟩ := exists_eq_minVal m
              rw [← hj, hm_le]
              have hmin_i : min (t₁ i) (t₂ i) = minVal t₁ := by rw [ht1, ht2, heq, min_self]
              have hmin_j : minVal t₁ ≤ min (t₁ j) (t₂ j) :=
                le_min (minVal_le t₁ j) (heq ▸ minVal_le t₂ j)
              rcases lt_or_eq_of_le hmin_j with hlt' | heq'
              · exact Or.inl (by linarith)
              · right
                refine ⟨by linarith, ?_⟩
                have hr0 : miRank ![t₁ i, t₂ i] = 0 := by simp [miRank_eq, ht1, ht2, heq]
                rw [hr0]; exact Nat.zero_le _
          have huW : (fun j : U => minIndicator t₁ j.1) ∈ W :=
            (hmemW _).mpr (Or.inr ⟨t₁, ht₁, rfl⟩)
          have hvW : (fun j : U => minIndicator t₂ j.1) ∈ W :=
            (hmemW _).mpr (Or.inr ⟨t₂, ht₂, rfl⟩)
          have huvW := hW_mul _ _ huW hvW
          have hmul_eq : (fun j : U => minIndicator m j.1) =
              (fun j : U => minIndicator t₁ j.1 * minIndicator t₂ j.1) := by
            ext j
            simp only [minIndicator_eq_ite, hm_eq]
            by_cases h1 : t₁ j.1 = minVal t₁ <;> by_cases h2 : t₂ j.1 = minVal t₂ <;>
              simp [h1, h2]
          rw [← hmul_eq] at huvW
          rcases (hmemW _).mp huvW with hzero | ⟨c, hcR, hc_eq⟩
          · exfalso
            have := congrFun hzero ⟨i₀, Finset.mem_univ i₀⟩
            simp [minIndicator_eq_ite, hm_eq, hi₀1, hi₀2] at this
          · refine ⟨c, hcR, ?_⟩
            ext i; exact congrFun hc_eq ⟨i, Finset.mem_univ i⟩
        · push Not at hboth
          refine ⟨t₂, ht₂, ?_⟩
          obtain ⟨i₀, hi₀⟩ := exists_eq_minVal t₂
          have hm_eq : ∀ i, m i = minVal m ↔ t₂ i = minVal t₂ := by
            intro i
            have hi₀_lt : t₂ i₀ < t₁ i₀ :=
              lt_of_le_of_ne (by linarith [minVal_le t₁ i₀]) (fun h => hboth i₀ (by linarith) hi₀)
            have hmin_i₀ : min (t₁ i₀) (t₂ i₀) = minVal t₂ := by
              rw [min_eq_right hi₀_lt.le, hi₀]
            have hrank_i₀ : miRank ![t₁ i₀, t₂ i₀] = 1 := by
              simp [miRank_eq, hi₀_lt.ne', hi₀_lt]
            constructor
            · intro hmi
              have hle : m i ≤ m i₀ := hmi.le.trans (minVal_le m i₀)
              rw [hm_le] at hle
              have hmin_i : minVal t₂ ≤ min (t₁ i) (t₂ i) :=
                le_min (heq ▸ minVal_le t₁ i) (minVal_le t₂ i)
              rcases hle with h | ⟨hmin_eq, hr⟩
              · linarith
              · rw [hrank_i₀] at hr
                by_contra hne2
                have ht2_gt : minVal t₂ < t₂ i := lt_of_le_of_ne (minVal_le t₂ i) (Ne.symm hne2)
                have ht1_eq : t₁ i = minVal t₂ := by
                  rcases min_choice (t₁ i) (t₂ i) with hm' | hm'
                  · linarith
                  · linarith
                have ht1_lt : t₁ i < t₂ i := by linarith
                have hrank2 : miRank ![t₁ i, t₂ i] = 2 := by
                  simp [miRank_eq, ht1_lt.ne, ht1_lt.not_gt]
                omega
            · intro ht2
              apply le_antisymm _ (minVal_le m i)
              obtain ⟨j, hj⟩ := exists_eq_minVal m
              rw [← hj, hm_le]
              have hti_lt : t₂ i < t₁ i :=
                lt_of_le_of_ne (by linarith [minVal_le t₁ i]) (fun h => hboth i (by linarith) ht2)
              have hmin_i : min (t₁ i) (t₂ i) = minVal t₂ := by rw [min_eq_right hti_lt.le, ht2]
              have hmin_j : minVal t₂ ≤ min (t₁ j) (t₂ j) :=
                le_min (heq ▸ minVal_le t₁ j) (minVal_le t₂ j)
              rcases lt_or_eq_of_le hmin_j with hlt' | heq'
              · exact Or.inl (by linarith)
              · right
                refine ⟨by linarith, ?_⟩
                have hrank_i : miRank ![t₁ i, t₂ i] = 1 := by simp [miRank_eq, hti_lt.ne', hti_lt]
                rw [hrank_i]
                have hne_j : t₁ j ≠ t₂ j := by
                  intro heqj
                  have h1 : t₁ j = minVal t₂ := by
                    have : min (t₁ j) (t₂ j) = t₁ j := by rw [heqj, min_self]
                    linarith
                  exact hboth j (by linarith) (by linarith)
                by_cases hlt : t₂ j < t₁ j <;> simp [miRank_eq, hne_j, hlt]
          ext i; simp only [minIndicator_eq_ite, hm_eq]
      · refine ⟨t₂, ht₂, ?_⟩
        obtain ⟨i₀, hi₀⟩ := exists_eq_minVal t₂
        have hm_eq : ∀ i, m i = minVal m ↔ t₂ i = minVal t₂ := by
          intro i
          have hmin_i₀ : min (t₁ i₀) (t₂ i₀) = minVal t₂ := by
            rw [min_eq_right (by linarith [minVal_le t₁ i₀]), hi₀]
          constructor
          · intro hmi
            have hle : m i ≤ m i₀ := hmi.le.trans (minVal_le m i₀)
            rw [hm_le] at hle
            have hmin_le : min (t₁ i) (t₂ i) ≤ minVal t₂ := by
              rcases hle with h | ⟨h, _⟩ <;> linarith [hmin_i₀]
            have ht2_le : t₂ i ≤ minVal t₂ := by
              rcases min_choice (t₁ i) (t₂ i) with hm' | hm'
              · linarith [minVal_le t₁ i]
              · linarith
            exact le_antisymm ht2_le (minVal_le t₂ i)
          · intro hti
            apply le_antisymm _ (minVal_le m i)
            obtain ⟨j, hj⟩ := exists_eq_minVal m
            rw [← hj, hm_le]
            have hmin_i : min (t₁ i) (t₂ i) = minVal t₂ := by
              rw [min_eq_right (by linarith [minVal_le t₁ i]), hti]
            have hmin_j : minVal t₂ ≤ min (t₁ j) (t₂ j) :=
              le_min (by linarith [minVal_le t₁ j]) (minVal_le t₂ j)
            rcases lt_or_eq_of_le hmin_j with hlt' | heq'
            · exact Or.inl (by linarith)
            · right
              refine ⟨by linarith, ?_⟩
              have ht2j : t₂ j = minVal t₂ := by
                rcases min_choice (t₁ j) (t₂ j) with hm' | hm'
                · linarith [minVal_le t₁ j]
                · linarith
              have hlt_i : t₂ i < t₁ i := by linarith [minVal_le t₁ i]
              have hlt_j : t₂ j < t₁ j := by linarith [minVal_le t₁ j]
              simp [miRank_eq, hlt_i.ne', hlt_j.ne', hlt_i, hlt_j]
        ext i; simp only [minIndicator_eq_ite, hm_eq]
    -- Step 2: Restrict to non-minimal coordinates `I' = univ \ S` and apply IH + `opMx`
    obtain ⟨c, hcR, hc_ind⟩ := hex_c
    let S : Finset (Fin n) := Finset.univ.filter (fun i => c i = minVal c)
    have hS_iff : ∀ i, i ∈ S ↔ c i = minVal c := fun i => by simp [S]
    have hS_m : ∀ i, i ∈ S ↔ m i = minVal m := fun i => by
      rw [hS_iff, ← minIndicator_eq_one_iff, hc_ind, minIndicator_eq_one_iff]
    let I' : Finset (Fin n) := Finset.univ \ S
    by_cases hI'_empty : I' = ∅
    · have hprof : SameOrderProfile c m := by
        intro i j
        have hiS : i ∈ S := by
          by_contra hi; exact Finset.notMem_empty i (hI'_empty ▸ Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ i, hi⟩)
        have hjS : j ∈ S := by
          by_contra hj; exact Finset.notMem_empty j (hI'_empty ▸ Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ j, hj⟩)
        rw [(hS_iff i).mp hiS, (hS_iff j).mp hjS, (hS_m i).mp hiS, (hS_m j).mp hjS]
        simp
      exact (isTemporalRelation_iff_orderInvariant R).mp hR_temp hprof hcR
    · have hI'_ne : I'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI'_empty
      have hS_ne : S.Nonempty := by
        obtain ⟨i₀, hi₀⟩ := exists_eq_minVal c
        exact ⟨i₀, (hS_iff i₀).mpr hi₀⟩
      have hk_lt : I'.card < n := by
        have hsum : S.card + I'.card = n := by
          have h1 : S ∪ I' = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
          have h2 : Disjoint S I' := disjoint_sdiff_self_right
          rw [← Finset.card_union_of_disjoint h2, h1, Finset.card_fin]
        have hSpos : 0 < S.card := Finset.card_pos.mpr hS_ne
        omega
      let k := I'.card
      let e : Fin k ≃ I' := (Fintype.equivFinOfCardEq (Fintype.card_coe I')).symm
      let R' : Set (Fin k → ℚ) := {u | ∃ x ∈ R, ∀ j : Fin k, x (e j).1 = u j}
      have hR'_temp : IsTemporalRelation R' := by
        rw [isTemporalRelation_iff_orderInvariant]
        rintro u v hprof ⟨x, hxR, hxu⟩
        obtain ⟨α, rfl⟩ := (sameOrderProfile_iff_exists_orderIso u v).mp hprof
        exact ⟨α ∘ x, hR_temp.map_orderIso α hxR, fun j => congrArg α (hxu j)⟩
      have hR'_mx : IsPolymorphism opMx R' := by
        intro rows hrows
        choose xs hxsR hxs_eq using hrows
        refine ⟨fun i => opMx (fun j => xs j i), hR_mx xs hxsR, fun l => ?_⟩
        dsimp only; congr 1; ext j; exact hxs_eq j l
      have hR'_min : IsPolymorphism opMin R' := by
        intro rows hrows
        choose xs hxsR hxs_eq using hrows
        refine ⟨fun i => opMin (fun j => xs j i), hR_min xs hxsR, fun l => ?_⟩
        dsimp only; congr 1; ext j; exact hxs_eq j l
      have hR'_mi : IsPolymorphism opMi R' := ih k hk_lt R' hR'_temp hR'_mx hR'_min
      have hm'_mem : (fun l : Fin k => m (e l).1) ∈ R' := by
        have hpol := hR'_mi ![fun l => t₁ (e l).1, fun l => t₂ (e l).1] (fun j => by
          fin_cases j
          · exact ⟨t₁, ht₁, fun _ => rfl⟩
          · exact ⟨t₂, ht₂, fun _ => rfl⟩)
        convert hpol using 1
        ext l; dsimp [m]; congr 1; ext j; fin_cases j <;> rfl
      obtain ⟨r, hrR, hr_eq⟩ := hm'_mem
      have hr_notS : ∀ i ∉ S, r i = m i := by
        intro i hi
        have hi' : i ∈ I' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        have h := hr_eq (e.symm ⟨i, hi'⟩)
        simpa using h
      -- Scale `r` to be `≥ 1` everywhere
      let αr : ℚ ≃o ℚ := posAffineOrderIso 1 1 (minVal r) zero_lt_one
      let r' : Fin n → ℚ := αr ∘ r
      have hr'R : r' ∈ R := hR_temp.map_orderIso αr hrR
      have hr'_pos : ∀ i, 0 < r' i := fun i => by
        change 0 < 1 + 1 * (r i - minVal r); linarith [minVal_le r i]
      -- Scale `c` so `minVal c ↦ 0` and all `i ∉ S` satisfy `c' i > r' i`
      let M : ℚ := Finset.univ.sup' Finset.univ_nonempty r' + 1
      have hM_pos : 0 < M := by
        obtain ⟨i₀, _⟩ := hS_ne
        dsimp [M]; linarith [hr'_pos i₀, Finset.le_sup' r' (Finset.mem_univ i₀)]
      have hM_gt : ∀ i, r' i < M := fun i => by
        dsimp [M]; linarith [Finset.le_sup' r' (Finset.mem_univ i)]
      let δ : ℚ := I'.inf' hI'_ne c
      have hδ_gt : minVal c < δ := by
        obtain ⟨i₀, hi₀I', hδ_eq⟩ := Finset.exists_mem_eq_inf' hI'_ne c
        have hi₀_notS : i₀ ∉ S := (Finset.mem_sdiff.mp hi₀I').2
        have hne : c i₀ ≠ minVal c := fun h => hi₀_notS ((hS_iff i₀).mpr h)
        change minVal c < I'.inf' hI'_ne c
        rw [hδ_eq]
        exact lt_of_le_of_ne (minVal_le c i₀) (Ne.symm hne)
      let scale : ℚ := M / (δ - minVal c)
      have hscale_pos : 0 < scale := div_pos hM_pos (sub_pos.mpr hδ_gt)
      let αc : ℚ ≃o ℚ := posAffineOrderIso 0 scale (minVal c) hscale_pos
      let c' : Fin n → ℚ := αc ∘ c
      have hc'R : c' ∈ R := hR_temp.map_orderIso αc hcR
      have hc'_S : ∀ i ∈ S, c' i = 0 := fun i hi => by
        change 0 + scale * (c i - minVal c) = 0
        rw [(hS_iff i).mp hi, sub_self, mul_zero, add_zero]
      have hc'_notS : ∀ i ∉ S, M ≤ c' i := fun i hi => by
        have hi' : i ∈ I' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        have hδ_le : δ ≤ c i := Finset.inf'_le c hi'
        change M ≤ 0 + scale * (c i - minVal c)
        have h1 : M = scale * (δ - minVal c) := by
          dsimp [scale]; field_simp [(sub_pos.mpr hδ_gt).ne']
        nlinarith
      let z : Fin n → ℚ := fun i => opMx ![c' i, r' i]
      have hzR : z ∈ R := by
        have hpol := hR_mx ![c', r'] (fun j => by fin_cases j <;> assumption)
        convert hpol using 1
        ext i; dsimp only [z]; congr 1; ext j; fin_cases j <;> rfl
      have hprof : SameOrderProfile z m := by
        intro i j
        dsimp only [z]
        rw [opMx_le_iff]
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · have hmi := (hS_m i).mp hi
          have hmj := (hS_m j).mp hj
          have hci := hc'_S i hi
          have hcj := hc'_S j hj
          have h1 : min (c' i) (r' i) = 0 := by rw [min_eq_left (by linarith [hr'_pos i]), hci]
          have h2 : min (c' j) (r' j) = 0 := by rw [min_eq_left (by linarith [hr'_pos j]), hcj]
          have hr1 : mxRank ![c' i, r' i] = 0 := by simp [mxRank_eq, hci, (hr'_pos i).ne]
          have hr2 : mxRank ![c' j, r' j] = 0 := by simp [mxRank_eq, hcj, (hr'_pos j).ne]
          exact iff_of_true (Or.inr ⟨by simp [h1, h2], by rw [hr1, hr2]⟩) (by rw [hmi, hmj])
        · have hmi := (hS_m i).mp hi
          have hmj : minVal m < m j :=
            lt_of_le_of_ne (minVal_le m j) (Ne.symm (fun h => hj ((hS_m j).mpr h)))
          have hci := hc'_S i hi
          have h1 : min (c' i) (r' i) = 0 := by rw [min_eq_left (by linarith [hr'_pos i]), hci]
          have h2 : min (c' j) (r' j) = r' j :=
            min_eq_right (le_trans (hM_gt j).le (hc'_notS j hj))
          exact iff_of_true (Or.inl (by simp [h1, h2, hr'_pos j])) (by linarith)
        · have hmi : minVal m < m i :=
            lt_of_le_of_ne (minVal_le m i) (Ne.symm (fun h => hi ((hS_m i).mpr h)))
          have hmj := (hS_m j).mp hj
          have hcj := hc'_S j hj
          have h1 : min (c' i) (r' i) = r' i :=
            min_eq_right (le_trans (hM_gt i).le (hc'_notS i hi))
          have h2 : min (c' j) (r' j) = 0 := by rw [min_eq_left (by linarith [hr'_pos j]), hcj]
          have hnl : ¬mxPreorder ![c' i, r' i] ![c' j, r' j] := by
            rintro (h | ⟨h, _⟩) <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h <;>
              linarith [hr'_pos i]
          exact iff_of_false hnl (by linarith)
        · have h1 : min (c' i) (r' i) = r' i :=
            min_eq_right (le_trans (hM_gt i).le (hc'_notS i hi))
          have h2 : min (c' j) (r' j) = r' j :=
            min_eq_right (le_trans (hM_gt j).le (hc'_notS j hj))
          have hne_i : c' i ≠ r' i := ne_of_gt (lt_of_lt_of_le (hM_gt i) (hc'_notS i hi))
          have hne_j : c' j ≠ r' j := ne_of_gt (lt_of_lt_of_le (hM_gt j) (hc'_notS j hj))
          have hr1 : mxRank ![c' i, r' i] = 0 := by simp [mxRank_eq, hne_i]
          have hr2 : mxRank ![c' j, r' j] = 0 := by simp [mxRank_eq, hne_j]
          have hpre : mxPreorder ![c' i, r' i] ![c' j, r' j] ↔ r' i ≤ r' j := by
            simp only [mxPreorder_iff, Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2, hr1, hr2,
              le_rfl, and_true, ← le_iff_lt_or_eq]
          rw [hpre]
          have hord : r' i ≤ r' j ↔ r i ≤ r j := αr.le_iff_le
          rw [hord, hr_notS i hi, hr_notS j hj]
      exact (isTemporalRelation_iff_orderInvariant R).mp hR_temp hprof hzR

/-- **Proposition 5.7 (`thm:mxmi`, `LMCS-Revision.tex:1569–1590`).**
Every temporal structure preserved by both `opMx` and `opMin` is preserved by `opMi`. -/
theorem prop_mx_min_implies_mi (L : Language.{u, v}) [L.IsRelational] [L.Structure ℚ]
    [htemp : IsTemporalStructure L]
    (hmx : IsStructurePolymorphism L opMx)
    (hmin : IsStructurePolymorphism L opMin) :
    IsStructurePolymorphism L opMi := by
  rw [isStructurePolymorphism_iff_forall_rel (L := L)] at hmx hmin ⊢
  intro k r
  exact isPolymorphism_opMi_of_opMx_and_opMin k _ (htemp.definable_rel r) (hmx r) (hmin r)

/-- **Proposition 5.8 (`thm:mx`, `LMCS-Revision.tex:1592–1604`).**
Let `(L, ℚ)` be a first-order expansion of $(\mathbb{Q}; <)$ preserved by `opMx` but not by `opMi`.
Then `relJ` is primitively positively definable in `L`. -/
theorem prop_mx_not_mi_ppDefines_J {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    (hexp : IsFOExpansionOfRatLt L)
    (hmx : IsStructurePolymorphism L opMx)
    (hnmi : ¬IsStructurePolymorphism L opMi) :
    IsPPDefinable L ℚ relJ := by
  let _ : IsTemporalStructure L := hexp.1
  rcases mx_preserved_temporal_dichotomy L hmx with hX | hconst | hmin
  · -- `relJ(x, y, z) ↔ ∃ h, relX(z, z, h) ∧ relX(x, y, h)`
    have h1 : IsPPDefinable L ℚ
        {w : (Fin 3 ⊕ Fin 1) → ℚ |
          w ∘ ![Sum.inl 2, Sum.inl 2, Sum.inr (0 : Fin 1)] ∈ relX} :=
      hX.preimage_comp ![Sum.inl 2, Sum.inl 2, Sum.inr (0 : Fin 1)]
    have h2 : IsPPDefinable L ℚ
        {w : (Fin 3 ⊕ Fin 1) → ℚ |
          w ∘ ![Sum.inl 0, Sum.inl 1, Sum.inr (0 : Fin 1)] ∈ relX} :=
      hX.preimage_comp ![Sum.inl 0, Sum.inl 1, Sum.inr (0 : Fin 1)]
    have hcomb := (h1.inter h2).exists_fin
    convert hcomb using 1
    ext x
    simp only [mem_relJ_iff, mem_relX_iff, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro (heq | ⟨hzx, hzy⟩)
      · refine ⟨fun _ => max (x 0) (x 2) + 1, ?_, ?_⟩
        · exact Or.inl ⟨trivial, by linarith [le_max_right (x 0) (x 2)]⟩
        · exact Or.inl ⟨heq, by linarith [le_max_left (x 0) (x 2)]⟩
      · rcases lt_trichotomy (x 0) (x 1) with hlt | heq | hgt
        · exact ⟨fun _ => x 0, Or.inl ⟨trivial, hzx⟩, Or.inr (Or.inl ⟨rfl, hlt⟩)⟩
        · exact ⟨fun _ => max (x 0) (x 2) + 1,
            Or.inl ⟨trivial, by linarith [le_max_right (x 0) (x 2)]⟩,
            Or.inl ⟨heq, by linarith [le_max_left (x 0) (x 2)]⟩⟩
        · exact ⟨fun _ => x 1, Or.inl ⟨trivial, hzy⟩, Or.inr (Or.inr ⟨rfl, hgt⟩)⟩
    · rintro ⟨us, hXz, hXxy⟩
      have hzu : x 2 < us 0 := by
        rcases hXz with ⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      rcases hXxy with ⟨heq, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl heq
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
  · exfalso
    obtain ⟨c, hc⟩ := hconst
    obtain ⟨rLt, hrLt⟩ := hexp.2
    have hrel : Structure.RelMap (L := L) rLt ![(0 : ℚ), 1] :=
      (hrLt ![(0 : ℚ), 1]).mpr (by norm_num)
    have hcc := (isStructurePolymorphism_iff_forall_rel (L := L)).mp hc rLt
      (fun _ => ![(0 : ℚ), 1]) (fun _ => hrel)
    have hlt := (hrLt _).mp hcc
    exact lt_irrefl c hlt
  · exact absurd (prop_mx_min_implies_mi L hmx hmin) hnmi

end Section5Mx

section Section5Min

/-- **Lemma 5.9 (`thm:NoLeqMxOrmi`, `LMCS-Revision.tex:1611–1620`).**
Let `(L, ℚ)` be a countable-signature FO expansion of $(\mathbb{Q}; <)$ preserved by `opPp` that
does not primitively positively define `≤`. Then `L` is preserved by `opMi` or `opMx`. -/
theorem lemma_noLeq_implies_mi_or_mx {L : Language.{u, v}} [L.IsRelational]
    [Countable (Σ l, L.Relations l)] [L.Structure ℚ]
    (hexp : IsFOExpansionOfRatLt L)
    (hpp : IsStructurePolymorphism L opPp)
    (hnle : ¬IsPPDefinable L ℚ relLe) :
    IsStructurePolymorphism L opMi ∨ IsStructurePolymorphism L opMx :=
  pp_not_ppDefinable_le_implies_mi_or_mx hexp hpp hnle

/-- **Proposition 5.10 (`thm:min`, `LMCS-Revision.tex:1622–1673`).**
Let `(L, ℚ)` be a countable-signature FO expansion of $(\mathbb{Q}; <)$ preserved by `opMin` but
neither by `opMi` nor by `opMx`. Then `relRMinLe`, `relRmi`, and `relJ` are all primitively
positively definable in `L`. -/
theorem prop_min_not_mi_not_mx_ppDefines_J {L : Language.{u, v}} [L.IsRelational]
    [Countable (Σ l, L.Relations l)] [L.Structure ℚ]
    (hexp : IsFOExpansionOfRatLt L)
    (hmin : IsStructurePolymorphism L opMin)
    (hnmi : ¬IsStructurePolymorphism L opMi)
    (hnmx : ¬IsStructurePolymorphism L opMx) :
    IsPPDefinable L ℚ relRMinLe ∧ IsPPDefinable L ℚ relRmi ∧ IsPPDefinable L ℚ relJ := by
  classical
  let _ : IsTemporalStructure L := hexp.1
  have hpp : IsStructurePolymorphism L opPp := by
    rw [isStructurePolymorphism_iff_forall_rel (L := L)] at hmin ⊢
    intro k r
    exact (hexp.1.definable_rel r).isPolymorphism_of_mem_localClosure (hmin r)
      opPp_mem_localClosure_opMin
  have hle : IsPPDefinable L ℚ relLe := by
    by_contra hnle
    rcases lemma_noLeq_implies_mi_or_mx hexp hpp hnle with hmi | hmx
    · exact hnmi hmi
    · exact hnmx hmx
  obtain ⟨rLt, hrLt⟩ := hexp.2
  have hlt_def : IsPPDefinable L ℚ relLt := by
    have heq : relLt = {x : Fin 2 → ℚ | Structure.RelMap (L := L) rLt (x ∘ id)} := by
      ext x; simp [mem_relLt_iff, hrLt]
    rw [heq]; exact IsPPDefinable.rel (L := L) rLt id
  have hex_rel : ∃ (k : ℕ) (r : L.Relations k),
      ¬IsPolymorphism opMi {x : Fin k → ℚ | Structure.RelMap r x} := by
    by_contra hall
    push Not at hall
    exact hnmi ((isStructurePolymorphism_iff_forall_rel (L := L)).mpr fun {k} r => hall k r)
  obtain ⟨k, r, hr_not_mi⟩ := hex_rel
  let R : Set (Fin k → ℚ) := {x | Structure.RelMap r x}
  have hk_ne : k ≠ 0 := by
    intro hk0; subst hk0
    apply hr_not_mi
    intro ts hts
    have heq : (fun i : Fin 0 => opMi (fun j => ts j i)) = ts 0 := funext fun i => Fin.elim0 i
    rw [heq]; exact hts 0
  let _ : NeZero k := ⟨hk_ne⟩
  have hR_temp : IsTemporalRelation R := hexp.1.definable_rel r
  have hR_min : IsPolymorphism opMin R :=
    (isStructurePolymorphism_iff_forall_rel (L := L)).mp hmin r
  obtain ⟨cs, hR_eq, hcs_tight⟩ := exists_tightened_minClauses hR_temp hR_min
  have hex_c : ∃ c ∈ cs, 2 ≤ c.geVars.length := by
    by_contra hall
    push Not at hall
    apply hr_not_mi
    change IsPolymorphism opMi R
    rw [hR_eq]
    intro ts hts c hc
    have hlen : c.geVars.length ≤ 1 := Nat.lt_succ_iff.mp (hall c hc)
    let cm : MiClause k := ⟨c.head, c.geVars.head?, [], c.gtVars⟩
    have hcm_iff : ∀ a : Fin k → ℚ, cm.Eval a ↔ c.Eval a := by
      intro a
      cases hge : c.geVars with
      | nil => simp [cm, MiClause.eval_iff, MinClause.eval_iff, hge]
      | cons y ys =>
        have hys : ys = [] := by
          rw [hge] at hlen; exact by simpa using hlen
        subst hys
        simp [cm, MiClause.eval_iff, MinClause.eval_iff, hge]
    rw [← hcm_iff]
    exact cm.isPolymorphism_opMi ts fun j => (hcm_iff (ts j)).mpr (hts j c hc)
  obtain ⟨c, hc_mem, hc_ge2⟩ := hex_c
  obtain ⟨hc_nd_ge, _, hc_wit_ge, _⟩ := hcs_tight c hc_mem
  rcases hge_eq : c.geVars with _ | ⟨y₁, _ | ⟨y₂, rest⟩⟩
  · rw [hge_eq] at hc_ge2; simp at hc_ge2
  · rw [hge_eq] at hc_ge2; simp at hc_ge2
  · rw [hge_eq] at hc_nd_ge
    have hy1_ne_y2 : y₁ ≠ y₂ := fun h =>
      (List.nodup_cons.mp hc_nd_ge).1 (h ▸ List.mem_cons_self)
    have hy1_mem : y₁ ∈ c.geVars := by rw [hge_eq]; exact List.mem_cons_self
    have hy2_mem : y₂ ∈ c.geVars := by rw [hge_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨t₁, ht₁R, ht₁_eq, ht₁_oth, ht₁_gt⟩ := hc_wit_ge y₁ hy1_mem
    obtain ⟨t₂, ht₂R, ht₂_eq, ht₂_oth, ht₂_gt⟩ := hc_wit_ge y₂ hy2_mem
    have ht₁_y2 : t₁ c.head < t₁ y₂ := ht₁_oth y₂ hy2_mem hy1_ne_y2.symm
    have ht₂_y1 : t₂ c.head < t₂ y₁ := ht₂_oth y₁ hy1_mem hy1_ne_y2
    have hrest_sub : ∀ y' ∈ rest, y' ∈ c.geVars ∧ y' ≠ y₁ ∧ y' ≠ y₂ := by
      intro y' hy'
      refine ⟨by rw [hge_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy'), ?_, ?_⟩
      · intro h; exact (List.nodup_cons.mp hc_nd_ge).1 (h ▸ List.mem_cons_of_mem _ hy')
      · intro h
        exact (List.nodup_cons.mp (List.nodup_cons.mp hc_nd_ge).2).1 (h ▸ hy')
    -- Build PP definition of `relRMinLe(x, u, v)` using `Fin k` existential variables
    have hR_def : IsPPDefinable L ℚ
        {w : (Fin 3 ⊕ Fin k) → ℚ | Structure.RelMap (L := L) r (w ∘ Sum.inr)} :=
      IsPPDefinable.rel (L := L) r Sum.inr
    have heq_def : IsPPDefinable L ℚ
        {w : (Fin 3 ⊕ Fin k) → ℚ | w (Sum.inr c.head) = w (Sum.inl 0)} :=
      IsPPDefinable.varEq (Sum.inr c.head) (Sum.inl 0)
    have hu_def : IsPPDefinable L ℚ
        {w : (Fin 3 ⊕ Fin k) → ℚ | w ∘ ![Sum.inl 1, Sum.inr y₁] ∈ relLe} :=
      hle.preimage_comp ![Sum.inl 1, Sum.inr y₁]
    have hv_def : IsPPDefinable L ℚ
        {w : (Fin 3 ⊕ Fin k) → ℚ | w ∘ ![Sum.inl 2, Sum.inr y₂] ∈ relLe} :=
      hle.preimage_comp ![Sum.inl 2, Sum.inr y₂]
    have hgt_def : IsPPDefinable L ℚ
        {w : (Fin 3 ⊕ Fin k) → ℚ | ∀ z ∈ c.gtVars, w ∘ ![Sum.inr c.head, Sum.inr z] ∈ relLe} :=
      isPPDefinable_fin_inter c.gtVars
        (fun z => {w | w ∘ ![Sum.inr c.head, Sum.inr z] ∈ relLe})
        (fun z _ => hle.preimage_comp ![Sum.inr c.head, Sum.inr z])
    have hrest_def : IsPPDefinable L ℚ
        {w : (Fin 3 ⊕ Fin k) → ℚ | ∀ y' ∈ rest, w ∘ ![Sum.inr c.head, Sum.inr y'] ∈ relLt} :=
      isPPDefinable_fin_inter rest
        (fun y' => {w | w ∘ ![Sum.inr c.head, Sum.inr y'] ∈ relLt})
        (fun y' _ => hlt_def.preimage_comp ![Sum.inr c.head, Sum.inr y'])
    have hRMinLe_def : IsPPDefinable L ℚ relRMinLe := by
      have hcomb :=
        (hR_def.inter (heq_def.inter
          (hu_def.inter (hv_def.inter (hgt_def.inter hrest_def))))).exists_fin
      convert hcomb using 1
      ext a
      simp only [mem_relRMinLe_iff, mem_relLe_iff, mem_relLt_iff, Set.mem_ofPred_eq,
        Set.mem_inter_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro (hba | hca)
        · let s : ℚ := max 1 ((a 2 - a 0) / (t₁ y₂ - t₁ c.head) + 1)
          have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          let α : ℚ ≃o ℚ := posAffineOrderIso (a 0) s (t₁ c.head) hs_pos
          refine ⟨α ∘ t₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact hR_temp.map_orderIso α ht₁R
          · change a 0 + s * (t₁ c.head - t₁ c.head) = a 0; ring
          · change a 1 ≤ a 0 + s * (t₁ y₁ - t₁ c.head); rw [← ht₁_eq]; linarith
          · change a 2 ≤ a 0 + s * (t₁ y₂ - t₁ c.head)
            have hdiff : 0 < t₁ y₂ - t₁ c.head := sub_pos.mpr ht₁_y2
            have hs_ge : (a 2 - a 0) / (t₁ y₂ - t₁ c.head) + 1 ≤ s := le_max_right _ _
            have hmul : (a 2 - a 0) + (t₁ y₂ - t₁ c.head) ≤ s * (t₁ y₂ - t₁ c.head) := by
              have h1 := mul_le_mul_of_nonneg_right hs_ge hdiff.le
              have h2 : ((a 2 - a 0) / (t₁ y₂ - t₁ c.head) + 1) * (t₁ y₂ - t₁ c.head) =
                  (a 2 - a 0) + (t₁ y₂ - t₁ c.head) := by
                field_simp [hdiff.ne']
              linarith
            linarith
          · intro z hz; exact α.monotone (ht₁_gt z hz)
          · intro y' hy'
            obtain ⟨hy'm, hne1, _⟩ := hrest_sub y' hy'
            exact α.strictMono (ht₁_oth y' hy'm hne1)
        · let s : ℚ := max 1 ((a 1 - a 0) / (t₂ y₁ - t₂ c.head) + 1)
          have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          let α : ℚ ≃o ℚ := posAffineOrderIso (a 0) s (t₂ c.head) hs_pos
          refine ⟨α ∘ t₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact hR_temp.map_orderIso α ht₂R
          · change a 0 + s * (t₂ c.head - t₂ c.head) = a 0; ring
          · change a 1 ≤ a 0 + s * (t₂ y₁ - t₂ c.head)
            have hdiff : 0 < t₂ y₁ - t₂ c.head := sub_pos.mpr ht₂_y1
            have hs_ge : (a 1 - a 0) / (t₂ y₁ - t₂ c.head) + 1 ≤ s := le_max_right _ _
            have hmul : (a 1 - a 0) + (t₂ y₁ - t₂ c.head) ≤ s * (t₂ y₁ - t₂ c.head) := by
              have h1 := mul_le_mul_of_nonneg_right hs_ge hdiff.le
              have h2 : ((a 1 - a 0) / (t₂ y₁ - t₂ c.head) + 1) * (t₂ y₁ - t₂ c.head) =
                  (a 1 - a 0) + (t₂ y₁ - t₂ c.head) := by
                field_simp [hdiff.ne']
              linarith
            linarith
          · change a 2 ≤ a 0 + s * (t₂ y₂ - t₂ c.head); rw [← ht₂_eq]; linarith
          · intro z hz; exact α.monotone (ht₂_gt z hz)
          · intro y' hy'
            obtain ⟨hy'm, _, hne2⟩ := hrest_sub y' hy'
            exact α.strictMono (ht₂_oth y' hy'm hne2)
      · rintro ⟨t, htR, hthead, hu_le, hv_le, hgt_le, hrest_lt⟩
        have htc : c.Eval t := by
          have ht' : t ∈ R := htR
          rw [hR_eq] at ht'
          exact ht' c hc_mem
        rcases htc with ⟨y, hy, hyle⟩ | ⟨z, hz, hzlt⟩
        · rw [hge_eq] at hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact Or.inl (hu_le.trans (hyle.trans_eq hthead))
          · rcases List.mem_cons.mp hy' with rfl | hy''
            · exact Or.inr (hv_le.trans (hyle.trans_eq hthead))
            · linarith [hrest_lt y hy'']
        · linarith [hgt_le z hz]
    -- Define `relRmi(x, y, z) ↔ ∃ h, relRMinLe(x, h, y) ∧ z < h`
    have hRmi_def : IsPPDefinable L ℚ relRmi := by
      have h1 : IsPPDefinable L ℚ
          {w : (Fin 3 ⊕ Fin 1) → ℚ |
            w ∘ ![Sum.inl 0, Sum.inr (0 : Fin 1), Sum.inl 1] ∈ relRMinLe} :=
        hRMinLe_def.preimage_comp ![Sum.inl 0, Sum.inr (0 : Fin 1), Sum.inl 1]
      have h2 : IsPPDefinable L ℚ
          {w : (Fin 3 ⊕ Fin 1) → ℚ |
            w ∘ ![Sum.inl 2, Sum.inr (0 : Fin 1)] ∈ relLt} :=
        hlt_def.preimage_comp ![Sum.inl 2, Sum.inr (0 : Fin 1)]
      have hcomb := (h1.inter h2).exists_fin
      convert hcomb using 1
      ext a
      simp only [mem_relRmi_iff, mem_relRMinLe_iff, mem_relLt_iff, Set.mem_ofPred_eq,
        Set.mem_inter_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro (hyx | hzx)
        · exact ⟨fun _ => a 2 + 1, Or.inr hyx, by linarith⟩
        · exact ⟨fun _ => a 0, Or.inl le_rfl, hzx⟩
      · rintro ⟨us, hux | hyx, hzu⟩
        · exact Or.inr (hzu.trans_le hux)
        · exact Or.inl hyx
    exact ⟨hRMinLe_def, hRmi_def, isPPDefinable_relJ_of_relRmi hRmi_def⟩

end Section5Min

section Section5T3AndDichotomy

/-- Relation symbol for the single ternary relation $T_3$ of Proposition 5.11 (`thm:pp-new`). -/
inductive T3Rel : ℕ → Type where
  /-- Ternary relation $T_3(x, y, z) \iff (x = y < z) \vee (x = z < y)$. -/
  | t3 : T3Rel 3
  deriving DecidableEq

/-- First-order relational language of $(\mathbb{Q}; T_3)$. -/
@[expose] def T3Lang : Language.{0, 0} where
  Functions _ := Empty
  Relations := T3Rel

instance : T3Lang.IsRelational := fun _ => Empty.instIsEmpty

/-- Canonical structure $(\mathbb{Q}; T_3)$. -/
@[expose, instance_reducible] def t3Structure : T3Lang.Structure ℚ where
  funMap f := isEmptyElim f
  RelMap
    | .t3, x => x ∈ relT3

/-- Local structure instance for $(\mathbb{Q}; T_3)$. -/
local instance instT3Structure : T3Lang.Structure ℚ := t3Structure

private theorem t3_relMap (x : Fin 3 → ℚ) :
    Structure.RelMap (L := T3Lang) T3Rel.t3 x ↔
      (x 0 = x 1 ∧ x 1 < x 2) ∨ (x 0 = x 2 ∧ x 2 < x 1) := Iff.rfl

/-- **Proposition 5.11 (`thm:pp-new`, `LMCS-Revision.tex:1680–1707`).**
A relation `R : Set (Fin n → ℚ)` ($n \ge 1$) is a temporal relation preserved by `opPp` if and only
if it is primitively positively definable in $(\mathbb{Q}; T_3)$. -/
theorem prop_pp_iff_ppDef_T3 {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ)) :
    (IsTemporalRelation R ∧ IsPolymorphism opPp R) ↔
      @IsPPDefinable T3Lang ℚ t3Structure (Fin n) R := by
  have hle_t3 : IsPPDefinable T3Lang ℚ relLe := by
    have h1 : IsPPDefinable T3Lang ℚ
        {w : (Fin 2 ⊕ Fin 1) → ℚ |
          Structure.RelMap (L := T3Lang) T3Rel.t3
            (w ∘ ![Sum.inl 0, Sum.inl 1, Sum.inr (0 : Fin 1)])} :=
      IsPPDefinable.rel (L := T3Lang) T3Rel.t3 ![Sum.inl 0, Sum.inl 1, Sum.inr (0 : Fin 1)]
    convert h1.exists_fin using 1
    ext x
    simp only [mem_relLe_iff, Set.mem_ofPred_eq, t3_relMap, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact ⟨fun _ => x 0, Or.inr ⟨rfl, hlt⟩⟩
      · exact ⟨fun _ => x 0 + 1, Or.inl ⟨heq, by linarith⟩⟩
    · rintro ⟨us, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ <;> linarith
  have hne_t3 : IsPPDefinable T3Lang ℚ relNe := by
    have h1 : IsPPDefinable T3Lang ℚ
        {w : (Fin 2 ⊕ Fin 1) → ℚ |
          Structure.RelMap (L := T3Lang) T3Rel.t3
            (w ∘ ![Sum.inr (0 : Fin 1), Sum.inl 0, Sum.inl 1])} :=
      IsPPDefinable.rel (L := T3Lang) T3Rel.t3 ![Sum.inr (0 : Fin 1), Sum.inl 0, Sum.inl 1]
    convert h1.exists_fin using 1
    ext x
    simp only [mem_relNe_iff, Set.mem_ofPred_eq, t3_relMap, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨![x 0], Or.inl ⟨rfl, hlt⟩⟩
      · exact ⟨![x 1], Or.inr ⟨rfl, hgt⟩⟩
    · rintro ⟨us, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> linarith
  have hrMinLe_t3 : IsPPDefinable T3Lang ℚ relRMinLe := by
    have h1 : IsPPDefinable T3Lang ℚ
        {w : (Fin 3 ⊕ Fin 3) → ℚ |
          Structure.RelMap (L := T3Lang) T3Rel.t3
            (w ∘ ![Sum.inr (0 : Fin 3), Sum.inr 1, Sum.inr 2])} :=
      IsPPDefinable.rel (L := T3Lang) T3Rel.t3 ![Sum.inr (0 : Fin 3), Sum.inr 1, Sum.inr 2]
    have h2 : IsPPDefinable T3Lang ℚ
        {w : (Fin 3 ⊕ Fin 3) → ℚ | w ∘ ![Sum.inr (0 : Fin 3), Sum.inl 0] ∈ relLe} :=
      hle_t3.preimage_comp ![Sum.inr (0 : Fin 3), Sum.inl 0]
    have h3 : IsPPDefinable T3Lang ℚ
        {w : (Fin 3 ⊕ Fin 3) → ℚ | w ∘ ![Sum.inl 1, Sum.inr (1 : Fin 3)] ∈ relLe} :=
      hle_t3.preimage_comp ![Sum.inl 1, Sum.inr (1 : Fin 3)]
    have h4 : IsPPDefinable T3Lang ℚ
        {w : (Fin 3 ⊕ Fin 3) → ℚ | w ∘ ![Sum.inl 2, Sum.inr (2 : Fin 3)] ∈ relLe} :=
      hle_t3.preimage_comp ![Sum.inl 2, Sum.inr (2 : Fin 3)]
    convert (h1.inter (h2.inter (h3.inter h4))).exists_fin using 1
    ext x
    simp only [mem_relRMinLe_iff, mem_relLe_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, t3_relMap,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro (hyx | hzx)
      · refine ⟨![x 1, x 1, max (x 1) (x 2) + 1], ?_, hyx, le_rfl, ?_⟩
        · exact Or.inl ⟨rfl, by simp; linarith [le_max_left (x 1) (x 2)]⟩
        · simp; linarith [le_max_right (x 1) (x 2)]
      · refine ⟨![x 2, max (x 1) (x 2) + 1, x 2], ?_, hzx, ?_, le_rfl⟩
        · exact Or.inr ⟨rfl, by simp; linarith [le_max_right (x 1) (x 2)]⟩
        · simp; linarith [le_max_left (x 1) (x 2)]
    · rintro ⟨us, ⟨h01, _⟩ | ⟨h02, _⟩, hx0, hy1, hz2⟩
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  have hsMi_t3 : IsPPDefinable T3Lang ℚ relSMi := by
    have h1 : IsPPDefinable T3Lang ℚ
        {w : (Fin 3 ⊕ Fin 2) → ℚ |
          Structure.RelMap (L := T3Lang) T3Rel.t3
            (w ∘ ![Sum.inl 0, Sum.inr (0 : Fin 2), Sum.inr 1])} :=
      IsPPDefinable.rel (L := T3Lang) T3Rel.t3 ![Sum.inl 0, Sum.inr (0 : Fin 2), Sum.inr 1]
    have h2 : IsPPDefinable T3Lang ℚ
        {w : (Fin 3 ⊕ Fin 2) → ℚ | w ∘ ![Sum.inr (0 : Fin 2), Sum.inl 1] ∈ relNe} :=
      hne_t3.preimage_comp ![Sum.inr (0 : Fin 2), Sum.inl 1]
    have h3 : IsPPDefinable T3Lang ℚ
        {w : (Fin 3 ⊕ Fin 2) → ℚ | w ∘ ![Sum.inl 2, Sum.inr (1 : Fin 2)] ∈ relLe} :=
      hle_t3.preimage_comp ![Sum.inl 2, Sum.inr (1 : Fin 2)]
    convert (h1.inter (h2.inter h3)).exists_fin using 1
    ext x
    simp only [mem_relSMi_iff, mem_relNe_iff, mem_relLe_iff, Set.mem_ofPred_eq, Set.mem_inter_iff,
      t3_relMap, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro (hne | hzx)
      · exact ⟨![x 0, max (x 0) (x 2) + 1],
          Or.inl ⟨rfl, by simp; linarith [le_max_left (x 0) (x 2)]⟩,
          hne, by simp; linarith [le_max_right (x 0) (x 2)]⟩
      · exact ⟨![max (x 0) (x 1) + 1, x 0],
          Or.inr ⟨rfl, by simp; linarith [le_max_left (x 0) (x 1)]⟩,
          by simp; linarith [le_max_right (x 0) (x 1)], hzx⟩
    · rintro ⟨us, ⟨h0u, _⟩ | ⟨h0v, _⟩, hune, hzv⟩
      · exact Or.inl (h0u ▸ hune)
      · exact Or.inr (h0v ▸ hzv)
  constructor
  · intro h
    have hppGen := (isPolymorphism_opPp_iff_isPPDefinable_ppGen R).mp h
    let _ : PpGenLang.Structure ℚ := ppGenStructure
    refine isPPDefinable_of_isPPDefinable_in_ppDef (L₁ := PpGenLang) (L₂ := T3Lang) ?_ hppGen
    intro k r
    cases r with
    | ne => exact hne_t3
    | rMinLe => exact hrMinLe_t3
    | sMi => exact hsMi_t3
  · intro hdef
    have hpp_t3 : IsStructurePolymorphism T3Lang opPp :=
      (isStructurePolymorphism_iff_forall_rel (L := T3Lang)).mpr fun {k} r => by
        cases r; exact isPolymorphism_opPp_relT3
    refine ⟨?_, hdef.isPolymorphism (by decide : 1 ≤ 2) hpp_t3⟩
    rw [isTemporalRelation_iff_orderInvariant]
    intro a b hprof ha
    obtain ⟨α, rfl⟩ := (sameOrderProfile_iff_exists_orderIso a b).mp hprof
    have hα_pol : IsStructurePolymorphism T3Lang (fun x : Fin 1 → ℚ => α (x 0)) := by
      rw [isStructurePolymorphism_iff_forall_rel (L := T3Lang)]
      intro k r ts hts
      cases r
      exact isTemporalRelation_relT3.map_orderIso α (hts 0)
    exact hdef.isPolymorphism le_rfl hα_pol (fun _ => a) (fun _ => ha)

private theorem isPPDefinable_of_isPPDefinable_T3 {L : Language.{u, v}} [L.Structure ℚ]
    (hT3 : IsPPDefinable L ℚ relT3) {n : ℕ} {R : Set (Fin n → ℚ)}
    (hR : @IsPPDefinable T3Lang ℚ t3Structure (Fin n) R) : IsPPDefinable L ℚ R := by
  obtain ⟨φ, hφ⟩ := hR
  have hall : ∀ (l : List (PPAtom T3Lang (Fin n ⊕ Fin φ.numQuant))),
      IsPPDefinable L ℚ {w : Fin n ⊕ Fin φ.numQuant → ℚ | ∀ a ∈ l, a.Realize ℚ w} := by
    intro l
    induction l with
    | nil => exact ⟨⟨0, []⟩, by ext w; simp [PPFormula.realize_iff]⟩
    | cons a l ih =>
      have ha : IsPPDefinable L ℚ {w : Fin n ⊕ Fin φ.numQuant → ℚ | a.Realize ℚ w} := by
        cases a with
        | falsum => exact ⟨⟨0, [.falsum]⟩, by ext w; simp [PPFormula.realize_iff]⟩
        | varEq u v => exact IsPPDefinable.varEq u v
        | rel r xs => cases r; exact hT3.preimage_comp xs
      convert ha.inter ih using 1
      ext w; simp [Set.mem_inter_iff]
  convert (hall φ.atoms).exists_fin using 1
  ext x; simp [hφ, PPFormula.realize_iff]

/-- **Theorem 5.1 (`thm:dichotomy`, `LMCS-Revision.tex:1203–1211`, `1712–1724`).**
Let `(L, ℚ)` be a countable-signature FO expansion of $(\mathbb{Q}; <)$ preserved by `opPp`. Then
`relJ` is primitively positively definable in `L` if and only if `L` is not preserved by `opLl`. -/
theorem thm_dichotomy_pp_J_iff_not_ll {L : Language.{u, v}} [L.IsRelational]
    [Countable (Σ l, L.Relations l)] [L.Structure ℚ]
    (hexp : IsFOExpansionOfRatLt L)
    (hpp : IsStructurePolymorphism L opPp) :
    IsPPDefinable L ℚ relJ ↔ ¬IsStructurePolymorphism L opLl := by
  let _ : IsTemporalStructure L := hexp.1
  constructor
  · intro hJ hll
    exact not_isPolymorphism_opLl_relJ (hJ.isPolymorphism (by decide : 1 ≤ 2) hll)
  · intro hnll
    rcases pp_preserved_temporal_dichotomy hexp hpp with hT3 | hmi | hmx | hmin
    · have hJ_t3 : @IsPPDefinable T3Lang ℚ t3Structure (Fin 3) relJ :=
        (prop_pp_iff_ppDef_T3 relJ).mp ⟨isTemporalRelation_relJ, isPolymorphism_opPp_relJ⟩
      exact isPPDefinable_of_isPPDefinable_T3 hT3 hJ_t3
    · exact prop_mi_not_ll_ppDefines_J hexp hmi hnll
    · by_cases hmi : IsStructurePolymorphism L opMi
      · exact prop_mi_not_ll_ppDefines_J hexp hmi hnll
      · exact prop_mx_not_mi_ppDefines_J hexp hmx hmi
    · by_cases hmi : IsStructurePolymorphism L opMi
      · exact prop_mi_not_ll_ppDefines_J hexp hmi hnll
      · by_cases hmx : IsStructurePolymorphism L opMx
        · exact prop_mx_not_mi_ppDefines_J hexp hmx hmi
        · exact (prop_min_not_mi_not_mx_ppDefines_J hexp hmin hmi hmx).2.2

/-- No binary injective operation on `ℚ` preserves `relJ`. -/
theorem not_isPolymorphism_relJ_of_binary_injective {f : (Fin 2 → ℚ) → ℚ}
    (hinj : Function.Injective f) : ¬IsPolymorphism f relJ := by
  intro hf
  have hne : f ![0, 1] ≠ f ![1, 0] := fun h => by
    have hvec := hinj h
    have h0 := congrFun hvec 0
    norm_num at h0
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hrow0 : (![0, 0, 1] : Fin 3 → ℚ) ∈ relJ := Or.inl rfl
    have hrow1 : (![1, 2, 0] : Fin 3 → ℚ) ∈ relJ := Or.inr ⟨by norm_num, by norm_num⟩
    have hres := hf ![![0, 0, 1], ![1, 2, 0] ] (fun j => by fin_cases j <;> assumption)
    have h0 : (fun i : Fin 3 => f (fun j => (![![0, 0, 1], ![1, 2, 0] ] : Fin 2 → Fin 3 → ℚ) j i))
        0 = f ![0, 1] := by dsimp only; congr 1; ext j; fin_cases j <;> rfl
    have h1 : (fun i : Fin 3 => f (fun j => (![![0, 0, 1], ![1, 2, 0] ] : Fin 2 → Fin 3 → ℚ) j i))
        1 = f ![0, 2] := by dsimp only; congr 1; ext j; fin_cases j <;> rfl
    have h2 : (fun i : Fin 3 => f (fun j => (![![0, 0, 1], ![1, 2, 0] ] : Fin 2 → Fin 3 → ℚ) j i))
        2 = f ![1, 0] := by dsimp only; congr 1; ext j; fin_cases j <;> rfl
    rcases hres with heq | ⟨h20, _⟩
    · rw [h0, h1] at heq
      have hvec := hinj heq
      have hc := congrFun hvec 1
      norm_num at hc
    · rw [h2, h0] at h20
      linarith
  · have hrow0 : (![1, 2, 0] : Fin 3 → ℚ) ∈ relJ := Or.inr ⟨by norm_num, by norm_num⟩
    have hrow1 : (![0, 0, 1] : Fin 3 → ℚ) ∈ relJ := Or.inl rfl
    have hres := hf ![![1, 2, 0], ![0, 0, 1] ] (fun j => by fin_cases j <;> assumption)
    have h0 : (fun i : Fin 3 => f (fun j => (![![1, 2, 0], ![0, 0, 1] ] : Fin 2 → Fin 3 → ℚ) j i))
        0 = f ![1, 0] := by dsimp only; congr 1; ext j; fin_cases j <;> rfl
    have h1 : (fun i : Fin 3 => f (fun j => (![![1, 2, 0], ![0, 0, 1] ] : Fin 2 → Fin 3 → ℚ) j i))
        1 = f ![2, 0] := by dsimp only; congr 1; ext j; fin_cases j <;> rfl
    have h2 : (fun i : Fin 3 => f (fun j => (![![1, 2, 0], ![0, 0, 1] ] : Fin 2 → Fin 3 → ℚ) j i))
        2 = f ![0, 1] := by dsimp only; congr 1; ext j; fin_cases j <;> rfl
    rcases hres with heq | ⟨h20, _⟩
    · rw [h0, h1] at heq
      have hvec := hinj heq
      have hc := congrFun hvec 0
      norm_num at hc
    · rw [h2, h0] at h20
      linarith

/-- Order-reversal dual of a relational structure `(L, ℚ)`. -/
@[expose, instance_reducible]
def dualRatStructure (L : Language.{u, v}) [L.IsRelational] [st : L.Structure ℚ] :
    L.Structure ℚ where
  funMap f := isEmptyElim f
  RelMap r x := @Structure.RelMap L ℚ st _ r (fun i => -x i)

private theorem isTemporalRelation_dualRel_fin {k : ℕ} {R : Set (Fin k → ℚ)}
    (hR : IsTemporalRelation R) : IsTemporalRelation (dualRel R) := by
  rw [isTemporalRelation_iff_orderInvariant] at hR ⊢
  intro a b hprof ha
  have hprof' : SameOrderProfile (fun i => -a i) (fun i => -b i) := by
    intro i j
    simp only [neg_le_neg_iff]
    exact hprof j i
  exact hR hprof' ha

private theorem isStructurePolymorphism_dualRatStructure_iff {L : Language.{u, v}}
    [L.IsRelational] [st : L.Structure ℚ] {m : ℕ} {f : (Fin m → ℚ) → ℚ} :
    @IsStructurePolymorphism L ℚ (dualRatStructure L) m f ↔
      IsStructurePolymorphism L (dualOp f) := by
  rw [@isStructurePolymorphism_iff_forall_rel L _ ℚ (dualRatStructure L) m f,
    isStructurePolymorphism_iff_forall_rel (L := L)]
  refine forall₂_congr fun k r => ?_
  exact (isPolymorphism_dualOp_iff f {x : Fin k → ℚ | Structure.RelMap (L := L) r x}).symm

private theorem isPPDefinable_dualRatStructure_iff {L : Language.{u, v}}
    [L.IsRelational] [st : L.Structure ℚ] {V : Type} {R : Set (V → ℚ)} :
    @IsPPDefinable L ℚ (dualRatStructure L) V R ↔ IsPPDefinable L ℚ (dualRel R) := by
  have hatom : ∀ {W : Type} (at_ : PPAtom L W) (w : W → ℚ),
      @PPAtom.Realize L ℚ (dualRatStructure L) W at_ w ↔
        at_.Realize ℚ (fun z => -w z) := by
    intro W at_ w
    cases at_ with
    | falsum => exact Iff.rfl
    | varEq x y => simp
    | rel r xs => exact Iff.rfl
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, ?_⟩
    ext a
    have ha : (fun i => -a i) ∈ R ↔ a ∈ dualRel R := Iff.rfl
    rw [← ha, hφ]
    simp only [Set.mem_ofPred_eq, PPFormula.realize_iff]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun j => -w j, fun at_ hat => ?_⟩
      have hcomp : (fun z => -Sum.elim (fun i => -a i) w z) = Sum.elim a (fun j => -w j) := by
        ext z; cases z <;> simp
      exact hcomp ▸ (hatom at_ (Sum.elim (fun i => -a i) w)).mp (hw at_ hat)
    · rintro ⟨w, hw⟩
      refine ⟨fun j => -w j, fun at_ hat => ?_⟩
      have hcomp : (fun z => -Sum.elim (fun i => -a i) (fun j => -w j) z) = Sum.elim a w := by
        ext z; cases z <;> simp
      exact (hatom at_ (Sum.elim (fun i => -a i) (fun j => -w j))).mpr (hcomp ▸ hw at_ hat)
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, ?_⟩
    ext a
    have ha : (fun i => -a i) ∈ dualRel R ↔ a ∈ R := by simp [mem_dualRel_iff]
    rw [← ha, hφ]
    simp only [Set.mem_ofPred_eq, PPFormula.realize_iff]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun j => -w j, fun at_ hat => ?_⟩
      have hcomp : (fun z => -Sum.elim a (fun j => -w j) z) = Sum.elim (fun i => -a i) w := by
        ext z; cases z <;> simp
      exact (hatom at_ (Sum.elim a (fun j => -w j))).mpr (hcomp ▸ hw at_ hat)
    · rintro ⟨w, hw⟩
      refine ⟨fun j => -w j, fun at_ hat => ?_⟩
      have hcomp : (fun z => -Sum.elim a w z) = Sum.elim (fun i => -a i) (fun j => -w j) := by
        ext z; cases z <;> simp
      exact hcomp ▸ (hatom at_ (Sum.elim a w)).mp (hw at_ hat)

private inductive DualAddLtRel (L : Language.{u, v}) : ℕ → Type v where
  | old {k : ℕ} (r : L.Relations k) : DualAddLtRel L k
  | lt : DualAddLtRel L 2

private def DualAddLtLang (L : Language.{u, v}) : Language.{u, v} where
  Functions _ := PEmpty
  Relations := DualAddLtRel L

private theorem dualAddLtIsRelational (L : Language.{u, v}) : (DualAddLtLang L).IsRelational :=
  fun _ => PEmpty.instIsEmpty

@[instance_reducible]
private def dualAddLtStructure (L : Language.{u, v}) [st : L.Structure ℚ] :
    (DualAddLtLang L).Structure ℚ where
  funMap f := PEmpty.elim f
  RelMap
    | .old r, x => @Structure.RelMap L ℚ st _ r (fun i => -x i)
    | .lt, x => x 0 < x 1

private theorem isPPDefinable_dualRel_relJ_of_dualOp_opPp {L : Language.{u, v}} [L.IsRelational]
    [hcnt : Countable (Σ l, L.Relations l)] [st : L.Structure ℚ]
    (hexp : IsFOExpansionOfRatLt L)
    (hdp : IsStructurePolymorphism L (dualOp opPp))
    (hndll : ¬IsStructurePolymorphism L (dualOp opLl)) :
    IsPPDefinable L ℚ (dualRel relJ) := by
  let _ : (DualAddLtLang L).IsRelational := dualAddLtIsRelational L
  let _ : (DualAddLtLang L).Structure ℚ := dualAddLtStructure L
  let _ : Countable (Σ l, (DualAddLtLang L).Relations l) := by
    let g : (Σ l, DualAddLtRel L l) → (Σ l, L.Relations l) ⊕ Unit
      | ⟨k, .old r⟩ => Sum.inl ⟨k, r⟩
      | ⟨_, .lt⟩ => Sum.inr ()
    refine Function.Injective.countable (f := g) fun a b hab => ?_
    rcases a with ⟨k₁, r₁⟩; rcases b with ⟨k₂, r₂⟩
    cases r₁ with
    | old r₁ =>
      cases r₂ with
      | old r₂ =>
        simp only [g, Sum.inl.injEq, Sigma.mk.inj_iff] at hab
        rcases hab with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
      | lt => simp [g] at hab
    | lt =>
      cases r₂ with
      | old r₂ => simp [g] at hab
      | lt => rfl
  have hexp' : IsFOExpansionOfRatLt (DualAddLtLang L) := by
    refine ⟨⟨fun {k} r => ?_⟩, ⟨DualAddLtRel.lt, fun _ => Iff.rfl⟩⟩
    cases r with
    | old r => exact isTemporalRelation_dualRel_fin (hexp.1.definable_rel r)
    | lt => exact isTemporalRelation_relLt
  have hpp' : IsStructurePolymorphism (DualAddLtLang L) opPp := by
    rw [isStructurePolymorphism_iff_forall_rel (L := DualAddLtLang L)]
    intro k r
    cases r with
    | old r =>
      exact (isPolymorphism_dualOp_iff opPp _).mp
        ((isStructurePolymorphism_iff_forall_rel (L := L)).mp hdp r)
    | lt => exact isPolymorphism_opPp_relLt
  have hnll' : ¬IsStructurePolymorphism (DualAddLtLang L) opLl := by
    intro hll'
    apply hndll
    rw [← isStructurePolymorphism_dualRatStructure_iff]
    rw [@isStructurePolymorphism_iff_forall_rel L _ ℚ (dualRatStructure L)]
    intro k r
    exact (isStructurePolymorphism_iff_forall_rel (L := DualAddLtLang L)).mp hll' (.old r)
  have hJ' : IsPPDefinable (DualAddLtLang L) ℚ relJ :=
    (thm_dichotomy_pp_J_iff_not_ll hexp' hpp').mpr hnll'
  obtain ⟨rLt, hrLt⟩ := hexp.2
  have hJ_dual : @IsPPDefinable L ℚ (dualRatStructure L) (Fin 3) relJ := by
    refine @isPPDefinable_of_isPPDefinable_in_ppDef (DualAddLtLang L) L ℚ
      (dualAddLtStructure L) (dualRatStructure L) (fun {k} r => ?_) (Fin 3) relJ hJ'
    cases r with
    | old r =>
      have heq : {x : Fin k → ℚ | @Structure.RelMap (DualAddLtLang L) ℚ
            (dualAddLtStructure L) k (.old r) x} =
          {x : Fin k → ℚ | @Structure.RelMap L ℚ (dualRatStructure L) k r (x ∘ id)} := rfl
      rw [heq]; exact @IsPPDefinable.rel L ℚ (dualRatStructure L) (Fin k) k r id
    | lt =>
      have heq : {x : Fin 2 → ℚ | @Structure.RelMap (DualAddLtLang L) ℚ
            (dualAddLtStructure L) 2 .lt x} =
          {x : Fin 2 → ℚ | @Structure.RelMap L ℚ (dualRatStructure L) 2 rLt (x ∘ ![1, 0])} := by
        ext x
        change x 0 < x 1 ↔ Structure.RelMap (L := L) rLt (fun i => -(x ∘ ![1, 0]) i)
        rw [hrLt]; simp [Function.comp_apply]
      rw [heq]; exact @IsPPDefinable.rel L ℚ (dualRatStructure L) (Fin 2) 2 rLt ![1, 0]
  exact isPPDefinable_dualRatStructure_iff.mp hJ_dual

private theorem isPolymorphism_dualOp_canonical_implies_pp {L : Language.{u, v}} [L.IsRelational]
    [L.Structure ℚ] [htemp : IsTemporalStructure L] {m : (Fin 2 → ℚ) → ℚ}
    (hm : IsStructurePolymorphism L m)
    (hmem : opPp ∈ localClosure (opWithOrderAut m) 2) :
    IsStructurePolymorphism L opPp := by
  rw [isStructurePolymorphism_iff_forall_rel (L := L)] at hm ⊢
  intro k r
  exact (htemp.definable_rel r).isPolymorphism_of_mem_localClosure (hm r) hmem

/-- **Theorem 1.4 (`thm:BinInjOrJ`, `LMCS-Revision.tex:387–394`, `1732–1749`).**
Let `(L, ℚ)` be a countable-signature FO expansion of $(\mathbb{Q}; <)$ preserved by one of the
eight canonical binary polymorphisms $\min, \mathrm{mi}, \mathrm{mx}, \mathrm{ll}$ or their
order-reversals. Then `(L, ℚ)` primitively positively defines `relJ` or `dualRel relJ` if and only
if `(L, ℚ)` has no binary injective polymorphism (equivalently, exactly one of the two cases holds).
-/
theorem thm_binInjOrJ {L : Language.{u, v}} [L.IsRelational]
    [hcnt : Countable (Σ l, L.Relations l)] [st : L.Structure ℚ]
    (hexp : IsFOExpansionOfRatLt L)
    (hcanon : IsStructurePolymorphism L opMin ∨ IsStructurePolymorphism L opMi ∨
      IsStructurePolymorphism L opMx ∨ IsStructurePolymorphism L opLl ∨
      IsStructurePolymorphism L (dualOp opMin) ∨ IsStructurePolymorphism L (dualOp opMi) ∨
      IsStructurePolymorphism L (dualOp opMx) ∨ IsStructurePolymorphism L (dualOp opLl)) :
    (IsPPDefinable L ℚ relJ ∨ IsPPDefinable L ℚ (dualRel relJ)) ↔
      ¬∃ f : (Fin 2 → ℚ) → ℚ, Function.Injective f ∧ IsStructurePolymorphism L f := by
  let _ : IsTemporalStructure L := hexp.1
  constructor
  · rintro (hJ | hDJ) ⟨f, hinj, hf⟩
    · exact not_isPolymorphism_relJ_of_binary_injective hinj
        (hJ.isPolymorphism (by decide : 1 ≤ 2) hf)
    · have hinj_dual : Function.Injective (dualOp f) := by
        intro a b hab
        have h1 : f (fun j => -a j) = f (fun j => -b j) := neg_inj.mp hab
        have h2 := hinj h1
        ext j; exact neg_inj.mp (congrFun h2 j)
      have hf_dual : IsPolymorphism (dualOp f) relJ := by
        rw [isPolymorphism_dualOp_iff]
        exact hDJ.isPolymorphism (by decide : 1 ≤ 2) hf
      exact not_isPolymorphism_relJ_of_binary_injective hinj_dual hf_dual
  · intro hnbin
    have hnll : ¬IsStructurePolymorphism L opLl :=
      fun h => hnbin ⟨opLl, injective_opLl, h⟩
    have hndll : ¬IsStructurePolymorphism L (dualOp opLl) := by
      intro h
      refine hnbin ⟨dualOp opLl, ?_, h⟩
      intro a b hab
      have h1 := injective_opLl (neg_inj.mp hab)
      ext j; exact neg_inj.mp (congrFun h1 j)
    rcases hcanon with hmin | hmi | hmx | hll | hdmin | hdmi | hdmx | hdll
    · left
      have hpp := isPolymorphism_dualOp_canonical_implies_pp hmin opPp_mem_localClosure_opMin
      exact (thm_dichotomy_pp_J_iff_not_ll hexp hpp).mpr hnll
    · left
      have hpp := isPolymorphism_dualOp_canonical_implies_pp hmi opPp_mem_localClosure_opMi
      exact (thm_dichotomy_pp_J_iff_not_ll hexp hpp).mpr hnll
    · left
      have hpp := isPolymorphism_dualOp_canonical_implies_pp hmx opPp_mem_localClosure_opMx
      exact (thm_dichotomy_pp_J_iff_not_ll hexp hpp).mpr hnll
    · exact absurd hll hnll
    · right
      have hdp : IsStructurePolymorphism L (dualOp opPp) := by
        rw [isStructurePolymorphism_iff_forall_rel (L := L)] at hdmin ⊢
        intro k r
        exact (hexp.1.definable_rel r).isPolymorphism_of_mem_localClosure (hdmin r)
          dualOp_opPp_mem_localClosure_dualOp_opMin
      exact isPPDefinable_dualRel_relJ_of_dualOp_opPp hexp hdp hndll
    · right
      have hdp : IsStructurePolymorphism L (dualOp opPp) := by
        rw [isStructurePolymorphism_iff_forall_rel (L := L)] at hdmi ⊢
        intro k r
        exact (hexp.1.definable_rel r).isPolymorphism_of_mem_localClosure (hdmi r)
          dualOp_opPp_mem_localClosure_dualOp_opMi
      exact isPPDefinable_dualRel_relJ_of_dualOp_opPp hexp hdp hndll
    · right
      have hdp : IsStructurePolymorphism L (dualOp opPp) := by
        rw [isStructurePolymorphism_iff_forall_rel (L := L)] at hdmx ⊢
        intro k r
        exact (hexp.1.definable_rel r).isPolymorphism_of_mem_localClosure (hdmx r)
          dualOp_opPp_mem_localClosure_dualOp_opMx
      exact isPPDefinable_dualRel_relJ_of_dualOp_opPp hexp hdp hndll
    · exact absurd hdll hndll

end Section5T3AndDichotomy

end Papers.arxiv_2012_05682
