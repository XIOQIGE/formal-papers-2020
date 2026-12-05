module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Armaselu, "Improved Algorithm for
   Computing the Maximum-volume Bichromatic Separating Box", arXiv:2012.12846,
   https://arxiv.org/abs/2012.12846. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12846.CasesBounds
import Papers.arxiv_2012_12846.RefutationBase
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized General-Position Refutations for Section 3 Exhaustiveness, Lemma 2, and Case 1

Formalizes three parameterized general-position counterexample families (each satisfying all
`StandingHyps`) refuting false combinatorial claims in Section 3 and Section 4 of
`main.tex`:

1. **Section 3 Case-Breakdown Exhaustiveness (`main.tex:248, 276-292`)**:
   `section_3_cases_not_exhaustive` and `section_3_outside_cases_not_quadratic` construct
   `k³ = Ω(m³)` candidate boxes (`m ≤ 3k + 9`) having at most 2 supports in every halfspace of
   `S_min`, hence lying in *none* of Cases 1–8.
2. **Lemma 2 Literal Enumeration Reading (`main.tex:575-578`)**:
   `lemma_2_case_7_omega_m_cubed` and `lemma_2_literal_not_quadratic` construct `k³ = Ω(m³)`
   distinct `InCase7` candidate boxes (`m ≤ 3k + 9`), matching `case_7_canonical_card_le` tightly.
3. **Case 1 `O(m)` Claim (`main.tex:297-317`)**:
   `case_1_omega_m_squared` and `case_1_not_linear` construct `k² = Ω(m²)` distinct `InCase1`
   candidate boxes (`m ≤ 2k + 9`), matching `case_1_sharp_upper_bound` to establish tight `Θ(m²)`.
-/

public section

namespace Papers.arxiv_2012_12846

/-! ### Refutation 1: Section 3 Case-Breakdown Not Exhaustive (`main.tex:248, 276-292`) -/

private def r1TK (k : ℕ) (i : Fin (k + 1)) : Point3 :=
  mkPt (1 + i.val) (-40 * ((k : ℝ) + 2) + 2 * i.val) (20 * ((k : ℝ) + 2) + 2 * i.val)

private def r1BR (k : ℕ) (i : Fin (k + 1)) : Point3 :=
  mkPt (20 * ((k : ℝ) + 2) + 2 * i.val) (1 + i.val) (-40 * ((k : ℝ) + 2) + 2 * i.val)

private noncomputable def r1Blue (k : ℕ) : Finset Point3 :=
  stdBound k ∪ Finset.univ.image (r1TK k) ∪ Finset.univ.image (r1BR k) ∪
    Finset.univ.image (refLF k)

private inductive R1Tag (k : ℕ)
  | tk (i : Fin (k + 1))
  | br (i : Fin (k + 1))
  | lf (i : Fin (k + 1))

private def r1TagPt (k : ℕ) : R1Tag k → Point3
  | .tk i => r1TK k i
  | .br i => r1BR k i
  | .lf i => refLF k i

private theorem r1Blue_card_le (k : ℕ) : (r1Blue k).card ≤ 3 * k + 9 := by
  unfold r1Blue
  have h1 := stdBound_card_le k
  have h2 : (Finset.univ.image (r1TK k)).card ≤ k + 1 := Finset.card_image_le.trans (by simp)
  have h3 : (Finset.univ.image (r1BR k)).card ≤ k + 1 := Finset.card_image_le.trans (by simp)
  have h4 : (Finset.univ.image (refLF k)).card ≤ k + 1 := Finset.card_image_le.trans (by simp)
  have hu1 := Finset.card_union_le (stdBound k ∪ Finset.univ.image (r1TK k) ∪
    Finset.univ.image (r1BR k)) (Finset.univ.image (refLF k))
  have hu2 := Finset.card_union_le (stdBound k ∪ Finset.univ.image (r1TK k))
    (Finset.univ.image (r1BR k))
  have hu3 := Finset.card_union_le (stdBound k) (Finset.univ.image (r1TK k))
  omega

private theorem r1_standing (k : ℕ) : StandingHyps (stdRed k) (r1Blue k) := by
  classical
  refine ⟨stdRed_nonempty k, ?_, ?_, ?_⟩
  · intro b hb hm
    have h0 := AxisBox.mem_iff.mp hm 0
    have h1 := AxisBox.mem_iff.mp hm 1
    have h2 := AxisBox.mem_iff.mp hm 2
    rw [minEnclosingBox_stdRed_lower_val, minEnclosingBox_stdRed_upper_val] at h0 h1 h2
    simp only [r1Blue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hb
    rcases hb with ((hb | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_stdBound_iff.mp hb
      exact basePt_not_mem_minBox hj hm
    · have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      simp [r1TK] at h2; linarith
    · have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      simp [r1BR] at h0; linarith
    · have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      simp only [refLF_apply_one] at h1; linarith
  · exact hasFiniteMaxBox_of_stdBound_subset fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  · let I : Finset (R1Tag k) :=
      Finset.univ.image R1Tag.tk ∪ Finset.univ.image R1Tag.br ∪ Finset.univ.image R1Tag.lf
    refine isGeneralPosition_with_base k I (r1TagPt k) (r1Blue k) ?_ ?_ ?_
    · intro p hp
      simp only [r1Blue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ((hp | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact Or.inl hp
      · exact Or.inr ⟨.tk i, by simp [I], rfl⟩
      · exact Or.inr ⟨.br i, by simp [I], rfl⟩
      · exact Or.inr ⟨.lf i, by simp [I], rfl⟩
    · intro c i t
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      cases t with
      | tk j =>
        have h1 := fin_nat_cast_lt j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
        rcases fin3_eq c with rfl | rfl | rfl <;>
          simp only [r1TagPt, r1TK, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] <;>
          exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
            (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith)) i _
      | br j =>
        have h1 := fin_nat_cast_lt j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
        rcases fin3_eq c with rfl | rfl | rfl <;>
          simp only [r1TagPt, r1BR, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] <;>
          exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
            (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith)) i _
      | lf j => exact refLF_ne_basePt j i c
    · intro c a b hEq
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      cases a with
      | tk ia =>
        have ha1 := fin_nat_cast_lt ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | tk ib =>
          congr 1; ext
          rcases fin3_eq c with rfl | rfl | rfl <;>
            (simp only [r1TagPt, r1TK, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq;
              exact_mod_cast (by linarith : (ia.val : ℝ) = ib.val))
        | br ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r1TagPt, r1TK, r1BR] at hEq <;> linarith
        | lf ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r1TagPt, r1TK] at hEq <;> linarith
      | br ia =>
        have ha1 := fin_nat_cast_lt ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | tk ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r1TagPt, r1BR, r1TK] at hEq <;> linarith
        | br ib =>
          congr 1; ext
          rcases fin3_eq c with rfl | rfl | rfl <;>
            (simp only [r1TagPt, r1BR, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq;
              exact_mod_cast (by linarith : (ia.val : ℝ) = ib.val))
        | lf ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r1TagPt, r1BR] at hEq <;> linarith
      | lf ia =>
        have ha1 := fin_nat_cast_lt ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | tk ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r1TagPt, r1TK] at hEq <;> linarith
        | br ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r1TagPt, r1BR] at hEq <;> linarith
        | lf ib => exact congr_arg R1Tag.lf (refLF_coord_inj c hEq)

private def r1Box (k : ℕ) (a b c : Fin k) : AxisBox :=
  AxisBox.mk6
    (-40 * ((k : ℝ) + 2) + 2 * c.val)
    (20 * ((k : ℝ) + 2) + 2 * (b.val + 1 : ℕ))
    (-40 * ((k : ℝ) + 2) + 2 * a.val)
    (20 * ((k : ℝ) + 2) + 2 * (c.val + 1 : ℕ))
    (-40 * ((k : ℝ) + 2) + 2 * b.val)
    (20 * ((k : ℝ) + 2) + 2 * (a.val + 1 : ℕ))
    (by have := fin_nat_cast_lt' c; have : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
        push_cast; linarith)
    (by have := fin_nat_cast_lt' a; have : (0 : ℝ) ≤ c.val := Nat.cast_nonneg _
        push_cast; linarith)
    (by have := fin_nat_cast_lt' b; have : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
        push_cast; linarith)

private theorem r1Box_cand_and_outside (k : ℕ) (a b c : Fin k) :
    IsCandidateBox (stdRed k) (r1Blue k) (stdRed_nonempty k) (r1Box k a b c) ∧
      ¬ InAnyOfCases1to8 (stdRed k) (r1Blue k) (stdRed_nonempty k) (r1Box k a b c) := by
  have ha1 := fin_nat_cast_lt' a; have ha0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
  have hb1 := fin_nat_cast_lt' b; have hb0 : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
  have hc1 := fin_nat_cast_lt' c; have hc0 : (0 : ℝ) ≤ c.val := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  let a0 : Fin (k + 1) := a.castSucc; let a1 : Fin (k + 1) := a.succ
  let b0 : Fin (k + 1) := b.castSucc; let b1 : Fin (k + 1) := b.succ
  let c0 : Fin (k + 1) := c.castSucc; let c1 : Fin (k + 1) := c.succ
  have hmemL : refLF k c0 ∈ r1Blue k :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hmemF : refLF k c1 ∈ r1Blue k :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hmemR : r1BR k b1 ∈ r1Blue k :=
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hmemB : r1BR k b0 ∈ r1Blue k :=
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hmemK : r1TK k a0 ∈ r1Blue k :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hmemT : r1TK k a1 ∈ r1Blue k :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hSupL : SupportsFace (r1Box k a b c) .left (refLF k c0) :=
    sup_mk6_left (by simp only [c0, Fin.val_castSucc])
      ⟨by simp only [c0, Fin.val_castSucc]; linarith,
       by simp only [c0, Fin.val_castSucc]; push_cast; linarith⟩
      ⟨by simp only [c0, Fin.val_castSucc]; linarith,
       by simp only [c0, Fin.val_castSucc]; push_cast; linarith⟩
  have hSupR : SupportsFace (r1Box k a b c) .right (r1BR k b1) :=
    sup_mk6_right (by simp only [b1, Fin.val_succ])
      ⟨by simp only [b1, Fin.val_succ]; push_cast; linarith,
       by simp only [b1, Fin.val_succ]; push_cast; linarith⟩
      ⟨by simp only [b1, Fin.val_succ]; push_cast; linarith,
       by simp only [b1, Fin.val_succ]; push_cast; linarith⟩
  have hSupK : SupportsFace (r1Box k a b c) .back (r1TK k a0) :=
    sup_mk6_back (by simp only [a0, Fin.val_castSucc])
      ⟨by simp only [a0, Fin.val_castSucc]; linarith,
       by simp only [a0, Fin.val_castSucc]; push_cast; linarith⟩
      ⟨by simp only [a0, Fin.val_castSucc]; linarith,
       by simp only [a0, Fin.val_castSucc]; push_cast; linarith⟩
  have hSupF : SupportsFace (r1Box k a b c) .front (refLF k c1) :=
    sup_mk6_front (by simp only [c1, Fin.val_succ])
      ⟨by simp only [c1, Fin.val_succ]; push_cast; linarith,
       by simp only [c1, Fin.val_succ]; push_cast; linarith⟩
      ⟨by simp only [c1, Fin.val_succ]; push_cast; linarith,
       by simp only [c1, Fin.val_succ]; push_cast; linarith⟩
  have hSupB : SupportsFace (r1Box k a b c) .bottom (r1BR k b0) :=
    sup_mk6_bottom (by simp only [b0, Fin.val_castSucc])
      ⟨by simp only [b0, Fin.val_castSucc]; linarith,
       by simp only [b0, Fin.val_castSucc]; push_cast; linarith⟩
      ⟨by simp only [b0, Fin.val_castSucc]; linarith,
       by simp only [b0, Fin.val_castSucc]; push_cast; linarith⟩
  have hSupT : SupportsFace (r1Box k a b c) .top (r1TK k a1) :=
    sup_mk6_top (by simp only [a1, Fin.val_succ])
      ⟨by simp only [a1, Fin.val_succ]; push_cast; linarith,
       by simp only [a1, Fin.val_succ]; push_cast; linarith⟩
      ⟨by simp only [a1, Fin.val_succ]; push_cast; linarith,
       by simp only [a1, Fin.val_succ]; push_cast; linarith⟩
  have hCand : IsCandidateBox (stdRed k) (r1Blue k) (stdRed_nonempty k) (r1Box k a b c) := by
    rw [isCandidateBox_iff, isSeparatingBox_iff]
    refine ⟨⟨mk6_encloses_stdRed_bounds (by linarith) (by push_cast; linarith)
      (by linarith) (by push_cast; linarith)
      (by linarith) (by push_cast; linarith), ?_⟩, ?_, ?_⟩
    · intro p hpB hpInt
      exfalso
      have h0 := AxisBox.mem_interior_iff.mp hpInt 0
      have h1 := AxisBox.mem_interior_iff.mp hpInt 1
      have h2 := AxisBox.mem_interior_iff.mp hpInt 2
      simp only [r1Blue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hpB
      rcases hpB with ((hpB | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := mem_stdBound_iff.mp hpB
        exact basePt_not_mem_interior_bounds hj
          (by simp only [r1Box, AxisBox.mk6_lower_zero]; linarith)
          (by simp only [r1Box, AxisBox.mk6_upper_zero]; push_cast; linarith)
          (by simp only [r1Box, AxisBox.mk6_lower_one]; linarith)
          (by simp only [r1Box, AxisBox.mk6_upper_one]; push_cast; linarith)
          (by simp only [r1Box, AxisBox.mk6_lower_two]; linarith)
          (by simp only [r1Box, AxisBox.mk6_upper_two]; push_cast; linarith) hpInt
      · simp only [r1Box, AxisBox.mk6_lower_one, AxisBox.mk6_upper_one, AxisBox.mk6_lower_two,
          AxisBox.mk6_upper_two, r1TK, mkPt_apply_one, mkPt_apply_two] at h1 h2
        have hma : a.val < m.val := by exact_mod_cast (by linarith : (a.val : ℝ) < m.val)
        have hm1 : m.val < a.val + 1 := by
          exact_mod_cast (by push_cast at h2; linarith : (m.val : ℝ) < (a.val : ℝ) + 1)
        omega
      · simp only [r1Box, AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero, AxisBox.mk6_lower_two,
          AxisBox.mk6_upper_two, r1BR, mkPt_apply_zero, mkPt_apply_two] at h0 h2
        have hmb : b.val < m.val := by exact_mod_cast (by linarith : (b.val : ℝ) < m.val)
        have hm1 : m.val < b.val + 1 := by
          exact_mod_cast (by push_cast at h0; linarith : (m.val : ℝ) < (b.val : ℝ) + 1)
        omega
      · simp only [r1Box, AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero, AxisBox.mk6_lower_one,
          AxisBox.mk6_upper_one, refLF_apply_zero, refLF_apply_one] at h0 h1
        have hmc : c.val < m.val := by exact_mod_cast (by linarith : (c.val : ℝ) < m.val)
        have hm1 : m.val < c.val + 1 := by
          exact_mod_cast (by push_cast at h1; linarith : (m.val : ℝ) < (c.val : ℝ) + 1)
        omega
    · intro i; rcases fin3_eq i with rfl | rfl | rfl <;>
        simp [r1Box, Nat.cast_add, Nat.cast_one] <;> linarith
    · intro f
      cases f with
      | left => exact ⟨refLF k c0, hmemL, hSupL⟩
      | right => exact ⟨r1BR k b1, hmemR, hSupR⟩
      | back => exact ⟨r1TK k a0, hmemK, hSupK⟩
      | front => exact ⟨refLF k c1, hmemF, hSupF⟩
      | bottom => exact ⟨r1BR k b0, hmemB, hSupB⟩
      | top => exact ⟨r1TK k a1, hmemT, hSupT⟩
  refine ⟨hCand, not_inAnyOfCases1to8_of_halfspace_le_two fun sup hSup H => ?_⟩
  have hgp := (r1_standing k).general_position
  have hS2 := (isSupportTuple_iff.mp hSup).2
  have hEqL : sup .left = refLF k c0 :=
    unique_support_of_general_position hgp (hS2 .left).1 hmemL (hS2 .left).2 hSupL
  have hEqR : sup .right = r1BR k b1 :=
    unique_support_of_general_position hgp (hS2 .right).1 hmemR (hS2 .right).2 hSupR
  have hEqK : sup .back = r1TK k a0 :=
    unique_support_of_general_position hgp (hS2 .back).1 hmemK (hS2 .back).2 hSupK
  have hEqF : sup .front = refLF k c1 :=
    unique_support_of_general_position hgp (hS2 .front).1 hmemF (hS2 .front).2 hSupF
  have hEqB : sup .bottom = r1BR k b0 :=
    unique_support_of_general_position hgp (hS2 .bottom).1 hmemB (hS2 .bottom).2 hSupB
  have hEqT : sup .top = r1TK k a1 :=
    unique_support_of_general_position hgp (hS2 .top).1 hmemT (hS2 .top).2 hSupT
  cases H with
  | left =>
    refine (supportCountIn_le_card (F := {.left, .front}) fun f hf => ?_).trans (by decide)
    rw [mem_halfspace_iff] at hf
    cases f <;> simp [hEqL, hEqR, hEqK, hEqF, hEqB, hEqT, minEnclosingBox_stdRed_lower_val,
      r1TK, r1BR, a0, a1, b0, b1, c0, c1] at hf ⊢ <;> linarith
  | right =>
    refine (supportCountIn_le_card (F := {.right, .bottom}) fun f hf => ?_).trans (by decide)
    rw [mem_halfspace_iff] at hf
    cases f <;> simp [hEqL, hEqR, hEqK, hEqF, hEqB, hEqT, minEnclosingBox_stdRed_upper_val,
      r1TK, r1BR, a0, a1, b0, b1, c0, c1] at hf ⊢ <;> linarith
  | back =>
    refine (supportCountIn_le_card (F := {.back, .top}) fun f hf => ?_).trans (by decide)
    rw [mem_halfspace_iff] at hf
    cases f <;> simp [hEqL, hEqR, hEqK, hEqF, hEqB, hEqT, minEnclosingBox_stdRed_lower_val,
      r1TK, r1BR, a0, a1, b0, b1, c0, c1] at hf ⊢ <;> linarith
  | front =>
    refine (supportCountIn_le_card (F := {.left, .front}) fun f hf => ?_).trans (by decide)
    rw [mem_halfspace_iff] at hf
    cases f <;> simp [hEqL, hEqR, hEqK, hEqF, hEqB, hEqT, minEnclosingBox_stdRed_upper_val,
      r1TK, r1BR, a0, a1, b0, b1, c0, c1] at hf ⊢ <;> linarith
  | bottom =>
    refine (supportCountIn_le_card (F := {.right, .bottom}) fun f hf => ?_).trans (by decide)
    rw [mem_halfspace_iff] at hf
    cases f <;> simp [hEqL, hEqR, hEqK, hEqF, hEqB, hEqT, minEnclosingBox_stdRed_lower_val,
      r1TK, r1BR, a0, a1, b0, b1, c0, c1] at hf ⊢ <;> linarith
  | top =>
    refine (supportCountIn_le_card (F := {.back, .top}) fun f hf => ?_).trans (by decide)
    rw [mem_halfspace_iff] at hf
    cases f <;> simp [hEqL, hEqR, hEqK, hEqF, hEqB, hEqT, minEnclosingBox_stdRed_upper_val,
      r1TK, r1BR, a0, a1, b0, b1, c0, c1] at hf ⊢ <;> linarith

/-- **Refutation of Section 3 case-breakdown exhaustiveness (`main.tex:248, 276-292`)**:
For every `k : ℕ`, there exists a general-position instance satisfying `StandingHyps` with
`B.card ≤ 3 * k + 9` having `k ^ 3` distinct candidate boxes that lie in *none* of Cases 1–8. -/
theorem section_3_cases_not_exhaustive (k : ℕ) :
    ∃ (R B : Finset Point3) (h : StandingHyps R B) (ℬ : Finset AxisBox),
      B.card ≤ 3 * k + 9 ∧ ℬ.card = k ^ 3 ∧
      ∀ S ∈ ℬ, IsCandidateBox R B h.red_nonempty S ∧
        ¬ InAnyOfCases1to8 R B h.red_nonempty S := by
  classical
  let f : Fin k × Fin k × Fin k → AxisBox := fun t => r1Box k t.1 t.2.1 t.2.2
  have hinj : Function.Injective f := by
    intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ hEq
    have h0 := congr_arg (fun S : AxisBox => S.lower 0) hEq
    have h1 := congr_arg (fun S : AxisBox => S.lower 1) hEq
    have h2 := congr_arg (fun S : AxisBox => S.lower 2) hEq
    simp only [f, r1Box, AxisBox.mk6_lower_zero, AxisBox.mk6_lower_one,
      AxisBox.mk6_lower_two] at h0 h1 h2
    have ha : a₁ = a₂ := Fin.ext (by exact_mod_cast (by linarith : (a₁.val : ℝ) = a₂.val))
    have hb : b₁ = b₂ := Fin.ext (by exact_mod_cast (by linarith : (b₁.val : ℝ) = b₂.val))
    have hc : c₁ = c₂ := Fin.ext (by exact_mod_cast (by linarith : (c₁.val : ℝ) = c₂.val))
    rw [ha, hb, hc]
  refine ⟨stdRed k, r1Blue k, r1_standing k, Finset.univ.image f, r1Blue_card_le k, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]; simp [pow_three]
  · intro S hS
    obtain ⟨⟨a, b, c⟩, _, rfl⟩ := Finset.mem_image.mp hS
    exact r1Box_cand_and_outside k a b c

/-- Asymptotic form of `section_3_cases_not_exhaustive`: candidate boxes outside Cases 1–8
cannot even be bounded by `O(m²)` (`Ω(m³)` family). -/
theorem section_3_outside_cases_not_quadratic (C : ℕ) :
    ∃ (R B : Finset Point3) (h : StandingHyps R B) (ℬ : Finset AxisBox),
      (∀ S ∈ ℬ, IsCandidateBox R B h.red_nonempty S ∧
        ¬ InAnyOfCases1to8 R B h.red_nonempty S) ∧
      C * B.card ^ 2 < ℬ.card := by
  let k := 16 * C + 20
  obtain ⟨R, B, h, ℬ, hB, hℬ, hProp⟩ := section_3_cases_not_exhaustive k
  refine ⟨R, B, h, ℬ, hProp, ?_⟩
  have h1 : B.card ≤ 4 * k := by omega
  have h2 : C * B.card ^ 2 ≤ C * (4 * k) ^ 2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h1 2)
  have h3 : C * (4 * k) ^ 2 = 16 * C * k ^ 2 := by ring
  have h4 : 16 * C * k ^ 2 < k * k ^ 2 :=
    Nat.mul_lt_mul_of_pos_right (by omega : 16 * C < k) (by positivity)
  have h5 : k * k ^ 2 = k ^ 3 := by ring
  omega

/-! ### Refutation 2: Lemma 2 Literal Enumeration Reading (`main.tex:575-578`, `Ω(m³)` Case 7) -/

private def r2BRF (k : ℕ) (i : Fin (k + 1)) : Point3 :=
  mkPt (20 * ((k : ℝ) + 2) + 2 * i.val) (15 * ((k : ℝ) + 2) + 2 * i.val)
    (-40 * ((k : ℝ) + 2) + 2 * i.val)

private noncomputable def r2Blue (k : ℕ) : Finset Point3 :=
  stdBound k ∪ Finset.univ.image (refTRK k) ∪ Finset.univ.image (r2BRF k) ∪
    Finset.univ.image (refLF k)

private inductive R2Tag (k : ℕ)
  | trk (i : Fin (k + 1))
  | brf (i : Fin (k + 1))
  | lf (i : Fin (k + 1))

private def r2TagPt (k : ℕ) : R2Tag k → Point3
  | .trk i => refTRK k i
  | .brf i => r2BRF k i
  | .lf i => refLF k i

private theorem r2Blue_card_le (k : ℕ) : (r2Blue k).card ≤ 3 * k + 9 := by
  unfold r2Blue
  have h1 := stdBound_card_le k
  have h2 : (Finset.univ.image (refTRK k)).card ≤ k + 1 := Finset.card_image_le.trans (by simp)
  have h3 : (Finset.univ.image (r2BRF k)).card ≤ k + 1 := Finset.card_image_le.trans (by simp)
  have h4 : (Finset.univ.image (refLF k)).card ≤ k + 1 := Finset.card_image_le.trans (by simp)
  have hu1 := Finset.card_union_le (stdBound k ∪ Finset.univ.image (refTRK k) ∪
    Finset.univ.image (r2BRF k)) (Finset.univ.image (refLF k))
  have hu2 := Finset.card_union_le (stdBound k ∪ Finset.univ.image (refTRK k))
    (Finset.univ.image (r2BRF k))
  have hu3 := Finset.card_union_le (stdBound k) (Finset.univ.image (refTRK k))
  omega

private theorem r2_standing (k : ℕ) : StandingHyps (stdRed k) (r2Blue k) := by
  classical
  refine ⟨stdRed_nonempty k, ?_, ?_, ?_⟩
  · intro b hb hm
    have h0 := AxisBox.mem_iff.mp hm 0
    have h1 := AxisBox.mem_iff.mp hm 1
    have h2 := AxisBox.mem_iff.mp hm 2
    rw [minEnclosingBox_stdRed_lower_val, minEnclosingBox_stdRed_upper_val] at h0 h1 h2
    simp only [r2Blue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hb
    rcases hb with ((hb | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_stdBound_iff.mp hb
      exact basePt_not_mem_minBox hj hm
    · have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      simp only [refTRK_apply_two] at h2; linarith
    · have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      simp [r2BRF] at h0; linarith
    · have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      simp only [refLF_apply_one] at h1; linarith
  · exact hasFiniteMaxBox_of_stdBound_subset fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  · let I : Finset (R2Tag k) :=
      Finset.univ.image R2Tag.trk ∪ Finset.univ.image R2Tag.brf ∪ Finset.univ.image R2Tag.lf
    refine isGeneralPosition_with_base k I (r2TagPt k) (r2Blue k) ?_ ?_ ?_
    · intro p hp
      simp only [r2Blue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ((hp | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact Or.inl hp
      · exact Or.inr ⟨.trk i, by simp [I], rfl⟩
      · exact Or.inr ⟨.brf i, by simp [I], rfl⟩
      · exact Or.inr ⟨.lf i, by simp [I], rfl⟩
    · intro c i t
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      cases t with
      | trk j => exact refTRK_ne_basePt j i c
      | brf j =>
        have h1 := fin_nat_cast_lt j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
        rcases fin3_eq c with rfl | rfl | rfl <;>
          simp only [r2TagPt, r2BRF, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] <;>
          exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
            (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith)) i _
      | lf j => exact refLF_ne_basePt j i c
    · intro c a b hEq
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      cases a with
      | trk ia =>
        have ha1 := fin_nat_cast_lt ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | trk ib => exact congr_arg R2Tag.trk (refTRK_coord_inj c hEq)
        | brf ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r2TagPt, r2BRF] at hEq <;> linarith
        | lf ib => exact absurd hEq (refTRK_ne_refLF c ia ib)
      | brf ia =>
        have ha1 := fin_nat_cast_lt ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | trk ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r2TagPt, r2BRF] at hEq <;> linarith
        | brf ib =>
          congr 1; ext
          rcases fin3_eq c with rfl | rfl | rfl <;>
            (simp only [r2TagPt, r2BRF, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq;
              exact_mod_cast (by linarith : (ia.val : ℝ) = ib.val))
        | lf ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r2TagPt, r2BRF] at hEq <;> linarith
      | lf ia =>
        have ha1 := fin_nat_cast_lt ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | trk ib => exact absurd hEq.symm (refTRK_ne_refLF c ib ia)
        | brf ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r2TagPt, r2BRF] at hEq <;> linarith
        | lf ib => exact congr_arg R2Tag.lf (refLF_coord_inj c hEq)

private theorem r2Box_inCase7 (k : ℕ) (a b c : Fin k) :
    InCase7 (stdRed k) (r2Blue k) (stdRed_nonempty k) (r1Box k a b c) := by
  have ha1 := fin_nat_cast_lt' a; have ha0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
  have hb1 := fin_nat_cast_lt' b; have hb0 : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
  have hc1 := fin_nat_cast_lt' c; have hc0 : (0 : ℝ) ≤ c.val := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  let a0 : Fin (k + 1) := a.castSucc; let a1 : Fin (k + 1) := a.succ
  let b0 : Fin (k + 1) := b.castSucc; let b1 : Fin (k + 1) := b.succ
  let c0 : Fin (k + 1) := c.castSucc; let c1 : Fin (k + 1) := c.succ
  let sup : Face → Point3
    | .left => refLF k c0
    | .right => r2BRF k b1
    | .back => refTRK k a0
    | .front => refLF k c1
    | .bottom => r2BRF k b0
    | .top => refTRK k a1
  have hSupAll : ∀ f : Face, sup f ∈ r2Blue k ∧ SupportsFace (r1Box k a b c) f (sup f) := by
    intro f
    cases f with
    | left =>
      refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        sup_mk6_left (by simp only [c0, Fin.val_castSucc])
          ⟨by simp only [c0, Fin.val_castSucc]; linarith,
           by simp only [c0, Fin.val_castSucc]; push_cast; linarith⟩
          ⟨by simp only [c0, Fin.val_castSucc]; linarith,
           by simp only [c0, Fin.val_castSucc]; push_cast; linarith⟩⟩
    | right =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
        sup_mk6_right (by simp only [b1, Fin.val_succ])
          ⟨by simp only [b1, Fin.val_succ]; push_cast; linarith,
           by simp only [b1, Fin.val_succ]; push_cast; linarith⟩
          ⟨by simp only [b1, Fin.val_succ]; push_cast; linarith,
           by simp only [b1, Fin.val_succ]; push_cast; linarith⟩⟩
    | back =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
        sup_mk6_back (by simp only [a0, Fin.val_castSucc])
          ⟨by simp only [a0, Fin.val_castSucc]; linarith,
           by simp only [a0, Fin.val_castSucc]; push_cast; linarith⟩
          ⟨by simp only [a0, Fin.val_castSucc]; linarith,
           by simp only [a0, Fin.val_castSucc]; push_cast; linarith⟩⟩
    | front =>
      refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        sup_mk6_front (by simp only [c1, Fin.val_succ])
          ⟨by simp only [c1, Fin.val_succ]; push_cast; linarith,
           by simp only [c1, Fin.val_succ]; push_cast; linarith⟩
          ⟨by simp only [c1, Fin.val_succ]; push_cast; linarith,
           by simp only [c1, Fin.val_succ]; push_cast; linarith⟩⟩
    | bottom =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
        sup_mk6_bottom (by simp only [b0, Fin.val_castSucc])
          ⟨by simp only [b0, Fin.val_castSucc]; linarith,
           by simp only [b0, Fin.val_castSucc]; push_cast; linarith⟩
          ⟨by simp only [b0, Fin.val_castSucc]; linarith,
           by simp only [b0, Fin.val_castSucc]; push_cast; linarith⟩⟩
    | top =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
        sup_mk6_top (by simp only [a1, Fin.val_succ])
          ⟨by simp only [a1, Fin.val_succ]; push_cast; linarith,
           by simp only [a1, Fin.val_succ]; push_cast; linarith⟩
          ⟨by simp only [a1, Fin.val_succ]; push_cast; linarith,
           by simp only [a1, Fin.val_succ]; push_cast; linarith⟩⟩
  have hCand : IsCandidateBox (stdRed k) (r2Blue k) (stdRed_nonempty k) (r1Box k a b c) := by
    rw [isCandidateBox_iff, isSeparatingBox_iff]
    refine ⟨⟨mk6_encloses_stdRed_bounds (by linarith) (by push_cast; linarith)
      (by linarith) (by push_cast; linarith)
      (by linarith) (by push_cast; linarith), ?_⟩, ?_,
      fun f => ⟨sup f, hSupAll f⟩⟩
    · intro p hpB hpInt
      exfalso
      have h0 := AxisBox.mem_interior_iff.mp hpInt 0
      have h1 := AxisBox.mem_interior_iff.mp hpInt 1
      have h2 := AxisBox.mem_interior_iff.mp hpInt 2
      simp only [r2Blue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hpB
      rcases hpB with ((hpB | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := mem_stdBound_iff.mp hpB
        exact basePt_not_mem_interior_bounds hj
          (by simp only [r1Box, AxisBox.mk6_lower_zero]; linarith)
          (by simp only [r1Box, AxisBox.mk6_upper_zero]; push_cast; linarith)
          (by simp only [r1Box, AxisBox.mk6_lower_one]; linarith)
          (by simp only [r1Box, AxisBox.mk6_upper_one]; push_cast; linarith)
          (by simp only [r1Box, AxisBox.mk6_lower_two]; linarith)
          (by simp only [r1Box, AxisBox.mk6_upper_two]; push_cast; linarith) hpInt
      · simp only [r1Box, AxisBox.mk6_lower_one, AxisBox.mk6_upper_one, AxisBox.mk6_lower_two,
          AxisBox.mk6_upper_two, refTRK_apply_one, refTRK_apply_two] at h1 h2
        have hma : a.val < m.val := by exact_mod_cast (by linarith : (a.val : ℝ) < m.val)
        have hm1 : m.val < a.val + 1 := by
          exact_mod_cast (by push_cast at h2; linarith : (m.val : ℝ) < (a.val : ℝ) + 1)
        omega
      · simp only [r1Box, AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero, AxisBox.mk6_lower_two,
          AxisBox.mk6_upper_two, r2BRF, mkPt_apply_zero, mkPt_apply_two] at h0 h2
        have hmb : b.val < m.val := by exact_mod_cast (by linarith : (b.val : ℝ) < m.val)
        have hm1 : m.val < b.val + 1 := by
          exact_mod_cast (by push_cast at h0; linarith : (m.val : ℝ) < (b.val : ℝ) + 1)
        omega
      · simp only [r1Box, AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero, AxisBox.mk6_lower_one,
          AxisBox.mk6_upper_one, refLF_apply_zero, refLF_apply_one] at h0 h1
        have hmc : c.val < m.val := by exact_mod_cast (by linarith : (c.val : ℝ) < m.val)
        have hm1 : m.val < c.val + 1 := by
          exact_mod_cast (by push_cast at h1; linarith : (m.val : ℝ) < (c.val : ℝ) + 1)
        omega
    · intro i; rcases fin3_eq i with rfl | rfl | rfl <;>
        simp [r1Box, Nat.cast_add, Nat.cast_one] <;> linarith
  rw [inCase7_iff]
  refine ⟨sup, isSupportTuple_iff.mpr ⟨hCand, hSupAll⟩, .right, .front, by decide, ?_,
    Region26.BRF, by decide, by decide, by decide, ?_⟩
  · rw [supportCountIn_eq_card_filter
      (fun f : Face => f = .right ∨ f = .back ∨ f = .bottom ∨ f = .top)]
    · decide
    · intro f
      rw [mem_halfspace_iff]
      cases f <;> simp [sup, minEnclosingBox_stdRed_upper_val, r2BRF,
        a0, a1, b0, b1, c0, c1] <;> linarith
  · rw [supportCountIn_eq_card_filter (fun f : Face => f = .right ∨ f = .bottom)]
    · decide
    · intro f
      rw [Region26.mem_zone_iff]
      cases f with
      | right =>
        simp only [true_or, iff_true]
        refine fin3_all ?_ ?_ ?_ <;>
          simp [sup, Region26.coordInSign_pos, Region26.coordInSign_neg,
            minEnclosingBox_stdRed_lower_val, minEnclosingBox_stdRed_upper_val, r2BRF, b1,
            Nat.cast_add, Nat.cast_one] <;> linarith
      | bottom =>
        simp only [or_true, iff_true]
        refine fin3_all ?_ ?_ ?_ <;>
          simp [sup, Region26.coordInSign_pos, Region26.coordInSign_neg,
            minEnclosingBox_stdRed_lower_val, minEnclosingBox_stdRed_upper_val, r2BRF, b0] <;>
          linarith
      | left =>
        simp only [reduceCtorEq, or_self, iff_false]; intro hz
        have h0 := hz 0
        simp [sup, Region26.coordInSign_pos, minEnclosingBox_stdRed_upper_val, c0] at h0; linarith
      | front =>
        simp only [reduceCtorEq, or_self, iff_false]; intro hz
        have h0 := hz 0
        simp [sup, Region26.coordInSign_pos, minEnclosingBox_stdRed_upper_val, c1] at h0; linarith
      | back =>
        simp only [reduceCtorEq, or_self, iff_false]; intro hz
        have h1 := hz 1
        simp [sup, Region26.coordInSign_pos, minEnclosingBox_stdRed_upper_val, a0] at h1; linarith
      | top =>
        simp only [reduceCtorEq, or_self, iff_false]; intro hz
        have h1 := hz 1
        simp [sup, Region26.coordInSign_pos, minEnclosingBox_stdRed_upper_val, a1] at h1; linarith

/-- **Refutation of Lemma 2 literal enumeration reading (`main.tex:575-578`)**: For every `k : ℕ`,
there exists a general-position instance satisfying `StandingHyps` with `B.card ≤ 3 * k + 9`
having `k ^ 3 = Ω(m³)` distinct `InCase7` candidate boxes. -/
theorem lemma_2_case_7_omega_m_cubed (k : ℕ) :
    ∃ (R B : Finset Point3) (h : StandingHyps R B) (ℬ : Finset AxisBox),
      B.card ≤ 3 * k + 9 ∧ ℬ.card = k ^ 3 ∧
      ∀ S ∈ ℬ, InCase7 R B h.red_nonempty S := by
  classical
  let f : Fin k × Fin k × Fin k → AxisBox := fun t => r1Box k t.1 t.2.1 t.2.2
  have hinj : Function.Injective f := by
    intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ hEq
    have h0 := congr_arg (fun S : AxisBox => S.lower 0) hEq
    have h1 := congr_arg (fun S : AxisBox => S.lower 1) hEq
    have h2 := congr_arg (fun S : AxisBox => S.lower 2) hEq
    simp only [f, r1Box, AxisBox.mk6_lower_zero, AxisBox.mk6_lower_one,
      AxisBox.mk6_lower_two] at h0 h1 h2
    have ha : a₁ = a₂ := Fin.ext (by exact_mod_cast (by linarith : (a₁.val : ℝ) = a₂.val))
    have hb : b₁ = b₂ := Fin.ext (by exact_mod_cast (by linarith : (b₁.val : ℝ) = b₂.val))
    have hc : c₁ = c₂ := Fin.ext (by exact_mod_cast (by linarith : (c₁.val : ℝ) = c₂.val))
    rw [ha, hb, hc]
  refine ⟨stdRed k, r2Blue k, r2_standing k, Finset.univ.image f, r2Blue_card_le k, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]; simp [pow_three]
  · intro S hS
    obtain ⟨⟨a, b, c⟩, _, rfl⟩ := Finset.mem_image.mp hS
    exact r2Box_inCase7 k a b c

/-- Asymptotic form of `lemma_2_case_7_omega_m_cubed`: Case 7 candidate boxes cannot be bounded
by `O(m²)`. -/
theorem lemma_2_literal_not_quadratic (C : ℕ) :
    ∃ (R B : Finset Point3) (h : StandingHyps R B) (ℬ : Finset AxisBox),
      (∀ S ∈ ℬ, InCase7 R B h.red_nonempty S) ∧ C * B.card ^ 2 < ℬ.card := by
  let k := 16 * C + 20
  obtain ⟨R, B, h, ℬ, hB, hℬ, hProp⟩ := lemma_2_case_7_omega_m_cubed k
  refine ⟨R, B, h, ℬ, hProp, ?_⟩
  have h1 : B.card ≤ 4 * k := by omega
  have h2 : C * B.card ^ 2 ≤ C * (4 * k) ^ 2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h1 2)
  have h3 : C * (4 * k) ^ 2 = 16 * C * k ^ 2 := by ring
  have h4 : 16 * C * k ^ 2 < k * k ^ 2 :=
    Nat.mul_lt_mul_of_pos_right (by omega : 16 * C < k) (by positivity)
  have h5 : k * k ^ 2 = k ^ 3 := by ring
  omega

/-! ### Refutation 3: Case 1 `O(m)` Bound (`main.tex:297-317`, `Ω(m²)` Case 1) -/

private def r3BRK (k : ℕ) (i : Fin (k + 1)) : Point3 :=
  mkPt (20 * ((k : ℝ) + 2) + 2 * i.val) (-17 * ((k : ℝ) + 2) + 2 * i.val)
    (-40 * ((k : ℝ) + 2) + 2 * i.val)

private def r3FR (k : ℕ) : Point3 :=
  mkPt (12 * ((k : ℝ) + 2)) (12 * ((k : ℝ) + 2)) 1

private noncomputable def r3Blue (k : ℕ) : Finset Point3 :=
  stdBound k ∪ Finset.univ.image (refTRK k) ∪ Finset.univ.image (r3BRK k) ∪ {r3FR k}

private inductive R3Tag (k : ℕ)
  | trk (i : Fin (k + 1))
  | brk (i : Fin (k + 1))
  | fr

private def r3TagPt (k : ℕ) : R3Tag k → Point3
  | .trk i => refTRK k i
  | .brk i => r3BRK k i
  | .fr => r3FR k

private theorem r3Blue_card_le (k : ℕ) : (r3Blue k).card ≤ 2 * k + 9 := by
  unfold r3Blue
  have h1 := stdBound_card_le k
  have h2 : (Finset.univ.image (refTRK k)).card ≤ k + 1 := Finset.card_image_le.trans (by simp)
  have h3 : (Finset.univ.image (r3BRK k)).card ≤ k + 1 := Finset.card_image_le.trans (by simp)
  have hu1 := Finset.card_union_le (stdBound k ∪ Finset.univ.image (refTRK k) ∪
    Finset.univ.image (r3BRK k)) {r3FR k}
  have hu2 := Finset.card_union_le (stdBound k ∪ Finset.univ.image (refTRK k))
    (Finset.univ.image (r3BRK k))
  have hu3 := Finset.card_union_le (stdBound k) (Finset.univ.image (refTRK k))
  simp only [Finset.card_singleton] at hu1
  omega

private theorem r3_standing (k : ℕ) : StandingHyps (stdRed k) (r3Blue k) := by
  classical
  refine ⟨stdRed_nonempty k, ?_, ?_, ?_⟩
  · intro b hb hm
    have h0 := AxisBox.mem_iff.mp hm 0
    have h2 := AxisBox.mem_iff.mp hm 2
    rw [minEnclosingBox_stdRed_lower_val, minEnclosingBox_stdRed_upper_val] at h0 h2
    simp only [r3Blue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hb
    rcases hb with ((hb | ⟨i, rfl⟩) | ⟨i, rfl⟩) | rfl
    · obtain ⟨j, hj, rfl⟩ := mem_stdBound_iff.mp hb
      exact basePt_not_mem_minBox hj hm
    · have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      simp only [refTRK_apply_two] at h2; linarith
    · have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      simp [r3BRK] at h0; linarith
    · simp [r3FR] at h0; linarith
  · exact hasFiniteMaxBox_of_stdBound_subset fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  · let I : Finset (R3Tag k) :=
      Finset.univ.image R3Tag.trk ∪ Finset.univ.image R3Tag.brk ∪ {R3Tag.fr}
    refine isGeneralPosition_with_base k I (r3TagPt k) (r3Blue k) ?_ ?_ ?_
    · intro p hp
      simp only [r3Blue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hp ⊢
      rcases hp with ((hp | ⟨i, rfl⟩) | ⟨i, rfl⟩) | rfl
      · exact Or.inl hp
      · exact Or.inr ⟨.trk i, by simp [I], rfl⟩
      · exact Or.inr ⟨.brk i, by simp [I], rfl⟩
      · exact Or.inr ⟨.fr, by simp [I], rfl⟩
    · intro c i t
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      cases t with
      | trk j => exact refTRK_ne_basePt j i c
      | brk j =>
        have h1 := fin_nat_cast_lt j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
        rcases fin3_eq c with rfl | rfl | rfl <;>
          simp only [r3TagPt, r3BRK, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] <;>
          exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
            (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith)) i _
      | fr =>
        rcases fin3_eq c with rfl | rfl | rfl <;>
          simp only [r3TagPt, r3FR, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] <;>
          exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
            (Or.inr (by linarith)) i _
    · intro c a b hEq
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      cases a with
      | trk ia =>
        have ha1 := fin_nat_cast_lt ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | trk ib => exact congr_arg R3Tag.trk (refTRK_coord_inj c hEq)
        | brk ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r3TagPt, r3BRK] at hEq <;> linarith
        | fr =>
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r3TagPt, r3FR] at hEq <;> linarith
      | brk ia =>
        have ha1 := fin_nat_cast_lt ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | trk ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r3TagPt, r3BRK] at hEq <;> linarith
        | brk ib =>
          congr 1; ext
          rcases fin3_eq c with rfl | rfl | rfl <;>
            (simp only [r3TagPt, r3BRK, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq;
              exact_mod_cast (by linarith : (ia.val : ℝ) = ib.val))
        | fr =>
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r3TagPt, r3BRK, r3FR] at hEq <;> linarith
      | fr =>
        cases b with
        | trk ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r3TagPt, r3FR] at hEq <;> linarith
        | brk ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r3TagPt, r3FR, r3BRK] at hEq <;> linarith
        | fr => rfl

private def r3Box (k : ℕ) (a b : Fin k) : AxisBox :=
  AxisBox.mk6
    (-1000 * ((k : ℝ) + 2) - 1)
    (20 * ((k : ℝ) + 2) + 2 * (b.val + 1 : ℕ))
    (-40 * ((k : ℝ) + 2) + 2 * a.val)
    (12 * ((k : ℝ) + 2))
    (-40 * ((k : ℝ) + 2) + 2 * b.val)
    (20 * ((k : ℝ) + 2) + 2 * (a.val + 1 : ℕ))
    (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _; push_cast; linarith)
    (by have := fin_nat_cast_lt' a; linarith)
    (by have := fin_nat_cast_lt' b; have : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
        push_cast; linarith)

private theorem r3Box_inCase1 (k : ℕ) (a b : Fin k) :
    InCase1 (stdRed k) (r3Blue k) (stdRed_nonempty k) (r3Box k a b) := by
  have ha1 := fin_nat_cast_lt' a; have ha0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
  have hb1 := fin_nat_cast_lt' b; have hb0 : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  let a0 : Fin (k + 1) := a.castSucc; let a1 : Fin (k + 1) := a.succ
  let b0 : Fin (k + 1) := b.castSucc; let b1 : Fin (k + 1) := b.succ
  let sup : Face → Point3
    | .left => basePt k 2
    | .right => r3BRK k b1
    | .back => refTRK k a0
    | .front => r3FR k
    | .bottom => r3BRK k b0
    | .top => refTRK k a1
  have hSupAll : ∀ f : Face, sup f ∈ r3Blue k ∧ SupportsFace (r3Box k a b) f (sup f) := by
    intro f
    cases f with
    | left =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (basePt_mem_stdBound (by decide)))),
        sup_mk6_left_basePt2 ⟨by linarith, by linarith⟩ ⟨by linarith, by push_cast; linarith⟩⟩
    | right =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
        sup_mk6_right (by simp only [b1, Fin.val_succ])
          ⟨by simp only [b1, Fin.val_succ]; push_cast; linarith,
           by simp only [b1, Fin.val_succ]; push_cast; linarith⟩
          ⟨by simp only [b1, Fin.val_succ]; push_cast; linarith,
           by simp only [b1, Fin.val_succ]; push_cast; linarith⟩⟩
    | back =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
        sup_mk6_back (by simp only [a0, Fin.val_castSucc])
          ⟨by simp only [a0, Fin.val_castSucc]; linarith,
           by simp only [a0, Fin.val_castSucc]; push_cast; linarith⟩
          ⟨by simp only [a0, Fin.val_castSucc]; linarith,
           by simp only [a0, Fin.val_castSucc]; push_cast; linarith⟩⟩
    | front =>
      refine ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _),
        sup_mk6_front rfl ⟨by linarith, by push_cast; linarith⟩
          ⟨by linarith, by push_cast; linarith⟩⟩
    | bottom =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
        sup_mk6_bottom (by simp only [b0, Fin.val_castSucc])
          ⟨by simp only [b0, Fin.val_castSucc]; linarith,
           by simp only [b0, Fin.val_castSucc]; push_cast; linarith⟩
          ⟨by simp only [b0, Fin.val_castSucc]; linarith,
           by simp only [b0, Fin.val_castSucc]; linarith⟩⟩
    | top =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
        sup_mk6_top (by simp only [a1, Fin.val_succ])
          ⟨by simp only [a1, Fin.val_succ]; push_cast; linarith,
           by simp only [a1, Fin.val_succ]; push_cast; linarith⟩
          ⟨by simp only [a1, Fin.val_succ]; push_cast; linarith,
           by simp only [a1, Fin.val_succ]; push_cast; linarith⟩⟩
  have hCand : IsCandidateBox (stdRed k) (r3Blue k) (stdRed_nonempty k) (r3Box k a b) := by
    rw [isCandidateBox_iff, isSeparatingBox_iff]
    refine ⟨⟨mk6_encloses_stdRed_bounds (by linarith) (by push_cast; linarith)
      (by linarith) (by linarith) (by linarith) (by push_cast; linarith), ?_⟩, ?_,
      fun f => ⟨sup f, hSupAll f⟩⟩
    · intro p hpB hpInt
      exfalso
      have h0 := AxisBox.mem_interior_iff.mp hpInt 0
      have h1 := AxisBox.mem_interior_iff.mp hpInt 1
      have h2 := AxisBox.mem_interior_iff.mp hpInt 2
      simp only [r3Blue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hpB
      rcases hpB with ((hpB | ⟨m, rfl⟩) | ⟨m, rfl⟩) | rfl
      · obtain ⟨j, hj, rfl⟩ := mem_stdBound_iff.mp hpB
        exact basePt_not_mem_interior_of_left_bound hj
          (by simp only [r3Box, AxisBox.mk6_lower_zero]; linarith)
          (by simp only [r3Box, AxisBox.mk6_upper_zero]; push_cast; linarith)
          (by simp only [r3Box, AxisBox.mk6_lower_one]; linarith)
          (by simp only [r3Box, AxisBox.mk6_upper_one]; linarith)
          (by simp only [r3Box, AxisBox.mk6_lower_two]; linarith)
          (by simp only [r3Box, AxisBox.mk6_upper_two]; push_cast; linarith) hpInt
      · simp only [r3Box, AxisBox.mk6_lower_one, AxisBox.mk6_upper_one, AxisBox.mk6_lower_two,
          AxisBox.mk6_upper_two, refTRK_apply_one, refTRK_apply_two] at h1 h2
        have hma : a.val < m.val := by exact_mod_cast (by linarith : (a.val : ℝ) < m.val)
        have hm1 : m.val < a.val + 1 := by
          exact_mod_cast (by push_cast at h2; linarith : (m.val : ℝ) < (a.val : ℝ) + 1)
        omega
      · simp only [r3Box, AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero, AxisBox.mk6_lower_two,
          AxisBox.mk6_upper_two, r3BRK, mkPt_apply_zero, mkPt_apply_two] at h0 h2
        have hmb : b.val < m.val := by exact_mod_cast (by linarith : (b.val : ℝ) < m.val)
        have hm1 : m.val < b.val + 1 := by
          exact_mod_cast (by push_cast at h0; linarith : (m.val : ℝ) < (b.val : ℝ) + 1)
        omega
      · simp only [r3Box, AxisBox.mk6_lower_one, AxisBox.mk6_upper_one, r3FR, mkPt_apply_one] at h1
        linarith
    · intro i; rcases fin3_eq i with rfl | rfl | rfl <;>
        simp [r3Box, Nat.cast_add, Nat.cast_one] <;> linarith
  rw [inCase1_iff]
  refine ⟨sup, isSupportTuple_iff.mpr ⟨hCand, hSupAll⟩, .right, .back, by decide, ?_, ?_⟩
  · rw [supportCountIn_eq_card_filter (fun f : Face => f ≠ .left)]
    · decide
    · intro f
      rw [mem_halfspace_iff]
      cases f <;> simp [sup, minEnclosingBox_stdRed_upper_val, basePt_two_apply_zero,
        r3BRK, r3FR, a0, a1, b0, b1] <;> linarith
  · rw [supportCountIn_eq_card_filter (fun f : Face => f ≠ .left ∧ f ≠ .front)]
    · decide
    · intro f
      rw [Set.mem_inter_iff, mem_halfspace_iff, mem_halfspace_iff]
      simp only [Face.isUpper_right, Face.isUpper_back, Face.axis_right, Face.axis_back,
        ↓reduceIte, Bool.false_eq_true, minEnclosingBox_stdRed_lower_val,
        minEnclosingBox_stdRed_upper_val]
      cases f <;> simp only [sup, basePt_two_apply_zero, basePt_two_apply_one, refTRK_apply_zero,
        refTRK_apply_one, r3BRK, r3FR, mkPt_apply_zero, mkPt_apply_one, a0, a1, b0, b1,
        Fin.val_castSucc, Fin.val_succ, reduceCtorEq, ne_eq, not_true_eq_false,
        not_false_eq_true, and_false, and_true, iff_true, iff_false]
      · intro ⟨h1, _⟩; linarith
      · exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · intro ⟨_, h2⟩; linarith
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- **Refutation of Case 1 `O(m)` claim (`main.tex:297-317`)**: For every `k : ℕ`, there exists
a general-position instance satisfying `StandingHyps` with `B.card ≤ 2 * k + 9` having
`k ^ 2 = Ω(m²)` distinct `InCase1` candidate boxes (matching `case_1_sharp_upper_bound` tightly
to `Θ(m²)`). -/
theorem case_1_omega_m_squared (k : ℕ) :
    ∃ (R B : Finset Point3) (h : StandingHyps R B) (ℬ : Finset AxisBox),
      B.card ≤ 2 * k + 9 ∧ ℬ.card = k ^ 2 ∧
      ∀ S ∈ ℬ, InCase1 R B h.red_nonempty S := by
  classical
  let f : Fin k × Fin k → AxisBox := fun t => r3Box k t.1 t.2
  have hinj : Function.Injective f := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
    have h1 := congr_arg (fun S : AxisBox => S.lower 1) hEq
    have h2 := congr_arg (fun S : AxisBox => S.lower 2) hEq
    simp only [f, r3Box, AxisBox.mk6_lower_one, AxisBox.mk6_lower_two] at h1 h2
    have ha : a₁ = a₂ := Fin.ext (by exact_mod_cast (by linarith : (a₁.val : ℝ) = a₂.val))
    have hb : b₁ = b₂ := Fin.ext (by exact_mod_cast (by linarith : (b₁.val : ℝ) = b₂.val))
    rw [ha, hb]
  refine ⟨stdRed k, r3Blue k, r3_standing k, Finset.univ.image f, r3Blue_card_le k, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]; simp [sq]
  · intro S hS
    obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hS
    exact r3Box_inCase1 k a b

/-- Asymptotic form of `case_1_omega_m_squared`: Case 1 candidate boxes cannot be bounded by
`O(m)`. -/
theorem case_1_not_linear (C : ℕ) :
    ∃ (R B : Finset Point3) (h : StandingHyps R B) (ℬ : Finset AxisBox),
      (∀ S ∈ ℬ, InCase1 R B h.red_nonempty S) ∧ C * B.card < ℬ.card := by
  let k := 3 * C + 12
  obtain ⟨R, B, h, ℬ, hB, hℬ, hProp⟩ := case_1_omega_m_squared k
  refine ⟨R, B, h, ℬ, hProp, ?_⟩
  have h1 : B.card ≤ 3 * k := by omega
  have h2 : C * B.card ≤ C * (3 * k) := Nat.mul_le_mul_left C h1
  have h3 : C * (3 * k) = (3 * C) * k := by ring
  have h4 : (3 * C) * k < k * k := Nat.mul_lt_mul_of_pos_right (by omega : 3 * C < k) (by omega)
  have h5 : k * k = k ^ 2 := (sq k).symm
  omega

end Papers.arxiv_2012_12846
