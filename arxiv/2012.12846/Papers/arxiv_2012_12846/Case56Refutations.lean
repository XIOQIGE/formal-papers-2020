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
# Parameterized General-Position Refutations for Cases 5 and 6

Formalizes two parameterized general-position counterexample families (each satisfying all
`StandingHyps`) refuting false combinatorial claims in Section 3 of
`main.tex`:

1. **Case 5 `O(m²)` Claim (`main.tex:410-436`)**:
   `case_5_omega_m_cubed` and `case_5_not_quadratic` construct `k³ = Ω(m³)` distinct `InCase5`
   candidate boxes (`m ≤ 4k + 8`).
2. **Case 6 `O(1)`-per-Top-Support Intermediate Claim (`main.tex:455`)**:
   `case_6_omega_m_per_top_support` and `case_6_per_top_support_unbounded` exhibit a single fixed
   top support `p_T ∈ TRK` shared by `k = Ω(m)` distinct `InCase6` candidate boxes (`m ≤ 5k + 7`),
   while `case_6_canonical_card_le` proves that the overall `O(m²)` bound for Case 6 still holds.
-/

public section

namespace Papers.arxiv_2012_12846

/-! ### Refutation 4: Case 5 `O(m²)` Bound (`main.tex:410-436`, `Ω(m³)` Case 5) -/

private def r4PB (k : ℕ) (j : Fin k) : Point3 :=
  mkPt (20 * ((k : ℝ) + 2) + 2 * j.val) (-17 * ((k : ℝ) + 2) + 2 * j.val)
    (-40 * ((k : ℝ) + 2) + 2 * j.val)

private def r4PR (k : ℕ) (j : Fin k) : Point3 :=
  mkPt (20 * ((k : ℝ) + 2) + 2 * j.val + 1) (15 * ((k : ℝ) + 2) + 2 * j.val)
    (-40 * ((k : ℝ) + 2) + 2 * j.val + 1)

private noncomputable def r4Blue (k : ℕ) : Finset Point3 :=
  stdBound k ∪ Finset.univ.image (refTRK k) ∪ Finset.univ.image (r4PB k) ∪
    Finset.univ.image (r4PR k) ∪ Finset.univ.image (refLF k)

private inductive R4Tag (k : ℕ)
  | base (i : Fin 8)
  | trk (i : Fin (k + 1))
  | pb (i : Fin k)
  | pr (i : Fin k)
  | lf (i : Fin (k + 1))

private def r4TagPt (k : ℕ) : R4Tag k → Point3
  | .base i => basePt k i
  | .trk i => refTRK k i
  | .pb i => r4PB k i
  | .pr i => r4PR k i
  | .lf i => refLF k i

private theorem r4Blue_card_le (k : ℕ) : (r4Blue k).card ≤ 4 * k + 8 := by
  unfold r4Blue
  have h1 := stdBound_card_le k
  have h2 : (Finset.univ.image (refTRK k)).card ≤ k + 1 := Finset.card_image_le.trans (by simp)
  have h3 : (Finset.univ.image (r4PB k)).card ≤ k := Finset.card_image_le.trans (by simp)
  have h4 : (Finset.univ.image (r4PR k)).card ≤ k := Finset.card_image_le.trans (by simp)
  have h5 : (Finset.univ.image (refLF k)).card ≤ k + 1 := Finset.card_image_le.trans (by simp)
  have hu1 := Finset.card_union_le (stdBound k ∪ Finset.univ.image (refTRK k) ∪
    Finset.univ.image (r4PB k) ∪ Finset.univ.image (r4PR k)) (Finset.univ.image (refLF k))
  have hu2 := Finset.card_union_le (stdBound k ∪ Finset.univ.image (refTRK k) ∪
    Finset.univ.image (r4PB k)) (Finset.univ.image (r4PR k))
  have hu3 := Finset.card_union_le (stdBound k ∪ Finset.univ.image (refTRK k))
    (Finset.univ.image (r4PB k))
  have hu4 := Finset.card_union_le (stdBound k) (Finset.univ.image (refTRK k))
  omega

private theorem r4_standing (k : ℕ) : StandingHyps (stdRed k) (r4Blue k) := by
  classical
  refine ⟨stdRed_nonempty k, ?_, ?_, ?_⟩
  · intro b hb hm
    have h0 := AxisBox.mem_iff.mp hm 0
    have h1 := AxisBox.mem_iff.mp hm 1
    have h2 := AxisBox.mem_iff.mp hm 2
    rw [minEnclosingBox_stdRed_lower_val, minEnclosingBox_stdRed_upper_val] at h0 h1 h2
    simp only [r4Blue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hb
    rcases hb with (((hb | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_stdBound_iff.mp hb
      exact basePt_not_mem_minBox hj hm
    · have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      simp only [refTRK_apply_two] at h2; linarith
    · have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      simp [r4PB] at h0; linarith
    · have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      simp [r4PR] at h0; linarith
    · have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      simp only [refLF_apply_one] at h1; linarith
  · exact hasFiniteMaxBox_of_stdBound_subset fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  · let I : Finset (R4Tag k) :=
      Finset.univ.image R4Tag.base ∪ Finset.univ.image R4Tag.trk ∪
        Finset.univ.image R4Tag.pb ∪ Finset.univ.image R4Tag.pr ∪ Finset.univ.image R4Tag.lf
    refine isGeneralPosition_of_coord_inj I (r4TagPt k) (stdRed k) (r4Blue k) ?_ ?_
    · intro p hp
      simp only [Finset.mem_union, mem_stdRed_iff, r4Blue, mem_stdBound_iff,
        Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with (rfl | rfl) |
        ((((⟨i, _, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact Finset.mem_image.mpr ⟨.base 0, by simp [I], rfl⟩
      · exact Finset.mem_image.mpr ⟨.base 1, by simp [I], rfl⟩
      · exact Finset.mem_image.mpr ⟨.base i, by simp [I], rfl⟩
      · exact Finset.mem_image.mpr ⟨.trk i, by simp [I], rfl⟩
      · exact Finset.mem_image.mpr ⟨.pb i, by simp [I], rfl⟩
      · exact Finset.mem_image.mpr ⟨.pr i, by simp [I], rfl⟩
      · exact Finset.mem_image.mpr ⟨.lf i, by simp [I], rfl⟩
    · intro c a b hEq
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have avoidBase : ∀ {i : Fin 8} {t : R4Tag k},
          (∀ j, t ≠ .base j) → r4TagPt k t c ≠ basePt k i c := by
        intro i t ht
        cases t with
        | base j => exact absurd rfl (ht j)
        | trk j => exact refTRK_ne_basePt j i c
        | pb j =>
          have h1 := fin_nat_cast_lt' j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r4TagPt, r4PB, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] <;>
            exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
              (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith)) i _
        | pr j =>
          have h1 := fin_nat_cast_lt' j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r4TagPt, r4PR, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] <;>
            exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
              (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith)) i _
        | lf j => exact refLF_ne_basePt j i c
      cases a with
      | base ia =>
        cases b with
        | base ib => exact congr_arg R4Tag.base (basePt_coord_inj c hEq)
        | _ => exact absurd hEq.symm (avoidBase (by intro j h; cases h))
      | trk ia =>
        have ha1 := fin_nat_cast_lt ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | base ib => exact absurd hEq (avoidBase (by intro j h; cases h))
        | trk ib =>
          congr 1; ext
          rcases fin3_eq c with rfl | rfl | rfl <;>
            (simp only [r4TagPt, refTRK_apply_zero, refTRK_apply_one, refTRK_apply_two] at hEq;
              exact_mod_cast (by linarith : (ia.val : ℝ) = ib.val))
        | pb ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r4TagPt, r4PB] at hEq <;> linarith
        | pr ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r4TagPt, r4PR] at hEq <;> linarith
        | lf ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r4TagPt] at hEq <;> linarith
      | pb ia =>
        have ha1 := fin_nat_cast_lt' ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | base ib => exact absurd hEq (avoidBase (by intro j h; cases h))
        | trk ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r4TagPt, r4PB] at hEq <;> linarith
        | pb ib =>
          congr 1; ext
          rcases fin3_eq c with rfl | rfl | rfl <;>
            (simp only [r4TagPt, r4PB, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq;
              exact_mod_cast (by linarith : (ia.val : ℝ) = ib.val))
        | pr ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r4TagPt, r4PB, r4PR, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq
          · exact absurd (by linarith : (2 : ℝ) * ia.val = 2 * ib.val + 1) even_ne_odd_real
          · linarith
          · exact absurd (by linarith : (2 : ℝ) * ia.val = 2 * ib.val + 1) even_ne_odd_real
        | lf ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r4TagPt, r4PB] at hEq <;> linarith
      | pr ia =>
        have ha1 := fin_nat_cast_lt' ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | base ib => exact absurd hEq (avoidBase (by intro j h; cases h))
        | trk ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r4TagPt, r4PR] at hEq <;> linarith
        | pb ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r4TagPt, r4PR, r4PB, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq
          · exact absurd (by linarith : (2 : ℝ) * ib.val = 2 * ia.val + 1) even_ne_odd_real
          · linarith
          · exact absurd (by linarith : (2 : ℝ) * ib.val = 2 * ia.val + 1) even_ne_odd_real
        | pr ib =>
          congr 1; ext
          rcases fin3_eq c with rfl | rfl | rfl <;>
            (simp only [r4TagPt, r4PR, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq;
              exact_mod_cast (by linarith : (ia.val : ℝ) = ib.val))
        | lf ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r4TagPt, r4PR] at hEq <;> linarith
      | lf ia =>
        have ha1 := fin_nat_cast_lt ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | base ib => exact absurd hEq (avoidBase (by intro j h; cases h))
        | trk ib =>
          have hb1 := fin_nat_cast_lt ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r4TagPt] at hEq <;> linarith
        | pb ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r4TagPt, r4PB] at hEq <;> linarith
        | pr ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r4TagPt, r4PR] at hEq <;> linarith
        | lf ib =>
          congr 1; ext
          rcases fin3_eq c with rfl | rfl | rfl <;>
            (simp only [r4TagPt, refLF_apply_zero, refLF_apply_one, refLF_apply_two] at hEq;
              exact_mod_cast (by linarith : (ia.val : ℝ) = ib.val))

private def r4Box (k : ℕ) (a b c : Fin k) : AxisBox :=
  AxisBox.mk6
    (-40 * ((k : ℝ) + 2) + 2 * c.val)
    (20 * ((k : ℝ) + 2) + 2 * b.val + 1)
    (-40 * ((k : ℝ) + 2) + 2 * a.val)
    (20 * ((k : ℝ) + 2) + 2 * (c.val + 1 : ℕ))
    (-40 * ((k : ℝ) + 2) + 2 * b.val)
    (20 * ((k : ℝ) + 2) + 2 * (a.val + 1 : ℕ))
    (by have := fin_nat_cast_lt' c; have : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _; linarith)
    (by have := fin_nat_cast_lt' a; have : (0 : ℝ) ≤ c.val := Nat.cast_nonneg _
        push_cast; linarith)
    (by have := fin_nat_cast_lt' b; have : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
        push_cast; linarith)

private theorem r4Box_inCase5 (k : ℕ) (a b c : Fin k) :
    InCase5 (stdRed k) (r4Blue k) (stdRed_nonempty k) (r4Box k a b c) := by
  have ha1 := fin_nat_cast_lt' a; have ha0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
  have hb1 := fin_nat_cast_lt' b; have hb0 : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
  have hc1 := fin_nat_cast_lt' c; have hc0 : (0 : ℝ) ≤ c.val := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  let a0 : Fin (k + 1) := a.castSucc; let a1 : Fin (k + 1) := a.succ
  let c0 : Fin (k + 1) := c.castSucc; let c1 : Fin (k + 1) := c.succ
  let sup : Face → Point3
    | .left => refLF k c0
    | .right => r4PR k b
    | .back => refTRK k a0
    | .front => refLF k c1
    | .bottom => r4PB k b
    | .top => refTRK k a1
  have hSupAll : ∀ f : Face, sup f ∈ r4Blue k ∧ SupportsFace (r4Box k a b c) f (sup f) := by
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
        sup_mk6_right rfl ⟨by linarith, by push_cast; linarith⟩
          ⟨by linarith, by push_cast; linarith⟩⟩
    | back =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))),
        sup_mk6_back (by simp only [a0, Fin.val_castSucc])
          ⟨by simp only [a0, Fin.val_castSucc]; linarith,
           by simp only [a0, Fin.val_castSucc]; linarith⟩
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
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
        sup_mk6_bottom rfl ⟨by linarith, by linarith⟩
          ⟨by linarith, by push_cast; linarith⟩⟩
    | top =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))),
        sup_mk6_top (by simp only [a1, Fin.val_succ])
          ⟨by simp only [a1, Fin.val_succ]; push_cast; linarith,
           by simp only [a1, Fin.val_succ]; push_cast; linarith⟩
          ⟨by simp only [a1, Fin.val_succ]; push_cast; linarith,
           by simp only [a1, Fin.val_succ]; push_cast; linarith⟩⟩
  have hCand : IsCandidateBox (stdRed k) (r4Blue k) (stdRed_nonempty k) (r4Box k a b c) := by
    rw [isCandidateBox_iff, isSeparatingBox_iff]
    refine ⟨⟨mk6_encloses_stdRed_bounds (by linarith) (by linarith)
      (by linarith) (by push_cast; linarith)
      (by linarith) (by push_cast; linarith), ?_⟩, ?_,
      fun f => ⟨sup f, hSupAll f⟩⟩
    · intro p hpB hpInt
      exfalso
      have h0 := AxisBox.mem_interior_iff.mp hpInt 0
      have h1 := AxisBox.mem_interior_iff.mp hpInt 1
      have h2 := AxisBox.mem_interior_iff.mp hpInt 2
      simp only [r4Blue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hpB
      rcases hpB with (((hpB | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := mem_stdBound_iff.mp hpB
        exact basePt_not_mem_interior_bounds hj
          (by simp only [r4Box, AxisBox.mk6_lower_zero]; linarith)
          (by simp only [r4Box, AxisBox.mk6_upper_zero]; linarith)
          (by simp only [r4Box, AxisBox.mk6_lower_one]; linarith)
          (by simp only [r4Box, AxisBox.mk6_upper_one]; push_cast; linarith)
          (by simp only [r4Box, AxisBox.mk6_lower_two]; linarith)
          (by simp only [r4Box, AxisBox.mk6_upper_two]; push_cast; linarith) hpInt
      · simp only [r4Box, AxisBox.mk6_lower_one, AxisBox.mk6_upper_one, AxisBox.mk6_lower_two,
          AxisBox.mk6_upper_two, refTRK_apply_one, refTRK_apply_two] at h1 h2
        have hma : a.val < m.val := by exact_mod_cast (by linarith : (a.val : ℝ) < m.val)
        have hm1 : m.val < a.val + 1 := by
          exact_mod_cast (by push_cast at h2; linarith : (m.val : ℝ) < (a.val : ℝ) + 1)
        omega
      · simp only [r4Box, AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero, AxisBox.mk6_lower_two,
          AxisBox.mk6_upper_two, r4PB, mkPt_apply_zero, mkPt_apply_two] at h0 h2
        have hmb : b.val < m.val := by exact_mod_cast (by linarith : (b.val : ℝ) < m.val)
        have hlt : 2 * m.val < 2 * b.val + 1 := by
          exact_mod_cast (by linarith : (2 : ℝ) * m.val < 2 * b.val + 1)
        omega
      · simp only [r4Box, AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero, AxisBox.mk6_lower_two,
          AxisBox.mk6_upper_two, r4PR, mkPt_apply_zero, mkPt_apply_two] at h0 h2
        have hlt : m.val < b.val := by exact_mod_cast (by linarith : (m.val : ℝ) < b.val)
        have hgt : 2 * b.val < 2 * m.val + 1 := by
          exact_mod_cast (by linarith : (2 : ℝ) * b.val < 2 * m.val + 1)
        omega
      · simp only [r4Box, AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero, AxisBox.mk6_lower_one,
          AxisBox.mk6_upper_one, refLF_apply_zero, refLF_apply_one] at h0 h1
        have hmc : c.val < m.val := by exact_mod_cast (by linarith : (c.val : ℝ) < m.val)
        have hm1 : m.val < c.val + 1 := by
          exact_mod_cast (by push_cast at h1; linarith : (m.val : ℝ) < (c.val : ℝ) + 1)
        omega
    · intro i; rcases fin3_eq i with rfl | rfl | rfl <;>
        simp [r4Box, Nat.cast_add, Nat.cast_one] <;> linarith
  rw [inCase5_iff]
  refine ⟨sup, isSupportTuple_iff.mpr ⟨hCand, hSupAll⟩, .right, .front, by decide, ?_, ?_⟩
  · rw [supportCountIn_eq_card_filter
      (fun f : Face => f = .right ∨ f = .back ∨ f = .bottom ∨ f = .top)]
    · decide
    · intro f
      rw [mem_halfspace_iff]
      cases f <;> simp [sup, minEnclosingBox_stdRed_upper_val, r4PB, r4PR,
        a0, a1, c0, c1] <;> linarith
  · rw [supportCountIn_eq_card_filter (fun f : Face => f = .back ∨ f = .bottom ∨ f = .top)]
    · decide
    · intro f
      rw [Set.mem_inter_iff, mem_complHalfspace_iff, mem_halfspace_iff, mem_halfspace_iff]
      simp only [Face.isUpper_right, Face.isUpper_front, Face.axis_right, Face.axis_front,
        ↓reduceIte, minEnclosingBox_stdRed_upper_val, not_lt]
      cases f <;> simp only [sup, refTRK_apply_zero, refTRK_apply_one, refLF_apply_zero,
        refLF_apply_one, r4PB, r4PR, mkPt_apply_zero, mkPt_apply_one, a0, a1, c0, c1,
        Fin.val_castSucc, Fin.val_succ, reduceCtorEq, or_self, or_false, or_true, iff_true,
        iff_false]
      · intro ⟨h1, _⟩; linarith
      · intro ⟨_, h2⟩; linarith
      · exact ⟨by linarith, by linarith⟩
      · intro ⟨h1, _⟩; push_cast at h1; linarith
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- **Refutation of Case 5 `O(m²)` claim (`main.tex:410-436`)**: For every `k : ℕ`, there exists
a general-position instance satisfying `StandingHyps` with `B.card ≤ 4 * k + 8` having
`k ^ 3 = Ω(m³)` distinct `InCase5` candidate boxes. -/
theorem case_5_omega_m_cubed (k : ℕ) :
    ∃ (R B : Finset Point3) (h : StandingHyps R B) (ℬ : Finset AxisBox),
      B.card ≤ 4 * k + 8 ∧ ℬ.card = k ^ 3 ∧
      ∀ S ∈ ℬ, InCase5 R B h.red_nonempty S := by
  classical
  let f : Fin k × Fin k × Fin k → AxisBox := fun t => r4Box k t.1 t.2.1 t.2.2
  have hinj : Function.Injective f := by
    intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ hEq
    have h0 := congr_arg (fun S : AxisBox => S.lower 0) hEq
    have h1 := congr_arg (fun S : AxisBox => S.lower 1) hEq
    have h2 := congr_arg (fun S : AxisBox => S.lower 2) hEq
    simp only [f, r4Box, AxisBox.mk6_lower_zero, AxisBox.mk6_lower_one,
      AxisBox.mk6_lower_two] at h0 h1 h2
    have ha : a₁ = a₂ := Fin.ext (by exact_mod_cast (by linarith : (a₁.val : ℝ) = a₂.val))
    have hb : b₁ = b₂ := Fin.ext (by exact_mod_cast (by linarith : (b₁.val : ℝ) = b₂.val))
    have hc : c₁ = c₂ := Fin.ext (by exact_mod_cast (by linarith : (c₁.val : ℝ) = c₂.val))
    rw [ha, hb, hc]
  refine ⟨stdRed k, r4Blue k, r4_standing k, Finset.univ.image f, r4Blue_card_le k, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]; simp [pow_three]
  · intro S hS
    obtain ⟨⟨a, b, c⟩, _, rfl⟩ := Finset.mem_image.mp hS
    exact r4Box_inCase5 k a b c

/-- Asymptotic form of `case_5_omega_m_cubed`: Case 5 candidate boxes cannot be bounded by
`O(m²)`. -/
theorem case_5_not_quadratic (C : ℕ) :
    ∃ (R B : Finset Point3) (h : StandingHyps R B) (ℬ : Finset AxisBox),
      (∀ S ∈ ℬ, InCase5 R B h.red_nonempty S) ∧ C * B.card ^ 2 < ℬ.card := by
  let k := 25 * C + 20
  obtain ⟨R, B, h, ℬ, hB, hℬ, hProp⟩ := case_5_omega_m_cubed k
  refine ⟨R, B, h, ℬ, hProp, ?_⟩
  have h1 : B.card ≤ 5 * k := by omega
  have h2 : C * B.card ^ 2 ≤ C * (5 * k) ^ 2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h1 2)
  have h3 : C * (5 * k) ^ 2 = 25 * C * k ^ 2 := by ring
  have h4 : 25 * C * k ^ 2 < k * k ^ 2 :=
    Nat.mul_lt_mul_of_pos_right (by omega : 25 * C < k) (by positivity)
  have h5 : k * k ^ 2 = k ^ 3 := by ring
  omega

/-! ### Refutation 5: Case 6 `O(1)`-per-Top-Support Intermediate Claim (`main.tex:455`) -/

private def r5PT (k : ℕ) : Point3 :=
  mkPt (12 * ((k : ℝ) + 2)) (-12 * ((k : ℝ) + 2)) (50 * ((k : ℝ) + 2))

private def r5PR (k : ℕ) (j : Fin k) : Point3 :=
  mkPt (20 * ((k : ℝ) + 2) + 2 * j.val) (40 * ((k : ℝ) + 2) - 3 * j.val - 1)
    (20 * ((k : ℝ) + 2) + 2 * j.val)

private def r5PB (k : ℕ) (j : Fin k) : Point3 :=
  mkPt (20 * ((k : ℝ) + 2) + 2 * j.val - 1) (15 * ((k : ℝ) + 2) + 2 * j.val)
    (-40 * ((k : ℝ) + 2) + 2 * j.val)

private def r5PK (k : ℕ) (j : Fin k) : Point3 :=
  mkPt (15 * ((k : ℝ) + 2) + 2 * j.val) (-20 * ((k : ℝ) + 2) - 2 * j.val)
    (-40 * ((k : ℝ) + 2) + 2 * j.val + 1)

private def r5PF (k : ℕ) (j : Fin k) : Point3 :=
  mkPt (-20 * ((k : ℝ) + 2) - 2 * j.val + 1) (40 * ((k : ℝ) + 2) - 3 * j.val) (1 + 2 * j.val)

private def r5PL (k : ℕ) (j : Fin k) : Point3 :=
  mkPt (-20 * ((k : ℝ) + 2) - 2 * j.val) (40 * ((k : ℝ) + 2) - 3 * j.val - 2) (2 + 2 * j.val)

private noncomputable def r5Blue (k : ℕ) : Finset Point3 :=
  stdBound k ∪ {r5PT k} ∪ Finset.univ.image (r5PR k) ∪ Finset.univ.image (r5PB k) ∪
    Finset.univ.image (r5PK k) ∪ Finset.univ.image (r5PF k) ∪ Finset.univ.image (r5PL k)

private inductive R5Tag (k : ℕ)
  | base (i : Fin 8)
  | pt
  | pr (j : Fin k)
  | pb (j : Fin k)
  | pk (j : Fin k)
  | pf (j : Fin k)
  | pl (j : Fin k)

private def r5TagPt (k : ℕ) : R5Tag k → Point3
  | .base i => basePt k i
  | .pt => r5PT k
  | .pr j => r5PR k j
  | .pb j => r5PB k j
  | .pk j => r5PK k j
  | .pf j => r5PF k j
  | .pl j => r5PL k j

private theorem r5Blue_card_le (k : ℕ) : (r5Blue k).card ≤ 5 * k + 7 := by
  unfold r5Blue
  have h1 := stdBound_card_le k
  have hR : (Finset.univ.image (r5PR k)).card ≤ k := Finset.card_image_le.trans (by simp)
  have hB : (Finset.univ.image (r5PB k)).card ≤ k := Finset.card_image_le.trans (by simp)
  have hK : (Finset.univ.image (r5PK k)).card ≤ k := Finset.card_image_le.trans (by simp)
  have hF : (Finset.univ.image (r5PF k)).card ≤ k := Finset.card_image_le.trans (by simp)
  have hL : (Finset.univ.image (r5PL k)).card ≤ k := Finset.card_image_le.trans (by simp)
  have u1 := Finset.card_union_le (stdBound k ∪ {r5PT k} ∪ Finset.univ.image (r5PR k) ∪
    Finset.univ.image (r5PB k) ∪ Finset.univ.image (r5PK k) ∪ Finset.univ.image (r5PF k))
    (Finset.univ.image (r5PL k))
  have u2 := Finset.card_union_le (stdBound k ∪ {r5PT k} ∪ Finset.univ.image (r5PR k) ∪
    Finset.univ.image (r5PB k) ∪ Finset.univ.image (r5PK k)) (Finset.univ.image (r5PF k))
  have u3 := Finset.card_union_le (stdBound k ∪ {r5PT k} ∪ Finset.univ.image (r5PR k) ∪
    Finset.univ.image (r5PB k)) (Finset.univ.image (r5PK k))
  have u4 := Finset.card_union_le (stdBound k ∪ {r5PT k} ∪ Finset.univ.image (r5PR k))
    (Finset.univ.image (r5PB k))
  have u5 := Finset.card_union_le (stdBound k ∪ {r5PT k}) (Finset.univ.image (r5PR k))
  have u6 := Finset.card_union_le (stdBound k) {r5PT k}
  simp only [Finset.card_singleton] at u6
  omega

private theorem r5_standing (k : ℕ) : StandingHyps (stdRed k) (r5Blue k) := by
  classical
  refine ⟨stdRed_nonempty k, ?_, ?_, ?_⟩
  · intro b hb hm
    have h0 := AxisBox.mem_iff.mp hm 0
    have h2 := AxisBox.mem_iff.mp hm 2
    rw [minEnclosingBox_stdRed_lower_val, minEnclosingBox_stdRed_upper_val] at h0 h2
    simp only [r5Blue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hb
    rcases hb with (((((hb | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_stdBound_iff.mp hb
      exact basePt_not_mem_minBox hi hm
    · simp [r5PT] at h2; linarith
    · have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
      simp [r5PR] at h0; linarith
    · have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
      simp [r5PB] at h0; linarith
    · have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
      simp [r5PK] at h0; linarith
    · have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
      simp [r5PF] at h0; linarith
    · have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
      simp [r5PL] at h0; linarith
  · exact hasFiniteMaxBox_of_stdBound_subset fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))))
  · let I : Finset (R5Tag k) :=
      Finset.univ.image R5Tag.base ∪ {R5Tag.pt} ∪ Finset.univ.image R5Tag.pr ∪
        Finset.univ.image R5Tag.pb ∪ Finset.univ.image R5Tag.pk ∪
        Finset.univ.image R5Tag.pf ∪ Finset.univ.image R5Tag.pl
    refine isGeneralPosition_of_coord_inj I (r5TagPt k) (stdRed k) (r5Blue k) ?_ ?_
    · intro p hp
      simp only [Finset.mem_union, mem_stdRed_iff, r5Blue, mem_stdBound_iff,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hp
      rcases hp with (rfl | rfl) | ((((((⟨i, _, rfl⟩ | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩) |
        ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · exact Finset.mem_image.mpr ⟨.base 0, by simp [I], rfl⟩
      · exact Finset.mem_image.mpr ⟨.base 1, by simp [I], rfl⟩
      · exact Finset.mem_image.mpr ⟨.base i, by simp [I], rfl⟩
      · exact Finset.mem_image.mpr ⟨.pt, by simp [I], rfl⟩
      · exact Finset.mem_image.mpr ⟨.pr j, by simp [I], rfl⟩
      · exact Finset.mem_image.mpr ⟨.pb j, by simp [I], rfl⟩
      · exact Finset.mem_image.mpr ⟨.pk j, by simp [I], rfl⟩
      · exact Finset.mem_image.mpr ⟨.pf j, by simp [I], rfl⟩
      · exact Finset.mem_image.mpr ⟨.pl j, by simp [I], rfl⟩
    · intro c a b hEq
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have avoidBase : ∀ {i : Fin 8} {t : R5Tag k},
          (∀ j, t ≠ .base j) → r5TagPt k t c ≠ basePt k i c := by
        intro i t ht
        cases t with
        | base j => exact absurd rfl (ht j)
        | pt =>
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PT, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] <;>
            exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
              (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith)) i _
        | pr j =>
          have h1 := fin_nat_cast_lt' j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PR, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] <;>
            exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
              (Or.inr (by linarith)) i _
        | pb j =>
          have h1 := fin_nat_cast_lt' j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PB, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] <;>
            exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
              (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith)) i _
        | pk j =>
          have h1 := fin_nat_cast_lt' j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PK, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] <;>
            exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
              (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith)) i _
        | pf j =>
          have h1 := fin_nat_cast_lt' j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PF, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] <;>
            exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
              (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith)) i _
        | pl j =>
          have h1 := fin_nat_cast_lt' j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PL, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] <;>
            exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
              (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith)) i _
      cases a with
      | base ia =>
        cases b with
        | base ib => exact congr_arg R5Tag.base (basePt_coord_inj c hEq)
        | _ => exact absurd hEq.symm (avoidBase (by intro j h; cases h))
      | pt =>
        cases b with
        | base ib => exact absurd hEq (avoidBase (by intro j h; cases h))
        | pt => rfl
        | pr j =>
          have h1 := fin_nat_cast_lt' j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PT, r5PR] at hEq <;> linarith
        | pb j =>
          have h1 := fin_nat_cast_lt' j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PT, r5PB] at hEq <;> linarith
        | pk j =>
          have h1 := fin_nat_cast_lt' j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PT, r5PK] at hEq <;> linarith
        | pf j =>
          have h1 := fin_nat_cast_lt' j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PT, r5PF] at hEq <;> linarith
        | pl j =>
          have h1 := fin_nat_cast_lt' j; have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PT, r5PL] at hEq <;> linarith
      | pr ia =>
        have ha1 := fin_nat_cast_lt' ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | base ib => exact absurd hEq (avoidBase (by intro j h; cases h))
        | pt =>
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PR, r5PT] at hEq <;> linarith
        | pr ib =>
          congr 1; ext
          rcases fin3_eq c with rfl | rfl | rfl <;>
            (simp only [r5TagPt, r5PR, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq;
              exact_mod_cast (by linarith : (ia.val : ℝ) = ib.val))
        | pb ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PR, r5PB, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq
          · exact absurd
              (by push_cast; linarith : (2 : ℝ) * ((ia.val + 1 : ℕ) : ℝ) = 2 * ib.val + 1)
              even_ne_odd_real
          · linarith
          · linarith
        | pk ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PR, r5PK] at hEq <;> linarith
        | pf ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PR, r5PF, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq
          · linarith
          · exact absurd
              (by push_cast; linarith : (3 : ℝ) * ia.val + (1 : ℕ) = 3 * ib.val + (0 : ℕ))
              (mod3_ne_real (by decide) (by decide) (by decide))
          · linarith
        | pl ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PR, r5PL, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq
          · linarith
          · exact absurd
              (by push_cast; linarith : (3 : ℝ) * ia.val + (1 : ℕ) = 3 * ib.val + (2 : ℕ))
              (mod3_ne_real (by decide) (by decide) (by decide))
          · linarith
      | pb ia =>
        have ha1 := fin_nat_cast_lt' ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | base ib => exact absurd hEq (avoidBase (by intro j h; cases h))
        | pt =>
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PB, r5PT] at hEq <;> linarith
        | pr ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PB, r5PR, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq
          · exact absurd
              (by push_cast; linarith : (2 : ℝ) * ((ib.val + 1 : ℕ) : ℝ) = 2 * ia.val + 1)
              even_ne_odd_real
          · linarith
          · linarith
        | pb ib =>
          congr 1; ext
          rcases fin3_eq c with rfl | rfl | rfl <;>
            (simp only [r5TagPt, r5PB, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq;
              exact_mod_cast (by linarith : (ia.val : ℝ) = ib.val))
        | pk ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PB, r5PK, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq
          · linarith
          · linarith
          · exact absurd (by linarith : (2 : ℝ) * ia.val = 2 * ib.val + 1) even_ne_odd_real
        | pf ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PB, r5PF] at hEq <;> linarith
        | pl ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PB, r5PL] at hEq <;> linarith
      | pk ia =>
        have ha1 := fin_nat_cast_lt' ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | base ib => exact absurd hEq (avoidBase (by intro j h; cases h))
        | pt =>
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PK, r5PT] at hEq <;> linarith
        | pr ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PK, r5PR] at hEq <;> linarith
        | pb ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PK, r5PB, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq
          · linarith
          · linarith
          · exact absurd (by linarith : (2 : ℝ) * ib.val = 2 * ia.val + 1) even_ne_odd_real
        | pk ib =>
          congr 1; ext
          rcases fin3_eq c with rfl | rfl | rfl <;>
            (simp only [r5TagPt, r5PK, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq;
              exact_mod_cast (by linarith : (ia.val : ℝ) = ib.val))
        | pf ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PK, r5PF] at hEq <;> linarith
        | pl ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PK, r5PL] at hEq <;> linarith
      | pf ia =>
        have ha1 := fin_nat_cast_lt' ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | base ib => exact absurd hEq (avoidBase (by intro j h; cases h))
        | pt =>
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PF, r5PT] at hEq <;> linarith
        | pr ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PF, r5PR, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq
          · linarith
          · exact absurd
              (by push_cast; linarith : (3 : ℝ) * ib.val + (1 : ℕ) = 3 * ia.val + (0 : ℕ))
              (mod3_ne_real (by decide) (by decide) (by decide))
          · linarith
        | pb ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PF, r5PB] at hEq <;> linarith
        | pk ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PF, r5PK] at hEq <;> linarith
        | pf ib =>
          congr 1; ext
          rcases fin3_eq c with rfl | rfl | rfl <;>
            (simp only [r5TagPt, r5PF, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq;
              exact_mod_cast (by linarith : (ia.val : ℝ) = ib.val))
        | pl ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PF, r5PL, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq
          · exact absurd (by linarith : (2 : ℝ) * ia.val = 2 * ib.val + 1) even_ne_odd_real
          · exact absurd
              (by push_cast; linarith : (3 : ℝ) * ia.val + (0 : ℕ) = 3 * ib.val + (2 : ℕ))
              (mod3_ne_real (by decide) (by decide) (by decide))
          · exact absurd
              (by push_cast; linarith : (2 : ℝ) * ((ib.val + 1 : ℕ) : ℝ) = 2 * ia.val + 1)
              even_ne_odd_real
      | pl ia =>
        have ha1 := fin_nat_cast_lt' ia; have ha2 : (0 : ℝ) ≤ ia.val := Nat.cast_nonneg _
        cases b with
        | base ib => exact absurd hEq (avoidBase (by intro j h; cases h))
        | pt =>
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PL, r5PT] at hEq <;> linarith
        | pr ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PL, r5PR, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq
          · linarith
          · exact absurd
              (by push_cast; linarith : (3 : ℝ) * ib.val + (1 : ℕ) = 3 * ia.val + (2 : ℕ))
              (mod3_ne_real (by decide) (by decide) (by decide))
          · linarith
        | pb ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PL, r5PB] at hEq <;> linarith
        | pk ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;> simp [r5TagPt, r5PL, r5PK] at hEq <;> linarith
        | pf ib =>
          have hb1 := fin_nat_cast_lt' ib; have hb2 : (0 : ℝ) ≤ ib.val := Nat.cast_nonneg _
          rcases fin3_eq c with rfl | rfl | rfl <;>
            simp only [r5TagPt, r5PL, r5PF, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq
          · exact absurd (by linarith : (2 : ℝ) * ib.val = 2 * ia.val + 1) even_ne_odd_real
          · exact absurd
              (by push_cast; linarith : (3 : ℝ) * ib.val + (0 : ℕ) = 3 * ia.val + (2 : ℕ))
              (mod3_ne_real (by decide) (by decide) (by decide))
          · exact absurd
              (by push_cast; linarith : (2 : ℝ) * ((ia.val + 1 : ℕ) : ℝ) = 2 * ib.val + 1)
              even_ne_odd_real
        | pl ib =>
          congr 1; ext
          rcases fin3_eq c with rfl | rfl | rfl <;>
            (simp only [r5TagPt, r5PL, mkPt_apply_zero, mkPt_apply_one, mkPt_apply_two] at hEq;
              exact_mod_cast (by linarith : (ia.val : ℝ) = ib.val))

private def r5Box (k : ℕ) (j : Fin k) : AxisBox :=
  AxisBox.mk6
    (-20 * ((k : ℝ) + 2) - 2 * j.val)
    (20 * ((k : ℝ) + 2) + 2 * j.val)
    (-20 * ((k : ℝ) + 2) - 2 * j.val)
    (40 * ((k : ℝ) + 2) - 3 * j.val)
    (-40 * ((k : ℝ) + 2) + 2 * j.val)
    (50 * ((k : ℝ) + 2))
    (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _; linarith)
    (by have := fin_nat_cast_lt' j; linarith)
    (by have := fin_nat_cast_lt' j; linarith)

private theorem r5Box_inCase6 (k : ℕ) (j : Fin k) :
    InCase6 (stdRed k) (r5Blue k) (stdRed_nonempty k) (r5Box k j) ∧
      SupportsFace (r5Box k j) .top (r5PT k) := by
  have hj1 := fin_nat_cast_lt' j; have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  let sup : Face → Point3
    | .left => r5PL k j
    | .right => r5PR k j
    | .back => r5PK k j
    | .front => r5PF k j
    | .bottom => r5PB k j
    | .top => r5PT k
  have hSupAll : ∀ f : Face, sup f ∈ r5Blue k ∧ SupportsFace (r5Box k j) f (sup f) := by
    intro f
    cases f with
    | left =>
      refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        sup_mk6_left rfl ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩
    | right =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))),
        sup_mk6_right rfl ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩
    | back =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
        sup_mk6_back rfl ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩
    | front =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
        sup_mk6_front rfl ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩
    | bottom =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))),
        sup_mk6_bottom rfl ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩
    | top =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton_self _)))))),
        sup_mk6_top rfl ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩
  have hCand : IsCandidateBox (stdRed k) (r5Blue k) (stdRed_nonempty k) (r5Box k j) := by
    rw [isCandidateBox_iff, isSeparatingBox_iff]
    refine ⟨⟨mk6_encloses_stdRed_bounds (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith), ?_⟩, ?_,
      fun f => ⟨sup f, hSupAll f⟩⟩
    · intro p hpB hpInt
      exfalso
      have h0 := AxisBox.mem_interior_iff.mp hpInt 0
      have h1 := AxisBox.mem_interior_iff.mp hpInt 1
      have h2 := AxisBox.mem_interior_iff.mp hpInt 2
      simp only [r5Blue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hpB
      rcases hpB with (((((hpB | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := mem_stdBound_iff.mp hpB
        exact basePt_not_mem_interior_bounds hi
          (by simp only [r5Box, AxisBox.mk6_lower_zero]; linarith)
          (by simp only [r5Box, AxisBox.mk6_upper_zero]; linarith)
          (by simp only [r5Box, AxisBox.mk6_lower_one]; linarith)
          (by simp only [r5Box, AxisBox.mk6_upper_one]; linarith)
          (by simp only [r5Box, AxisBox.mk6_lower_two]; linarith)
          (by simp only [r5Box, AxisBox.mk6_upper_two]; linarith) hpInt
      · simp only [r5Box, AxisBox.mk6_lower_two, AxisBox.mk6_upper_two, r5PT, mkPt_apply_two] at h2
        linarith
      · simp only [r5Box, AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero, AxisBox.mk6_lower_one,
          AxisBox.mk6_upper_one, r5PR, mkPt_apply_zero, mkPt_apply_one] at h0 h1
        have hm1 : m.val < j.val := by exact_mod_cast (by linarith : (m.val : ℝ) < j.val)
        have hm2 : 3 * j.val < 3 * m.val + 1 := by
          exact_mod_cast (by linarith : (3 : ℝ) * j.val < 3 * m.val + 1)
        omega
      · simp only [r5Box, AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero, AxisBox.mk6_lower_two,
          AxisBox.mk6_upper_two, r5PB, mkPt_apply_zero, mkPt_apply_two] at h0 h2
        have hm1 : j.val < m.val := by exact_mod_cast (by linarith : (j.val : ℝ) < m.val)
        have hm2 : 2 * m.val < 2 * j.val + 1 := by
          exact_mod_cast (by linarith : (2 : ℝ) * m.val < 2 * j.val + 1)
        omega
      · simp only [r5Box, AxisBox.mk6_lower_one, AxisBox.mk6_upper_one, AxisBox.mk6_lower_two,
          AxisBox.mk6_upper_two, r5PK, mkPt_apply_one, mkPt_apply_two] at h1 h2
        have hm1 : m.val < j.val := by exact_mod_cast (by linarith : (m.val : ℝ) < j.val)
        have hm2 : 2 * j.val < 2 * m.val + 1 := by
          exact_mod_cast (by linarith : (2 : ℝ) * j.val < 2 * m.val + 1)
        omega
      · simp only [r5Box, AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero, AxisBox.mk6_lower_one,
          AxisBox.mk6_upper_one, r5PF, mkPt_apply_zero, mkPt_apply_one] at h0 h1
        have hm1 : j.val < m.val := by exact_mod_cast (by linarith : (j.val : ℝ) < m.val)
        have hm2 : 2 * m.val < 2 * j.val + 1 := by
          exact_mod_cast (by linarith : (2 : ℝ) * m.val < 2 * j.val + 1)
        omega
      · simp only [r5Box, AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero, AxisBox.mk6_lower_one,
          AxisBox.mk6_upper_one, r5PL, mkPt_apply_zero, mkPt_apply_one] at h0 h1
        have hm1 : m.val < j.val := by exact_mod_cast (by linarith : (m.val : ℝ) < j.val)
        have hm2 : 3 * j.val < 3 * m.val + 2 := by
          exact_mod_cast (by linarith : (3 : ℝ) * j.val < 3 * m.val + 2)
        omega
    · intro i; rcases fin3_eq i with rfl | rfl | rfl <;> simp [r5Box] <;> linarith
  refine ⟨inCase6_iff.mpr ⟨sup, isSupportTuple_iff.mpr ⟨hCand, hSupAll⟩, .right, .top,
    by decide, ?_, ?_⟩, (hSupAll .top).2⟩
  · rw [supportCountIn_eq_card_filter
      (fun f : Face => f = .right ∨ f = .back ∨ f = .bottom ∨ f = .top)]
    · decide
    · intro f
      rw [mem_halfspace_iff]
      cases f <;> simp [sup, minEnclosingBox_stdRed_upper_val, r5PT, r5PR, r5PB, r5PK, r5PF,
        r5PL] <;> linarith
  · intro C hC hCR hCT
    have hcases : C = Region26.TRK ∨ C = Region26.TRF := by
      have h0 : C.sign 0 = .pos := by simpa [Region26.inHalfspace_iff] using hCR
      have h2 : C.sign 2 = .pos := by simpa [Region26.inHalfspace_iff] using hCT
      have hne1 : C.sign 1 ≠ .mid := by
        have hfull : (Finset.univ.filter fun a : Fin 3 => C.sign a ≠ .mid) = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          have h3 : (Finset.univ.filter fun a : Fin 3 => C.sign a ≠ .mid).card = 3 := hC
          simp [h3]
        have h1mem : (1 : Fin 3) ∈ Finset.univ.filter (fun a : Fin 3 => C.sign a ≠ .mid) := by
          rw [hfull]; exact Finset.mem_univ 1
        exact (Finset.mem_filter.mp h1mem).2
      cases hs : C.sign 1 with
      | mid => exact absurd hs hne1
      | neg =>
        left; cases C with | mk s hne =>
        congr 1; funext a; rcases fin3_eq a with rfl | rfl | rfl
        · exact h0
        · exact hs
        · exact h2
      | pos =>
        right; cases C with | mk s hne =>
        congr 1; funext a; rcases fin3_eq a with rfl | rfl | rfl
        · exact h0
        · exact hs
        · exact h2
    rcases hcases with rfl | rfl
    · rw [supportCountIn_eq_card_filter (fun f : Face => f = .top)]
      · decide
      · intro f
        rw [Region26.mem_zone_iff]
        cases f with
        | top =>
          simp only [iff_true]
          refine fin3_all ?_ ?_ ?_ <;>
            simp [sup, Region26.coordInSign_pos, Region26.coordInSign_neg,
              minEnclosingBox_stdRed_lower_val, minEnclosingBox_stdRed_upper_val, r5PT] <;>
            linarith
        | left =>
          simp only [reduceCtorEq, iff_false]; intro hz
          have h0 := hz 0; simp [sup, Region26.coordInSign_pos,
            minEnclosingBox_stdRed_upper_val, r5PL] at h0; linarith
        | front =>
          simp only [reduceCtorEq, iff_false]; intro hz
          have h0 := hz 0; simp [sup, Region26.coordInSign_pos,
            minEnclosingBox_stdRed_upper_val, r5PF] at h0; linarith
        | right =>
          simp only [reduceCtorEq, iff_false]; intro hz
          have h1 := hz 1; simp [sup, Region26.coordInSign_neg,
            minEnclosingBox_stdRed_lower_val, r5PR] at h1; linarith
        | bottom =>
          simp only [reduceCtorEq, iff_false]; intro hz
          have h1 := hz 1; simp [sup, Region26.coordInSign_neg,
            minEnclosingBox_stdRed_lower_val, r5PB] at h1; linarith
        | back =>
          simp only [reduceCtorEq, iff_false]; intro hz
          have h2 := hz 2; simp [sup, Region26.coordInSign_pos,
            minEnclosingBox_stdRed_upper_val, r5PK] at h2; linarith
    · rw [supportCountIn_eq_card_filter (fun f : Face => f = .right)]
      · decide
      · intro f
        rw [Region26.mem_zone_iff]
        cases f with
        | right =>
          simp only [iff_true]
          refine fin3_all ?_ ?_ ?_ <;>
            simp [sup, Region26.coordInSign_pos,
              minEnclosingBox_stdRed_upper_val, r5PR] <;> linarith
        | left =>
          simp only [reduceCtorEq, iff_false]; intro hz
          have h0 := hz 0; simp [sup, Region26.coordInSign_pos,
            minEnclosingBox_stdRed_upper_val, r5PL] at h0; linarith
        | front =>
          simp only [reduceCtorEq, iff_false]; intro hz
          have h0 := hz 0; simp [sup, Region26.coordInSign_pos,
            minEnclosingBox_stdRed_upper_val, r5PF] at h0; linarith
        | top =>
          simp only [reduceCtorEq, iff_false]; intro hz
          have h1 := hz 1; simp [sup, Region26.coordInSign_pos,
            minEnclosingBox_stdRed_upper_val, r5PT] at h1; linarith
        | back =>
          simp only [reduceCtorEq, iff_false]; intro hz
          have h1 := hz 1; simp [sup, Region26.coordInSign_pos,
            minEnclosingBox_stdRed_upper_val, r5PK] at h1; linarith
        | bottom =>
          simp only [reduceCtorEq, iff_false]; intro hz
          have h2 := hz 2; simp [sup, Region26.coordInSign_pos,
            minEnclosingBox_stdRed_upper_val, r5PB] at h2; linarith

/-- **Refutation of Case 6 intermediate `O(1)`-per-top-support claim (`main.tex:455`)**: For every
`k : ℕ`, there exists a general-position instance satisfying `StandingHyps` with
`B.card ≤ 5 * k + 7` and a single fixed blue point `pT ∈ TRK` that serves as the top support of
`k = Ω(m)` distinct `InCase6` candidate boxes. -/
theorem case_6_omega_m_per_top_support (k : ℕ) :
    ∃ (R B : Finset Point3) (h : StandingHyps R B) (pT : Point3) (ℬ : Finset AxisBox),
      B.card ≤ 5 * k + 7 ∧ pT ∈ B ∧
      pT ∈ Region26.zone (minEnclosingBox R h.red_nonempty) Region26.TRK ∧
      ℬ.card = k ∧
      ∀ S ∈ ℬ, InCase6 R B h.red_nonempty S ∧ SupportsFace S .top pT := by
  classical
  have hinj : Function.Injective (r5Box k) := by
    intro j₁ j₂ hEq
    have h0 := congr_arg (fun S : AxisBox => S.upper 0) hEq
    simp only [r5Box, AxisBox.mk6_upper_zero] at h0
    exact Fin.ext (by exact_mod_cast (by linarith : (j₁.val : ℝ) = j₂.val))
  refine ⟨stdRed k, r5Blue k, r5_standing k, r5PT k, Finset.univ.image (r5Box k),
    r5Blue_card_le k, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_singleton_self _))))))
  · rw [Region26.mem_zone_iff]
    refine fin3_all ?_ ?_ ?_ <;>
      simp [Region26.coordInSign_pos, Region26.coordInSign_neg,
        minEnclosingBox_stdRed_lower_val, minEnclosingBox_stdRed_upper_val, r5PT] <;>
      linarith
  · rw [Finset.card_image_of_injective _ hinj]; simp
  · intro S hS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
    exact r5Box_inCase6 k j

/-- Asymptotic form of `case_6_omega_m_per_top_support`: the number of `InCase6` candidate boxes
sharing a single top support `pT ∈ TRK` is unbounded (`Ω(m)`), not `O(1)`. -/
theorem case_6_per_top_support_unbounded (C : ℕ) :
    ∃ (R B : Finset Point3) (h : StandingHyps R B) (pT : Point3) (ℬ : Finset AxisBox),
      pT ∈ B ∧ pT ∈ Region26.zone (minEnclosingBox R h.red_nonempty) Region26.TRK ∧
      (∀ S ∈ ℬ, InCase6 R B h.red_nonempty S ∧ SupportsFace S .top pT) ∧
      C < ℬ.card := by
  obtain ⟨R, B, h, pT, ℬ, _, hpB, hpZ, hℬ, hProp⟩ := case_6_omega_m_per_top_support (C + 1)
  exact ⟨R, B, h, pT, ℬ, hpB, hpZ, hProp, by omega⟩

end Papers.arxiv_2012_12846
