module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinCavity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Bowyer–Watson Insertion, Base-Case Lower Hull, and Uniqueness

This module proves the correctness of exact single-point Bowyer–Watson cavity insertion on
`ArcTri`, derives the `O(n²)` base-case builder `buildBaseHullM`, and establishes existence and
uniqueness of the perturbed lower-hull triangulation `ArcTri`.

## Main definitions
* `basePrefixArr`, `buildBaseLoopM`, `buildBaseHullM`: deterministic `O(n²)` base-case builder.

## Main results
* `insertGapArcTri_spec`, `buildBaseHullM_spec`: validity, local convexity, and tick bounds.
* `exists_arcTri_locallyConvex`, `arcTri_unique_of_locallyConvex`: existence and uniqueness of
  the perturbed lower-hull triangulation `ArcTri`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-- Specification of `collectGapBoundary` on a subtree whose root is in `K(p)`. -/
private theorem collectGapBoundary_spec {H : Array Point2D} {j : ℕ} {p : Point2D}
    (hj : j + 1 < H.size) (hH' : IsLowerLeftConvexChain (insertPointArr H j p).toList)
    {tFull : ArcTri} (_hvt : tFull.Valid H.size 0 (H.size - 1)) :
    ∀ (t : ArcTri) (l r : ℕ), t.Valid H.size l r → t.LocallyConvex H →
      (∀ a b c, t.HasTri a b c → tFull.HasTri a b c) →
      (match t with | .edge _ _ => True | .tri a b c _ _ => inCavity H[a]! H[b]! H[c]! p) →
      (∃ ta tb tc, tFull.HasTri ta tb tc ∧ inCavity H[ta]! H[tb]! H[tc]! p ∧
        (ta = l ∨ tb = l ∨ tc = l)) →
      (∃ ta tb tc, tFull.HasTri ta tb tc ∧ inCavity H[ta]! H[tb]! H[tc]! p ∧
        (ta = r ∨ tb = r ∨ tc = r)) →
      let (lefts, rights) := collectGapBoundary H p j t
      (r ≤ j →
        rights = [] ∧
        CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j) lefts
          (shiftIdx j l) (shiftIdx j r) ∧
        (∀ e ∈ lefts, e.2.1 ≤ shiftIdx j r)) ∧
      (j + 1 ≤ l →
        lefts = [] ∧
        CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j) rights
          (shiftIdx j l) (shiftIdx j r) ∧
        (∀ e ∈ rights, e.2.1 ≤ shiftIdx j r)) ∧
      (l ≤ j ∧ j + 1 ≤ r →
        CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j) lefts
          (shiftIdx j l) j ∧
        CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j) rights
          (j + 2) (shiftIdx j r) ∧
        (∀ e ∈ lefts, e.2.1 ≤ j) ∧
        (∀ e ∈ rights, e.2.1 ≤ shiftIdx j r)) := by
  have hp_eq : (insertPointArr H j p)[j + 1]! = p := insertPointArr_mid H j p (by omega)
  intro t
  induction t with
  | edge l' r' =>
    intro l r hv _ _ _ hcl hcr
    rcases hv with ⟨hl, hr, h1, hrk⟩; subst l'; subst r'; subst r
    simp only [collectGapBoundary_edge]
    refine ⟨?_, ?_, ?_⟩
    · intro hle
      have hne : l ≠ j := by omega
      simp only [hne, ↓reduceIte, hle]
      refine ⟨trivial, ?_, fun e he ↦ by
        simp only [List.mem_singleton] at he; subst he; simp only [shiftIdx_eq]; split_ifs; omega⟩
      have hshl : shiftIdx j l = l := by simp [shiftIdx_eq]; omega
      have hshr : shiftIdx j (l + 1) = l + 1 := by simp [shiftIdx_eq]; omega
      rw [hshl, hshr]
      refine ⟨rfl, by omega, le_rfl, ⟨rfl, rfl, rfl, by rw [insertPointArr_size]; omega⟩, trivial,
        trivial, ?_, ?_, rfl⟩
      · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcl
        exact ⟨ta, tb, tc, ht, hp_eq.symm ▸ hc, by
          rcases hm with rfl | rfl | rfl
          · exact Or.inl hshl
          · exact Or.inr (Or.inl hshl)
          · exact Or.inr (Or.inr hshl)⟩
      · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcr
        exact ⟨ta, tb, tc, ht, hp_eq.symm ▸ hc, by
          rcases hm with rfl | rfl | rfl
          · exact Or.inl hshr
          · exact Or.inr (Or.inl hshr)
          · exact Or.inr (Or.inr hshr)⟩
    · intro hge
      have hne : l ≠ j := by omega
      have hnot : ¬ (l + 1 ≤ j) := by omega
      simp only [hne, ↓reduceIte, hnot]
      refine ⟨trivial, ?_, fun e he ↦ by
        simp only [List.mem_singleton] at he; subst he; simp only [shiftIdx_eq]; split_ifs; omega⟩
      have hshl : shiftIdx j l = l + 1 := by simp [shiftIdx_eq]; omega
      have hshr : shiftIdx j (l + 1) = l + 2 := by simp [shiftIdx_eq]; omega
      rw [hshl, hshr]
      refine ⟨rfl, by omega, le_rfl, ⟨rfl, rfl, rfl, by rw [insertPointArr_size]; omega⟩, trivial,
        trivial, ?_, ?_, rfl⟩
      · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcl
        exact ⟨ta, tb, tc, ht, hp_eq.symm ▸ hc, by
          rcases hm with rfl | rfl | rfl
          · exact Or.inl hshl
          · exact Or.inr (Or.inl hshl)
          · exact Or.inr (Or.inr hshl)⟩
      · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcr
        exact ⟨ta, tb, tc, ht, hp_eq.symm ▸ hc, by
          rcases hm with rfl | rfl | rfl
          · exact Or.inl hshr
          · exact Or.inr (Or.inl hshr)
          · exact Or.inr (Or.inr hshr)⟩
    · intro hmid
      have heq : l = j := by omega
      subst heq
      simp only [↓reduceIte, shiftIdx_eq, le_refl, show ¬(l + 1 ≤ l) by omega]
      exact ⟨rfl, rfl, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | tri l' m' r' L R ihL ihR =>
    intro l r hv hloc hsub hroot hcl hcr
    have hv_orig := hv
    rcases hv with ⟨hl, hr, hlm, hmr, hrk, hvL, hvR⟩; subst l'; subst r'
    rcases hloc with ⟨hlocL, hlocR, hlL, hlR⟩
    have hroot_b : (!lexPosBool (orient3D H[l]! H[m']! H[r]! p)) = true := by
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lexPosBool_eq_true]
      exact hroot
    have htri_self : tFull.HasTri l m' r := hsub l m' r (Or.inl ⟨rfl, rfl, rfl⟩)
    have hcl_self : ∃ ta tb tc, tFull.HasTri ta tb tc ∧ inCavity H[ta]! H[tb]! H[tc]! p ∧
        (ta = l ∨ tb = l ∨ tc = l) := ⟨l, m', r, htri_self, hroot, Or.inl rfl⟩
    have hcm_self : ∃ ta tb tc, tFull.HasTri ta tb tc ∧ inCavity H[ta]! H[tb]! H[tc]! p ∧
        (ta = m' ∨ tb = m' ∨ tc = m') := ⟨l, m', r, htri_self, hroot, Or.inr (Or.inl rfl)⟩
    have hcr_self : ∃ ta tb tc, tFull.HasTri ta tb tc ∧ inCavity H[ta]! H[tb]! H[tc]! p ∧
        (ta = r ∨ tb = r ∨ tc = r) := ⟨l, m', r, htri_self, hroot, Or.inr (Or.inr rfl)⟩
    -- Helper when a child subtree is NOT in `K(p)` (and therefore lies on one side of gap `j`):
    have hside_child : ∀ (sub : ArcTri) (a b : ℕ), sub.Valid H.size a b → sub.LocallyConvex H →
        (a ≤ b ∧ (b ≤ j ∨ j + 1 ≤ a)) →
        (match sub with | .edge _ _ => False | .tri u w v _ _ => ¬ inCavity H[u]! H[w]! H[v]! p) →
        (∃ ta tb tc, tFull.HasTri ta tb tc ∧ inCavity H[ta]! H[tb]! H[tc]! p ∧
          (ta = a ∨ tb = a ∨ tc = a)) →
        (∃ ta tb tc, tFull.HasTri ta tb tc ∧ inCavity H[ta]! H[tb]! H[tc]! p ∧
          (ta = b ∨ tb = b ∨ tc = b)) →
        (b ≤ j →
          (collectGapBoundary H p j sub).2 = [] ∧
          CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j)
            (collectGapBoundary H p j sub).1 (shiftIdx j a) (shiftIdx j b) ∧
          (∀ e ∈ (collectGapBoundary H p j sub).1, e.2.1 ≤ shiftIdx j b)) ∧
        (j + 1 ≤ a →
          (collectGapBoundary H p j sub).1 = [] ∧
          CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j)
            (collectGapBoundary H p j sub).2 (shiftIdx j a) (shiftIdx j b) ∧
          (∀ e ∈ (collectGapBoundary H p j sub).2, e.2.1 ≤ shiftIdx j b)) := by
      intro sub a b hvS hlcS hsideS hnotS hcaS hcbS
      cases sub with
      | edge _ _ => exact hnotS.elim
      | tri u w v sL sR =>
        have hvS0 := hvS
        rcases hvS with ⟨hu, hv', huw, hwv, hvk, _, _⟩; subst u; subst v
        have hposS : lexPos (orient3D H[a]! H[w]! H[b]! p) := by simpa [inCavity_iff] using hnotS
        have hbF : (!lexPosBool (orient3D H[a]! H[w]! H[b]! p)) = false := by
          simp [lexPosBool_eq_true, hposS]
        have hsh := shiftArcTri_valid_lc (p := p) hj hvS0 hlcS hsideS.2
        have hroot_pos : lexPos (orient3D (insertPointArr H j p)[shiftIdx j a]!
            (insertPointArr H j p)[shiftIdx j w]! (insertPointArr H j p)[shiftIdx j b]!
            (insertPointArr H j p)[j + 1]!) := by
          rw [insertPointArr_shiftIdx H j a p (by omega),
            insertPointArr_shiftIdx H j w p (by omega),
            insertPointArr_shiftIdx H j b p hvk, hp_eq]
          exact hposS
        simp only [collectGapBoundary_tri, hbF, Bool.false_eq_true,
          ↓reduceIte]
        constructor
        · intro hle
          simp only [hle, ↓reduceIte]
          have hsha : shiftIdx j a = a := by simp [shiftIdx_eq]; omega
          have hshb : shiftIdx j b = b := by simp [shiftIdx_eq]; omega
          refine ⟨trivial, ?_, fun e he ↦ by
            simp only [List.mem_singleton] at he; subst he; rw [hshb]⟩
          rw [hsha, hshb]
          refine ⟨rfl, by omega, le_rfl, ?_, hsh.2, ?_, ?_, ?_, rfl⟩
          · have h1 := hsh.1; rw [hsha, hshb, ← insertPointArr_size H j p] at h1; exact h1
          · simpa [shiftArcTri_edge, shiftArcTri_tri] using hroot_pos
          · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcaS
            exact ⟨ta, tb, tc, ht, hp_eq.symm ▸ hc, by
              rcases hm with rfl | rfl | rfl
              · exact Or.inl hsha
              · exact Or.inr (Or.inl hsha)
              · exact Or.inr (Or.inr hsha)⟩
          · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcbS
            exact ⟨ta, tb, tc, ht, hp_eq.symm ▸ hc, by
              rcases hm with rfl | rfl | rfl
              · exact Or.inl hshb
              · exact Or.inr (Or.inl hshb)
              · exact Or.inr (Or.inr hshb)⟩
        · intro hge
          have hnot : ¬(b ≤ j) := by omega
          simp only [hnot, ↓reduceIte]
          have hsha : shiftIdx j a = a + 1 := by simp [shiftIdx_eq]; omega
          have hshb : shiftIdx j b = b + 1 := by simp [shiftIdx_eq]; omega
          refine ⟨trivial, ?_, fun e he ↦ by
            simp only [List.mem_singleton] at he; subst he; rw [hshb]⟩
          rw [hsha, hshb]
          refine ⟨rfl, by omega, le_rfl, ?_, hsh.2, ?_, ?_, ?_, rfl⟩
          · have h1 := hsh.1; rw [hsha, hshb, ← insertPointArr_size H j p] at h1; exact h1
          · simpa [shiftArcTri_edge, shiftArcTri_tri] using hroot_pos
          · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcaS
            exact ⟨ta, tb, tc, ht, hp_eq.symm ▸ hc, by
              rcases hm with rfl | rfl | rfl
              · exact Or.inl hsha
              · exact Or.inr (Or.inl hsha)
              · exact Or.inr (Or.inr hsha)⟩
          · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcbS
            exact ⟨ta, tb, tc, ht, hp_eq.symm ▸ hc, by
              rcases hm with rfl | rfl | rfl
              · exact Or.inl hshb
              · exact Or.inr (Or.inl hshb)
              · exact Or.inr (Or.inr hshb)⟩
    have hL_eval : ∀ (hside : m' ≤ j ∨ j + 1 ≤ l ∨ (l ≤ j ∧ j + 1 ≤ m')),
        (m' ≤ j → (collectGapBoundary H p j L).2 = [] ∧
          CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j)
            (collectGapBoundary H p j L).1 (shiftIdx j l) (shiftIdx j m') ∧
          ∀ e ∈ (collectGapBoundary H p j L).1, e.2.1 ≤ shiftIdx j m') ∧
        (j + 1 ≤ l → (collectGapBoundary H p j L).1 = [] ∧
          CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j)
            (collectGapBoundary H p j L).2 (shiftIdx j l) (shiftIdx j m') ∧
          ∀ e ∈ (collectGapBoundary H p j L).2, e.2.1 ≤ shiftIdx j m') ∧
        (l ≤ j ∧ j + 1 ≤ m' →
          CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j)
            (collectGapBoundary H p j L).1 (shiftIdx j l) j ∧
          CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j)
            (collectGapBoundary H p j L).2 (j + 2) (shiftIdx j m') ∧
          (∀ e ∈ (collectGapBoundary H p j L).1, e.2.1 ≤ j) ∧
          (∀ e ∈ (collectGapBoundary H p j L).2, e.2.1 ≤ shiftIdx j m')) := by
      intro _
      by_cases hLcav : match L with
          | .edge _ _ => True | .tri a b c _ _ => inCavity H[a]! H[b]! H[c]! p
      · exact ihL l m' hvL hlL (fun a b c h ↦ hsub a b c (Or.inr (Or.inl h)))
          hLcav hcl_self hcm_self
      · cases L with
        | edge _ _ => exact (hLcav trivial).elim
        | tri a b c LL LR =>
          have hLnot : ¬ inCavity H[a]! H[b]! H[c]! p := hLcav
          have hgap := (gap_child_inCavity_of_root hj hH' hv_orig ⟨hlocL, hlocR, hlL, hlR⟩ hroot).1
          refine ⟨fun h1 ↦ (hside_child (.tri a b c LL LR) l m' hvL hlL ⟨by omega,
            Or.inl h1⟩ hLnot hcl_self hcm_self).1 h1,
            fun h2 ↦ (hside_child (.tri a b c LL LR) l m' hvL hlL ⟨by omega, Or.inr h2⟩
              hLnot hcl_self hcm_self).2 h2,
            fun h3 ↦ (hLnot (hgap h3)).elim⟩
    have hR_eval : ∀ (hside : r ≤ j ∨ j + 1 ≤ m' ∨ (m' ≤ j ∧ j + 1 ≤ r)),
        (r ≤ j → (collectGapBoundary H p j R).2 = [] ∧
          CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j)
            (collectGapBoundary H p j R).1 (shiftIdx j m') (shiftIdx j r) ∧
          ∀ e ∈ (collectGapBoundary H p j R).1, e.2.1 ≤ shiftIdx j r) ∧
        (j + 1 ≤ m' → (collectGapBoundary H p j R).1 = [] ∧
          CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j)
            (collectGapBoundary H p j R).2 (shiftIdx j m') (shiftIdx j r) ∧
          ∀ e ∈ (collectGapBoundary H p j R).2, e.2.1 ≤ shiftIdx j r) ∧
        (m' ≤ j ∧ j + 1 ≤ r →
          CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j)
            (collectGapBoundary H p j R).1 (shiftIdx j m') j ∧
          CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j)
            (collectGapBoundary H p j R).2 (j + 2) (shiftIdx j r) ∧
          (∀ e ∈ (collectGapBoundary H p j R).1, e.2.1 ≤ j) ∧
          (∀ e ∈ (collectGapBoundary H p j R).2, e.2.1 ≤ shiftIdx j r)) := by
      intro _
      by_cases hRcav : match R with
          | .edge _ _ => True | .tri a b c _ _ => inCavity H[a]! H[b]! H[c]! p
      · exact ihR m' r hvR hlR (fun a b c h ↦ hsub a b c (Or.inr (Or.inr h)))
          hRcav hcm_self hcr_self
      · cases R with
        | edge _ _ => exact (hRcav trivial).elim
        | tri a b c RL RR =>
          have hRnot : ¬ inCavity H[a]! H[b]! H[c]! p := hRcav
          have hgap := (gap_child_inCavity_of_root hj hH' hv_orig ⟨hlocL, hlocR, hlL, hlR⟩ hroot).2
          refine ⟨fun h1 ↦ (hside_child (.tri a b c RL RR) m' r hvR hlR ⟨by omega,
            Or.inl h1⟩ hRnot hcm_self hcr_self).1 h1,
            fun h2 ↦ (hside_child (.tri a b c RL RR) m' r hvR hlR ⟨by omega, Or.inr h2⟩
              hRnot hcm_self hcr_self).2 h2,
            fun h3 ↦ (hRnot (hgap h3)).elim⟩
    have hLres := hL_eval (by omega)
    have hRres := hR_eval (by omega)
    simp only [collectGapBoundary_tri, hroot_b, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · intro hrj
      obtain ⟨hLr, hLl, hLb⟩ := hLres.1 (by omega)
      obtain ⟨hRr, hRl, hRb⟩ := hRres.1 hrj
      have hshm_le : shiftIdx j m' ≤ shiftIdx j r := by simp [shiftIdx_eq]; split_ifs <;> omega
      refine ⟨by simp [hLr, hRr], combChainValid_append hLl hRl hLb hshm_le, fun e he ↦ ?_⟩
      rcases List.mem_append.mp he with h1 | h2
      · exact (hLb e h1).trans hshm_le
      · exact hRb e h2
    · intro hjl
      obtain ⟨hLl, hLr, hLb⟩ := hLres.2.1 hjl
      obtain ⟨hRl, hRr, hRb⟩ := hRres.2.1 (by omega)
      have hshm_le : shiftIdx j m' ≤ shiftIdx j r := by simp [shiftIdx_eq]; split_ifs <;> omega
      refine ⟨by simp [hLl, hRl], combChainValid_append hLr hRr hLb hshm_le, fun e he ↦ ?_⟩
      rcases List.mem_append.mp he with h1 | h2
      · exact (hLb e h1).trans hshm_le
      · exact hRb e h2
    · intro ⟨hlj, hjr⟩
      by_cases hjm : j < m'
      · obtain ⟨hLl, hLr, hLbL, hLbR⟩ := hLres.2.2 ⟨hlj, by omega⟩
        obtain ⟨hRl, hRr, hRb⟩ := hRres.2.1 (by omega)
        have hshm_le : shiftIdx j m' ≤ shiftIdx j r := by simp [shiftIdx_eq]; split_ifs <;> omega
        refine ⟨by simpa [hRl] using hLl, combChainValid_append hLr hRr hLbR hshm_le,
          by simpa [hRl] using hLbL, fun e he ↦ ?_⟩
        rcases List.mem_append.mp he with h1 | h2
        · exact (hLbR e h1).trans hshm_le
        · exact hRb e h2
      · obtain ⟨hLr, hLl, hLb⟩ := hLres.1 (by omega)
        obtain ⟨hRl, hRr, hRbL, hRbR⟩ := hRres.2.2 ⟨by omega, hjr⟩
        have hshm_le : shiftIdx j m' ≤ j := by simp [shiftIdx_eq]; split_ifs <;> omega
        refine ⟨combChainValid_append hLl hRl hLb hshm_le, by simpa [hLr] using hRr,
          fun e he ↦ ?_, by simpa [hLr] using hRbR⟩
        rcases List.mem_append.mp he with h1 | h2
        · exact (hLb e h1).trans hshm_le
        · exact hRbL e h2

/-- **Exact Bowyer–Watson Single-Point Insertion Specification**:
Inserting `p` at gap `j` into a valid `LocallyConvex` `ArcTri` `t` on `H` produces a valid
`LocallyConvex` `ArcTri` on `insertPointArr H j p`. -/
theorem insertGapArcTri_spec {H : Array Point2D} {j : ℕ} {p : Point2D}
    (hj : j + 1 < H.size) (hH' : IsLowerLeftConvexChain (insertPointArr H j p).toList)
    {tFull : ArcTri} (hvtFull : tFull.Valid H.size 0 (H.size - 1))
    (hlcFull : tFull.LocallyConvex H) :
    ∀ (t : ArcTri) (l r : ℕ), t.Valid H.size l r → t.LocallyConvex H →
      (∀ a b c, t.HasTri a b c → tFull.HasTri a b c) →
      l ≤ j → j + 1 ≤ r →
      (insertGapArcTri H p j t).Valid (H.size + 1) (shiftIdx j l) (shiftIdx j r) ∧
      (insertGapArcTri H p j t).LocallyConvex (insertPointArr H j p) ∧
      (match insertGapArcTri H p j t with
        | .edge _ _ => False
        | .tri _ mNew _ _ _ =>
            mNew = j + 1 ∨
            (∃ mOrig, mNew = shiftIdx j mOrig ∧ t.HasTri l mOrig r ∧
              ¬ inCavity H[l]! H[mOrig]! H[r]! p)) := by
  have hH := isLowerLeftConvexChain_of_insertPointArr hj hH'
  have hp_eq : (insertPointArr H j p)[j + 1]! = p := insertPointArr_mid H j p (by omega)
  have hmap_eq : ∀ k, k < H.size → (insertPointArr H j p)[shiftIdx j k]! = H[k]! :=
    fun k hk ↦ insertPointArr_shiftIdx H j k p hk
  have hmap_lt : ∀ k, k < H.size → shiftIdx j k < (insertPointArr H j p).size := by
    intro k hk; rw [insertPointArr_size]; simp only [shiftIdx_eq]; split_ifs <;> omega
  have hmap_mono : ∀ a b, a < b → b < H.size → shiftIdx j a < shiftIdx j b := by
    intro a b hab _; simp only [shiftIdx_eq]; split_ifs <;> omega
  have hc_fresh : ∀ k, k < H.size → shiftIdx j k ≠ j + 1 := by
    intro k _; simp only [shiftIdx_eq]; split_ifs <;> omega
  have hc_prev : ∃ k, k < H.size ∧ shiftIdx j k = j + 1 - 1 :=
    ⟨j, by omega, by simp [shiftIdx_eq]⟩
  intro t
  induction t with
  | edge l' r' =>
    intro l r hv _ _ hlj hjr
    rcases hv with ⟨hl, hr, h1, hrk⟩; subst l'; subst r'; subst r
    have heq : l = j := by omega
    subst heq
    simp only [insertGapArcTri_edge, ↓reduceIte, shiftIdx_eq, le_refl,
      show ¬(l + 1 ≤ l) by omega]
    exact ⟨⟨rfl, rfl, by omega, by omega, by omega,
      ⟨rfl, rfl, rfl, by omega⟩, ⟨rfl, rfl, rfl, by omega⟩⟩,
      ⟨trivial, trivial, trivial, trivial⟩, Or.inl trivial⟩
  | tri l' m' r' L R ihL ihR =>
    intro l r hv hloc hsub hlj hjr
    have hv0 := hv
    rcases hv with ⟨hl, hr, hlm, hmr, hrk, hvL, hvR⟩; subst l'; subst r'
    rcases hloc with ⟨hlocL, hlocR, hlL, hlR⟩
    simp only [insertGapArcTri_tri]
    by_cases hcav : inCavity H[l]! H[m']! H[r]! p
    · have hb : (!lexPosBool (orient3D H[l]! H[m']! H[r]! p)) = true := by
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lexPosBool_eq_true]
        exact hcav
      simp only [hb, ↓reduceIte]
      have htri_self : tFull.HasTri l m' r := hsub l m' r (Or.inl ⟨rfl, rfl, rfl⟩)
      have hcol := collectGapBoundary_spec hj hH' hvtFull (.tri l m' r L R) l r hv0
        ⟨hlocL, hlocR, hlL, hlR⟩ hsub hcav
        ⟨l, m', r, htri_self, hcav, Or.inl rfl⟩ ⟨l, m', r, htri_self, hcav, Or.inr (Or.inr rfl)⟩
      set lr := collectGapBoundary H p j (.tri l m' r L R)
      obtain ⟨hLch0, hRch0, _, _⟩ := hcol.2.2 ⟨hlj, hjr⟩
      have hLch : CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j)
          lr.1 (shiftIdx j l) j := hLch0
      have hRch : CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j)
          lr.2 (j + 2) (shiftIdx j r) := hRch0
      have hLcomb := buildLeftComb_valid_lc hH hH' hvtFull hlcFull (by omega)
        (by rw [insertPointArr_size]; omega) hmap_eq hmap_lt hmap_mono hc_fresh hc_prev hLch
      have hRcomb := buildRightComb_valid_lc hH hH' hvtFull hlcFull
        (by rw [insertPointArr_size]; omega) hmap_eq hmap_lt hmap_mono hc_fresh
        (by rw [insertPointArr_size]; simp only [shiftIdx_eq]; split_ifs <;> omega) hRch
      have hshl_lt : shiftIdx j l < j + 1 := by simp only [shiftIdx_eq]; split_ifs; omega
      have hshr_gt : j + 1 < shiftIdx j r := by simp only [shiftIdx_eq]; split_ifs <;> omega
      have hshr_lt : shiftIdx j r < H.size + 1 := by simp only [shiftIdx_eq]; split_ifs <;> omega
      refine ⟨⟨rfl, rfl, hshl_lt, hshr_gt, hshr_lt,
        by rw [← insertPointArr_size H j p]; exact hLcomb.1,
        by rw [← insertPointArr_size H j p]; exact hRcomb.1⟩,
        ⟨?_, ?_, hLcomb.2.1, hRcomb.2.1⟩, Or.inl trivial⟩
      · -- Local convexity of root `(shiftIdx j l, j+1, shiftIdx j r)` against `buildLeftComb`:
        cases hls : lr.1 with
        | nil => simp only [buildLeftComb_nil]
        | cons hd tl =>
          rcases hd with ⟨a, b, sub⟩
          simp only [buildLeftComb_cons]
          rw [hls] at hLch
          rcases hLch with ⟨rfl, hab, hbj, _, _, _, hca, hcb, _⟩
          obtain ⟨ta, tb, tc, htri, hcav_a, hamem⟩ := hca
          obtain ⟨ta2, tb2, tc2, htri2, _, hbmem⟩ := hcb
          have hb_inv : ∃ kb, kb < H.size ∧ shiftIdx j kb = b := by
            have hb2 := ArcTri.hasTri_bounds hvtFull htri2
            rcases hbmem with h | h | h <;> exact ⟨_, by omega, h⟩
          have hr_inv : ∃ kr, kr < H.size ∧ shiftIdx j kr = shiftIdx j r := ⟨r, hrk, rfl⟩
          have hrad := radial_convex_from_cav_tri hH hH' hvtFull hlcFull
            (by rw [insertPointArr_size]; omega) hmap_eq hmap_lt hmap_mono hc_fresh
            htri hcav_a hr_inv hb_inv hamem
            (Or.inr (Or.inl ⟨hab, by omega, hshr_gt⟩))
          have hperm : orient3D (insertPointArr H j p)[shiftIdx j l]!
              (insertPointArr H j p)[j + 1]! (insertPointArr H j p)[shiftIdx j r]!
              (insertPointArr H j p)[b]! =
            orient3D (insertPointArr H j p)[shiftIdx j r]! (insertPointArr H j p)[shiftIdx j l]!
              (insertPointArr H j p)[j + 1]! (insertPointArr H j p)[b]! := by
            simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
          rwa [hperm]
      · -- Local convexity of root `(shiftIdx j l, j+1, shiftIdx j r)` against `buildRightComb`:
        cases hrs : lr.2.reverse with
        | nil => simp only [buildRightComb_eq, hrs, buildRightCombRev_nil]
        | cons hd tl =>
          rcases hd with ⟨a, b, sub⟩
          simp only [buildRightComb_eq, hrs, buildRightCombRev_cons]
          have hrev : lr.2 = tl.reverse ++ [(a, b, sub)] := by
            have := congrArg List.reverse hrs
            simpa using this
          rw [hrev] at hRch
          -- Extract the last element's invariants from `CombChainValid` on `tl.reverse ++ [(a, b,
          -- sub)]`:
          have hlast : ∀ {ys : List (ℕ × ℕ × ArcTri)} {lo hi : ℕ},
              CombChainValid H (insertPointArr H j p) tFull (j + 1) (shiftIdx j)
                (ys ++ [(a, b, sub)]) lo hi →
              b = hi ∧ a < b ∧ lo ≤ a ∧
              (∃ ta tb tc, tFull.HasTri ta tb tc ∧
                inCavity H[ta]! H[tb]! H[tc]! (insertPointArr H j p)[j + 1]! ∧
                (shiftIdx j ta = a ∨ shiftIdx j tb = a ∨ shiftIdx j tc = a)) ∧
              (∃ ta tb tc, tFull.HasTri ta tb tc ∧
                inCavity H[ta]! H[tb]! H[tc]! (insertPointArr H j p)[j + 1]! ∧
                (shiftIdx j ta = b ∨ shiftIdx j tb = b ∨ shiftIdx j tc = b)) := by
            intro ys
            induction ys with
            | nil =>
              intro lo hi h; rcases h with ⟨rfl, hab, _, _, _, _, hca, hcb, rfl⟩
              exact ⟨rfl, hab, le_rfl, hca, hcb⟩
            | cons x rest ihr =>
              rcases x with ⟨u, v, s⟩
              intro lo hi h; rcases h with ⟨rfl, huv, _, _, _, _, _, _, hrest⟩
              obtain ⟨rfl, hab, hva, hca, hcb⟩ := ihr hrest
              exact ⟨rfl, hab, by omega, hca, hcb⟩
          obtain ⟨rfl, hab, hja, hca, hcb⟩ := hlast hRch
          obtain ⟨ta, tb, tc, htri, hcav_b, hbmem⟩ := hcb
          obtain ⟨ta1, tb1, tc1, htri1, _, hamem⟩ := hca
          have ha_inv : ∃ ka, ka < H.size ∧ shiftIdx j ka = a := by
            have hb1 := ArcTri.hasTri_bounds hvtFull htri1
            rcases hamem with h | h | h <;> exact ⟨_, by omega, h⟩
          have hl_inv : ∃ kl, kl < H.size ∧ shiftIdx j kl = shiftIdx j l := ⟨l, by omega, rfl⟩
          have hrad := radial_convex_from_cav_tri hH hH' hvtFull hlcFull
            (by rw [insertPointArr_size]; omega) hmap_eq hmap_lt hmap_mono hc_fresh
            htri hcav_b ha_inv hl_inv hbmem
            (Or.inr (Or.inr (Or.inl ⟨hshl_lt, by omega, hab⟩)))
          have hperm : orient3D (insertPointArr H j p)[shiftIdx j l]!
              (insertPointArr H j p)[j + 1]! (insertPointArr H j p)[shiftIdx j r]!
              (insertPointArr H j p)[a]! =
            orient3D (insertPointArr H j p)[a]! (insertPointArr H j p)[shiftIdx j r]!
              (insertPointArr H j p)[j + 1]! (insertPointArr H j p)[shiftIdx j l]! := by
            simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
          rwa [hperm]
    · have hb : (!lexPosBool (orient3D H[l]! H[m']! H[r]! p)) = false := by
        simp [lexPosBool_eq_true, show lexPos (orient3D H[l]! H[m']! H[r]! p) by
          simpa [inCavity_iff] using hcav]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hpos_root : lexPos (orient3D H[l]! H[m']! H[r]! p) := by simpa [inCavity_iff] using hcav
      by_cases hjm : j < m'
      · simp only [hjm, ↓reduceIte]
        have hLrec := ihL l m' hvL hlL (fun a b c h ↦ hsub a b c (Or.inr (Or.inl h))) hlj (by omega)
        have hRsh := shiftArcTri_valid_lc (p := p) hj hvR hlR (Or.inr (by omega))
        refine ⟨⟨rfl, rfl, hmap_mono l m' hlm (by omega), hmap_mono m' r hmr hrk,
          by rw [← insertPointArr_size H j p]; exact hmap_lt r hrk, hLrec.1, hRsh.1⟩,
          ⟨?_, ?_, hLrec.2.1, hRsh.2⟩,
          Or.inr ⟨m', rfl, Or.inl ⟨rfl, rfl, rfl⟩, hcav⟩⟩
        · cases hLt : insertGapArcTri H p j L with
          | edge _ _ => trivial
          | tri aNew mNew bNew _ _ =>
            dsimp only
            have hinfo := hLrec.2.2; rw [hLt] at hinfo
            rcases hinfo with rfl | ⟨mOrig, rfl, htriL, _⟩
            · rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk, hp_eq]
              exact hpos_root
            · cases L with
              | edge _ _ => exact htriL.elim
              | tri lL mL rL LL LR =>
                rcases hvL with ⟨hlL', hrL', hlmL, hmLm, _, hvLL, hvLR⟩; subst lL; subst rL
                have hmEq : mOrig = mL := by
                  rcases htriL with ⟨_, rfl, _⟩ | hL1 | hR1
                  · rfl
                  · have := ArcTri.hasTri_bounds hvLL hL1; omega
                  · have := ArcTri.hasTri_bounds hvLR hR1; omega
                subst mOrig
                rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk,
                  hmap_eq mL (by omega)]
                exact hlocL
        · cases R with
          | edge _ _ => trivial
          | tri lR mR rR _ _ =>
            rcases hvR with ⟨hlR', hrR', hlmR, hmRr, _, _, _⟩; subst lR; subst rR
            simp only [shiftArcTri_tri]
            rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk, hmap_eq mR (by omega)]
            exact hlocR
      · simp only [hjm, ↓reduceIte]
        have hLsh := shiftArcTri_valid_lc (p := p) hj hvL hlL (Or.inl (by omega))
        have hRrec := ihR m' r hvR hlR (fun a b c h ↦ hsub a b c (Or.inr (Or.inr h))) (by omega) hjr
        refine ⟨⟨rfl, rfl, hmap_mono l m' hlm (by omega), hmap_mono m' r hmr hrk,
          by rw [← insertPointArr_size H j p]; exact hmap_lt r hrk, hLsh.1, hRrec.1⟩,
          ⟨?_, ?_, hLsh.2, hRrec.2.1⟩,
          Or.inr ⟨m', rfl, Or.inl ⟨rfl, rfl, rfl⟩, hcav⟩⟩
        · cases L with
          | edge _ _ => trivial
          | tri lL mL rL _ _ =>
            rcases hvL with ⟨hlL', hrL', hlmL, hmLm, _, _, _⟩; subst lL; subst rL
            simp only [shiftArcTri_tri]
            rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk, hmap_eq mL (by omega)]
            exact hlocL
        · cases hRt : insertGapArcTri H p j R with
          | edge _ _ => trivial
          | tri aNew mNew bNew _ _ =>
            dsimp only
            have hinfo := hRrec.2.2; rw [hRt] at hinfo
            rcases hinfo with rfl | ⟨mOrig, rfl, htriR, _⟩
            · rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk, hp_eq]
              exact hpos_root
            · cases R with
              | edge _ _ => exact htriR.elim
              | tri lR mR rR RL RR =>
                rcases hvR with ⟨hlR', hrR', hlmR, hmRr, _, hvRL, hvRR⟩; subst lR; subst rR
                have hmEq : mOrig = mR := by
                  rcases htriR with ⟨_, rfl, _⟩ | hL1 | hR1
                  · rfl
                  · have := ArcTri.hasTri_bounds hvRL hL1; omega
                  · have := ArcTri.hasTri_bounds hvRR hR1; omega
                subst mOrig
                rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk,
                  hmap_eq mR (by omega)]
                exact hlocR

theorem collectGapBoundaryM_eq (H : Array Point2D) (p : Point2D) (j : ℕ) (t : ArcTri) :
    (collectGapBoundaryM H p j t).ret = collectGapBoundary H p j t ∧
    (collectGapBoundaryM H p j t).time ≤ 2 * t.numTris + 1 := by
  induction t with
  | edge l r =>
    simp only [collectGapBoundaryM_edge, collectGapBoundary_edge, ArcTri.numTris_edge]
    split_ifs <;> simp
  | tri l m r L R ihL ihR =>
    simp only [collectGapBoundaryM_tri, collectGapBoundary_tri, ArcTri.numTris_tri]
    split_ifs
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure,
        add_zero, ihL.1, ihR.1]
      exact ⟨trivial, by omega⟩
    · simp
    · simp

theorem insertGapArcTriM_eq (H : Array Point2D) (p : Point2D) (j : ℕ) (t : ArcTri) :
    (insertGapArcTriM H p j t).ret = insertGapArcTri H p j t ∧
    (insertGapArcTriM H p j t).time ≤ 2 * t.numTris + 2 := by
  induction t with
  | edge l r =>
    simp only [insertGapArcTriM_edge, insertGapArcTri_edge, ArcTri.numTris_edge]
    split_ifs <;> simp
  | tri l m r L R ihL ihR =>
    simp only [insertGapArcTriM_tri, insertGapArcTri_tri, ArcTri.numTris_tri]
    split_ifs
    · have hc := collectGapBoundaryM_eq H p j (.tri l m r L R)
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure,
        add_zero, hc.1, ArcTri.numTris_tri] at hc ⊢
      exact ⟨trivial, by omega⟩
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure,
        add_zero, ihL.1]
      exact ⟨trivial, by omega⟩
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure,
        add_zero, ihR.1]
      exact ⟨trivial, by omega⟩

/-- Helper array: `[H[0], ..., H[k-2], H[n-1]]` of size `k` (`2 ≤ k ≤ H.size`). -/
@[expose] def basePrefixArr (H : Array Point2D) (k : ℕ) : Array Point2D :=
  Array.ofFn fun i : Fin k ↦ if i.1 + 1 < k then H[i.1]! else H[H.size - 1]!

/-- Incremental loop inserting `H[1], H[2], ..., H[n-2]` into `#[H[0], H[n-1]]`. -/
noncomputable def buildBaseLoopM (H : Array Point2D) : ℕ → ArcTri → TimeM ℕ ArcTri
  | 0, t => pure t
  | s + 1, t => do
    let k := H.size - 1 - s
    let t' ← insertGapArcTriM (basePrefixArr H k) H[k - 1]! (k - 2) t
    buildBaseLoopM H s t'

/-- Deterministic `O(n²)` base-case builder of the perturbed lower-hull triangulation `ArcTri`
for any convex chain `H` (`2 ≤ H.size`). -/
noncomputable def buildBaseHullM (H : Array Point2D) : TimeM ℕ ArcTri :=
  buildBaseLoopM H (H.size - 2) (.edge 0 1)

private theorem basePrefixArr_insert (H : Array Point2D) (k : ℕ) (hk2 : 2 ≤ k)
    (_hk : k < H.size) :
    insertPointArr (basePrefixArr H k) (k - 2) H[k - 1]! = basePrefixArr H (k + 1) := by
  apply Array.ext
  · simp [insertPointArr_size, basePrefixArr]
  · intro i hi1 hi2
    simp only [insertPointArr_eq, basePrefixArr, Array.getElem_ofFn]
    have hks : k - 2 + 1 = k - 1 := by omega
    by_cases h1 : i ≤ k - 2
    · have h1a : i < k := by omega
      have h1b : i + 1 < k := by omega
      have h1c : i + 1 < k + 1 := by omega
      simp [h1, h1a, h1b, h1c]
    · by_cases h2 : i = k - 2 + 1
      · simp [h2, hks, show k - 1 < k by omega]
      · have h3 : i = k := by simp [basePrefixArr] at hi2; omega
        have h3a : ¬ (i + 1 < k + 1) := by omega
        have h3b : ¬ (i - 1 + 1 < k) := by omega
        have h3c : i - 1 < k := by omega
        simp [h1, h2, h3a, h3b, h3c]

private theorem basePrefixArr_full (H : Array Point2D) (h2 : 2 ≤ H.size) :
    basePrefixArr H H.size = H := by
  apply Array.ext (by simp [basePrefixArr])
  intro i hi1 hi2
  simp only [basePrefixArr, Array.getElem_ofFn]
  split_ifs with h
  · exact getElem!_pos H i hi2
  · have : i = H.size - 1 := by omega
    subst this; exact getElem!_pos H (H.size - 1) hi2

private theorem basePrefixArr_chain {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    (k : ℕ) (hk2 : 2 ≤ k) (hk : k ≤ H.size) :
    IsLowerLeftConvexChain (basePrefixArr H k).toList := by
  let idx : Array ℕ := Array.ofFn fun i : Fin k ↦ if i.1 + 1 < k then i.1 else H.size - 1
  have hsub := isLowerLeftConvexChain_of_strictMono hH
    (idx := idx)
    (fun a b ha hb hab ↦ by
      simp only [idx, Array.size_ofFn] at ha hb
      simp only [idx, Array.getElem_ofFn]; split_ifs <;> omega)
    (fun a ha ↦ by
      simp only [idx, Array.size_ofFn] at ha
      simp only [idx, Array.getElem_ofFn]; split_ifs <;> omega)
  have heq : (idx.map (fun m ↦ H[m]!)).toList = (basePrefixArr H k).toList := by
    apply List.ext_getElem (by simp [idx, basePrefixArr])
    intro i hi1 hi2
    simp only [Array.toList_map, List.getElem_map, Array.getElem_toList, idx, basePrefixArr,
      Array.getElem_ofFn]
    split_ifs <;> rfl
  rwa [heq] at hsub

/-- Specification of `buildBaseHullM`: returns a valid `LocallyConvex` `ArcTri` on `H` in
`≤ 2 * H.size * H.size` ticks. -/
theorem buildBaseHullM_spec {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    (hH2 : 2 ≤ H.size) :
    (buildBaseHullM H).ret.Valid H.size 0 (H.size - 1) ∧
    (buildBaseHullM H).ret.LocallyConvex H ∧
    (buildBaseHullM H).time ≤ 2 * H.size * H.size := by
  have hloop : ∀ (s : ℕ) (t : ArcTri), s ≤ H.size - 2 →
      t.Valid (H.size - s) 0 (H.size - s - 1) → t.LocallyConvex (basePrefixArr H (H.size - s)) →
      (buildBaseLoopM H s t).ret.Valid H.size 0 (H.size - 1) ∧
      (buildBaseLoopM H s t).ret.LocallyConvex H ∧
      (buildBaseLoopM H s t).time ≤ 2 * s * H.size := by
    intro s
    induction s with
    | zero =>
      intro t _ hv hlc
      have hk : H.size - 0 = H.size := by omega
      simp only [buildBaseLoopM, TimeM.ret_pure, TimeM.time_pure]
      rw [hk] at hv hlc
      rw [basePrefixArr_full H hH2] at hlc
      exact ⟨hv, hlc, Nat.zero_le _⟩
    | succ s ih =>
      intro t hs hv hlc
      set k := H.size - (s + 1)
      have hk2 : 2 ≤ k := by omega
      have hk_lt : k < H.size := by omega
      have hkeq : H.size - 1 - s = k := by omega
      have hArr : insertPointArr (basePrefixArr H k) (k - 2) H[k - 1]! =
          basePrefixArr H (k + 1) := basePrefixArr_insert H k hk2 hk_lt
      have hch' : IsLowerLeftConvexChain
          (insertPointArr (basePrefixArr H k) (k - 2) H[k - 1]!).toList := by
        rw [hArr]; exact basePrefixArr_chain hH (k + 1) (by omega) (by omega)
      have hsz_eq : (basePrefixArr H k).size = k := by simp [basePrefixArr]
      have hstep := insertGapArcTri_spec (H := basePrefixArr H k) (j := k - 2) (p := H[k - 1]!)
        (by omega) hch' (by rw [hsz_eq]; exact hv) hlc t 0 (k - 1)
        (by rw [hsz_eq]; exact hv) hlc (fun _ _ _ h ↦ h) (by omega) (by omega)
      have hm := insertGapArcTriM_eq (basePrefixArr H k) H[k - 1]! (k - 2) t
      have hsh0 : shiftIdx (k - 2) 0 = 0 := by simp [shiftIdx_eq]
      have hsh1 : shiftIdx (k - 2) (k - 1) = k := by simp only [shiftIdx_eq]; split_ifs <;> omega
      have hnt : t.numTris = k - 2 := by have := t.numTris_eq hv; omega
      have htv' : (insertGapArcTriM (basePrefixArr H k) H[k - 1]! (k - 2) t).ret.Valid
          (H.size - s) 0 (H.size - s - 1) := by
        rw [hm.1, show H.size - s = (basePrefixArr H k).size + 1 by omega,
          show (basePrefixArr H k).size + 1 - 1 = shiftIdx (k - 2) (k - 1) by omega, ← hsh0]
        exact hstep.1
      have htlc' : (insertGapArcTriM (basePrefixArr H k) H[k - 1]! (k - 2) t).ret.LocallyConvex
          (basePrefixArr H (H.size - s)) := by
        rw [hm.1, show H.size - s = k + 1 by omega, ← hArr]
        exact hstep.2.1
      have hrec := ih _ (by omega) htv' htlc'
      simp only [buildBaseLoopM, hkeq, TimeM.ret_bind, TimeM.time_bind]
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      have h1 := hm.2; have h2 := hrec.2.2
      have hmul : 2 * (s + 1) * H.size = 2 * s * H.size + 2 * H.size := by ring
      omega
  have hbase := hloop (H.size - 2) (.edge 0 1) le_rfl
    ⟨rfl, by omega, by omega, by omega⟩ trivial
  refine ⟨hbase.1, hbase.2.1, ?_⟩
  have hle : H.size - 2 ≤ H.size := by omega
  calc (buildBaseHullM H).time ≤ 2 * (H.size - 2) * H.size := hbase.2.2
    _ ≤ 2 * H.size * H.size := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)

/-- **Existence of the Perturbed Lower-Hull Triangulation**:
Every lower-left convex chain `H` of length `≥ 2` admits a valid locally convex `ArcTri`. -/
theorem exists_arcTri_locallyConvex {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    (hH2 : 2 ≤ H.size) :
    ∃ t : ArcTri, t.Valid H.size 0 (H.size - 1) ∧ t.LocallyConvex H :=
  ⟨(buildBaseHullM H).ret, (buildBaseHullM_spec hH hH2).1, (buildBaseHullM_spec hH hH2).2.1⟩

/-- **Uniqueness of the Perturbed Lower-Hull Triangulation**:
Any two valid locally convex `ArcTri`s on the same lower-left convex chain `H` are identical. -/
theorem arcTri_unique_of_locallyConvex {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {t₁ t₂ : ArcTri} (hv₁ : t₁.Valid H.size 0 (H.size - 1)) (hlc₁ : t₁.LocallyConvex H)
    (hv₂ : t₂.Valid H.size 0 (H.size - 1)) (hlc₂ : t₂.LocallyConvex H) :
    t₁ = t₂ := by
  suffices aux : ∀ (d : ℕ) (s₁ s₂ : ArcTri) (l r : ℕ), r - l ≤ d →
      s₁.Valid H.size l r → s₂.Valid H.size l r →
      (∀ a b c, s₁.HasTri a b c → t₁.HasTri a b c) →
      (∀ a b c, s₂.HasTri a b c → t₂.HasTri a b c) → s₁ = s₂ from
    aux (H.size - 1) t₁ t₂ 0 (H.size - 1) (by omega) hv₁ hv₂
      (fun _ _ _ h ↦ h) (fun _ _ _ h ↦ h)
  intro d
  induction d with
  | zero =>
    intro s₁ s₂ l r hle hv1 _ _ _
    cases s₁ with
    | edge _ _ => rcases hv1 with ⟨_, _, h1, _⟩; omega
    | tri _ _ _ _ _ => rcases hv1 with ⟨_, _, h1, h2, _, _, _⟩; omega
  | succ d ih =>
    intro s₁ s₂ l r hle hv1 hv2 hsub1 hsub2
    cases s₁ with
    | edge l1 r1 =>
      rcases hv1 with ⟨rfl, rfl, h1, _⟩
      cases s₂ with
      | edge l2 r2 => rcases hv2 with ⟨rfl, rfl, _, _⟩; rfl
      | tri _ _ _ _ _ => rcases hv2 with ⟨_, _, ha, hb, _, _, _⟩; omega
    | tri l1 m1 r1 L1 R1 =>
      rcases hv1 with ⟨hl1, hr1, hlm1, hm1r, hrk, hvL1, hvR1⟩; subst l1; subst r1
      cases s₂ with
      | edge _ _ => rcases hv2 with ⟨_, _, h1, _⟩; omega
      | tri l2 m2 r2 L2 R2 =>
        rcases hv2 with ⟨hl2, hr2, hlm2, hm2r, _, hvL2, hvR2⟩; subst l2; subst r2
        have hm_eq : m1 = m2 := by
          by_contra hne
          have h1 := ArcTri.globalConvex hH hv₁ hlc₁ (hsub1 l m1 r (Or.inl ⟨rfl, rfl, rfl⟩))
            (v := m2) (by omega) (by omega) (by omega) (by omega)
          have h2 := ArcTri.globalConvex hH hv₂ hlc₂ (hsub2 l m2 r (Or.inl ⟨rfl, rfl, rfl⟩))
            (v := m1) (by omega) (by omega) (by omega) (by omega)
          have hneg : orient3D H[l]! H[m2]! H[r]! H[m1]! =
              (-(orient3D H[l]! H[m1]! H[r]! H[m2]!).1,
                -(orient3D H[l]! H[m1]! H[r]! H[m2]!).2) := by
            simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
          rw [hneg] at h2
          rcases h1 with a | ⟨a, b⟩ <;> rcases h2 with c | ⟨c, e⟩ <;> linarith
        subst hm_eq
        congr 1
        · exact ih L1 L2 l m1 (by omega) hvL1 hvL2
            (fun a b c h ↦ hsub1 a b c (Or.inr (Or.inl h)))
            (fun a b c h ↦ hsub2 a b c (Or.inr (Or.inl h)))
        · exact ih R1 R2 m1 r (by omega) hvR1 hvR2
            (fun a b c h ↦ hsub1 a b c (Or.inr (Or.inr h)))
            (fun a b c h ↦ hsub2 a b c (Or.inr (Or.inr h)))

end

end Papers.arxiv_2007_08123

