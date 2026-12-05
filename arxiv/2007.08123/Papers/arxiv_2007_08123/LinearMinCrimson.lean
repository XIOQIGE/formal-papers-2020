module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinPart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic `O(n)` Simultaneous Crimson Insertion into `T_B`

This module performs simultaneous single-DFS insertion of all selected Crimson vertices `C`
into the Blue lower-hull triangulation `T_B` (handling both Fast Path A empty cavities and
Path B pairwise-disjoint extended cavities `M(g)`), assembling the full `O(n)` step
`selectAndInsertCrimsonM`.

## Main definitions
* `insertEmptyDfsM`: Fast Path A single-DFS ear attachment.
* `insertCrimsonDfsM`, `collectCrimBndDfsM`: Path B single-DFS simultaneous cavity replacement.
* `CrimsonStep`, `selectAndInsertCrimsonM`: full `O(n)` Crimson selection + insertion step.

## Main results
* `selectAndInsertCrimsonM_spec`: `O(n)` tick bound (`≤ 1600 * H.size`), exact partition
  `P₁ ⊔ G = {0, ..., n - 1}`, isolated Green vertices (`g - 1, g + 1 ∈ P₁`), valid locally-convex
  `T_P1` on `H_P1`, and constant-fraction progress `960 * (|B| + |G|) ≤ 959 * n`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Fast Path A ear attachment (`insertEmptyDfsM`) -/

/-- Fast Path A: simultaneously attach all empty-cavity Crimson ears in one DFS (`O(|B|)` ticks). -/
def insertEmptyDfsM (shiftB : Array ℕ) (gapCrimIdx : Array (Option ℕ)) :
    ArcTri → TimeM ℕ ArcTri
  | .edge l r => do
      TimeM.tick 1
      match gapCrimIdx[l]! with
      | none => pure (.edge shiftB[l]! shiftB[r]!)
      | some cIdx =>
          pure (.tri shiftB[l]! cIdx shiftB[r]! (.edge shiftB[l]! cIdx) (.edge cIdx shiftB[r]!))
  | .tri l m r L R => do
      TimeM.tick 1
      let L' ← insertEmptyDfsM shiftB gapCrimIdx L
      let R' ← insertEmptyDfsM shiftB gapCrimIdx R
      pure (.tri shiftB[l]! shiftB[m]! shiftB[r]! L' R')

private theorem insertEmptyDfsM_spec {H_B H_P1 : Array Point2D} {shiftB : Array ℕ}
    {gapCrimIdx : Array (Option ℕ)} {gapPt : ℕ → Point2D}
    (hmap_eq : ∀ k < H_B.size, H_P1[shiftB[k]!]! = H_B[k]!)
    (hmap_lt : ∀ k < H_B.size, shiftB[k]! < H_P1.size)
    (hmap_mono : ∀ a b, a < b → b < H_B.size → shiftB[a]! < shiftB[b]!)
    (hgap_spec : ∀ g, g + 1 < H_B.size →
      match gapCrimIdx[g]! with
      | none => shiftB[g + 1]! = shiftB[g]! + 1
      | some cIdx => cIdx = shiftB[g]! + 1 ∧ shiftB[g + 1]! = shiftB[g]! + 2 ∧
          H_P1[cIdx]! = gapPt g)
    {tFull : ArcTri}
    (hempty : ∀ g, g + 1 < H_B.size → (gapCrimIdx[g]!).isSome →
      ∀ a b c, tFull.HasTri a b c → ¬ inCavity H_B[a]! H_B[b]! H_B[c]! (gapPt g)) :
    ∀ (t : ArcTri) (l r : ℕ), t.Valid H_B.size l r → t.LocallyConvex H_B →
      (∀ a b c, t.HasTri a b c → tFull.HasTri a b c) →
      let res := (insertEmptyDfsM shiftB gapCrimIdx t).ret
      (insertEmptyDfsM shiftB gapCrimIdx t).time = 2 * t.numTris + 1 ∧
      res.Valid H_P1.size shiftB[l]! shiftB[r]! ∧
      res.LocallyConvex H_P1 ∧
      (match t with
       | .edge _ _ =>
           match gapCrimIdx[l]! with
           | none => res = .edge shiftB[l]! shiftB[r]!
           | some cIdx =>
               ∃ L' R', res = .tri shiftB[l]! cIdx shiftB[r]! L' R' ∧ H_P1[cIdx]! = gapPt l
       | .tri _ m _ _ _ =>
           ∃ L' R', res = .tri shiftB[l]! shiftB[m]! shiftB[r]! L' R') := by
  intro t
  induction t with
  | edge l' r' =>
    intro l r hv _ _
    rcases hv with ⟨hl, hr, h1, hrk⟩; subst l'; subst r'; subst r
    have hgs := hgap_spec l hrk
    have hlt_r := hmap_lt (l + 1) hrk
    simp only [insertEmptyDfsM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind,
      ArcTri.numTris_edge]
    cases hgc : gapCrimIdx[l]! with
    | none =>
      rw [hgc] at hgs
      simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
      exact ⟨trivial, ⟨rfl, rfl, hgs, hlt_r⟩, trivial, trivial⟩
    | some cIdx =>
      rw [hgc] at hgs
      simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
      exact ⟨trivial, ⟨rfl, rfl, by omega, by omega, hlt_r,
        ⟨rfl, rfl, by omega, by omega⟩, ⟨rfl, rfl, by omega, hlt_r⟩⟩,
        ⟨trivial, trivial, trivial, trivial⟩, ⟨_, _, rfl, hgs.2.2⟩⟩
  | tri l' m' r' L R ihL ihR =>
    intro l r hv hloc hsub
    rcases hv with ⟨hl, hr, hlm, hmr, hrk, hvL, hvR⟩; subst l'; subst r'
    rcases hloc with ⟨hlocL, hlocR, hlL, hlR⟩
    have hL := ihL l m' hvL hlL (fun a b c h ↦ hsub a b c (Or.inr (Or.inl h)))
    have hR := ihR m' r hvR hlR (fun a b c h ↦ hsub a b c (Or.inr (Or.inr h)))
    dsimp only at hL hR
    simp only [insertEmptyDfsM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, TimeM.ret_pure,
      TimeM.time_pure, add_zero, ArcTri.numTris_tri]
    refine ⟨by omega,
      ⟨rfl, rfl, hmap_mono l m' hlm (by omega), hmap_mono m' r hmr hrk, hmap_lt r hrk,
        hL.2.1, hR.2.1⟩,
      ⟨?_, ?_, hL.2.2.1, hR.2.2.1⟩, ⟨_, _, rfl⟩⟩
    · cases L with
      | edge lL rL =>
        rcases hvL with ⟨hlL', hrL', h1, _⟩; subst lL; subst rL
        cases hgc : gapCrimIdx[l]! with
        | none =>
          have heq := hL.2.2.2; rw [hgc] at heq; rw [heq]; trivial
        | some cIdx =>
          have heq := hL.2.2.2; rw [hgc] at heq
          obtain ⟨L', R', heq', hpt⟩ := heq; rw [heq']; dsimp only
          rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk, hpt]
          have hnc := hempty l (by omega) (by simp [hgc]) l m' r (hsub l m' r (Or.inl ⟨rfl, rfl,
            rfl⟩))
          simpa [inCavity_iff] using hnc
      | tri lL mL rL _ _ =>
        rcases hvL with ⟨hlL', hrL', hlmL, _, _, _, _⟩; subst lL; subst rL
        obtain ⟨L', R', heq⟩ := hL.2.2.2; rw [heq]; dsimp only
        rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk, hmap_eq mL (by omega)]
        exact hlocL
    · cases R with
      | edge lR rR =>
        rcases hvR with ⟨hlR', hrR', h1, _⟩; subst lR; subst rR
        cases hgc : gapCrimIdx[m']! with
        | none =>
          have heq := hR.2.2.2; rw [hgc] at heq; rw [heq]; trivial
        | some cIdx =>
          have heq := hR.2.2.2; rw [hgc] at heq
          obtain ⟨L', R', heq', hpt⟩ := heq; rw [heq']; dsimp only
          rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk, hpt]
          have hnc := hempty m' (by omega) (by simp [hgc]) l m' r (hsub l m' r (Or.inl ⟨rfl, rfl,
            rfl⟩))
          simpa [inCavity_iff] using hnc
      | tri lR mR rR _ _ =>
        rcases hvR with ⟨hlR', hrR', hlmR, _, _, _, _⟩; subst lR; subst rR
        obtain ⟨L', R', heq⟩ := hR.2.2.2; rw [heq]; dsimp only
        rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk, hmap_eq mR (by omega)]
        exact hlocR

/-! ### Section 2: Path B simultaneous cavity replacement (`insertCrimsonDfsM`) -/

mutual
/-- Path B: simultaneously replace every selected Crimson cavity `K(g)` in one DFS (`O(|B|)` ticks).
-/
noncomputable def insertCrimsonDfsM (H_B : Array Point2D) (gapPt : ℕ → Point2D)
    (shiftB : Array ℕ) (gapCrimIdx : Array (Option ℕ)) (rootMap : Array (Option ℕ)) :
    TagArcTri → TimeM ℕ ArcTri
  | .edge l r => do
      TimeM.tick 1
      pure (.edge shiftB[l]! shiftB[r]!)
  | .tri id l m r L R => do
      TimeM.tick 1
      match rootMap[id]! with
      | none =>
          let L' ← insertCrimsonDfsM H_B gapPt shiftB gapCrimIdx rootMap L
          let R' ← insertCrimsonDfsM H_B gapPt shiftB gapCrimIdx rootMap R
          pure (.tri shiftB[l]! shiftB[m]! shiftB[r]! L' R')
      | some g =>
          let cIdx := (gapCrimIdx[g]!).getD 0
          let p := gapPt g
          let (lL, rL) ← collectCrimBndDfsM H_B gapPt shiftB gapCrimIdx rootMap g cIdx p L
          let (lR, rR) ← collectCrimBndDfsM H_B gapPt shiftB gapCrimIdx rootMap g cIdx p R
          pure (.tri shiftB[l]! cIdx shiftB[r]!
            (buildLeftComb cIdx (lL ++ lR)) (buildRightComb cIdx (rL ++ rR)))

/-- Helper DFS traversing inside a selected cavity `K(g)` and invoking `insertCrimsonDfsM` on
every non-cavity boundary subtree. -/
noncomputable def collectCrimBndDfsM (H_B : Array Point2D) (gapPt : ℕ → Point2D)
    (shiftB : Array ℕ) (gapCrimIdx : Array (Option ℕ)) (rootMap : Array (Option ℕ))
    (g cIdx : ℕ) (p : Point2D) :
    TagArcTri → TimeM ℕ (List (ℕ × ℕ × ArcTri) × List (ℕ × ℕ × ArcTri))
  | .edge l r => do
      TimeM.tick 1
      if l = g then pure ([], [])
      else if r ≤ g then pure ([(shiftB[l]!, shiftB[r]!, .edge shiftB[l]! shiftB[r]!)], [])
      else pure ([], [(shiftB[l]!, shiftB[r]!, .edge shiftB[l]! shiftB[r]!)])
  | .tri _ l m r L R => do
      TimeM.tick 1
      if !lexPosBool (orient3D H_B[l]! H_B[m]! H_B[r]! p) then
        let (lL, rL) ← collectCrimBndDfsM H_B gapPt shiftB gapCrimIdx rootMap g cIdx p L
        let (lR, rR) ← collectCrimBndDfsM H_B gapPt shiftB gapCrimIdx rootMap g cIdx p R
        pure (lL ++ lR, rL ++ rR)
      else
        let L' ← insertCrimsonDfsM H_B gapPt shiftB gapCrimIdx rootMap L
        let R' ← insertCrimsonDfsM H_B gapPt shiftB gapCrimIdx rootMap R
        let sub := ArcTri.tri shiftB[l]! shiftB[m]! shiftB[r]! L' R'
        if r ≤ g then pure ([(shiftB[l]!, shiftB[r]!, sub)], [])
        else pure ([], [(shiftB[l]!, shiftB[r]!, sub)])
end

private theorem insertCrimsonDfsM_time (H_B : Array Point2D) (gapPt : ℕ → Point2D)
    (shiftB : Array ℕ) (gapCrimIdx : Array (Option ℕ)) (rootMap : Array (Option ℕ)) :
    ∀ (t : TagArcTri),
      (insertCrimsonDfsM H_B gapPt shiftB gapCrimIdx rootMap t).time = 2 * t.numTris + 1 ∧
      (∀ g cIdx p,
        (collectCrimBndDfsM H_B gapPt shiftB gapCrimIdx rootMap g cIdx p t).time =
          2 * t.numTris + 1) := by
  intro t
  induction t with
  | edge l r =>
    refine ⟨by simp [insertCrimsonDfsM, TagArcTri.numTris_edge],
      fun g cIdx p ↦ ?_⟩
    simp only [collectCrimBndDfsM, TimeM.time_bind, TimeM.time_tick, TagArcTri.numTris_edge]
    split_ifs <;> simp
  | tri id l m r L R ihL ihR =>
    refine ⟨?_, fun g cIdx p ↦ ?_⟩
    · simp only [insertCrimsonDfsM, TimeM.time_bind, TimeM.time_tick, TagArcTri.numTris_tri]
      cases rootMap[id]! with
      | none =>
        simp only [TimeM.time_bind, TimeM.time_pure, add_zero, ihL.1, ihR.1]; omega
      | some g =>
        simp only [TimeM.time_bind, TimeM.time_pure, add_zero, ihL.2, ihR.2]; omega
    · simp only [collectCrimBndDfsM, TimeM.time_bind, TimeM.time_tick, TagArcTri.numTris_tri]
      split_ifs
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, ihL.2, ihR.2]; omega
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, ihL.1, ihR.1]; omega
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, ihL.1, ihR.1]; omega

private theorem bndTriOf_of_hasTri {k : ℕ} :
    ∀ {u : ArcTri} {ul ur j a b c : ℕ}, u.Valid k ul ur →
      u.HasTri a b c → ((j = a ∧ b = a + 1) ∨ (j = b ∧ c = b + 1)) →
      u.bndTriOf j = some (a, b, c) := by
  intro u
  induction u with
  | edge _ _ => intro _ _ _ _ _ _ _ ht; exact ht.elim
  | tri ul' um ur' uL uR ihuL ihuR =>
    intro ul ur j a b c hvu htu hje
    rcases hvu with ⟨hl, hr, hum, hmr', _, hvuL, hvuR⟩; subst ul'; subst ur'
    rcases htu with ⟨rfl, rfl, rfl⟩ | htL | htR
    · rcases hje with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · rw [ArcTri.bndTriOf_tri]
        rw [ite_eq_left (by omega)]
        cases uL with
        | edge _ _ => rfl
        | tri _ _ _ _ _ => rcases hvuL with ⟨_, _, x, y, _⟩; omega
      · rw [ArcTri.bndTriOf_tri]
        rw [ite_eq_right (by omega)]
        cases uR with
        | edge _ _ => rfl
        | tri _ _ _ _ _ => rcases hvuR with ⟨_, _, x, y, _⟩; omega
    · have hbL := ArcTri.hasTri_bounds hvuL htL
      have hjm : j < um := by omega
      cases uL with
      | edge _ _ => exact htL.elim
      | tri _ _ _ _ _ =>
        simp only [ArcTri.bndTriOf_tri, hjm, ↓reduceIte]
        exact ihuL hvuL htL hje
    · have hbR := ArcTri.hasTri_bounds hvuR htR
      have hjm : ¬ j < um := by omega
      cases uR with
      | edge _ _ => exact htR.elim
      | tri _ _ _ _ _ =>
        simp only [ArcTri.bndTriOf_tri, hjm, ↓reduceIte]
        exact ihuR hvuR htR hje

private theorem combChain_combine {H_B H_P1 : Array Point2D} {T_B : ArcTri} {cIdx : ℕ}
    {f : ℕ → ℕ} {l m' r g : ℕ}
    (hlm : l < m') (hmr : m' < r) (hrk : r < H_B.size)
    (hmono : ∀ a b, a < b → b < H_B.size → f a < f b)
    {lrL lrR : List (ℕ × ℕ × ArcTri) × List (ℕ × ℕ × ArcTri)}
    (hLres : (m' ≤ g → lrL.2 = [] ∧
        CombChainValid H_B H_P1 T_B cIdx f lrL.1 (f l) (f m') ∧
        ∀ e ∈ lrL.1, e.2.1 ≤ f m') ∧
      (g + 1 ≤ l → lrL.1 = [] ∧
        CombChainValid H_B H_P1 T_B cIdx f lrL.2 (f l) (f m') ∧
        ∀ e ∈ lrL.2, e.2.1 ≤ f m') ∧
      (l ≤ g ∧ g + 1 ≤ m' →
        CombChainValid H_B H_P1 T_B cIdx f lrL.1 (f l) (f g) ∧
        CombChainValid H_B H_P1 T_B cIdx f lrL.2 (f (g + 1)) (f m') ∧
        (∀ e ∈ lrL.1, e.2.1 ≤ f g) ∧ (∀ e ∈ lrL.2, e.2.1 ≤ f m')))
    (hRres : (r ≤ g → lrR.2 = [] ∧
        CombChainValid H_B H_P1 T_B cIdx f lrR.1 (f m') (f r) ∧
        ∀ e ∈ lrR.1, e.2.1 ≤ f r) ∧
      (g + 1 ≤ m' → lrR.1 = [] ∧
        CombChainValid H_B H_P1 T_B cIdx f lrR.2 (f m') (f r) ∧
        ∀ e ∈ lrR.2, e.2.1 ≤ f r) ∧
      (m' ≤ g ∧ g + 1 ≤ r →
        CombChainValid H_B H_P1 T_B cIdx f lrR.1 (f m') (f g) ∧
        CombChainValid H_B H_P1 T_B cIdx f lrR.2 (f (g + 1)) (f r) ∧
        (∀ e ∈ lrR.1, e.2.1 ≤ f g) ∧ (∀ e ∈ lrR.2, e.2.1 ≤ f r))) :
    (r ≤ g → lrL.2 ++ lrR.2 = [] ∧
      CombChainValid H_B H_P1 T_B cIdx f (lrL.1 ++ lrR.1) (f l) (f r) ∧
      ∀ e ∈ lrL.1 ++ lrR.1, e.2.1 ≤ f r) ∧
    (g + 1 ≤ l → lrL.1 ++ lrR.1 = [] ∧
      CombChainValid H_B H_P1 T_B cIdx f (lrL.2 ++ lrR.2) (f l) (f r) ∧
      ∀ e ∈ lrL.2 ++ lrR.2, e.2.1 ≤ f r) ∧
    (l ≤ g ∧ g + 1 ≤ r →
      CombChainValid H_B H_P1 T_B cIdx f (lrL.1 ++ lrR.1) (f l) (f g) ∧
      CombChainValid H_B H_P1 T_B cIdx f (lrL.2 ++ lrR.2) (f (g + 1)) (f r) ∧
      (∀ e ∈ lrL.1 ++ lrR.1, e.2.1 ≤ f g) ∧ (∀ e ∈ lrL.2 ++ lrR.2, e.2.1 ≤ f r)) := by
  have hsh_mr : f m' ≤ f r := (hmono m' r hmr hrk).le
  refine ⟨?_, ?_, ?_⟩
  · intro hrg
    obtain ⟨hLr, hLl, hLb⟩ := hLres.1 (by omega)
    obtain ⟨hRr, hRl, hRb⟩ := hRres.1 hrg
    refine ⟨by simp [hLr, hRr], combChainValid_append hLl hRl hLb hsh_mr, fun e he ↦ ?_⟩
    rcases List.mem_append.mp he with h1 | h2
    · exact (hLb e h1).trans hsh_mr
    · exact hRb e h2
  · intro hgl
    obtain ⟨hLl, hLr, hLb⟩ := hLres.2.1 hgl
    obtain ⟨hRl, hRr, hRb⟩ := hRres.2.1 (by omega)
    refine ⟨by simp [hLl, hRl], combChainValid_append hLr hRr hLb hsh_mr, fun e he ↦ ?_⟩
    rcases List.mem_append.mp he with h1 | h2
    · exact (hLb e h1).trans hsh_mr
    · exact hRb e h2
  · rintro ⟨hlg, hgr⟩
    by_cases hgm : g < m'
    · obtain ⟨hLl, hLr, hLbL, hLbR⟩ := hLres.2.2 ⟨hlg, by omega⟩
      obtain ⟨hRl, hRr, hRb⟩ := hRres.2.1 (by omega)
      refine ⟨by rw [hRl, List.append_nil]; exact hLl,
        combChainValid_append hLr hRr hLbR hsh_mr,
        by rw [hRl, List.append_nil]; exact hLbL, fun e he ↦ ?_⟩
      rcases List.mem_append.mp he with h1 | h2
      · exact (hLbR e h1).trans hsh_mr
      · exact hRb e h2
    · obtain ⟨hLr, hLl, hLb⟩ := hLres.1 (by omega)
      obtain ⟨hRl, hRr, hRbL, hRbR⟩ := hRres.2.2 ⟨by omega, hgr⟩
      have hsh_mg : f m' ≤ f g := by
        rcases eq_or_lt_of_le (show m' ≤ g by omega) with rfl | hlt
        · exact le_rfl
        · exact (hmono m' g hlt (by omega)).le
      refine ⟨combChainValid_append hLl hRl hLb hsh_mg,
        by rw [hLr, List.nil_append]; exact hRr, fun e he ↦ ?_,
        by rw [hLr, List.nil_append]; exact hRbR⟩
      rcases List.mem_append.mp he with h1 | h2
      · exact (hLb e h1).trans hsh_mg
      · exact hRbL e h2

private theorem bndTriOf_span {k g : ℕ} :
    ∀ (u : ArcTri) (ul ur ba bb bc : ℕ), u.Valid k ul ur →
      ul ≤ g → g + 1 ≤ ur → u.bndTriOf g = some (ba, bb, bc) → ba ≤ g ∧ g + 1 ≤ bc := by
  intro u
  induction u with
  | edge _ _ => intro _ _ _ _ _ _ _ _ h; simp [ArcTri.bndTriOf_edge] at h
  | tri ul' um ur' uL uR ihuL ihuR =>
    intro ul ur ba bb bc hvu h1 h2 hbt'
    rcases hvu with ⟨rfl, rfl, _, _, _, hvuL, hvuR⟩
    simp only [ArcTri.bndTriOf_tri] at hbt'
    split_ifs at hbt' with hgm
    · cases uL with
      | edge _ _ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hbt'
        rcases hbt' with ⟨rfl, rfl, rfl⟩; omega
      | tri _ _ _ _ _ => exact ihuL ul' um ba bb bc hvuL h1 (by omega) hbt'
    · cases uR with
      | edge _ _ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hbt'
        rcases hbt' with ⟨rfl, rfl, rfl⟩; omega
      | tri _ _ _ _ _ => exact ihuR um ur' ba bb bc hvuR (by omega) h2 hbt'

private theorem combChain_last {H_B H_P1 : Array Point2D} {T_B : ArcTri} {cIdx : ℕ}
    {shiftB : Array ℕ} {a b : ℕ} {sub : ArcTri} :
    ∀ {ys : List (ℕ × ℕ × ArcTri)} {lo hi : ℕ},
      CombChainValid H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) (ys ++ [(a, b, sub)]) lo hi →
      b = hi ∧ a < b ∧ lo ≤ a ∧
      (∃ ta tb tc, T_B.HasTri ta tb tc ∧
        inCavity H_B[ta]! H_B[tb]! H_B[tc]! H_P1[cIdx]! ∧
        (shiftB[ta]! = a ∨ shiftB[tb]! = a ∨ shiftB[tc]! = a)) ∧
      (∃ ta tb tc, T_B.HasTri ta tb tc ∧
        inCavity H_B[ta]! H_B[tb]! H_B[tc]! H_P1[cIdx]! ∧
        (shiftB[ta]! = b ∨ shiftB[tb]! = b ∨ shiftB[tc]! = b)) := by
  intro ys
  induction ys with
  | nil =>
    intro lo hi h; rcases h with ⟨rfl, hab, _, _, _, _, hca, hcb, rfl⟩
    exact ⟨rfl, hab, le_rfl, hca, hcb⟩
  | cons x rest ihr =>
    rcases x with ⟨u', v', s'⟩
    intro lo hi h; rcases h with ⟨rfl, huv, _, _, _, _, _, _, hrest⟩
    obtain ⟨rfl, hab, hva, hca, hcb⟩ := ihr hrest
    exact ⟨rfl, hab, by omega, hca, hcb⟩

private def tagRootLt (nodesSize : ℕ) : TagArcTri → Prop
  | .edge _ _ => True
  | .tri cid _ _ _ _ _ => cid < nodesSize

private def tagNoSelInside (H_B : Array Point2D) (gapPt : ℕ → Point2D)
    (selected : List ℕ) (rootMap : Array (Option ℕ)) : TagArcTri → Prop
  | .edge l' _ => l' ∉ selected
  | .tri cid cl cm cr _ _ =>
      ∀ g ∈ selected, inCavity H_B[cl]! H_B[cm]! H_B[cr]! (gapPt g) → rootMap[cid]! = some g

private def tagInsertShape (shiftB : Array ℕ) (rootMap : Array (Option ℕ)) (l r : ℕ)
    (res : ArcTri) : TagArcTri → Prop
  | .edge _ _ => res = .edge shiftB[l]! shiftB[r]!
  | .tri id _ m' _ _ _ =>
      match rootMap[id]! with
      | none => ∃ L' R', res = .tri shiftB[l]! shiftB[m']! shiftB[r]! L' R'
      | some g => ∃ L' R', res = .tri shiftB[l]! (shiftB[g]! + 1) shiftB[r]! L' R'

private def tagTriParent (T_B : ArcTri) (u : ℕ × ℕ × ℕ) : TagArcTri → Prop
  | .edge l' _ => T_B.bndTriOf l' = some u
  | .tri _ l' m' r' _ _ => T_B.triParent l' m' r' = some u

private def tagGapCav (H_B : Array Point2D) (gapPt : ℕ → Point2D) (g : ℕ) : TagArcTri → Prop
  | .edge _ _ => True
  | .tri _ l' m' r' _ _ => inCavity H_B[l']! H_B[m']! H_B[r']! (gapPt g)

private theorem child_nsi_of_noncav {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {sp : BlueRedSplit} (hsp : sp.Valid H)
    {T_B : ArcTri} (hvt : T_B.Valid sp.H_B.size 0 (sp.H_B.size - 1))
    (hlc : T_B.LocallyConvex sp.H_B)
    {selected : List ℕ} (hsel_red : ∀ g ∈ selected, g ∈ sp.redGaps)
    (hsel_ne : ∀ g ∈ selected, (T_B.cavRoot sp.H_B (sp.gapPt H g) g).isSome)
    {tbl : TriTable} {rootMap : Array (Option ℕ)}
    (htbl_nd : ∀ id < tbl.nodes.size,
      T_B.HasTri tbl.nodes[id]!.l tbl.nodes[id]!.m tbl.nodes[id]!.r ∧
      (match tbl.nodes[id]!.parent with
       | none => T_B.triParent tbl.nodes[id]!.l tbl.nodes[id]!.m tbl.nodes[id]!.r = none
       | some pid => pid < tbl.nodes.size ∧
           T_B.triParent tbl.nodes[id]!.l tbl.nodes[id]!.m tbl.nodes[id]!.r =
             some (tbl.nodes[pid]!.l, tbl.nodes[pid]!.m, tbl.nodes[pid]!.r)))
    (hrm_iff : ∀ id < tbl.nodes.size, ∀ g,
      rootMap[id]! = some g ↔
        g ∈ selected ∧
        T_B.cavRoot sp.H_B (sp.gapPt H g) g =
          some (tbl.nodes[id]!.l, tbl.nodes[id]!.m, tbl.nodes[id]!.r))
    {id l m' r : ℕ} {L R : TagArcTri} {parId : Option ℕ} {dep : ℕ}
    (hvP : (TagArcTri.tri id l m' r L R).eraseTag.Valid sp.H_B.size l r)
    (hmtP : (TagArcTri.tri id l m' r L R).MatchesTable tbl.nodes parId dep)
    (hsubP : ∀ a b c, (TagArcTri.tri id l m' r L R).eraseTag.HasTri a b c → T_B.HasTri a b c)
    (hno : ∀ g ∈ selected, ¬ inCavity sp.H_B[l]! sp.H_B[m']! sp.H_B[r]! (sp.gapPt H g)) :
    tagNoSelInside sp.H_B (sp.gapPt H) selected rootMap L ∧
    tagNoSelInside sp.H_B (sp.gapPt H) selected rootMap R := by
  have hBsz_g : sp.gapRed.size + 1 = sp.H_B.size := by
    have := hsp.1; have := hsp.2.2.2.2.2.2.1; omega
  have hsel_lt : ∀ g ∈ selected, g + 1 < sp.H_B.size := fun g hg ↦ by
    have := ((hsp.2.2.2.2.2.2.2.2.2.2.2.1 g).mp (hsel_red g hg)).1; omega
  rcases hmtP with ⟨hid, hnd, hmL, hmR⟩
  rcases hvP with ⟨_, _, hlm, hmr, hrk, hvL, hvR⟩
  have htri_side : ∀ (ch : TagArcTri),
      ch.MatchesTable tbl.nodes (some id) (dep + 1) →
      ∀ cid cl cm cr cL cR, ch = .tri cid cl cm cr cL cR →
      ∀ g ∈ selected, inCavity sp.H_B[cl]! sp.H_B[cm]! sp.H_B[cr]! (sp.gapPt H g) →
        rootMap[cid]! = some g := by
    intro ch hm_ch cid cl cm cr cL cR hcheq g hg hcav
    subst hcheq
    rcases hm_ch with ⟨hclt, hcnd, _, _⟩
    have hne := hsel_ne g hg
    cases hcr : T_B.cavRoot sp.H_B (sp.gapPt H g) g with
    | none => simp [hcr] at hne
    | some rg =>
      have hglt := hsel_lt g hg
      have hch := BlueRedSplit.insertGap_chain hH hsp (hsel_red g hg)
      have hcr_sp := (ArcTri.cavRoot_spec hglt hch T_B 0 (sp.H_B.size - 1) hvt hlc
        (Nat.zero_le _) (by omega)).2 rg.1 rg.2.1 rg.2.2 hcr
      have hnd_c := htbl_nd cid hclt
      rw [hcnd] at hnd_c
      rcases hcr_sp.2.2.2 cl cm cr hnd_c.1 hcav with ⟨rfl, rfl, rfl⟩ | ⟨pa, pb, pc, hp, _, hcP⟩
      · exact (hrm_iff cid hclt g).mpr ⟨hg, by simpa [hcnd] using hcr⟩
      · rw [hnd_c.2.2] at hp
        have heq := Option.some.inj hp
        simp only [Prod.mk.injEq] at heq
        rw [hnd] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact (hno g hg hcP).elim
  have hedge_side : ∀ (j : ℕ), j + 1 < sp.H_B.size →
      T_B.bndTriOf j = some (l, m', r) → j ∉ selected := by
    intro j hj hbt hjsel
    have hne := hsel_ne j hjsel
    cases hcr : T_B.cavRoot sp.H_B (sp.gapPt H j) j with
    | none => simp [hcr] at hne
    | some rg =>
      have hch := BlueRedSplit.insertGap_chain hH hsp (hsel_red j hjsel)
      have hcr_sp := (ArcTri.cavRoot_spec hj hch T_B 0 (sp.H_B.size - 1) hvt hlc
        (Nat.zero_le _) (by omega)).2 rg.1 rg.2.1 rg.2.2 hcr
      have hb_iff := (ArcTri.bndTriOf_inCavity_iff hj hch T_B 0 (sp.H_B.size - 1)
        hvt hlc (Nat.zero_le _) (by omega)).2 l m' r hbt
      exact hno j hjsel (hb_iff.2.mpr ⟨rg.1, rg.2.1, rg.2.2, hcr_sp.1, hcr_sp.2.1⟩)
  constructor
  · cases L with
    | edge lL rL =>
      rcases hvL with ⟨hlL, hrL, hstep, _⟩; subst lL; subst rL
      exact hedge_side l (by omega)
        (bndTriOf_of_hasTri hvt (hsubP l m' r (Or.inl ⟨rfl, rfl, rfl⟩)) (Or.inl ⟨rfl, hstep⟩))
    | tri cid cl cm cr cL cR => exact htri_side _ hmL cid cl cm cr cL cR rfl
  · cases R with
    | edge lR rR =>
      rcases hvR with ⟨hlR, hrR, hstep, _⟩; subst lR; subst rR
      exact hedge_side m' (by omega)
        (bndTriOf_of_hasTri hvt (hsubP l m' r (Or.inl ⟨rfl, rfl, rfl⟩)) (Or.inr ⟨rfl, hstep⟩))
    | tri cid cl cm cr cL cR => exact htri_side _ hmR cid cl cm cr cL cR rfl

private theorem build_surv_tri {H : Array Point2D} {sp : BlueRedSplit}
    {H_P1 : Array Point2D} {shiftB : Array ℕ} {gapCrimIdx : Array (Option ℕ)}
    {selected : List ℕ} {tbl : TriTable} {rootMap : Array (Option ℕ)}
    (hmap_eq : ∀ k < sp.H_B.size, H_P1[shiftB[k]!]! = sp.H_B[k]!)
    (hmap_lt : ∀ k < sp.H_B.size, shiftB[k]! < H_P1.size)
    (hmap_mono : ∀ a b, a < b → b < sp.H_B.size → shiftB[a]! < shiftB[b]!)
    (hgap_sel : ∀ g ∈ selected,
      gapCrimIdx[g]! = some (shiftB[g]! + 1) ∧
      shiftB[g]! + 1 < H_P1.size ∧
      H_P1[shiftB[g]! + 1]! = sp.gapPt H g ∧
      shiftB[g + 1]! = shiftB[g]! + 2)
    (hrm_sel : ∀ id < tbl.nodes.size, ∀ g, rootMap[id]! = some g → g ∈ selected)
    {l m' r : ℕ} {L R : TagArcTri} {L' R' : ArcTri}
    (hv : (ArcTri.tri l m' r L.eraseTag R.eraseTag).Valid sp.H_B.size l r)
    (hloc : (ArcTri.tri l m' r L.eraseTag R.eraseTag).LocallyConvex sp.H_B)
    (hno : ∀ g ∈ selected, ¬ inCavity sp.H_B[l]! sp.H_B[m']! sp.H_B[r]! (sp.gapPt H g))
    (hLr : L'.Valid H_P1.size shiftB[l]! shiftB[m']! ∧ L'.LocallyConvex H_P1 ∧
      tagInsertShape shiftB rootMap l m' L' L)
    (hRr : R'.Valid H_P1.size shiftB[m']! shiftB[r]! ∧ R'.LocallyConvex H_P1 ∧
      tagInsertShape shiftB rootMap m' r R' R)
    (hidL : tagRootLt tbl.nodes.size L)
    (hidR : tagRootLt tbl.nodes.size R) :
    (ArcTri.tri shiftB[l]! shiftB[m']! shiftB[r]! L' R').Valid H_P1.size shiftB[l]! shiftB[r]! ∧
    (ArcTri.tri shiftB[l]! shiftB[m']! shiftB[r]! L' R').LocallyConvex H_P1 := by
  rcases hv with ⟨_, _, hlm, hmr, hrk, hvL, hvR⟩
  rcases hloc with ⟨hlocL, hlocR, _, _⟩
  rcases hLr with ⟨hvL', hlcL', hshL'⟩
  rcases hRr with ⟨hvR', hlcR', hshR'⟩
  refine ⟨⟨rfl, rfl, hmap_mono l m' hlm (by omega), hmap_mono m' r hmr hrk, hmap_lt r hrk,
    hvL', hvR'⟩, ⟨?_, ?_, hlcL', hlcR'⟩⟩
  · cases L with
    | edge _ _ => rw [hshL']; trivial
    | tri idL lL mL rL _ _ =>
      simp only [tagInsertShape] at hshL'
      cases hrmL : rootMap[idL]! with
      | none =>
        rw [hrmL] at hshL'; obtain ⟨a, b, rfl⟩ := hshL'; dsimp only
        rcases hvL with ⟨_, _, h1, h2, _, _, _⟩
        rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk, hmap_eq mL (by omega)]
        exact hlocL
      | some g =>
        rw [hrmL] at hshL'; obtain ⟨a, b, rfl⟩ := hshL'; dsimp only
        have hg := hrm_sel idL hidL g hrmL
        rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk, (hgap_sel g hg).2.2.1]
        simpa [inCavity_iff] using hno g hg
  · cases R with
    | edge _ _ => rw [hshR']; trivial
    | tri idR lR mR rR _ _ =>
      simp only [tagInsertShape] at hshR'
      cases hrmR : rootMap[idR]! with
      | none =>
        rw [hrmR] at hshR'; obtain ⟨a, b, rfl⟩ := hshR'; dsimp only
        rcases hvR with ⟨_, _, h1, h2, _, _, _⟩
        rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk, hmap_eq mR (by omega)]
        exact hlocR
      | some g =>
        rw [hrmR] at hshR'; obtain ⟨a, b, rfl⟩ := hshR'; dsimp only
        have hg := hrm_sel idR hidR g hrmR
        rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk, (hgap_sel g hg).2.2.1]
        simpa [inCavity_iff] using hno g hg

private theorem build_crim_root_tri {H_B H_P1 : Array Point2D} {T_B : ArcTri}
    {shiftB : Array ℕ} {l r g : ℕ}
    (hHB_ch : IsLowerLeftConvexChain H_B.toList)
    (hHP1_ch : IsLowerLeftConvexChain H_P1.toList)
    (hvt : T_B.Valid H_B.size 0 (H_B.size - 1)) (hlc : T_B.LocallyConvex H_B)
    (hrk : r < H_B.size) (hglt : g + 1 < H_B.size) (hgap_in : l ≤ g ∧ g + 1 ≤ r)
    (hc_lt : shiftB[g]! + 1 < H_P1.size)
    (hstep_g : shiftB[g + 1]! = shiftB[g]! + 2)
    (hmap_eq : ∀ k < H_B.size, H_P1[shiftB[k]!]! = H_B[k]!)
    (hmap_lt : ∀ k < H_B.size, shiftB[k]! < H_P1.size)
    (hmap_mono : ∀ a b, a < b → b < H_B.size → shiftB[a]! < shiftB[b]!)
    (hfresh : ∀ k < H_B.size, shiftB[k]! ≠ shiftB[g]! + 1)
    {xs ys : List (ℕ × ℕ × ArcTri)}
    (hLch : CombChainValid H_B H_P1 T_B (shiftB[g]! + 1) (fun k ↦ shiftB[k]!)
      xs shiftB[l]! shiftB[g]!)
    (hRch : CombChainValid H_B H_P1 T_B (shiftB[g]! + 1) (fun k ↦ shiftB[k]!)
      ys shiftB[g + 1]! shiftB[r]!) :
    let cIdx := shiftB[g]! + 1
    let res := ArcTri.tri shiftB[l]! cIdx shiftB[r]! (buildLeftComb cIdx xs)
      (buildRightComb cIdx ys)
    res.Valid H_P1.size shiftB[l]! shiftB[r]! ∧ res.LocallyConvex H_P1 := by
  dsimp only
  set cIdx := shiftB[g]! + 1
  have hLch' : CombChainValid H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) xs shiftB[l]! (cIdx - 1) := by
    simpa [cIdx] using hLch
  have hRch' : CombChainValid H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) ys (cIdx + 1) shiftB[r]! := by
    simpa [cIdx, hstep_g] using hRch
  have hLcomb := buildLeftComb_valid_lc hHB_ch hHP1_ch hvt hlc (by omega) hc_lt
    hmap_eq hmap_lt hmap_mono hfresh ⟨g, by omega, by simp [cIdx]⟩ hLch'
  have hRcomb := buildRightComb_valid_lc hHB_ch hHP1_ch hvt hlc
    (by have := hmap_lt (g + 1) hglt; omega)
    hmap_eq hmap_lt hmap_mono hfresh (hmap_lt r hrk) hRch'
  have hshl_lt : shiftB[l]! < cIdx := by
    rcases eq_or_lt_of_le hgap_in.1 with rfl | hlt
    · omega
    · have := hmap_mono l g hlt (by omega); omega
  have hshr_gt : cIdx < shiftB[r]! := by
    rcases eq_or_lt_of_le hgap_in.2 with heq | hlt
    · rw [← heq]; omega
    · have := hmap_mono (g + 1) r hlt hrk; omega
  refine ⟨⟨rfl, rfl, hshl_lt, hshr_gt, hmap_lt r hrk, hLcomb.1, hRcomb.1⟩,
    ⟨?_, ?_, hLcomb.2.1, hRcomb.2.1⟩⟩
  · cases hls : xs with
    | nil => simp only [buildLeftComb_nil]
    | cons hd tl =>
      rcases hd with ⟨a, b, sub⟩
      simp only [buildLeftComb_cons]
      rw [hls] at hLch'
      rcases hLch' with ⟨rfl, hab, hbj, _, _, _, hca, hcb, _⟩
      obtain ⟨ta, tb, tc, htri, hcav_a, hamem⟩ := hca
      obtain ⟨ta2, tb2, tc2, htri2, _, hbmem⟩ := hcb
      have hb_inv : ∃ kb, kb < H_B.size ∧ shiftB[kb]! = b := by
        have hb2 := ArcTri.hasTri_bounds hvt htri2
        rcases hbmem with h | h | h <;> exact ⟨_, by omega, h⟩
      have hr_inv : ∃ kr, kr < H_B.size ∧ shiftB[kr]! = shiftB[r]! := ⟨r, hrk, rfl⟩
      have hrad := radial_convex_from_cav_tri hHB_ch hHP1_ch hvt hlc hc_lt
        hmap_eq hmap_lt hmap_mono hfresh htri hcav_a hr_inv hb_inv hamem
        (Or.inr (Or.inl ⟨hab, by omega, hshr_gt⟩))
      have hperm : orient3D H_P1[shiftB[l]!]! H_P1[cIdx]! H_P1[shiftB[r]!]! H_P1[b]! =
          orient3D H_P1[shiftB[r]!]! H_P1[shiftB[l]!]! H_P1[cIdx]! H_P1[b]! := by
        simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
      rwa [hperm]
  · cases hrs : ys.reverse with
    | nil => simp only [buildRightComb_eq, hrs, buildRightCombRev_nil]
    | cons hd tl =>
      rcases hd with ⟨a, b, sub⟩
      simp only [buildRightComb_eq, hrs, buildRightCombRev_cons]
      have hrev : ys = tl.reverse ++ [(a, b, sub)] := by
        have := congrArg List.reverse hrs; simpa using this
      rw [hrev] at hRch'
      obtain ⟨rfl, hab, hja, hca, hcb⟩ := combChain_last hRch'
      obtain ⟨ta, tb, tc, htri, hcav_b, hbmem⟩ := hcb
      obtain ⟨ta1, tb1, tc1, htri1, _, hamem⟩ := hca
      have ha_inv : ∃ ka, ka < H_B.size ∧ shiftB[ka]! = a := by
        have hb1 := ArcTri.hasTri_bounds hvt htri1
        rcases hamem with h | h | h <;> exact ⟨_, by omega, h⟩
      have hl_inv : ∃ kl, kl < H_B.size ∧ shiftB[kl]! = shiftB[l]! := ⟨l, by omega, rfl⟩
      have hrad := radial_convex_from_cav_tri hHB_ch hHP1_ch hvt hlc hc_lt
        hmap_eq hmap_lt hmap_mono hfresh htri hcav_b ha_inv hl_inv hbmem
        (Or.inr (Or.inr (Or.inl ⟨hshl_lt, by omega, hab⟩)))
      have hperm : orient3D H_P1[shiftB[l]!]! H_P1[cIdx]! H_P1[shiftB[r]!]! H_P1[a]! =
          orient3D H_P1[a]! H_P1[shiftB[r]!]! H_P1[cIdx]! H_P1[shiftB[l]!]! := by
        simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
      rwa [hperm]

private theorem collectCrimBnd_noncav_step {H : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) {sp : BlueRedSplit} (hsp : sp.Valid H)
    {T_B : ArcTri} (hvt : T_B.Valid sp.H_B.size 0 (sp.H_B.size - 1))
    (hlc : T_B.LocallyConvex sp.H_B)
    {H_P1 : Array Point2D} {shiftB : Array ℕ} {gapCrimIdx : Array (Option ℕ)}
    (hmap_eq : ∀ k < sp.H_B.size, H_P1[shiftB[k]!]! = sp.H_B[k]!)
    (hmap_lt : ∀ k < sp.H_B.size, shiftB[k]! < H_P1.size)
    (hmap_mono : ∀ a b, a < b → b < sp.H_B.size → shiftB[a]! < shiftB[b]!)
    {selected : List ℕ} (hsel_red : ∀ g ∈ selected, g ∈ sp.redGaps)
    (hsel_lt : ∀ g ∈ selected, g + 1 < sp.H_B.size)
    (hsel_ne : ∀ g ∈ selected, (T_B.cavRoot sp.H_B (sp.gapPt H g) g).isSome)
    (hsel_disj : ∀ g₁ ∈ selected, ∀ g₂ ∈ selected, g₁ ≠ g₂ →
      ∀ u, ¬(T_B.extCavMem sp.H_B (sp.gapPt H g₁) g₁ u ∧
             T_B.extCavMem sp.H_B (sp.gapPt H g₂) g₂ u))
    (hgap_sel : ∀ g ∈ selected,
      gapCrimIdx[g]! = some (shiftB[g]! + 1) ∧
      shiftB[g]! + 1 < H_P1.size ∧
      H_P1[shiftB[g]! + 1]! = sp.gapPt H g ∧
      shiftB[g + 1]! = shiftB[g]! + 2)
    {tbl : TriTable} {rootMap : Array (Option ℕ)}
    (htbl_nd : ∀ id < tbl.nodes.size,
      T_B.HasTri tbl.nodes[id]!.l tbl.nodes[id]!.m tbl.nodes[id]!.r ∧
      (match tbl.nodes[id]!.parent with
       | none => T_B.triParent tbl.nodes[id]!.l tbl.nodes[id]!.m tbl.nodes[id]!.r = none
       | some pid => pid < tbl.nodes.size ∧
           T_B.triParent tbl.nodes[id]!.l tbl.nodes[id]!.m tbl.nodes[id]!.r =
             some (tbl.nodes[pid]!.l, tbl.nodes[pid]!.m, tbl.nodes[pid]!.r)))
    (hrm_iff : ∀ id < tbl.nodes.size, ∀ g,
      rootMap[id]! = some g ↔
        g ∈ selected ∧
        T_B.cavRoot sp.H_B (sp.gapPt H g) g =
          some (tbl.nodes[id]!.l, tbl.nodes[id]!.m, tbl.nodes[id]!.r))
    (hrm_sel : ∀ id < tbl.nodes.size, ∀ g, rootMap[id]! = some g → g ∈ selected)
    {id l m' r : ℕ} {L R : TagArcTri} {parId : Option ℕ} {dep : ℕ}
    (hv0 : (TagArcTri.tri id l m' r L R).eraseTag.Valid sp.H_B.size l r)
    (hloc0 : (TagArcTri.tri id l m' r L R).eraseTag.LocallyConvex sp.H_B)
    (hmt0 : (TagArcTri.tri id l m' r L R).MatchesTable tbl.nodes parId dep)
    (hsub : ∀ a b c, (TagArcTri.tri id l m' r L R).eraseTag.HasTri a b c → T_B.HasTri a b c)
    (hidL_lt : tagRootLt tbl.nodes.size L)
    (hidR_lt : tagRootLt tbl.nodes.size R)
    (hL_ok : tagNoSelInside sp.H_B (sp.gapPt H) selected rootMap L →
      let res := (insertCrimsonDfsM sp.H_B (sp.gapPt H) shiftB gapCrimIdx rootMap L).ret
      res.Valid H_P1.size shiftB[l]! shiftB[m']! ∧ res.LocallyConvex H_P1 ∧
      tagInsertShape shiftB rootMap l m' res L)
    (hR_ok : tagNoSelInside sp.H_B (sp.gapPt H) selected rootMap R →
      let res := (insertCrimsonDfsM sp.H_B (sp.gapPt H) shiftB gapCrimIdx rootMap R).ret
      res.Valid H_P1.size shiftB[m']! shiftB[r]! ∧ res.LocallyConvex H_P1 ∧
      tagInsertShape shiftB rootMap m' r res R)
    {g : ℕ} (hg : g ∈ selected) {u : ℕ × ℕ × ℕ}
    (hut : T_B.HasTri u.1 u.2.1 u.2.2)
    (hucav : inCavity sp.H_B[u.1]! sp.H_B[u.2.1]! sp.H_B[u.2.2]! (sp.gapPt H g))
    (htp : T_B.triParent l m' r = some u)
    (hgap_c : l ≤ g ∧ g + 1 ≤ r → inCavity sp.H_B[l]! sp.H_B[m']! sp.H_B[r]! (sp.gapPt H g))
    (hcl : ∃ ta tb tc, T_B.HasTri ta tb tc ∧
      inCavity sp.H_B[ta]! sp.H_B[tb]! sp.H_B[tc]! (sp.gapPt H g) ∧
      (ta = l ∨ tb = l ∨ tc = l))
    (hcr : ∃ ta tb tc, T_B.HasTri ta tb tc ∧
      inCavity sp.H_B[ta]! sp.H_B[tb]! sp.H_B[tc]! (sp.gapPt H g) ∧
      (ta = r ∨ tb = r ∨ tc = r))
    (hrcav : ¬ inCavity sp.H_B[l]! sp.H_B[m']! sp.H_B[r]! (sp.gapPt H g)) :
    let cIdx := shiftB[g]! + 1
    let lr := (collectCrimBndDfsM sp.H_B (sp.gapPt H) shiftB gapCrimIdx rootMap
      g cIdx (sp.gapPt H g) (.tri id l m' r L R)).ret
    (r ≤ g → lr.2 = [] ∧
      CombChainValid sp.H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) lr.1 shiftB[l]! shiftB[r]! ∧
      ∀ e ∈ lr.1, e.2.1 ≤ shiftB[r]!) ∧
    (g + 1 ≤ l → lr.1 = [] ∧
      CombChainValid sp.H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) lr.2 shiftB[l]! shiftB[r]! ∧
      ∀ e ∈ lr.2, e.2.1 ≤ shiftB[r]!) ∧
    (l ≤ g ∧ g + 1 ≤ r →
      CombChainValid sp.H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) lr.1 shiftB[l]! shiftB[g]! ∧
      CombChainValid sp.H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) lr.2 shiftB[g + 1]! shiftB[r]! ∧
      (∀ e ∈ lr.1, e.2.1 ≤ shiftB[g]!) ∧
      (∀ e ∈ lr.2, e.2.1 ≤ shiftB[r]!)) := by
  dsimp only
  simp only [collectCrimBndDfsM, TimeM.ret_bind]
  have hb : (!lexPosBool (orient3D sp.H_B[l]! sp.H_B[m']! sp.H_B[r]! (sp.gapPt H g))) = false := by
    simp [lexPosBool_eq_true, show lexPos (orient3D sp.H_B[l]! sp.H_B[m']! sp.H_B[r]!
      (sp.gapPt H g)) by simpa [inCavity_iff] using hrcav]
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  have hno_all : ∀ g' ∈ selected,
      ¬ inCavity sp.H_B[l]! sp.H_B[m']! sp.H_B[r]! (sp.gapPt H g') := by
    intro g' hg' hcav'
    by_cases hgg : g' = g
    · subst hgg; exact hrcav hcav'
    · have hne' := hsel_ne g' hg'
      cases hcr' : T_B.cavRoot sp.H_B (sp.gapPt H g') g' with
      | none => simp [hcr'] at hne'
      | some rg' =>
        have hglt' := hsel_lt g' hg'
        have hch' := BlueRedSplit.insertGap_chain hH hsp (hsel_red g' hg')
        have hsp' := (ArcTri.cavRoot_spec hglt' hch' T_B 0 (sp.H_B.size - 1) hvt hlc
          (Nat.zero_le _) (by omega)).2 rg'.1 rg'.2.1 rg'.2.2 hcr'
        rcases hsp'.2.2.2 l m' r (hsub l m' r (Or.inl ⟨rfl, rfl, rfl⟩)) hcav' with
          ⟨hl_eq, hm_eq, hr_eq⟩ | ⟨pa, pb, pc, hp, htP, hcP⟩
        · exact hsel_disj g' hg' g hg hgg u
            ⟨Or.inr ⟨l, m', r, by rwa [hl_eq, hm_eq, hr_eq], htp⟩, Or.inl ⟨hut, hucav⟩⟩
        · rw [htp] at hp
          have heq := Option.some.inj hp
          rw [heq] at hut hucav
          exact hsel_disj g' hg' g hg hgg (pa, pb, pc)
            ⟨Or.inl ⟨htP, hcP⟩, Or.inl ⟨hut, hucav⟩⟩
  obtain ⟨hnsiL, hnsiR⟩ :=
    child_nsi_of_noncav hH hsp hvt hlc hsel_red hsel_ne htbl_nd hrm_iff
      hv0 hmt0 hsub hno_all
  have hLr := hL_ok hnsiL
  have hRr := hR_ok hnsiR
  have hsub_ok := build_surv_tri hmap_eq hmap_lt hmap_mono hgap_sel hrm_sel
    hv0 hloc0 hno_all hLr hRr hidL_lt hidR_lt
  obtain ⟨_, _, _, _, hrk, _, _⟩ := hv0
  have hgp_eq := (hgap_sel g hg).2.2.1
  have hpos_root : lexPos (orient3D H_P1[shiftB[l]!]! H_P1[shiftB[m']!]! H_P1[shiftB[r]!]!
      H_P1[shiftB[g]! + 1]!) := by
    rw [hmap_eq l (by omega), hmap_eq m' (by omega), hmap_eq r hrk, hgp_eq]
    simpa [inCavity_iff] using hrcav
  have hsh_lt : shiftB[l]! < shiftB[r]! := hmap_mono l r (by omega) hrk
  refine ⟨?_, ?_, fun hmid ↦ (hrcav (hgap_c hmid)).elim⟩
  · intro hrg
    simp only [hrg, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
    refine ⟨trivial, ?_,
      fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact le_rfl⟩
    refine ⟨rfl, hsh_lt, le_rfl, hsub_ok.1, hsub_ok.2, hpos_root, ?_, ?_, rfl⟩
    · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcl
      exact ⟨ta, tb, tc, ht, hgp_eq.symm ▸ hc, by
        rcases hm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)⟩
    · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcr
      exact ⟨ta, tb, tc, ht, hgp_eq.symm ▸ hc, by
        rcases hm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)⟩
  · intro hgl
    have hnot : ¬ r ≤ g := by omega
    simp only [hnot, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
    refine ⟨trivial, ?_,
      fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact le_rfl⟩
    refine ⟨rfl, hsh_lt, le_rfl, hsub_ok.1, hsub_ok.2, hpos_root, ?_, ?_, rfl⟩
    · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcl
      exact ⟨ta, tb, tc, ht, hgp_eq.symm ▸ hc, by
        rcases hm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)⟩
    · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcr
      exact ⟨ta, tb, tc, ht, hgp_eq.symm ▸ hc, by
        rcases hm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)⟩

private theorem cavRoot_contains_gap {H : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) {sp : BlueRedSplit} (hsp : sp.Valid H)
    {T_B : ArcTri} (hvt : T_B.Valid sp.H_B.size 0 (sp.H_B.size - 1))
    (hlc : T_B.LocallyConvex sp.H_B)
    {g l m' r : ℕ} (hg_red : g ∈ sp.redGaps) (hglt : g + 1 < sp.H_B.size)
    (hcr_g : T_B.cavRoot sp.H_B (sp.gapPt H g) g = some (l, m', r)) :
    l ≤ g ∧ g + 1 ≤ r ∧ T_B.HasTri l m' r ∧
    inCavity sp.H_B[l]! sp.H_B[m']! sp.H_B[r]! (sp.gapPt H g) := by
  have hch := BlueRedSplit.insertGap_chain hH hsp hg_red
  have hcr_sp := (ArcTri.cavRoot_spec hglt hch T_B 0 (sp.H_B.size - 1) hvt hlc
    (Nat.zero_le _) (by omega)).2 l m' r hcr_g
  have hTpos : T_B.numTris > 0 := by
    have := ArcTri.numTris_eq hvt
    have := ArcTri.hasTri_bounds hvt hcr_sp.1
    omega
  have htbl := indexArcTriM_spec hvt
  dsimp only at htbl
  obtain ⟨bid, _, hblt, hbt⟩ := htbl.2.2.2.2.2.2.2.2.2 g (by omega) hTpos
  have hb_iff := (ArcTri.bndTriOf_inCavity_iff hglt hch T_B 0 (sp.H_B.size - 1)
    hvt hlc (Nat.zero_le _) (by omega)).2 _ _ _ hbt
  have hbcav := hb_iff.2.mpr ⟨l, m', r, hcr_sp.1, hcr_sp.2.1⟩
  have hbd_b := hcr_sp.2.2.1 _ _ _ hb_iff.1 hbcav
  have hsp_b := bndTriOf_span T_B 0 (sp.H_B.size - 1) _ _ _ hvt (Nat.zero_le _) (by omega) hbt
  exact ⟨by omega, by omega, hcr_sp.1, hcr_sp.2.1⟩

private theorem insertCrimsonDfsM_spec {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {sp : BlueRedSplit} (hsp : sp.Valid H)
    {T_B : ArcTri} (hvt : T_B.Valid sp.H_B.size 0 (sp.H_B.size - 1))
    (hlc : T_B.LocallyConvex sp.H_B)
    {H_P1 : Array Point2D} (hHP1_ch : IsLowerLeftConvexChain H_P1.toList)
    {shiftB : Array ℕ} {gapCrimIdx : Array (Option ℕ)}
    (hmap_eq : ∀ k < sp.H_B.size, H_P1[shiftB[k]!]! = sp.H_B[k]!)
    (hmap_lt : ∀ k < sp.H_B.size, shiftB[k]! < H_P1.size)
    (hmap_mono : ∀ a b, a < b → b < sp.H_B.size → shiftB[a]! < shiftB[b]!)
    {selected : List ℕ} (hsel_red : ∀ g ∈ selected, g ∈ sp.redGaps)
    (hsel_ne : ∀ g ∈ selected, (T_B.cavRoot sp.H_B (sp.gapPt H g) g).isSome)
    (hsel_disj : ∀ g₁ ∈ selected, ∀ g₂ ∈ selected, g₁ ≠ g₂ →
      ∀ u, ¬(T_B.extCavMem sp.H_B (sp.gapPt H g₁) g₁ u ∧
             T_B.extCavMem sp.H_B (sp.gapPt H g₂) g₂ u))
    (hgap_sel : ∀ g ∈ selected,
      gapCrimIdx[g]! = some (shiftB[g]! + 1) ∧
      shiftB[g]! + 1 < H_P1.size ∧
      H_P1[shiftB[g]! + 1]! = sp.gapPt H g ∧
      shiftB[g + 1]! = shiftB[g]! + 2)
    (hgap_unsel : ∀ g, g + 1 < sp.H_B.size → g ∉ selected →
      shiftB[g + 1]! = shiftB[g]! + 1)
    {rootMap : Array (Option ℕ)}
    (hrm_iff : ∀ id < (indexArcTriM sp.H_B.size T_B).ret.nodes.size, ∀ g,
      rootMap[id]! = some g ↔
        g ∈ selected ∧
        T_B.cavRoot sp.H_B (sp.gapPt H g) g =
          some ((indexArcTriM sp.H_B.size T_B).ret.nodes[id]!.l,
                (indexArcTriM sp.H_B.size T_B).ret.nodes[id]!.m,
                (indexArcTriM sp.H_B.size T_B).ret.nodes[id]!.r)) :
    let tbl := (indexArcTriM sp.H_B.size T_B).ret
    ∀ (t : TagArcTri) (l r : ℕ) (parId : Option ℕ) (dep : ℕ),
      t.eraseTag.Valid sp.H_B.size l r → t.eraseTag.LocallyConvex sp.H_B →
      t.MatchesTable tbl.nodes parId dep →
      (∀ a b c, t.eraseTag.HasTri a b c → T_B.HasTri a b c) →
      -- Part 1 (`insertCrimsonDfsM`):
      (tagNoSelInside sp.H_B (sp.gapPt H) selected rootMap t →
        let res := (insertCrimsonDfsM sp.H_B (sp.gapPt H) shiftB gapCrimIdx rootMap t).ret
        res.Valid H_P1.size shiftB[l]! shiftB[r]! ∧
        res.LocallyConvex H_P1 ∧
        tagInsertShape shiftB rootMap l r res t) ∧
      -- Part 2 (`collectCrimBndDfsM`):
      (∀ g ∈ selected, ∀ u : ℕ × ℕ × ℕ,
        T_B.HasTri u.1 u.2.1 u.2.2 →
        inCavity sp.H_B[u.1]! sp.H_B[u.2.1]! sp.H_B[u.2.2]! (sp.gapPt H g) →
        tagTriParent T_B u t →
        (l ≤ g ∧ g + 1 ≤ r → tagGapCav sp.H_B (sp.gapPt H) g t) →
        (∃ ta tb tc, T_B.HasTri ta tb tc ∧
          inCavity sp.H_B[ta]! sp.H_B[tb]! sp.H_B[tc]! (sp.gapPt H g) ∧
          (ta = l ∨ tb = l ∨ tc = l)) →
        (∃ ta tb tc, T_B.HasTri ta tb tc ∧
          inCavity sp.H_B[ta]! sp.H_B[tb]! sp.H_B[tc]! (sp.gapPt H g) ∧
          (ta = r ∨ tb = r ∨ tc = r)) →
        let cIdx := shiftB[g]! + 1
        let lr := (collectCrimBndDfsM sp.H_B (sp.gapPt H) shiftB gapCrimIdx rootMap
          g cIdx (sp.gapPt H g) t).ret
        (r ≤ g → lr.2 = [] ∧
          CombChainValid sp.H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) lr.1 shiftB[l]! shiftB[r]! ∧
          ∀ e ∈ lr.1, e.2.1 ≤ shiftB[r]!) ∧
        (g + 1 ≤ l → lr.1 = [] ∧
          CombChainValid sp.H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) lr.2 shiftB[l]! shiftB[r]! ∧
          ∀ e ∈ lr.2, e.2.1 ≤ shiftB[r]!) ∧
        (l ≤ g ∧ g + 1 ≤ r →
          CombChainValid sp.H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) lr.1 shiftB[l]! shiftB[g]! ∧
          CombChainValid sp.H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) lr.2 shiftB[g + 1]! shiftB[r]! ∧
          (∀ e ∈ lr.1, e.2.1 ≤ shiftB[g]!) ∧
          (∀ e ∈ lr.2, e.2.1 ≤ shiftB[r]!))) := by
  dsimp only
  have htbl := indexArcTriM_spec hvt
  dsimp only at htbl
  generalize htbl_eq : (indexArcTriM sp.H_B.size T_B).ret = tbl at htbl hrm_iff ⊢
  clear htbl_eq
  have hBsz_g : sp.gapRed.size + 1 = sp.H_B.size := by
    have := hsp.1; have := hsp.2.2.2.2.2.2.1; omega
  have hsel_lt : ∀ g ∈ selected, g + 1 < sp.H_B.size := fun g hg ↦ by
    have := ((hsp.2.2.2.2.2.2.2.2.2.2.2.1 g).mp (hsel_red g hg)).1; omega
  have htbl_nd := fun id hid ↦
    And.intro (htbl.2.2.2.2.2.1 id hid).1 (htbl.2.2.2.2.2.1 id hid).2.2
  have hrm_sel : ∀ id < tbl.nodes.size, ∀ g, rootMap[id]! = some g → g ∈ selected :=
    fun id hid g h ↦ ((hrm_iff id hid g).mp h).1
  have hfresh : ∀ g ∈ selected, ∀ k < sp.H_B.size, shiftB[k]! ≠ shiftB[g]! + 1 := by
    intro g hg k hk
    have hglt := hsel_lt g hg
    have hstep := (hgap_sel g hg).2.2.2
    by_cases hkg : k ≤ g
    · rcases eq_or_lt_of_le hkg with rfl | hlt
      · omega
      · have := hmap_mono k g hlt (by omega); omega
    · rcases eq_or_lt_of_le (show g + 1 ≤ k by omega) with rfl | hlt
      · omega
      · have := hmap_mono (g + 1) k hlt hk; omega
  -- Structural induction on `t : TagArcTri`:
  intro t
  induction t with
  | edge l' r' =>
    intro l r parId dep hv _ _ _
    rcases hv with ⟨hl, hr, h1, hrk⟩; subst l'; subst r'; subst r
    constructor
    · intro hnot_sel
      simp only [insertCrimsonDfsM, TimeM.ret_bind, TimeM.ret_pure]
      have hstep := hgap_unsel l hrk hnot_sel
      exact ⟨⟨rfl, rfl, hstep, hmap_lt (l + 1) hrk⟩, trivial, rfl⟩
    · intro g hg u hut hucav hbt _ hcl hcr
      have hglt := hsel_lt g hg
      have hgp_eq := (hgap_sel g hg).2.2.1
      have hl_not_of_ne : l ≠ g → l ∉ selected := by
        intro hne hls
        have hne_l := hsel_ne l hls
        cases hcr_l : T_B.cavRoot sp.H_B (sp.gapPt H l) l with
        | none => simp [hcr_l] at hne_l
        | some rl =>
          have hll := hsel_lt l hls
          have hch_l := BlueRedSplit.insertGap_chain hH hsp (hsel_red l hls)
          have hcr_sp := (ArcTri.cavRoot_spec hll hch_l T_B 0 (sp.H_B.size - 1) hvt hlc
            (Nat.zero_le _) (by omega)).2 rl.1 rl.2.1 rl.2.2 hcr_l
          have hb_iff := (ArcTri.bndTriOf_inCavity_iff hll hch_l T_B 0 (sp.H_B.size - 1)
            hvt hlc (Nat.zero_le _) (by omega)).2 u.1 u.2.1 u.2.2 hbt
          have hu_in_l := hb_iff.2.mpr ⟨rl.1, rl.2.1, rl.2.2, hcr_sp.1, hcr_sp.2.1⟩
          exact hsel_disj l hls g hg hne u ⟨Or.inl ⟨hut, hu_in_l⟩, Or.inl ⟨hut, hucav⟩⟩
      simp only [collectCrimBndDfsM, TimeM.ret_bind]
      refine ⟨?_, ?_, ?_⟩
      · intro hle
        have hne : l ≠ g := by omega
        have hstep := hgap_unsel l hrk (hl_not_of_ne hne)
        simp only [hne, ↓reduceIte, hle, TimeM.ret_pure]
        refine ⟨trivial, ?_, fun e he ↦ by
          have he' := List.mem_singleton.mp he; subst he'; exact le_rfl⟩
        refine ⟨rfl, by omega, le_rfl, ⟨rfl, rfl, hstep, hmap_lt (l + 1) hrk⟩, trivial, trivial,
          ?_, ?_, rfl⟩
        · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcl
          exact ⟨ta, tb, tc, ht, hgp_eq.symm ▸ hc, by
            rcases hm with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)⟩
        · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcr
          exact ⟨ta, tb, tc, ht, hgp_eq.symm ▸ hc, by
            rcases hm with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)⟩
      · intro hge
        have hne : l ≠ g := by omega
        have hnot : ¬ (l + 1 ≤ g) := by omega
        have hstep := hgap_unsel l hrk (hl_not_of_ne hne)
        simp only [hne, ↓reduceIte, hnot, TimeM.ret_pure]
        refine ⟨trivial, ?_, fun e he ↦ by
          have he' := List.mem_singleton.mp he; subst he'; exact le_rfl⟩
        refine ⟨rfl, by omega, le_rfl, ⟨rfl, rfl, hstep, hmap_lt (l + 1) hrk⟩, trivial, trivial,
          ?_, ?_, rfl⟩
        · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcl
          exact ⟨ta, tb, tc, ht, hgp_eq.symm ▸ hc, by
            rcases hm with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)⟩
        · obtain ⟨ta, tb, tc, ht, hc, hm⟩ := hcr
          exact ⟨ta, tb, tc, ht, hgp_eq.symm ▸ hc, by
            rcases hm with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)⟩
      · intro hmid
        have heq : l = g := by omega
        subst heq
        simp only [↓reduceIte, TimeM.ret_pure]
        exact ⟨rfl, rfl, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | tri id l' m' r' L R ihL ihR =>
    intro l r parId dep hv hloc hmt hsub
    have hv0 := hv
    rcases hv with ⟨hl, hr, hlm, hmr, hrk, hvL, hvR⟩; subst l'; subst r'
    rcases hloc with ⟨hlocL, hlocR, hlL, hlR⟩
    rcases hmt with ⟨hid, hnd, hmL, hmR⟩
    have hsubL : ∀ a b c, L.eraseTag.HasTri a b c → T_B.HasTri a b c :=
      fun a b c h ↦ hsub a b c (Or.inr (Or.inl h))
    have hsubR : ∀ a b c, R.eraseTag.HasTri a b c → T_B.HasTri a b c :=
      fun a b c h ↦ hsub a b c (Or.inr (Or.inr h))
    have hLall := ihL l m' (some id) (dep + 1) hvL hlL hmL hsubL
    have hRall := ihR m' r (some id) (dep + 1) hvR hlR hmR hsubR
    have hidL_lt : tagRootLt tbl.nodes.size L := by
      cases L with | edge _ _ => trivial | tri _ _ _ _ _ _ => exact hmL.1
    have hidR_lt : tagRootLt tbl.nodes.size R := by
      cases R with | edge _ _ => trivial | tri _ _ _ _ _ _ => exact hmR.1
    have hparL : tagTriParent T_B (l, m', r) L := by
      cases L with
      | edge lL rL =>
        rcases hvL with ⟨hlL, hrL, h1, _⟩; subst lL; subst rL
        exact bndTriOf_of_hasTri hvt (hsub l m' r (Or.inl ⟨rfl, rfl, rfl⟩)) (Or.inl ⟨rfl, h1⟩)
      | tri idL a b c _ _ =>
        rcases hmL with ⟨hltL, hndL, _, _⟩
        have h1 := (htbl.2.2.2.2.2.1 idL hltL).2.2
        rw [hndL] at h1; dsimp only at h1; rw [hnd] at h1; exact h1.2
    have hparR : tagTriParent T_B (l, m', r) R := by
      cases R with
      | edge lR rR =>
        rcases hvR with ⟨hlR, hrR, h1, _⟩; subst lR; subst rR
        exact bndTriOf_of_hasTri hvt (hsub l m' r (Or.inl ⟨rfl, rfl, rfl⟩)) (Or.inr ⟨rfl, h1⟩)
      | tri idR a b c _ _ =>
        rcases hmR with ⟨hltR, hndR, _, _⟩
        have h1 := (htbl.2.2.2.2.2.1 idR hltR).2.2
        rw [hndR] at h1; dsimp only at h1; rw [hnd] at h1; exact h1.2
    -- Helper combining `(lL, rL)` and `(lR, rR)` when `(l, m', r) ∈ K(g)`:
    have hcomb_in : ∀ g ∈ selected, inCavity sp.H_B[l]! sp.H_B[m']! sp.H_B[r]! (sp.gapPt H g) →
        let cIdx := shiftB[g]! + 1
        let lrL := (collectCrimBndDfsM sp.H_B (sp.gapPt H) shiftB gapCrimIdx rootMap
          g cIdx (sp.gapPt H g) L).ret
        let lrR := (collectCrimBndDfsM sp.H_B (sp.gapPt H) shiftB gapCrimIdx rootMap
          g cIdx (sp.gapPt H g) R).ret
        (r ≤ g → lrL.2 ++ lrR.2 = [] ∧
          CombChainValid sp.H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) (lrL.1 ++ lrR.1)
            shiftB[l]! shiftB[r]! ∧
          ∀ e ∈ lrL.1 ++ lrR.1, e.2.1 ≤ shiftB[r]!) ∧
        (g + 1 ≤ l → lrL.1 ++ lrR.1 = [] ∧
          CombChainValid sp.H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) (lrL.2 ++ lrR.2)
            shiftB[l]! shiftB[r]! ∧
          ∀ e ∈ lrL.2 ++ lrR.2, e.2.1 ≤ shiftB[r]!) ∧
        (l ≤ g ∧ g + 1 ≤ r →
          CombChainValid sp.H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) (lrL.1 ++ lrR.1)
            shiftB[l]! shiftB[g]! ∧
          CombChainValid sp.H_B H_P1 T_B cIdx (fun k ↦ shiftB[k]!) (lrL.2 ++ lrR.2)
            shiftB[g + 1]! shiftB[r]! ∧
          (∀ e ∈ lrL.1 ++ lrR.1, e.2.1 ≤ shiftB[g]!) ∧
          (∀ e ∈ lrL.2 ++ lrR.2, e.2.1 ≤ shiftB[r]!)) := by
      intro g hg hgcav
      have hgs := BlueRedSplit.gap_mem_spec hsp (hsel_red g hg)
      have hgs_lt : g + 1 < sp.H_B.size := by
        have := hsp.2.2.2.2.2.2.1; have := hgs.1; omega
      have hch := BlueRedSplit.insertGap_chain hH hsp (hsel_red g hg)
      have hgap_LR := gap_child_inCavity_of_root hgs_lt hch hv0 ⟨hlocL, hlocR, hlL, hlR⟩ hgcav
      have htri_self : T_B.HasTri l m' r := hsub l m' r (Or.inl ⟨rfl, rfl, rfl⟩)
      have hLres := hLall.2 g hg (l, m', r) htri_self hgcav hparL
        (fun h1 ↦ by
          have := hgap_LR.1 h1
          cases L with | edge _ _ => trivial | tri _ _ _ _ _ _ => exact this)
        ⟨l, m', r, htri_self, hgcav, Or.inl rfl⟩
        ⟨l, m', r, htri_self, hgcav, Or.inr (Or.inl rfl)⟩
      have hRres := hRall.2 g hg (l, m', r) htri_self hgcav hparR
        (fun h1 ↦ by
          have := hgap_LR.2 h1
          cases R with | edge _ _ => trivial | tri _ _ _ _ _ _ => exact this)
        ⟨l, m', r, htri_self, hgcav, Or.inr (Or.inl rfl)⟩
        ⟨l, m', r, htri_self, hgcav, Or.inr (Or.inr rfl)⟩
      dsimp only at hLres hRres ⊢
      exact combChain_combine hlm hmr hrk hmap_mono hLres hRres
    constructor
    · -- Part 1: `insertCrimsonDfsM`
      intro hnsi
      simp only [insertCrimsonDfsM, TimeM.ret_bind]
      cases hrm : rootMap[id]! with
      | none =>
        have hno : ∀ g ∈ selected, ¬ inCavity sp.H_B[l]! sp.H_B[m']! sp.H_B[r]! (sp.gapPt H g) := by
          intro g hg hcav; have := hnsi g hg hcav; rw [hrm] at this; simp at this
        obtain ⟨hnsiL, hnsiR⟩ :=
          child_nsi_of_noncav hH hsp hvt hlc hsel_red hsel_ne htbl_nd hrm_iff
            hv0 ⟨hid, hnd, hmL, hmR⟩ hsub hno
        have hres := build_surv_tri hmap_eq hmap_lt hmap_mono hgap_sel hrm_sel
          hv0 ⟨hlocL, hlocR, hlL, hlR⟩ hno (hLall.1 hnsiL) (hRall.1 hnsiR) hidL_lt hidR_lt
        exact ⟨hres.1, hres.2, by simp only [tagInsertShape, hrm]; exact ⟨_, _, rfl⟩⟩
      | some g =>
        obtain ⟨hg_sel, hcr_g⟩ := (hrm_iff id hid g).mp hrm
        rw [hnd] at hcr_g
        have hglt := hsel_lt g hg_sel
        obtain ⟨hlg, hgr, _, hgcav⟩ :=
          cavRoot_contains_gap hH hsp hvt hlc (hsel_red g hg_sel) hglt hcr_g
        have hgc_eq : (gapCrimIdx[g]!).getD 0 = shiftB[g]! + 1 := by
          rw [(hgap_sel g hg_sel).1]; rfl
        obtain ⟨hLch, hRch, _, _⟩ := (hcomb_in g hg_sel hgcav).2.2 ⟨hlg, hgr⟩
        have hrt := build_crim_root_tri hsp.2.2.2.1 hHP1_ch hvt hlc hrk hglt ⟨hlg, hgr⟩
          (hgap_sel g hg_sel).2.1 (hgap_sel g hg_sel).2.2.2 hmap_eq hmap_lt hmap_mono
          (hfresh g hg_sel) hLch hRch
        dsimp only at hrt
        simp only [hgc_eq]
        exact ⟨hrt.1, hrt.2, by simp only [tagInsertShape, hrm]; exact ⟨_, _, rfl⟩⟩
    · -- Part 2: `collectCrimBndDfsM`
      intro g hg u hut hucav htp hgap_c hcl hcr
      by_cases hrcav : inCavity sp.H_B[l]! sp.H_B[m']! sp.H_B[r]! (sp.gapPt H g)
      · simp only [collectCrimBndDfsM, TimeM.ret_bind]
        have hb : (!lexPosBool (orient3D sp.H_B[l]! sp.H_B[m']! sp.H_B[r]! (sp.gapPt H g))) =
          true := by
          simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lexPosBool_eq_true]; exact hrcav
        simp only [hb, ↓reduceIte]
        exact hcomb_in g hg hrcav
      · exact collectCrimBnd_noncav_step hH hsp hvt hlc hmap_eq hmap_lt hmap_mono
          hsel_red hsel_lt hsel_ne hsel_disj hgap_sel htbl_nd hrm_iff hrm_sel
          hv0 ⟨hlocL, hlocR, hlL, hlR⟩ ⟨hid, hnd, hmL, hmR⟩ hsub
          hidL_lt hidR_lt hLall.1 hRall.1 hg hut hucav htp hgap_c hcl hcr hrcav

/-! ### Section 3: Full deterministic `O(n)` Crimson step (`selectAndInsertCrimsonM`) -/

/-- Output of the deterministic `O(n)` Crimson selection and simultaneous insertion step. -/
structure CrimsonStep where
  /-- Strictly increasing original indices of `P₁ = B ∪ C` (`origP1[0] = 0`, `origP1[last] = n-1`).
  -/
  origP1 : Array ℕ
  /-- Lower-left convex chain `H_P1` of `P₁ = B ∪ C`. -/
  H_P1 : Array Point2D
  /-- Valid locally-convex lower-hull triangulation `T_P1` of `H_P1`. -/
  T_P1 : ArcTri
  /-- Strictly increasing original indices of `G = R \ C` (isolated inside `P₁`). -/
  origG : Array ℕ
  /-- Lower-left convex chain `H_G` of `G = R \ C`. -/
  H_G : Array Point2D

/-- Deterministic `O(n)` Crimson selection and simultaneous insertion into `T_B`. -/
noncomputable def selectAndInsertCrimsonM (H : Array Point2D) (sp : BlueRedSplit) (T_B : ArcTri) :
    TimeM ℕ CrimsonStep := do
  let tbl ← indexArcTriM sp.H_B.size T_B
  let ch ← selectCrimsonM H sp tbl
  let pa ← buildPartitionArraysM H sp ch.isCrim
  let T_P1 ← if ch.isFastPath then
      insertEmptyDfsM pa.shiftB pa.gapCrimIdx T_B
    else
      insertCrimsonDfsM sp.H_B (sp.gapPt H) pa.shiftB pa.gapCrimIdx ch.rootMap tbl.tag
  pure { origP1 := pa.origP1, H_P1 := pa.H_P1, T_P1, origG := pa.origG, H_G := pa.H_G }

/-- **Main Specification of `selectAndInsertCrimsonM`**:
Runs in `≤ 1600 * H.size` ticks and produces a valid locally-convex triangulation `T_P1` on
`P₁ = B ∪ C` together with the isolated complementary chain `G = R \ C` satisfying
`960 * (|B| + |G|) ≤ 959 * H.size`. -/
theorem selectAndInsertCrimsonM_spec {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    (hn : 40 ≤ H.size) {T_B : ArcTri}
    (hvt : T_B.Valid (splitBlueRedM H).ret.H_B.size 0 ((splitBlueRedM H).ret.H_B.size - 1))
    (hlc : T_B.LocallyConvex (splitBlueRedM H).ret.H_B) :
    let sp := (splitBlueRedM H).ret
    let cs := (selectAndInsertCrimsonM H sp T_B).ret
    (selectAndInsertCrimsonM H sp T_B).time ≤ 1600 * H.size ∧
    cs.H_P1.size = cs.origP1.size ∧
    cs.H_G.size = cs.origG.size ∧
    cs.origP1.size + cs.origG.size = H.size ∧
    2 ≤ cs.origP1.size ∧
    cs.origP1[0]! = 0 ∧
    cs.origP1[cs.origP1.size - 1]! = H.size - 1 ∧
    IsLowerLeftConvexChain cs.H_P1.toList ∧
    IsLowerLeftConvexChain cs.H_G.toList ∧
    (∀ i (hi : i < cs.origP1.size), cs.origP1[i] < H.size ∧ cs.H_P1[i]! = H[cs.origP1[i]]!) ∧
    (∀ a b (ha : a < cs.origP1.size) (hb : b < cs.origP1.size), a < b →
      cs.origP1[a] < cs.origP1[b]) ∧
    (∀ i (hi : i < cs.origG.size), cs.origG[i] < H.size ∧ cs.H_G[i]! = H[cs.origG[i]]!) ∧
    (∀ a b (ha : a < cs.origG.size) (hb : b < cs.origG.size), a < b →
      cs.origG[a] < cs.origG[b]) ∧
    (∀ i (hi : i < cs.origG.size),
      0 < cs.origG[i] ∧ cs.origG[i] + 1 < H.size ∧
      (∃ a < cs.origP1.size, cs.origP1[a]! = cs.origG[i] - 1) ∧
      (∃ a < cs.origP1.size, cs.origP1[a]! = cs.origG[i] + 1)) ∧
    (∀ x < H.size,
      (∃ a < cs.origP1.size, cs.origP1[a]! = x) ↔ ¬(∃ b < cs.origG.size, cs.origG[b]! = x)) ∧
    cs.T_P1.Valid cs.H_P1.size 0 (cs.H_P1.size - 1) ∧
    cs.T_P1.LocallyConvex cs.H_P1 ∧
    960 * (sp.H_B.size + cs.H_G.size) ≤ 959 * H.size := by
  dsimp only
  have hsp : (splitBlueRedM H).ret.Valid H := BlueRedSplit.valid_of_splitBlueRedM hH hn
  have hsel := selectCrimsonM_spec hH hn hvt hlc
  dsimp only at hsel
  generalize hsp_eq : (splitBlueRedM H).ret = sp at hvt hlc hsp hsel ⊢
  clear hsp_eq
  simp only [selectAndInsertCrimsonM, TimeM.ret_bind, TimeM.time_bind]
  have htbl := indexArcTriM_spec hvt
  dsimp only at htbl
  set tbl := (indexArcTriM sp.H_B.size T_B).ret
  set ch := (selectCrimsonM H sp tbl).ret
  have hpa := buildPartitionArraysM_spec hH hsp hsel.2.2.2.2.1
  dsimp only at hpa
  set pa := (buildPartitionArraysM H sp ch.isCrim).ret
  -- Count of Crimson gaps equals `ch.selected.length`:
  have hcnt_crim : (List.range sp.gapRed.size).countP
      (fun g ↦ ch.isCrim[g]! && (sp.gapRed[g]!).isSome) = ch.selected.length := by
    rw [List.countP_eq_length_filter]
    have hnd1 : ((List.range sp.gapRed.size).filter
        (fun g ↦ ch.isCrim[g]! && (sp.gapRed[g]!).isSome)).Nodup := List.nodup_range.filter _
    have hsub1 : (List.range sp.gapRed.size).filter
        (fun g ↦ ch.isCrim[g]! && (sp.gapRed[g]!).isSome) ⊆ ch.selected := by
      intro g hg
      obtain ⟨hr, hp⟩ := List.mem_filter.mp hg
      simp only [Bool.and_eq_true] at hp
      exact (hsel.2.2.2.2.2.1 g (List.mem_range.mp hr)).mp hp.1
    have hsub2 : ch.selected ⊆ (List.range sp.gapRed.size).filter
        (fun g ↦ ch.isCrim[g]! && (sp.gapRed[g]!).isSome) := by
      intro g hg
      have hg_red := hsel.2.2.1 g hg
      have hrm := (hsp.2.2.2.2.2.2.2.2.2.2.2.1 g).mp hg_red
      rw [List.mem_filter, List.mem_range]
      exact ⟨hrm.1, by simp [(hsel.2.2.2.2.2.1 g hrm.1).mpr hg, hrm.2]⟩
    have h1 := List.Nodup.length_le_of_subset hnd1 hsub1
    have h2 := List.Nodup.length_le_of_subset hsel.2.1 hsub2
    omega
  have hBsz : sp.H_B.size = sp.origB.size := hsp.1
  have hB_ge2 : 2 ≤ sp.H_B.size := hsp.2.1
  have hP1sz : pa.H_P1.size = pa.origP1.size := hpa.2.1
  have hGsz : pa.H_G.size = pa.origG.size := hpa.2.2.1
  have hsum_sz : pa.origP1.size + pa.origG.size = H.size := hpa.2.2.2.1
  have hP1_cnt : pa.origP1.size = sp.origB.size + ch.selected.length := by
    have := hpa.2.2.2.2.1; rw [hcnt_crim] at this; exact this
  have hsel_lb : H.size ≤ 960 * ch.selected.length := hsel.2.2.2.1
  have hprog : 960 * (sp.H_B.size + pa.H_G.size) ≤ 959 * H.size := by omega
  have hmap_eq : ∀ k < sp.H_B.size, pa.H_P1[pa.shiftB[k]!]! = sp.H_B[k]! :=
    fun k hk ↦ (hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (by omega)).2.2
  have hmap_lt : ∀ k < sp.H_B.size, pa.shiftB[k]! < pa.H_P1.size := fun k hk ↦ by
    have := (hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (by omega)).1; omega
  have hmap_mono : ∀ a b, a < b → b < sp.H_B.size → pa.shiftB[a]! < pa.shiftB[b]! :=
    fun a b hab hb ↦ hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b hab (by omega)
  have hsh0 : pa.shiftB[0]! = 0 := hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hshL : pa.shiftB[sp.H_B.size - 1]! = pa.H_P1.size - 1 := by
    rw [hBsz, hP1sz]; exact hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnt_le : T_B.numTris ≤ sp.H_B.size := by have := ArcTri.numTris_eq hvt; omega
  have hB2 : 2 * sp.H_B.size ≤ H.size + 4 := hsp.2.2.1
  have ht_tbl : (indexArcTriM sp.H_B.size T_B).time ≤ 3 * sp.H_B.size := htbl.1
  have ht_sel : (selectCrimsonM H sp tbl).time ≤ 1500 * H.size := hsel.1
  have ht_pa : (buildPartitionArraysM H sp ch.isCrim).time = sp.origB.size := hpa.1
  split_ifs with hfp
  · -- Fast Path A:
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
    have hgap_sp : ∀ g, g + 1 < sp.H_B.size →
        match pa.gapCrimIdx[g]! with
        | none => pa.shiftB[g + 1]! = pa.shiftB[g]! + 1
        | some cIdx => cIdx = pa.shiftB[g]! + 1 ∧ pa.shiftB[g + 1]! = pa.shiftB[g]! + 2 ∧
            pa.H_P1[cIdx]! = sp.gapPt H g := by
      intro g hg
      have hg' : g < sp.gapRed.size := by have := hsp.2.2.2.2.2.2.1; omega
      have hspec := hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg'
      cases hv : sp.gapRed[g]! with
      | none => rw [hv] at hspec; simp [hspec.1, hspec.2]
      | some r =>
        rw [hv] at hspec
        by_cases hc : ch.isCrim[g]! = true
        · simp only [hc, ↓reduceIte] at hspec
          simp only [hspec.1]
          exact ⟨trivial, hspec.2.2.2.2, by rw [BlueRedSplit.gapPt_eq, hv]; exact hspec.2.2.2.1⟩
        · simp only [hc] at hspec
          simp [hspec.1, hspec.2]
    have hempty : ∀ g, g + 1 < sp.H_B.size → (pa.gapCrimIdx[g]!).isSome →
        ∀ a b c, T_B.HasTri a b c → ¬ inCavity sp.H_B[a]! sp.H_B[b]! sp.H_B[c]! (sp.gapPt H g) := by
      intro g hg hsome a b c ht
      have hg' : g < sp.gapRed.size := by have := hsp.2.2.2.2.2.2.1; omega
      have hspec := hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg'
      have hgsel : g ∈ ch.selected := by
        cases hv : sp.gapRed[g]! with
        | none => rw [hv] at hspec; simp [hspec.1] at hsome
        | some r =>
          rw [hv] at hspec
          by_cases hc : ch.isCrim[g]! = true
          · exact (hsel.2.2.2.2.2.1 g hg').mp hc
          · simp only [hc] at hspec; simp [hspec.1] at hsome
      exact hsel.2.2.2.2.2.2.2.1 hfp g hgsel a b c ht
    have hins := insertEmptyDfsM_spec hmap_eq hmap_lt hmap_mono hgap_sp hempty
      T_B 0 (sp.H_B.size - 1) hvt hlc (fun _ _ _ h ↦ h)
    dsimp only at hins
    rw [hsh0, hshL] at hins
    have ht_ins := hins.1
    refine ⟨?_, hpa.2.1, hpa.2.2.1, hpa.2.2.2.1, ?_,
      hpa.2.2.2.2.2.2.2.1, hpa.2.2.2.2.2.2.2.2.1, hpa.2.2.2.2.2.2.2.2.2.1,
      hpa.2.2.2.2.2.2.2.2.2.2.1, hpa.2.2.2.2.2.2.2.2.2.2.2.1,
      hpa.2.2.2.2.2.2.2.2.2.2.2.2.1, hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hins.2.1, hins.2.2.1, hprog⟩
    · change (indexArcTriM sp.H_B.size T_B).time + ((selectCrimsonM H sp tbl).time +
        ((buildPartitionArraysM H sp ch.isCrim).time +
          (insertEmptyDfsM pa.shiftB pa.gapCrimIdx T_B).time)) ≤ 1600 * H.size
      omega
    · change 2 ≤ pa.origP1.size; omega
  · -- Path B:
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
    have hfp_f : ch.isFastPath = false := Bool.eq_false_iff.mpr hfp
    obtain ⟨hsel_ne, hsel_disj, hrm_iff⟩ := hsel.2.2.2.2.2.2.2.2 hfp_f
    have hgap_sel : ∀ g ∈ ch.selected,
        pa.gapCrimIdx[g]! = some (pa.shiftB[g]! + 1) ∧
        pa.shiftB[g]! + 1 < pa.H_P1.size ∧
        pa.H_P1[pa.shiftB[g]! + 1]! = sp.gapPt H g ∧
        pa.shiftB[g + 1]! = pa.shiftB[g]! + 2 := by
      intro g hg
      have hg_red := hsel.2.2.1 g hg
      have hrm := (hsp.2.2.2.2.2.2.2.2.2.2.2.1 g).mp hg_red
      have hspec := hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hrm.1
      have hct : ch.isCrim[g]! = true := (hsel.2.2.2.2.2.1 g hrm.1).mpr hg
      cases hv : sp.gapRed[g]! with
      | none => simp [hv] at hrm
      | some r =>
        rw [hv] at hspec; simp only [hct, ↓reduceIte] at hspec
        exact ⟨hspec.1, by omega, by rw [BlueRedSplit.gapPt_eq, hv]; exact hspec.2.2.2.1,
          hspec.2.2.2.2⟩
    have hgap_unsel : ∀ g, g + 1 < sp.H_B.size → g ∉ ch.selected →
        pa.shiftB[g + 1]! = pa.shiftB[g]! + 1 := by
      intro g hg hnot
      have hg' : g < sp.gapRed.size := by have := hsp.2.2.2.2.2.2.1; omega
      have hspec := hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg'
      have hcf : ¬ ch.isCrim[g]! = true := fun ht ↦ hnot ((hsel.2.2.2.2.2.1 g hg').mp ht)
      cases hv : sp.gapRed[g]! with
      | none => rw [hv] at hspec; exact hspec.2
      | some r => rw [hv] at hspec; simp only [hcf] at hspec; exact hspec.2
    have htime_ins := (insertCrimsonDfsM_time sp.H_B (sp.gapPt H) pa.shiftB pa.gapCrimIdx
      ch.rootMap tbl.tag).1
    rw [TagArcTri.numTris_eraseTag, htbl.2.1] at htime_ins
    have hins := (insertCrimsonDfsM_spec hH hsp hvt hlc hpa.2.2.2.2.2.2.2.2.2.1
      hmap_eq hmap_lt hmap_mono hsel.2.2.1 hsel_ne hsel_disj hgap_sel hgap_unsel hrm_iff
      tbl.tag 0 (sp.H_B.size - 1) none 0
      (by rw [htbl.2.1]; exact hvt) (by rw [htbl.2.1]; exact hlc) htbl.2.2.2.2.1
      (fun a b c h ↦ by rwa [htbl.2.1] at h)).1
    have hroot_nsi : tagNoSelInside sp.H_B (sp.gapPt H) ch.selected ch.rootMap tbl.tag := by
      cases htg : tbl.tag with
      | edge l' r' =>
        intro hl'
        have hT_edge : T_B = .edge l' r' := by rw [← htbl.2.1, htg]; rfl
        have hne := hsel_ne l' hl'
        simp [hT_edge, ArcTri.cavRoot_edge] at hne
      | tri id l' m' r' L R =>
        have hmt_r := htbl.2.2.2.2.1; rw [htg] at hmt_r
        rcases hmt_r with ⟨hid, hnd, _, _⟩
        intro g hg hcav
        have hT_tri : T_B = .tri l' m' r' L.eraseTag R.eraseTag := by
          rw [← htbl.2.1, htg]; rfl
        have hb : (!lexPosBool (orient3D sp.H_B[l']! sp.H_B[m']! sp.H_B[r']! (sp.gapPt H g))) =
          true := by
          simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lexPosBool_eq_true]; exact hcav
        have hcr : T_B.cavRoot sp.H_B (sp.gapPt H g) g = some (l', m', r') := by
          rw [hT_tri]; simp [ArcTri.cavRoot_tri, hb]
        exact (hrm_iff id hid g).mpr ⟨hg, by simpa [hnd] using hcr⟩
    have hins_ok := hins hroot_nsi
    dsimp only at hins_ok
    rw [hsh0, hshL] at hins_ok
    refine ⟨?_, hpa.2.1, hpa.2.2.1, hpa.2.2.2.1, ?_,
      hpa.2.2.2.2.2.2.2.1, hpa.2.2.2.2.2.2.2.2.1, hpa.2.2.2.2.2.2.2.2.2.1,
      hpa.2.2.2.2.2.2.2.2.2.2.1, hpa.2.2.2.2.2.2.2.2.2.2.2.1,
      hpa.2.2.2.2.2.2.2.2.2.2.2.2.1, hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hins_ok.1, hins_ok.2.1, hprog⟩
    · change (indexArcTriM sp.H_B.size T_B).time + ((selectCrimsonM H sp tbl).time +
        ((buildPartitionArraysM H sp ch.isCrim).time +
          (insertCrimsonDfsM sp.H_B (sp.gapPt H) pa.shiftB pa.gapCrimIdx ch.rootMap
            tbl.tag).time)) ≤ 1600 * H.size
      omega
    · change 2 ≤ pa.origP1.size; omega

end

end Papers.arxiv_2007_08123
