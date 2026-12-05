module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AGSS Dual-Tree Structure and Cavity Root Specification

This module defines the pure dual-tree triangle list, depths, parent pointers, boundary triangles,
cavity lists, and cavity roots for `ArcTri`, and proves that every non-empty cavity `K(p)` is a
connected parent-closed subtree rooted at `cavRoot` containing `bndTriOf`.

## Main definitions
* `ArcTri.triList`, `ArcTri.triDepth`, `ArcTri.triParent`, `ArcTri.bndTriOf`: dual-tree topology.
* `ArcTri.cavList`, `ArcTri.cavRoot`: cavity triangles and minimum-depth root of `K(p)`.

## Main results
* `ArcTri.triList_nodup`, `ArcTri.mem_triList_iff`, `ArcTri.triList_length`.
* `ArcTri.cavRoot_spec`, `ArcTri.bndTriOf_inCavity_iff`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Pure `ArcTri` triangle/cavity sets, paths, and connectivity -/

/-- Exact finite set of triangle triples `(a, b, c)` contained in an `ArcTri`. -/
@[expose] def ArcTri.triList : ArcTri → List (ℕ × ℕ × ℕ)
  | .edge _ _ => []
  | .tri l m r L R => (l, m, r) :: (L.triList ++ R.triList)

/-- `ArcTri.triList` on an edge is `[]`. -/
theorem ArcTri.triList_edge (l r : ℕ) : (ArcTri.edge l r).triList = [] := rfl

/-- `ArcTri.triList` on a triangle node. -/
theorem ArcTri.triList_tri (l m r : ℕ) (L R : ArcTri) :
    (ArcTri.tri l m r L R).triList = (l, m, r) :: (L.triList ++ R.triList) := rfl

theorem ArcTri.mem_triList_iff {t : ArcTri} {a b c : ℕ} :
    (a, b, c) ∈ t.triList ↔ t.HasTri a b c := by
  induction t with
  | edge _ _ => simp [triList, HasTri]
  | tri l m r L R ihL ihR =>
    simp only [triList, HasTri, List.mem_cons, List.mem_append, Prod.mk.injEq, ihL, ihR]

theorem ArcTri.triList_length (t : ArcTri) : t.triList.length = t.numTris := by
  induction t with
  | edge _ _ => rfl
  | tri _ _ _ L R ihL ihR => simp [triList, numTris, ihL, ihR]; omega

theorem ArcTri.triList_nodup {k : ℕ} :
    ∀ {t : ArcTri} {l r : ℕ}, t.Valid k l r → t.triList.Nodup := by
  intro t
  induction t with
  | edge _ _ => intro _ _ _; simp [triList]
  | tri l' m' r' L R ihL ihR =>
    intro l r hv
    rcases hv with ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩
    simp only [triList, List.nodup_cons, List.mem_append, mem_triList_iff, List.nodup_append]
    refine ⟨?_, ihL hvL, ihR hvR, ?_⟩
    · rintro (hL | hR)
      · have := hasTri_bounds hvL hL; omega
      · have := hasTri_bounds hvR hR; omega
    · rintro ⟨a, b, c⟩ hL ⟨a', b', c'⟩ hR heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      have hbL := hasTri_bounds hvL (mem_triList_iff.mp hL)
      have hbR := hasTri_bounds hvR (mem_triList_iff.mp hR)
      omega

/-- Exact tree depth of triangle `(a, b, c)` in `t` (`0` at root). -/
@[expose] def ArcTri.triDepth (a b c : ℕ) : ArcTri → ℕ
  | .edge _ _ => 0
  | .tri l m r L R =>
      if a = l ∧ b = m ∧ c = r then 0
      else if c ≤ m then 1 + L.triDepth a b c
      else 1 + R.triDepth a b c

/-- Parent triangle of `(a, b, c)` in `t` (`none` if `(a, b, c)` is the root or absent). -/
@[expose] def ArcTri.triParent (a b c : ℕ) : ArcTri → Option (ℕ × ℕ × ℕ)
  | .edge _ _ => none
  | .tri l m r L R =>
      if a = l ∧ b = m ∧ c = r then none
      else if c ≤ m then
        match L with
        | .edge _ _ => none
        | .tri lL mL rL _ _ =>
            if a = lL ∧ b = mL ∧ c = rL then some (l, m, r) else L.triParent a b c
      else
        match R with
        | .edge _ _ => none
        | .tri lR mR rR _ _ =>
            if a = lR ∧ b = mR ∧ c = rR then some (l, m, r) else R.triParent a b c

/-- Boundary triangle adjacent to boundary edge `(j, j + 1)` in `t`. -/
@[expose] def ArcTri.bndTriOf (j : ℕ) : ArcTri → Option (ℕ × ℕ × ℕ)
  | .edge _ _ => none
  | .tri l m r L R =>
      if j < m then
        match L with
        | .edge _ _ => some (l, m, r)
        | .tri _ _ _ _ _ => L.bndTriOf j
      else
        match R with
        | .edge _ _ => some (l, m, r)
        | .tri _ _ _ _ _ => R.bndTriOf j

/-- Exact cavity list of point `p` in `t`: all triangles of `t` satisfying `inCavity ... p`. -/
@[expose] noncomputable def ArcTri.cavList (H : Array Point2D) (t : ArcTri) (p : Point2D) :
    List (ℕ × ℕ × ℕ) :=
  t.triList.filter fun u ↦ !lexPosBool (orient3D H[u.1]! H[u.2.1]! H[u.2.2]! p)

theorem ArcTri.mem_cavList_iff {H : Array Point2D} {t : ArcTri} {p : Point2D} {a b c : ℕ} :
    (a, b, c) ∈ t.cavList H p ↔ t.HasTri a b c ∧ inCavity H[a]! H[b]! H[c]! p := by
  simp only [cavList, List.mem_filter, mem_triList_iff, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, lexPosBool_eq_true, inCavity_iff]

/-- Highest (minimum-depth) triangle of a cavity `K(p)` in `t` (`none` iff `K(p)` is empty). -/
@[expose] noncomputable def ArcTri.cavRoot (H : Array Point2D) (p : Point2D) (j : ℕ) :
    ArcTri → Option (ℕ × ℕ × ℕ)
  | .edge _ _ => none
  | .tri l m r L R =>
      if !lexPosBool (orient3D H[l]! H[m]! H[r]! p) then some (l, m, r)
      else if j < m then L.cavRoot H p j
      else R.cavRoot H p j

/-- `ArcTri.triDepth` on an edge is `0`. -/
theorem ArcTri.triDepth_edge (a b c l r : ℕ) : (ArcTri.edge l r).triDepth a b c = 0 := rfl

/-- `ArcTri.triDepth` on a triangle node. -/
theorem ArcTri.triDepth_tri (a b c l m r : ℕ) (L R : ArcTri) :
    (ArcTri.tri l m r L R).triDepth a b c =
      if a = l ∧ b = m ∧ c = r then 0
      else if c ≤ m then 1 + L.triDepth a b c else 1 + R.triDepth a b c := rfl

/-- `ArcTri.triParent` on an edge is `none`. -/
theorem ArcTri.triParent_edge (a b c l r : ℕ) : (ArcTri.edge l r).triParent a b c = none := rfl

/-- `ArcTri.triParent` on a triangle node. -/
theorem ArcTri.triParent_tri (a b c l m r : ℕ) (L R : ArcTri) :
    (ArcTri.tri l m r L R).triParent a b c =
      if a = l ∧ b = m ∧ c = r then none
      else if c ≤ m then
        match L with
        | .edge _ _ => none
        | .tri lL mL rL _ _ =>
            if a = lL ∧ b = mL ∧ c = rL then some (l, m, r) else L.triParent a b c
      else
        match R with
        | .edge _ _ => none
        | .tri lR mR rR _ _ =>
            if a = lR ∧ b = mR ∧ c = rR then some (l, m, r) else R.triParent a b c := rfl

/-- `ArcTri.bndTriOf` on an edge is `none`. -/
theorem ArcTri.bndTriOf_edge (j l r : ℕ) : (ArcTri.edge l r).bndTriOf j = none := rfl

/-- `ArcTri.bndTriOf` on a triangle node. -/
theorem ArcTri.bndTriOf_tri (j l m r : ℕ) (L R : ArcTri) :
    (ArcTri.tri l m r L R).bndTriOf j =
      if j < m then
        match L with | .edge _ _ => some (l, m, r) | .tri _ _ _ _ _ => L.bndTriOf j
      else
        match R with | .edge _ _ => some (l, m, r) | .tri _ _ _ _ _ => R.bndTriOf j := rfl

/-- `ArcTri.cavRoot` on an edge is `none`. -/
theorem ArcTri.cavRoot_edge (H : Array Point2D) (p : Point2D) (j l r : ℕ) :
    (ArcTri.edge l r).cavRoot H p j = none := rfl

/-- `ArcTri.cavRoot` on a triangle node. -/
theorem ArcTri.cavRoot_tri (H : Array Point2D) (p : Point2D) (j l m r : ℕ) (L R : ArcTri) :
    (ArcTri.tri l m r L R).cavRoot H p j =
      if !lexPosBool (orient3D H[l]! H[m]! H[r]! p) then some (l, m, r)
      else if j < m then L.cavRoot H p j else R.cavRoot H p j := rfl

/-- If `K(p)` is non-empty for a point `p` inserted at gap `j`, then `cavRoot` returns the unique
ancestor triangle of EVERY triangle in `K(p)`. -/
theorem ArcTri.cavRoot_spec {H : Array Point2D} {j : ℕ} {p : Point2D}
    (hj : j + 1 < H.size) (hH' : IsLowerLeftConvexChain (insertPointArr H j p).toList) :
    ∀ (t : ArcTri) (l r : ℕ), t.Valid H.size l r → t.LocallyConvex H →
      l ≤ j → j + 1 ≤ r →
      (t.cavRoot H p j = none → ∀ a b c, t.HasTri a b c → ¬ inCavity H[a]! H[b]! H[c]! p) ∧
      (∀ ra rb rc, t.cavRoot H p j = some (ra, rb, rc) →
        t.HasTri ra rb rc ∧ inCavity H[ra]! H[rb]! H[rc]! p ∧
        (∀ a b c, t.HasTri a b c → inCavity H[a]! H[b]! H[c]! p →
          ra ≤ a ∧ c ≤ rb.max rc ∧ c ≤ rc ∧
          t.triDepth ra rb rc ≤ t.triDepth a b c) ∧
        (∀ a b c, t.HasTri a b c → inCavity H[a]! H[b]! H[c]! p →
          (a = ra ∧ b = rb ∧ c = rc) ∨
          (∃ pa pb pc, t.triParent a b c = some (pa, pb, pc) ∧
            t.HasTri pa pb pc ∧ inCavity H[pa]! H[pb]! H[pc]! p))) := by
  intro t
  induction t with
  | edge l' r' =>
    intro l r _ _ _ _
    exact ⟨fun _ _ _ _ ht ↦ ht.elim, fun _ _ _ h ↦ by simp [cavRoot] at h⟩
  | tri l' m' r' L R ihL ihR =>
    intro l r hv hloc hlj hjr
    have hv0 := hv
    rcases hv with ⟨hl, hr, hlm, hmr, hrk, hvL, hvR⟩; subst l'; subst r'
    rcases hloc with ⟨hlocL, hlocR, hlL, hlR⟩
    have hpar_in_cav : ∀ (sub : ArcTri) (sl sr : ℕ), sub.Valid H.size sl sr → sub.LocallyConvex H →
        (match sub with | .edge _ _ => True | .tri u w v _ _ => inCavity H[u]! H[w]! H[v]! p) →
        ∀ a b c, sub.HasTri a b c → inCavity H[a]! H[b]! H[c]! p →
          (match sub with | .edge _ _ => False | .tri u w v _ _ => a = u ∧ b = w ∧ c = v) ∨
          (∃ pa pb pc, sub.triParent a b c = some (pa, pb, pc) ∧
            sub.HasTri pa pb pc ∧ inCavity H[pa]! H[pb]! H[pc]! p) := by
      intro sub
      induction sub with
      | edge _ _ => intro _ _ _ _ _ _ _ _ ht; exact ht.elim
      | tri ul um ur uL uR ihuL ihuR =>
        intro sl sr hvu hlcu hrcav a b c htu hcav
        rcases hvu with ⟨rfl, rfl, hum, hmr', _, hvuL, hvuR⟩
        rcases hlcu with ⟨_, _, hlcuL, hlcuR⟩
        rcases htu with ⟨rfl, rfl, rfl⟩ | htL | htR
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · right
          have hbL := hasTri_bounds hvuL htL
          have hnot_root : ¬(a = ul ∧ b = um ∧ c = ur) := by omega
          have hcm : c ≤ um := hbL.2.2.2.1
          cases uL with
          | edge _ _ => exact htL.elim
          | tri lL mL rL LL LR =>
            have hvuL' := hvuL
            rcases hvuL' with ⟨hlL_eq, hrL_eq, _, _, _, _, _⟩
            subst lL; subst rL
            by_cases h1 : a = ul ∧ b = mL ∧ c = um
            · refine ⟨ul, um, ur, ?_, Or.inl ⟨rfl, rfl, rfl⟩, hrcav⟩
              rw [triParent.eq_def]; simp only [hnot_root, hcm, ↓reduceIte]; simp [h1]
            · have hLcav : inCavity H[ul]! H[mL]! H[um]! p := by
                by_contra hnotL
                by_cases hgapL : ul ≤ j ∧ j + 1 ≤ um
                · exact hnotL ((gap_child_inCavity_of_root hj hH'
                    ⟨rfl, rfl, hum, hmr', by omega, hvuL, hvuR⟩
                    ⟨‹_›, ‹_›, hlcuL, hlcuR⟩ hrcav).1 hgapL)
                · exact not_inCavity_of_root_not_inCavity hj hH' hvuL hlcuL
                    (by omega) hnotL htL hcav
              rcases ihuL ul um hvuL hlcuL hLcav a b c htL hcav with
                hEq | ⟨pa, pb, pc, hp, ht, hc⟩
              · exact (h1 hEq).elim
              · refine ⟨pa, pb, pc, ?_, Or.inr (Or.inl ht), hc⟩
                rw [triParent.eq_def]; simp only [hnot_root, ↓reduceIte, hcm, h1]; exact hp
        · right
          have hbR := hasTri_bounds hvuR htR
          have hnot_root : ¬(a = ul ∧ b = um ∧ c = ur) := by omega
          have hcm : ¬(c ≤ um) := by omega
          cases uR with
          | edge _ _ => exact htR.elim
          | tri lR mR rR RL RR =>
            have hvuR' := hvuR
            rcases hvuR' with ⟨hlR_eq, hrR_eq, _, _, _, _, _⟩
            subst lR; subst rR
            by_cases h1 : a = um ∧ b = mR ∧ c = ur
            · refine ⟨ul, um, ur, ?_, Or.inl ⟨rfl, rfl, rfl⟩, hrcav⟩
              rw [triParent.eq_def]; simp only [hnot_root, hcm, ↓reduceIte]; simp [h1]
            · have hRcav : inCavity H[um]! H[mR]! H[ur]! p := by
                by_contra hnotR
                by_cases hgapR : um ≤ j ∧ j + 1 ≤ ur
                · exact hnotR ((gap_child_inCavity_of_root hj hH'
                    ⟨rfl, rfl, hum, hmr', by omega, hvuL, hvuR⟩
                    ⟨‹_›, ‹_›, hlcuL, hlcuR⟩ hrcav).2 hgapR)
                · exact not_inCavity_of_root_not_inCavity hj hH' hvuR hlcuR
                    (by omega) hnotR htR hcav
              rcases ihuR um ur hvuR hlcuR hRcav a b c htR hcav with
                hEq | ⟨pa, pb, pc, hp, ht, hc⟩
              · exact (h1 hEq).elim
              · refine ⟨pa, pb, pc, ?_, Or.inr (Or.inr ht), hc⟩
                rw [triParent.eq_def]; simp only [hnot_root, ↓reduceIte, hcm, h1]; exact hp
    by_cases hroot : inCavity H[l]! H[m']! H[r]! p
    · have hb : (!lexPosBool (orient3D H[l]! H[m']! H[r]! p)) = true := by
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lexPosBool_eq_true]
        exact hroot
      simp only [cavRoot, hb, ↓reduceIte]
      refine ⟨fun h ↦ by simp at h, ?_⟩
      intro ra rb rc hsome
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl, rfl⟩
      refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, hroot, ?_, ?_⟩
      · intro a b c ht _
        have hbd := hasTri_bounds hv0 ht
        simp only [triDepth, and_self, ↓reduceIte]
        exact ⟨hbd.1, le_trans hbd.2.2.2.1 (le_max_right m' r), hbd.2.2.2.1, Nat.zero_le _⟩
      · intro a b c ht hcav
        exact hpar_in_cav (.tri l m' r L R) l r hv0
          ⟨hlocL, hlocR, hlL, hlR⟩ hroot a b c ht hcav
    · have hb : (!lexPosBool (orient3D H[l]! H[m']! H[r]! p)) = false := by
        simp [lexPosBool_eq_true, show lexPos (orient3D H[l]! H[m']! H[r]! p) by
          simpa [inCavity_iff] using hroot]
      simp only [cavRoot, hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hjm : j < m'
      · simp only [hjm, ↓reduceIte]
        have hLrec := ihL l m' hvL hlL hlj (by omega)
        have hRnone : ∀ a b c, R.HasTri a b c → ¬ inCavity H[a]! H[b]! H[c]! p := by
          intro a b c htR
          cases R with
          | edge _ _ => exact htR.elim
          | tri lR mR rR RL RR =>
            have hR_not : ¬ inCavity H[lR]! H[mR]! H[rR]! p := by
              have hvR' := hvR
              rcases hvR' with ⟨hlR_eq, hrR_eq, hlmR, hmRr, _, _, _⟩
              subst lR; subst rR
              have hH := isLowerLeftConvexChain_of_insertPointArr hj hH'
              have getH : ∀ {k : ℕ} (hk : k < H.size),
                  H[k]! = H.toList[k]'(by simpa using hk) := fun hk ↦ by simp [hk]
              have getH' : ∀ {k : ℕ} (hk : k < H.size),
                  H[k]! = (insertPointArr H j p).toList[shiftIdx j k]'(by
                    rw [Array.length_toList, insertPointArr_size]
                    simp only [shiftIdx_eq]; split_ifs <;> omega) := by
                intro k hk; rw [← insertPointArr_shiftIdx H j k p hk]
                have hlt : shiftIdx j k < (insertPointArr H j p).size := by
                  rw [insertPointArr_size]; simp only [shiftIdx_eq]; split_ifs <;> omega
                simp [hlt]
              have getP : p = (insertPointArr H j p).toList[j + 1]'(by
                  rw [Array.length_toList, insertPointArr_size]; omega) := by
                have hlt : j + 1 < (insertPointArr H j p).size := by
                  rw [insertPointArr_size]; omega
                exact (insertPointArr_mid H j p (by omega)).symm.trans (by simp [hlt])
              have hpos_rt : lexPos (orient3D H[m']! H[r]! H[l]! p) := by
                rw [orient3D_cyc]; simpa [inCavity_iff] using hroot
              have hcr_rt : 0 < cross2D H[m']! H[r]! H[l]! := by
                rw [cross2D_cyc_lh, getH (by omega), getH (by omega), getH hrk]
                exact cross2D_pos_of_chain hH hlm hmr (by simpa using hrk)
              have hcr_R : 0 < cross2D H[m']! H[mR]! H[r]! := by
                rw [getH (by omega), getH (by omega), getH hrk]
                exact cross2D_pos_of_chain hH hlmR hmRr (by simpa using hrk)
              have hcr_mR : cross2D H[m']! H[r]! H[mR]! < 0 := by rw [cross2D_swap23_lh]; linarith
              have hcr_p : 0 < cross2D H[m']! H[r]! p := by
                rw [getP, getH' (by omega), getH' hrk]
                have h1 : j + 1 < shiftIdx j m' := by simp only [shiftIdx_eq]; split_ifs <;> omega
                have h2 : shiftIdx j m' < shiftIdx j r := by
                  simp only [shiftIdx_eq]; split_ifs <;> omega
                exact cross2D_pos_of_cycOrder hH'
                  (by rw [Array.length_toList, insertPointArr_size]
                      simp only [shiftIdx_eq]; split_ifs <;> omega)
                  (by rw [Array.length_toList, insertPointArr_size]
                      simp only [shiftIdx_eq]; split_ifs <;> omega)
                  (by rw [Array.length_toList, insertPointArr_size]; omega)
                  (Or.inr (Or.inr ⟨h1, h2⟩))
              have hlocR' : lexPos (orient3D H[m']! H[r]! H[l]! H[mR]!) := by rwa [orient3D_cyc]
              have hstep := (planeValLex_lt_across_edge hcr_rt hcr_mR hlocR').1 hcr_p
              have hsw : planeValLex H[m']! H[r]! H[mR]! p = planeValLex H[m']! H[mR]! H[r]! p := by
                simp only [planeValLex_eq, planeVal_swap23 _ _ _ _ _ hcr_R.ne']
              rw [hsw] at hstep
              have hpl := lexLt_trans hstep ((planeValLex_lt_zLex_iff hcr_rt).mpr hpos_rt)
              intro hcav; exact hcav ((planeValLex_lt_zLex_iff hcr_R).mp hpl)
            exact not_inCavity_of_root_not_inCavity hj hH' hvR hlR (Or.inr (by omega)) hR_not htR
        refine ⟨?_, ?_⟩
        · intro hnone a b c ht
          rcases ht with ⟨rfl, rfl, rfl⟩ | htL | htR
          · exact hroot
          · exact hLrec.1 hnone a b c htL
          · exact hRnone a b c htR
        · intro ra rb rc hsome
          obtain ⟨htL, hcav_r, hbnds_r, hpar_r⟩ := hLrec.2 ra rb rc hsome
          have hbd_r := hasTri_bounds hvL htL
          refine ⟨Or.inr (Or.inl htL), hcav_r, ?_, ?_⟩
          · intro a b c ht hcav
            rcases ht with ⟨rfl, rfl, rfl⟩ | htL' | htR'
            · exact (hroot hcav).elim
            · have hb := hbnds_r a b c htL' hcav
              have hbd_a := hasTri_bounds hvL htL'
              have hnr1 : ¬(ra = l ∧ rb = m' ∧ rc = r) := by omega
              have hnr2 : ¬(a = l ∧ b = m' ∧ c = r) := by omega
              simp only [triDepth, hnr1, hnr2, ↓reduceIte, hbd_r.2.2.2.1, hbd_a.2.2.2.1]
              exact ⟨hb.1, hb.2.1, hb.2.2.1, by omega⟩
            · exact (hRnone a b c htR' hcav).elim
          · intro a b c ht hcav
            rcases ht with ⟨rfl, rfl, rfl⟩ | htL' | htR'
            · exact (hroot hcav).elim
            · rcases hpar_r a b c htL' hcav with hEq | ⟨pa, pb, pc, hp, htP, hcP⟩
              · exact Or.inl hEq
              · right
                have hbd_a := hasTri_bounds hvL htL'
                have hnr : ¬(a = l ∧ b = m' ∧ c = r) := by omega
                cases L with
                | edge _ _ => exact htL'.elim
                | tri lL mL rL LL LR =>
                  have hne_L : ¬(a = lL ∧ b = mL ∧ c = rL) := by
                    intro hEq; simp [triParent, hEq] at hp
                  refine ⟨pa, pb, pc, ?_, Or.inr (Or.inl htP), hcP⟩
                  rw [triParent.eq_def]; simp only [hnr, ↓reduceIte, hbd_a.2.2.2.1, hne_L]; exact hp
            · exact (hRnone a b c htR' hcav).elim
      · simp only [hjm, ↓reduceIte]
        have hRrec := ihR m' r hvR hlR (by omega) hjr
        have hLnone : ∀ a b c, L.HasTri a b c → ¬ inCavity H[a]! H[b]! H[c]! p := by
          intro a b c htL
          cases L with
          | edge _ _ => exact htL.elim
          | tri lL mL rL LL LR =>
            have hL_not : ¬ inCavity H[lL]! H[mL]! H[rL]! p := by
              have hvL' := hvL
              rcases hvL' with ⟨hlL_eq, hrL_eq, hlmL, hmLm, _, _, _⟩
              subst lL; subst rL
              have hH := isLowerLeftConvexChain_of_insertPointArr hj hH'
              have getH : ∀ {k : ℕ} (hk : k < H.size),
                  H[k]! = H.toList[k]'(by simpa using hk) := fun hk ↦ by simp [hk]
              have getH' : ∀ {k : ℕ} (hk : k < H.size),
                  H[k]! = (insertPointArr H j p).toList[shiftIdx j k]'(by
                    rw [Array.length_toList, insertPointArr_size]
                    simp only [shiftIdx_eq]; split_ifs <;> omega) := by
                intro k hk; rw [← insertPointArr_shiftIdx H j k p hk]
                have hlt : shiftIdx j k < (insertPointArr H j p).size := by
                  rw [insertPointArr_size]; simp only [shiftIdx_eq]; split_ifs <;> omega
                simp [hlt]
              have getP : p = (insertPointArr H j p).toList[j + 1]'(by
                  rw [Array.length_toList, insertPointArr_size]; omega) := by
                have hlt : j + 1 < (insertPointArr H j p).size := by
                  rw [insertPointArr_size]; omega
                exact (insertPointArr_mid H j p (by omega)).symm.trans (by simp [hlt])
              have hpos_rt : lexPos (orient3D H[l]! H[m']! H[r]! p) := by
                simpa [inCavity_iff] using hroot
              have hcr_rt : 0 < cross2D H[l]! H[m']! H[r]! := by
                rw [getH (by omega), getH (by omega), getH hrk]
                exact cross2D_pos_of_chain hH hlm hmr (by simpa using hrk)
              have hcr_L : 0 < cross2D H[l]! H[mL]! H[m']! := by
                rw [getH (by omega), getH (by omega), getH (by omega)]
                exact cross2D_pos_of_chain hH hlmL hmLm (by simpa using (by omega : m' < H.size))
              have hcr_mL : cross2D H[l]! H[m']! H[mL]! < 0 := by rw [cross2D_swap23_lh]; linarith
              have hcr_p : 0 < cross2D H[l]! H[m']! p := by
                rw [getP, getH' (by omega), getH' (by omega)]
                have h1 : shiftIdx j l < shiftIdx j m' := by
                  simp only [shiftIdx_eq]; split_ifs <;> omega
                have h2 : shiftIdx j m' < j + 1 := by simp only [shiftIdx_eq]; split_ifs <;> omega
                exact cross2D_pos_of_chain hH' h1 h2
                  (by rw [Array.length_toList, insertPointArr_size]; omega)
              have hstep := (planeValLex_lt_across_edge hcr_rt hcr_mL hlocL).1 hcr_p
              have hsw : planeValLex H[l]! H[m']! H[mL]! p = planeValLex H[l]! H[mL]! H[m']! p := by
                simp only [planeValLex_eq, planeVal_swap23 _ _ _ _ _ hcr_L.ne']
              rw [hsw] at hstep
              have hpl := lexLt_trans hstep ((planeValLex_lt_zLex_iff hcr_rt).mpr hpos_rt)
              intro hcav; exact hcav ((planeValLex_lt_zLex_iff hcr_L).mp hpl)
            exact not_inCavity_of_root_not_inCavity hj hH' hvL hlL (Or.inl (by omega)) hL_not htL
        refine ⟨?_, ?_⟩
        · intro hnone a b c ht
          rcases ht with ⟨rfl, rfl, rfl⟩ | htL | htR
          · exact hroot
          · exact hLnone a b c htL
          · exact hRrec.1 hnone a b c htR
        · intro ra rb rc hsome
          obtain ⟨htR, hcav_r, hbnds_r, hpar_r⟩ := hRrec.2 ra rb rc hsome
          have hbd_r := hasTri_bounds hvR htR
          refine ⟨Or.inr (Or.inr htR), hcav_r, ?_, ?_⟩
          · intro a b c ht hcav
            rcases ht with ⟨rfl, rfl, rfl⟩ | htL' | htR'
            · exact (hroot hcav).elim
            · exact (hLnone a b c htL' hcav).elim
            · have hb := hbnds_r a b c htR' hcav
              have hbd_a := hasTri_bounds hvR htR'
              have hnr1 : ¬(ra = l ∧ rb = m' ∧ rc = r) := by omega
              have hnr2 : ¬(a = l ∧ b = m' ∧ c = r) := by omega
              have hnc1 : ¬(rc ≤ m') := by omega
              have hnc2 : ¬(c ≤ m') := by omega
              simp only [triDepth, hnr1, hnr2, hnc1, hnc2, ↓reduceIte]
              exact ⟨hb.1, hb.2.1, hb.2.2.1, by omega⟩
          · intro a b c ht hcav
            rcases ht with ⟨rfl, rfl, rfl⟩ | htL' | htR'
            · exact (hroot hcav).elim
            · exact (hLnone a b c htL' hcav).elim
            · rcases hpar_r a b c htR' hcav with hEq | ⟨pa, pb, pc, hp, htP, hcP⟩
              · exact Or.inl hEq
              · right
                have hbd_a := hasTri_bounds hvR htR'
                have hnr : ¬(a = l ∧ b = m' ∧ c = r) := by omega
                have hnc : ¬(c ≤ m') := by omega
                cases R with
                | edge _ _ => exact htR'.elim
                | tri lR mR rR RL RR =>
                  have hne_R : ¬(a = lR ∧ b = mR ∧ c = rR) := by
                    intro hEq; simp [triParent, hEq] at hp
                  refine ⟨pa, pb, pc, ?_, Or.inr (Or.inr htP), hcP⟩
                  rw [triParent.eq_def]; simp only [hnr, hnc, ↓reduceIte, hne_R]; exact hp

/-- Boundary-triangle criterion: `K(p)` is non-empty iff the unique triangle `bndTriOf j t`
touching `edge j (j+1)` is in `K(p)`. -/
theorem ArcTri.bndTriOf_inCavity_iff {H : Array Point2D} {j : ℕ} {p : Point2D}
    (hj : j + 1 < H.size) (hH' : IsLowerLeftConvexChain (insertPointArr H j p).toList) :
    ∀ (t : ArcTri) (l r : ℕ), t.Valid H.size l r → t.LocallyConvex H →
      l ≤ j → j + 1 ≤ r →
      (t.bndTriOf j = none → ∀ a b c, ¬ t.HasTri a b c) ∧
      (∀ ba bb bc, t.bndTriOf j = some (ba, bb, bc) →
        t.HasTri ba bb bc ∧
        (inCavity H[ba]! H[bb]! H[bc]! p ↔
          ∃ a b c, t.HasTri a b c ∧ inCavity H[a]! H[b]! H[c]! p)) := by
  intro t
  induction t with
  | edge l' r' =>
    intro l r _ _ _ _
    exact ⟨fun _ _ _ _ ht ↦ ht.elim, fun _ _ _ h ↦ by simp [bndTriOf] at h⟩
  | tri l' m' r' L R ihL ihR =>
    intro l r hv hloc hlj hjr
    have hv0 := hv
    rcases hv with ⟨hl, hr, hlm, hmr, hrk, hvL, hvR⟩; subst l'; subst r'
    rcases hloc with ⟨hlocL, hlocR, hlL, hlR⟩
    have hcr_root_iff := cavRoot_spec hj hH' (.tri l m' r L R) l r hv0 ⟨hlocL, hlocR, hlL, hlR⟩
      hlj hjr
    by_cases hjm : j < m'
    · cases L with
      | edge lL rL =>
        simp only [bndTriOf, hjm, ↓reduceIte]
        refine ⟨fun h ↦ by simp at h, ?_⟩
        intro ba bb bc hsome
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl, rfl⟩
        refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, ⟨fun hc ↦ ⟨l, m', r, Or.inl ⟨rfl, rfl, rfl⟩, hc⟩, ?_⟩⟩
        rintro ⟨a, b, c, ht, hcav⟩
        by_contra hnot
        have hcr_none : (ArcTri.tri l m' r (.edge lL rL) R).cavRoot H p j = none := by
          have hb : (!lexPosBool (orient3D H[l]! H[m']! H[r]! p)) = false := by
            simp [lexPosBool_eq_true, show lexPos (orient3D H[l]! H[m']! H[r]! p) by
              simpa [inCavity_iff] using hnot]
          simp [cavRoot, hb, hjm]
        exact hcr_root_iff.1 hcr_none a b c ht hcav
      | tri lL mL rL LL LR =>
        rw [bndTriOf.eq_def]; simp only [hjm, ↓reduceIte]
        have hLrec := ihL l m' hvL hlL hlj (by omega)
        refine ⟨fun h ↦ by
          have := hLrec.1 h lL mL rL (Or.inl ⟨rfl, rfl, rfl⟩); exact this.elim, ?_⟩
        intro ba bb bc hsome
        obtain ⟨htL, hiffL⟩ := hLrec.2 ba bb bc hsome
        refine ⟨Or.inr (Or.inl htL), ⟨fun hc ↦ ⟨ba, bb, bc, Or.inr (Or.inl htL), hc⟩, ?_⟩⟩
        rintro ⟨a, b, c, ht, hcav⟩
        rw [hiffL]
        by_cases hroot : inCavity H[l]! H[m']! H[r]! p
        · have hgapL := (gap_child_inCavity_of_root hj hH' hv0 ⟨hlocL, hlocR, hlL, hlR⟩ hroot).1
            ⟨hlj, by omega⟩
          exact ⟨lL, mL, rL, Or.inl ⟨rfl, rfl, rfl⟩, hgapL⟩
        · by_contra hnoL
          push Not at hnoL
          have hcrL_none : (ArcTri.tri lL mL rL LL LR).cavRoot H p j = none := by
            cases hcr : (ArcTri.tri lL mL rL LL LR).cavRoot H p j with
            | none => rfl
            | some u =>
              have hspecL := (cavRoot_spec hj hH' (.tri lL mL rL LL LR) l m' hvL hlL hlj
                (by omega)).2 u.1 u.2.1 u.2.2 hcr
              exact (hnoL u.1 u.2.1 u.2.2 hspecL.1 hspecL.2.1).elim
          have hcr_none : (ArcTri.tri l m' r (.tri lL mL rL LL LR) R).cavRoot H p j = none := by
            have hb : (!lexPosBool (orient3D H[l]! H[m']! H[r]! p)) = false := by
              simp [lexPosBool_eq_true, show lexPos (orient3D H[l]! H[m']! H[r]! p) by
                simpa [inCavity_iff] using hroot]
            rw [cavRoot]; simp only [hb, Bool.false_eq_true, ↓reduceIte, hjm, hcrL_none]
          exact hcr_root_iff.1 hcr_none a b c ht hcav
    · cases R with
      | edge lR rR =>
        simp only [bndTriOf, hjm, ↓reduceIte]
        refine ⟨fun h ↦ by simp at h, ?_⟩
        intro ba bb bc hsome
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl, rfl⟩
        refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, ⟨fun hc ↦ ⟨l, m', r, Or.inl ⟨rfl, rfl, rfl⟩, hc⟩, ?_⟩⟩
        rintro ⟨a, b, c, ht, hcav⟩
        by_contra hnot
        have hcr_none : (ArcTri.tri l m' r L (.edge lR rR)).cavRoot H p j = none := by
          have hb : (!lexPosBool (orient3D H[l]! H[m']! H[r]! p)) = false := by
            simp [lexPosBool_eq_true, show lexPos (orient3D H[l]! H[m']! H[r]! p) by
              simpa [inCavity_iff] using hnot]
          simp [cavRoot, hb, hjm]
        exact hcr_root_iff.1 hcr_none a b c ht hcav
      | tri lR mR rR RL RR =>
        rw [bndTriOf.eq_def]; simp only [hjm, ↓reduceIte]
        have hRrec := ihR m' r hvR hlR (by omega) hjr
        refine ⟨fun h ↦ by
          have := hRrec.1 h lR mR rR (Or.inl ⟨rfl, rfl, rfl⟩); exact this.elim, ?_⟩
        intro ba bb bc hsome
        obtain ⟨htR, hiffR⟩ := hRrec.2 ba bb bc hsome
        refine ⟨Or.inr (Or.inr htR), ⟨fun hc ↦ ⟨ba, bb, bc, Or.inr (Or.inr htR), hc⟩, ?_⟩⟩
        rintro ⟨a, b, c, ht, hcav⟩
        rw [hiffR]
        by_cases hroot : inCavity H[l]! H[m']! H[r]! p
        · have hgapR := (gap_child_inCavity_of_root hj hH' hv0 ⟨hlocL, hlocR, hlL, hlR⟩ hroot).2
            ⟨by omega, hjr⟩
          exact ⟨lR, mR, rR, Or.inl ⟨rfl, rfl, rfl⟩, hgapR⟩
        · by_contra hnoR
          push Not at hnoR
          have hcrR_none : (ArcTri.tri lR mR rR RL RR).cavRoot H p j = none := by
            cases hcr : (ArcTri.tri lR mR rR RL RR).cavRoot H p j with
            | none => rfl
            | some u =>
              have hspecR := (cavRoot_spec hj hH' (.tri lR mR rR RL RR) m' r hvR hlR (by omega)
                hjr).2 u.1 u.2.1 u.2.2 hcr
              exact (hnoR u.1 u.2.1 u.2.2 hspecR.1 hspecR.2.1).elim
          have hcr_none : (ArcTri.tri l m' r L (.tri lR mR rR RL RR)).cavRoot H p j = none := by
            have hb : (!lexPosBool (orient3D H[l]! H[m']! H[r]! p)) = false := by
              simp [lexPosBool_eq_true, show lexPos (orient3D H[l]! H[m']! H[r]! p) by
                simpa [inCavity_iff] using hroot]
            rw [cavRoot]; simp only [hb, Bool.false_eq_true, ↓reduceIte, hjm, hcrR_none]
          exact hcr_root_iff.1 hcr_none a b c ht hcav


end

end Papers.arxiv_2007_08123
