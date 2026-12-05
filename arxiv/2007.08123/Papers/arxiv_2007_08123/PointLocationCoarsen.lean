module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.PointLocationRing
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Independent-Star Coarsening Validity for Planar Triangulations

Proves `coarsen_preserves_valid`: simultaneously removing an independent set of interior vertices
from a conforming planar triangulation `P : PlanarTri` and re-triangulating each resulting star
polygon preserves `PlanarTri.Valid`.

## Main results
* `coarsen_preserves_valid`: independent-star coarsening preserves `PlanarTri.Valid`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 4: Coarsening round preserves `PlanarTri.Valid` -/

/-- Helper: signed edge balance is preserved when each star `incIds w` is replaced by a
ring-conforming triangulation `repTris w`. -/
private theorem coarsen_edgeBalanced {P : PlanarTri} (hP : P.Valid) {I : List ℕ}
    (rings : ℕ → List ℕ) (repTris : ℕ → List (ℕ × ℕ × ℕ))
    (hrings : ∀ w ∈ I,
      3 ≤ (rings w).length ∧
      (((List.range P.tris.size).filter fun id ↦ triHasVertBool w P.tris[id]!).map fun id ↦
        ((rotTriTo w P.tris[id]!).2.1, (rotTriTo w P.tris[id]!).2.2)).Perm
        (ringDirectedEdges (rings w)))
    (hrep_conf : ∀ w ∈ I, ConformsToRing (rings w) (repTris w))
    {survIds : List ℕ} {newTris : Array (ℕ × ℕ × ℕ)}
    (hpart_ids : (List.range P.tris.size).Perm (survIds ++ I.flatMap fun w ↦
      (List.range P.tris.size).filter fun id ↦ triHasVertBool w P.tris[id]!))
    (hnew_perm : newTris.toList.Perm
      ((survIds.map fun id ↦ P.tris[id]!) ++ I.flatMap repTris)) :
    EdgeBalanced [0, 1, 2] newTris.toList := by
  set incIds : ℕ → List ℕ := fun w ↦
    (List.range P.tris.size).filter fun id ↦ triHasVertBool w P.tris[id]!
  have hflat_perm : ∀ L₁ L₂ : List (ℕ × ℕ × ℕ), L₁.Perm L₂ →
      (trisDirectedEdges L₁).Perm (trisDirectedEdges L₂) :=
    fun _ _ hp ↦ hp.flatMap (fun _ _ ↦ List.Perm.refl _)
  have hinc_bal : ∀ w ∈ I, ∀ u v : ℕ,
      ((trisDirectedEdges ((incIds w).map fun id ↦ P.tris[id]!)).count (u, v) : ℤ) -
      ((trisDirectedEdges ((incIds w).map fun id ↦ P.tris[id]!)).count (v, u) : ℤ) =
      ((ringDirectedEdges (rings w)).count (u, v) : ℤ) -
      ((ringDirectedEdges (rings w)).count (v, u) : ℤ) := by
    intro w hw u v
    have hpm := (hrings w hw).2
    have hrot_list : (trisDirectedEdges ((incIds w).map fun id ↦ P.tris[id]!)).Perm
        ((incIds w).flatMap fun id ↦
          let tr := rotTriTo w P.tris[id]!
          [(w, tr.2.1), (tr.2.1, tr.2.2), (tr.2.2, w)]) := by
      have hsub : ∀ id ∈ incIds w, triHasVert w P.tris[id]! := by
        intro id hid
        simp only [incIds, List.mem_filter, triHasVertBool_eq_true] at hid; exact hid.2
      rw [trisDirectedEdges_eq, List.flatMap_map]
      have hgen : ∀ (L : List ℕ), (∀ id ∈ L, triHasVert w P.tris[id]!) →
          (L.flatMap fun id ↦ [(P.tris[id]!.1, P.tris[id]!.2.1),
            (P.tris[id]!.2.1, P.tris[id]!.2.2), (P.tris[id]!.2.2, P.tris[id]!.1)]).Perm
          (L.flatMap fun id ↦
            let tr := rotTriTo w P.tris[id]!
            [(w, tr.2.1), (tr.2.1, tr.2.2), (tr.2.2, w)]) := by
        intro L; induction L with
        | nil => intro _; exact List.Perm.refl _
        | cons id ids ih =>
          intro hL
          have hwt := hL id (List.mem_cons_self ..)
          have h1 := (rotTriTo_dirEdges_perm w P.tris[id]!).2
          rw [rotTriTo_fst hwt] at h1
          exact h1.symm.append (ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
      exact hgen (incIds w) hsub
    have hsplit3 : ∀ (L : List (ℕ × ℕ)),
        (L.flatMap fun p ↦ [(w, p.1), (p.1, p.2), (p.2, w)]).Perm
        (L ++ (L.map fun p ↦ (w, p.1)) ++ (L.map fun p ↦ (p.2, w))) := by
      intro L; induction L with
      | nil => simp
      | cons p ps ih =>
        simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append,
          List.append_assoc] at ih ⊢
        refine (List.Perm.cons (w, p.1) (List.Perm.cons (p.1, p.2)
          (List.Perm.cons (p.2, w) ih))).trans ?_
        have pA : ((w, p.1) :: (p.1, p.2) :: (p.2, w) ::
            (ps ++ ((ps.map fun q ↦ (w, q.1)) ++ (ps.map fun q ↦ (q.2, w))))).Perm
          ((p.1, p.2) :: (w, p.1) :: (p.2, w) ::
            (ps ++ ((ps.map fun q ↦ (w, q.1)) ++ (ps.map fun q ↦ (q.2, w))))) :=
          List.Perm.swap ..
        refine pA.trans (List.Perm.cons (p.1, p.2) ?_)
        have h1' : ((w, p.1) :: (p.2, w) ::
            (ps ++ ((ps.map fun q ↦ (w, q.1)) ++ (ps.map fun q ↦ (q.2, w))))).Perm
          ((w, p.1) :: (ps ++ ((p.2, w) ::
            ((ps.map fun q ↦ (w, q.1)) ++ (ps.map fun q ↦ (q.2, w)))))) :=
          List.Perm.cons (w, p.1) List.perm_middle.symm
        have pB : ((w, p.1) :: (p.2, w) ::
            (ps ++ ((ps.map fun q ↦ (w, q.1)) ++ (ps.map fun q ↦ (q.2, w))))).Perm
          (ps ++ ((w, p.1) :: (p.2, w) ::
            ((ps.map fun q ↦ (w, q.1)) ++ (ps.map fun q ↦ (q.2, w))))) :=
          h1'.trans List.perm_middle.symm
        exact pB.trans (List.Perm.append_left ps (List.Perm.cons (w, p.1) List.perm_middle.symm))
    set L_w := (incIds w).map fun id ↦
      ((rotTriTo w P.tris[id]!).2.1, (rotTriTo w P.tris[id]!).2.2)
    have htot_perm : (trisDirectedEdges ((incIds w).map fun id ↦ P.tris[id]!)).Perm
        (ringDirectedEdges (rings w) ++
          ((ringDirectedEdges (rings w)).map fun p ↦ (w, p.1)) ++
          ((ringDirectedEdges (rings w)).map fun p ↦ (p.2, w))) := by
      have h1 : ((incIds w).flatMap fun id ↦
          let tr := rotTriTo w P.tris[id]!
          [(w, tr.2.1), (tr.2.1, tr.2.2), (tr.2.2, w)]) =
          L_w.flatMap fun p ↦ [(w, p.1), (p.1, p.2), (p.2, w)] := by
        simp [L_w, List.flatMap_map]
      rw [h1] at hrot_list
      exact (hrot_list.trans (hsplit3 L_w)).trans
        ((hpm.append (hpm.map _)).append (hpm.map _))
    have hfst_eq : ((ringDirectedEdges (rings w)).map Prod.fst) = rings w := by
      apply List.ext_getElem (by simp [ringDirectedEdges_eq])
      intro k hk1 _
      simp only [ringDirectedEdges_eq, List.getElem_map, List.getElem_range]
      rw [getElem!_pos (rings w) k (by simpa [ringDirectedEdges_eq] using hk1)]
    have hsnd_eq : ((ringDirectedEdges (rings w)).map Prod.snd) = (rings w).rotate 1 := by
      apply List.ext_getElem (by simp [ringDirectedEdges_eq])
      intro k hk1 _
      simp only [ringDirectedEdges_eq, List.getElem_map, List.getElem_range, List.getElem_rotate]
      rw [getElem!_pos (rings w) ((k + 1) % (rings w).length)
        (Nat.mod_lt _ (by have := (hrings w hw).1; omega))]
    have hspoke_eq : ∀ x y : ℕ,
        (((ringDirectedEdges (rings w)).map fun p ↦ (w, p.1)).count (x, y)) =
        (((ringDirectedEdges (rings w)).map fun p ↦ (p.2, w)).count (y, x)) := by
      intro x y
      have h1 : ((ringDirectedEdges (rings w)).map fun p ↦ (w, p.1)) =
          (rings w).map fun a ↦ (w, a) := by
        conv_rhs => rw [← hfst_eq, List.map_map]
        rfl
      have h2 : ((ringDirectedEdges (rings w)).map fun p ↦ (p.2, w)) =
          ((rings w).rotate 1).map fun a ↦ (a, w) := by
        conv_rhs => rw [← hsnd_eq, List.map_map]
        rfl
      rw [h1, h2, ((List.rotate_perm (rings w) 1).map fun a ↦ (a, w)).count_eq]
      induction rings w with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons, List.count_cons, beq_iff_eq, Prod.mk.injEq, ih]
        by_cases h1' : w = x ∧ a = y <;> simp [h1', and_comm]
    rw [htot_perm.count_eq, htot_perm.count_eq, List.count_append, List.count_append,
      List.count_append, List.count_append, hspoke_eq u v, hspoke_eq v u]
    omega
  have hflat_bal : ∀ (L : List ℕ), (∀ w ∈ L, w ∈ I) → ∀ u v : ℕ,
      ((trisDirectedEdges (L.flatMap repTris)).count (u, v) : ℤ) -
      ((trisDirectedEdges (L.flatMap repTris)).count (v, u) : ℤ) =
      ((trisDirectedEdges ((L.flatMap incIds).map fun id ↦ P.tris[id]!)).count (u, v) : ℤ) -
      ((trisDirectedEdges ((L.flatMap incIds).map fun id ↦ P.tris[id]!)).count (v, u) : ℤ) := by
    intro L; induction L with
    | nil => intro _ _ _; simp [trisDirectedEdges_eq]
    | cons w ws ih =>
      intro hsub u v
      have hw := hsub w (List.mem_cons_self ..)
      have h1 := (hrep_conf w hw).2 u v
      have h2 := hinc_bal w hw u v
      have hrec := ih (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)) u v
      simp only [List.flatMap_cons, List.map_append, trisDirectedEdges_eq, List.flatMap_append,
        List.count_append] at h1 h2 hrec ⊢
      omega
  intro u v
  have hp_old : (P.tris.toList).Perm
      ((survIds.map fun id ↦ P.tris[id]!) ++ ((I.flatMap incIds).map fun id ↦ P.tris[id]!)) := by
    have hrange : P.tris.toList = (List.range P.tris.size).map fun id ↦ P.tris[id]! := by
      apply List.ext_getElem (by simp)
      intro k hk1 _; simp only [List.getElem_map, List.getElem_range]
      rw [getElem!_pos P.tris k (by simpa using hk1)]; rfl
    rw [hrange, ← List.map_append]; exact hpart_ids.map _
  rw [(hflat_perm _ _ hnew_perm).count_eq, (hflat_perm _ _ hnew_perm).count_eq]
  have hbal_P := hP.2.2.2.2.2.2.2.2.2.2.2.2 u v
  rw [(hflat_perm _ _ hp_old).count_eq, (hflat_perm _ _ hp_old).count_eq] at hbal_P
  have hfb := hflat_bal I (fun _ h ↦ h) u v
  simp only [trisDirectedEdges_eq, List.flatMap_append, List.count_append] at hbal_P hfb ⊢
  omega

/-- Helper: pairwise disjointness of open triangles after independent-star coarsening. -/
private theorem coarsen_openTri_disj {P : PlanarTri} (hP : P.Valid) {I : List ℕ} (hI_nd : I.Nodup)
    (hI_indep : ∀ w₁ ∈ I, ∀ w₂ ∈ I, w₁ ≠ w₂ →
      ∀ i < P.tris.size, ¬ (triHasVert w₁ P.tris[i]! ∧ triHasVert w₂ P.tris[i]!))
    (rings : ℕ → List ℕ) (repTris : ℕ → List (ℕ × ℕ × ℕ))
    (hrep_pos : ∀ w ∈ I, ∀ t ∈ repTris w, 0 < cross2D P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]!)
    (hrep_disj : ∀ w ∈ I, ∀ a b (ha : a < (repTris w).length) (hb : b < (repTris w).length),
      a ≠ b →
      OpenTri P.verts[(repTris w)[a].1]! P.verts[(repTris w)[a].2.1]! P.verts[(repTris w)[a].2.2]! ∩
      OpenTri P.verts[(repTris w)[b].1]! P.verts[(repTris w)[b].2.1]! P.verts[(repTris w)[b].2.2]! =
        ∅)
    (hrep_cov : ∀ w ∈ I, ∀ q : Point2D,
      (∃ t ∈ repTris w, q ∈ ClosedTri P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]!) ↔
      q ∈ StarUnion P.verts[w]! ((rings w).map fun u ↦ P.verts[u]!))
    (hstar_eq_inc : ∀ w ∈ I, ∀ q : Point2D,
      q ∈ StarUnion P.verts[w]! ((rings w).map fun u ↦ P.verts[u]!) ↔
      ∃ id ∈ (List.range P.tris.size).filter (fun id ↦ triHasVertBool w P.tris[id]!),
        q ∈ ClosedTri P.verts[P.tris[id]!.1]!
          P.verts[P.tris[id]!.2.1]! P.verts[P.tris[id]!.2.2]!)
    {newTris : Array (ℕ × ℕ × ℕ)}
    (hnew_perm : newTris.toList.Perm
      (((List.range P.tris.size).filter fun id ↦ I.all fun w ↦ !triHasVertBool w P.tris[id]!).map
          (fun id ↦ P.tris[id]!) ++ I.flatMap repTris)) :
    ∀ i j, i < newTris.size → j < newTris.size → i ≠ j →
      OpenTri P.verts[newTris[i]!.1]! P.verts[newTris[i]!.2.1]! P.verts[newTris[i]!.2.2]! ∩
      OpenTri P.verts[newTris[j]!.1]! P.verts[newTris[j]!.2.1]! P.verts[newTris[j]!.2.2]! = ∅ := by
  set survIds := (List.range P.tris.size).filter fun id ↦
    I.all fun w ↦ !triHasVertBool w P.tris[id]!
  set incIds : ℕ → List ℕ := fun w ↦
    (List.range P.tris.size).filter fun id ↦ triHasVertBool w P.tris[id]!
  set L := (survIds.map fun id ↦ P.tris[id]!) ++ I.flatMap repTris
  have hrep_disj_old : ∀ w ∈ I, ∀ t ∈ repTris w, ∀ id < P.tris.size, id ∉ incIds w →
      OpenTri P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]! ∩
      OpenTri P.verts[P.tris[id]!.1]!
        P.verts[P.tris[id]!.2.1]! P.verts[P.tris[id]!.2.2]! = ∅ := by
    intro w hw t ht id hid hnot_w
    let cover := (incIds w).map fun jd ↦
      (P.verts[P.tris[jd]!.1]!, P.verts[P.tris[jd]!.2.1]!, P.verts[P.tris[jd]!.2.2]!)
    refine openTri_disjoint_of_subset_closedUnion (cover := cover) ?_ ?_ ?_
    · intro z hz
      have hst := (hrep_cov w hw z).mp ⟨t, ht, openTri_subset_closedTri _ _ _ hz⟩
      obtain ⟨jd, hjd, hzj⟩ := (hstar_eq_inc w hw z).mp hst
      exact ⟨_, List.mem_map.mpr ⟨jd, hjd, rfl⟩, hzj⟩
    · intro ct hct
      obtain ⟨jd, hjd, rfl⟩ := List.mem_map.mp hct
      have hjd_lt : jd < P.tris.size := by
        simp only [incIds, List.mem_filter, List.mem_range] at hjd; exact hjd.1
      exact hP.2.2.2.2.2.2.2.2.2.2.1 jd id hjd_lt hid (fun h ↦ hnot_w (h ▸ hjd))
    · intro ct hct
      obtain ⟨jd, hjd, rfl⟩ := List.mem_map.mp hct
      have hjd_lt : jd < P.tris.size := by
        simp only [incIds, List.mem_filter, List.mem_range] at hjd; exact hjd.1
      exact (hP.2.2.2.2.2.2.2.2.2.1 jd hjd_lt).2.2.2.2.2.2
  have hrep_disj_rep : ∀ w₁ ∈ I, ∀ w₂ ∈ I, w₁ ≠ w₂ → ∀ t₁ ∈ repTris w₁, ∀ t₂ ∈ repTris w₂,
      OpenTri P.verts[t₁.1]! P.verts[t₁.2.1]! P.verts[t₁.2.2]! ∩
      OpenTri P.verts[t₂.1]! P.verts[t₂.2.1]! P.verts[t₂.2.2]! = ∅ := by
    intro w₁ hw₁ w₂ hw₂ hne t₁ ht₁ t₂ ht₂
    let cover := (incIds w₁).map fun jd ↦
      (P.verts[P.tris[jd]!.1]!, P.verts[P.tris[jd]!.2.1]!, P.verts[P.tris[jd]!.2.2]!)
    refine openTri_disjoint_of_subset_closedUnion (cover := cover) ?_ ?_ ?_
    · intro z hz
      have hst := (hrep_cov w₁ hw₁ z).mp ⟨t₁, ht₁, openTri_subset_closedTri _ _ _ hz⟩
      obtain ⟨jd, hjd, hzj⟩ := (hstar_eq_inc w₁ hw₁ z).mp hst
      exact ⟨_, List.mem_map.mpr ⟨jd, hjd, rfl⟩, hzj⟩
    · intro ct hct
      obtain ⟨jd, hjd, rfl⟩ := List.mem_map.mp hct
      have hjd_lt : jd < P.tris.size := by
        simp only [incIds, List.mem_filter, List.mem_range] at hjd; exact hjd.1
      have hnot2 : jd ∉ incIds w₂ := by
        intro h2
        simp only [incIds, List.mem_filter, List.mem_range, triHasVertBool_eq_true] at hjd h2
        exact hI_indep w₁ hw₁ w₂ hw₂ hne jd hjd.1 ⟨hjd.2, h2.2⟩
      rw [Set.inter_comm]
      exact hrep_disj_old w₂ hw₂ t₂ ht₂ jd hjd_lt hnot2
    · intro ct hct
      obtain ⟨jd, hjd, rfl⟩ := List.mem_map.mp hct
      have hjd_lt : jd < P.tris.size := by
        simp only [incIds, List.mem_filter, List.mem_range] at hjd; exact hjd.1
      exact (hP.2.2.2.2.2.2.2.2.2.1 jd hjd_lt).2.2.2.2.2.2
  have hflat_disj : ∀ (W : List ℕ), W.Nodup → (∀ w ∈ W, w ∈ I) →
      ∀ a b (ha : a < (W.flatMap repTris).length) (hb : b < (W.flatMap repTris).length), a ≠ b →
        OpenTri P.verts[(W.flatMap repTris)[a].1]! P.verts[(W.flatMap repTris)[a].2.1]!
          P.verts[(W.flatMap repTris)[a].2.2]! ∩
        OpenTri P.verts[(W.flatMap repTris)[b].1]! P.verts[(W.flatMap repTris)[b].2.1]!
          P.verts[(W.flatMap repTris)[b].2.2]! = ∅ := by
    intro W; induction W with
    | nil => intro _ _ a _ ha; simp at ha
    | cons w ws ih =>
      intro hnd hsub a b ha hb hne
      obtain ⟨hw_not, hnd_ws⟩ := List.nodup_cons.mp hnd
      have hwI := hsub w (List.mem_cons_self ..)
      simp only [List.flatMap_cons, List.length_append] at ha hb
      by_cases ha1 : a < (repTris w).length <;> by_cases hb1 : b < (repTris w).length
      · simp only [List.flatMap_cons, List.getElem_append_left ha1, List.getElem_append_left hb1]
        exact hrep_disj w hwI a b ha1 hb1 hne
      · simp only [List.flatMap_cons, List.getElem_append_left ha1,
          List.getElem_append_right (Nat.le_of_not_lt hb1)]
        have hmem_b : (ws.flatMap repTris)[b - (repTris w).length]'(by omega) ∈
            ws.flatMap repTris := List.getElem_mem ..
        obtain ⟨w', hw', ht'⟩ := List.mem_flatMap.mp hmem_b
        exact hrep_disj_rep w hwI w' (hsub w' (List.mem_cons_of_mem _ hw'))
          (fun h ↦ hw_not (h ▸ hw')) _ (List.getElem_mem ..) _ ht'
      · simp only [List.flatMap_cons, List.getElem_append_right (Nat.le_of_not_lt ha1),
          List.getElem_append_left hb1]
        have hmem_a : (ws.flatMap repTris)[a - (repTris w).length]'(by omega) ∈
            ws.flatMap repTris := List.getElem_mem ..
        obtain ⟨w', hw', ht'⟩ := List.mem_flatMap.mp hmem_a
        exact hrep_disj_rep w' (hsub w' (List.mem_cons_of_mem _ hw')) w hwI
          (fun h ↦ hw_not (h.symm ▸ hw')) _ ht' _ (List.getElem_mem ..)
      · simp only [List.flatMap_cons, List.getElem_append_right (Nat.le_of_not_lt ha1),
          List.getElem_append_right (Nat.le_of_not_lt hb1)]
        exact ih hnd_ws (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx))
          (a - (repTris w).length) (b - (repTris w).length) (by omega) (by omega) (by omega)
  have hL_left : ∀ i (hi : i < L.length) (hi1 : i < survIds.length),
      L[i] = P.tris[survIds[i]]! := by
    intro i _ hi1
    simp only [L]
    rw [List.getElem_append_left (by rw [List.length_map]; exact hi1), List.getElem_map]
  have hL_right : ∀ i (hi : i < L.length) (hi1 : ¬ i < survIds.length),
      L[i] = (I.flatMap repTris)[i - survIds.length]'(by
        have : i < survIds.length + (I.flatMap repTris).length := by
          simpa [L, List.length_append, List.length_map] using hi
        omega) := by
    intro i _ hi1
    simp only [L]
    rw [List.getElem_append_right (by rw [List.length_map]; omega)]
    simp only [List.length_map]
  have hL_disj : ∀ a b (ha : a < L.length) (hb : b < L.length), a ≠ b →
      OpenTri P.verts[L[a].1]! P.verts[L[a].2.1]! P.verts[L[a].2.2]! ∩
      OpenTri P.verts[L[b].1]! P.verts[L[b].2.1]! P.verts[L[b].2.2]! = ∅ := by
    intro a b ha hb hne
    have ha_len : a < survIds.length + (I.flatMap repTris).length := by
      simpa [L, List.length_append, List.length_map] using ha
    have hb_len : b < survIds.length + (I.flatMap repTris).length := by
      simpa [L, List.length_append, List.length_map] using hb
    by_cases ha1 : a < survIds.length <;> by_cases hb1 : b < survIds.length
    · rw [hL_left a ha ha1, hL_left b hb hb1]
      have hnd_s : survIds.Nodup := List.nodup_range.filter _
      have hida : survIds[a] < P.tris.size := by
        have hm := List.getElem_mem (l := survIds) ha1
        simp only [survIds, List.mem_filter, List.mem_range] at hm; exact hm.1
      have hidb : survIds[b] < P.tris.size := by
        have hm := List.getElem_mem (l := survIds) hb1
        simp only [survIds, List.mem_filter, List.mem_range] at hm; exact hm.1
      exact hP.2.2.2.2.2.2.2.2.2.2.1 survIds[a] survIds[b] hida hidb
        (fun h ↦ hne ((List.Nodup.getElem_inj_iff hnd_s).mp h))
    · rw [hL_left a ha ha1, hL_right b hb hb1]
      have hma : survIds[a] ∈ survIds := List.getElem_mem ..
      simp only [survIds, List.mem_filter, List.mem_range, List.all_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, triHasVertBool_eq_true] at hma
      have hmb : (I.flatMap repTris)[b - survIds.length]'(by omega) ∈ I.flatMap repTris :=
        List.getElem_mem ..
      obtain ⟨w, hwI, htw⟩ := List.mem_flatMap.mp hmb
      rw [Set.inter_comm]
      exact hrep_disj_old w hwI _ htw survIds[a] hma.1 (fun hin ↦ by
        simp only [incIds, List.mem_filter, triHasVertBool_eq_true] at hin
        exact hma.2 w hwI hin.2)
    · rw [hL_right a ha ha1, hL_left b hb hb1]
      have hmb : survIds[b] ∈ survIds := List.getElem_mem ..
      simp only [survIds, List.mem_filter, List.mem_range, List.all_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, triHasVertBool_eq_true] at hmb
      have hma : (I.flatMap repTris)[a - survIds.length]'(by omega) ∈ I.flatMap repTris :=
        List.getElem_mem ..
      obtain ⟨w, hwI, htw⟩ := List.mem_flatMap.mp hma
      exact hrep_disj_old w hwI _ htw survIds[b] hmb.1 (fun hin ↦ by
        simp only [incIds, List.mem_filter, triHasVertBool_eq_true] at hin
        exact hmb.2 w hwI hin.2)
    · rw [hL_right a ha ha1, hL_right b hb hb1]
      exact hflat_disj I hI_nd (fun _ h ↦ h) (a - survIds.length) (b - survIds.length)
        (by omega) (by omega) (by omega)
  have hL_nd : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    dsimp only at heq
    by_contra hne
    have hdj := hL_disj a b ha hb (fun h ↦ hne (Fin.ext h))
    rw [heq] at hdj
    have hccw : 0 < cross2D P.verts[L[b].1]! P.verts[L[b].2.1]! P.verts[L[b].2.2]! := by
      rcases List.mem_append.mp (List.getElem_mem (l := L) hb) with hs | hr
      · obtain ⟨id, hid, hid_eq⟩ := List.mem_map.mp hs
        simp only [survIds, List.mem_filter, List.mem_range] at hid
        rw [← hid_eq]; exact (hP.2.2.2.2.2.2.2.2.2.1 id hid.1).2.2.2.2.2.2
      · obtain ⟨w, hwI, htw⟩ := List.mem_flatMap.mp hr
        exact hrep_pos w hwI _ htw
    let cen : Point2D :=
      ((P.verts[L[b].1]!.1 + P.verts[L[b].2.1]!.1 + P.verts[L[b].2.2]!.1) / 3,
       (P.verts[L[b].1]!.2 + P.verts[L[b].2.1]!.2 + P.verts[L[b].2.2]!.2) / 3)
    have hcen : cen ∈ OpenTri P.verts[L[b].1]! P.verts[L[b].2.1]! P.verts[L[b].2.2]! := by
      refine ⟨?_, ?_, ?_⟩
      · have : cross2D P.verts[L[b].1]! P.verts[L[b].2.1]! cen =
            cross2D P.verts[L[b].1]! P.verts[L[b].2.1]! P.verts[L[b].2.2]! / 3 := by
          simp only [cross2D_eq, cen]; ring
        linarith
      · have : cross2D P.verts[L[b].2.1]! P.verts[L[b].2.2]! cen =
            cross2D P.verts[L[b].1]! P.verts[L[b].2.1]! P.verts[L[b].2.2]! / 3 := by
          simp only [cross2D_eq, cen]; ring
        linarith
      · have : cross2D P.verts[L[b].2.2]! P.verts[L[b].1]! cen =
            cross2D P.verts[L[b].1]! P.verts[L[b].2.1]! P.verts[L[b].2.2]! / 3 := by
          simp only [cross2D_eq, cen]; ring
        linarith
    exact Set.notMem_empty cen (hdj ▸ ⟨hcen, hcen⟩)
  have hnew_nd : newTris.toList.Nodup := hnew_perm.nodup_iff.mpr hL_nd
  intro i j hi hj hne
  have hmi : newTris[i]! ∈ L := hnew_perm.mem_iff.mp (by
    rw [getElem!_pos newTris i hi]; exact Array.mem_toList_iff.mpr (Array.getElem_mem ..))
  have hmj : newTris[j]! ∈ L := hnew_perm.mem_iff.mp (by
    rw [getElem!_pos newTris j hj]; exact Array.mem_toList_iff.mpr (Array.getElem_mem ..))
  obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem hmi
  obtain ⟨b, hb, hb_eq⟩ := List.getElem_of_mem hmj
  have hab : a ≠ b := by
    intro h; subst h
    have : newTris.toList[i]'(by simpa using hi) = newTris.toList[j]'(by simpa using hj) := by
      simpa [Array.getElem_toList, getElem!_pos newTris i hi, getElem!_pos newTris j hj] using
        ha_eq.symm.trans hb_eq
    exact hne ((List.Nodup.getElem_inj_iff hnew_nd).mp this)
  rw [← ha_eq, ← hb_eq]
  exact hL_disj a b ha hb hab

/-- Replacing the stars of a pairwise-independent set `I` of interior vertices of a valid
`PlanarTri` by their `triangulateStarM` triangulations preserves `PlanarTri.Valid`. -/
theorem coarsen_preserves_valid {P : PlanarTri} (hP : P.Valid)
    {I : List ℕ} (hI_nd : I.Nodup)
    (hI_int : ∀ w ∈ I, w ∈ P.active ∧ w ≠ 0 ∧ w ≠ 1 ∧ w ≠ 2)
    (hI_indep : ∀ w₁ ∈ I, ∀ w₂ ∈ I, w₁ ≠ w₂ →
      ∀ i < P.tris.size, ¬ (triHasVert w₁ P.tris[i]! ∧ triHasVert w₂ P.tris[i]!))
    (rings : ℕ → List ℕ)
    (hrings : ∀ w ∈ I,
      (rings w).Nodup ∧ 3 ≤ (rings w).length ∧
      (∀ u ∈ rings w, u ∈ P.active ∧ u ≠ w) ∧
      StarRing P.verts[w]! ((rings w).map fun u ↦ P.verts[u]!) ∧
      (((List.range P.tris.size).filter fun id ↦ triHasVertBool w P.tris[id]!).map fun id ↦
        ((rotTriTo w P.tris[id]!).2.1, (rotTriTo w P.tris[id]!).2.2)).Perm
        (ringDirectedEdges (rings w)))
    {newTris : Array (ℕ × ℕ × ℕ)}
    (hnew_perm : newTris.toList.Perm
      (((List.range P.tris.size).filter fun id ↦ I.all fun w ↦ !triHasVertBool w P.tris[id]!).map
          (fun id ↦ P.tris[id]!) ++
        I.flatMap fun w ↦ (triangulateStarM P.verts P.verts[w]! (rings w)).ret)) :
    let P' : PlanarTri := {
      verts := P.verts
      active := P.active.filter fun v ↦ !I.contains v
      tris := newTris
    }
    P'.Valid := by
  dsimp only
  set survIds := (List.range P.tris.size).filter fun id ↦
    I.all fun w ↦ !triHasVertBool w P.tris[id]!
  set incIds : ℕ → List ℕ := fun w ↦
    (List.range P.tris.size).filter fun id ↦ triHasVertBool w P.tris[id]!
  set repTris : ℕ → List (ℕ × ℕ × ℕ) := fun w ↦
    (triangulateStarM P.verts P.verts[w]! (rings w)).ret
  set active' := P.active.filter fun v ↦ !I.contains v
  -- Helper: `active'` membership and length:
  have hact'_iff : ∀ v, v ∈ active' ↔ v ∈ P.active ∧ v ∉ I := by
    intro v; simp [active', List.mem_filter]
  have hI_sub : I ⊆ P.active := fun w hw ↦ (hI_int w hw).1
  have hact'_len : active'.length + I.length = P.active.length := by
    have hnd_ai : (active' ++ I).Nodup := by
      rw [List.nodup_append]
      refine ⟨hP.2.2.1.filter _, hI_nd, fun v hv1 _ hv2 heq ↦ ?_⟩
      subst heq
      exact ((hact'_iff v).mp hv1).2 hv2
    have hpm : (active' ++ I).Perm P.active := by
      refine (List.perm_ext_iff_of_nodup hnd_ai hP.2.2.1).mpr fun x ↦ ?_
      simp only [List.mem_append, hact'_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hI_sub h2), fun hx ↦ by
        by_cases hxI : x ∈ I
        · exact Or.inr hxI
        · exact Or.inl ⟨hx, hxI⟩⟩
    simpa [List.length_append] using hpm.length_eq
  -- Partition of `List.range P.tris.size` into `survIds ++ I.flatMap incIds`:
  have hpart_ids : (List.range P.tris.size).Perm (survIds ++ I.flatMap incIds) := by
    have hnd_r : (survIds ++ I.flatMap incIds).Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_range.filter _, ?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun w _ ↦ List.nodup_range.filter _, hI_nd.imp_of_mem fun {w₁ w₂} h1 h2 hne ↦ ?_⟩
        intro id hid1 hid2
        simp only [incIds, List.mem_filter, List.mem_range, triHasVertBool_eq_true] at hid1 hid2
        exact hI_indep w₁ h1 w₂ h2 hne id hid1.1 ⟨hid1.2, hid2.2⟩
      · intro id h1 _ h2 heq; subst heq
        simp only [survIds, List.mem_filter, List.mem_range, List.all_eq_true, Bool.not_eq_true',
          Bool.eq_false_iff, ne_eq, triHasVertBool_eq_true] at h1
        rw [List.mem_flatMap] at h2
        obtain ⟨w, hw, hidw⟩ := h2
        simp only [incIds, List.mem_filter, List.mem_range, triHasVertBool_eq_true] at hidw
        exact h1.2 w hw hidw.2
    refine (List.perm_ext_iff_of_nodup List.nodup_range hnd_r).mpr fun id ↦ ?_
    simp only [List.mem_range, List.mem_append, List.mem_flatMap, survIds, incIds,
      List.mem_filter, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      triHasVertBool_eq_true]
    constructor
    · intro hlt
      by_cases hex : ∃ w ∈ I, triHasVert w P.tris[id]!
      · obtain ⟨w, hw, hwt⟩ := hex; exact Or.inr ⟨w, hw, hlt, hwt⟩
      · push Not at hex; exact Or.inl ⟨hlt, hex⟩
    · rintro (⟨hlt, _⟩ | ⟨_, _, hlt, _⟩) <;> exact hlt
  -- Spec of `triangulateStarM` for every `w ∈ I`:
  have hrep_spec : ∀ w ∈ I,
      (repTris w).length = (rings w).length - 2 ∧
      (∀ t ∈ repTris w, 0 < cross2D P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]!) ∧
      (∀ a b (ha : a < (repTris w).length) (hb : b < (repTris w).length), a ≠ b →
        OpenTri P.verts[(repTris w)[a].1]! P.verts[(repTris w)[a].2.1]!
          P.verts[(repTris w)[a].2.2]! ∩
        OpenTri P.verts[(repTris w)[b].1]! P.verts[(repTris w)[b].2.1]!
          P.verts[(repTris w)[b].2.2]! = ∅) ∧
      (∀ q : Point2D,
        (∃ t ∈ repTris w, q ∈ ClosedTri P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]!) ↔
        q ∈ StarUnion P.verts[w]! ((rings w).map fun u ↦ P.verts[u]!)) ∧
      ConformsToRing (rings w) (repTris w) := by
    intro w hw
    obtain ⟨hnd, _, hact, hsr, _⟩ := hrings w hw
    have hsp := triangulateStarM_spec P.verts P.verts[w]! (rings w) hnd
      (fun u hu ↦ hP.2.2.2.1 u (hact u hu).1) hsr
    exact ⟨hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
  -- For each `w ∈ I`, `rings w` contains NO vertex of `I` (by independence of `I`!) and
  -- `StarUnion w (rings w)` equals `⋃_{id ∈ incIds w} ClosedTri P.tris[id]!`:
  have hring_disj_I : ∀ w ∈ I, ∀ u ∈ rings w, u ∉ I := by
    intro w hw u hu huI
    obtain ⟨_, h3, hact, _, hpm⟩ := hrings w hw
    have hne : u ≠ w := (hact u hu).2
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have hmem_re : ((rings w)[k], (rings w)[(k + 1) % (rings w).length]'(Nat.mod_lt _ (by omega))) ∈
        ringDirectedEdges (rings w) := by
      simp only [ringDirectedEdges_eq, List.mem_map, List.mem_range]
      refine ⟨k, hk, ?_⟩
      rw [getElem!_pos (rings w) k hk,
        getElem!_pos (rings w) ((k + 1) % (rings w).length) (Nat.mod_lt _ (by omega))]
    have hmem_inc := hpm.mem_iff.mpr hmem_re
    rw [List.mem_map] at hmem_inc
    obtain ⟨id, hid, hid_eq⟩ := hmem_inc
    simp only [List.mem_filter, List.mem_range, triHasVertBool_eq_true] at hid
    have hu_in_t : triHasVert (rings w)[k] P.tris[id]! := by
      have h1 : (rotTriTo w P.tris[id]!).2.1 = (rings w)[k] := congrArg Prod.fst hid_eq
      have hmem_p := (rotTriTo_dirEdges_perm w P.tris[id]!).1.mem_iff.mp
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [h1] at hmem_p
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_p
      rcases hmem_p with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    exact hI_indep w hw (rings w)[k] huI hne.symm id hid.1 ⟨hid.2, hu_in_t⟩
  have hstar_eq_inc : ∀ w ∈ I, ∀ q : Point2D,
      q ∈ StarUnion P.verts[w]! ((rings w).map fun u ↦ P.verts[u]!) ↔
      ∃ id ∈ incIds w,
        q ∈ ClosedTri P.verts[P.tris[id]!.1]!
          P.verts[P.tris[id]!.2.1]! P.verts[P.tris[id]!.2.2]! := by
    intro w hw q
    obtain ⟨_, h3, _, _, hpm⟩ := hrings w hw
    constructor
    · rintro ⟨⟨k, hk⟩, hqk⟩
      simp only [List.length_map] at hk
      have hmem_re : ((rings w)[k], (rings w)[(k +
        1) % (rings w).length]'(Nat.mod_lt _ (by omega))) ∈
          ringDirectedEdges (rings w) := by
        simp only [ringDirectedEdges_eq, List.mem_map, List.mem_range]
        exact ⟨k, hk, by rw [getElem!_pos (rings w) k hk,
          getElem!_pos (rings w) ((k + 1) % (rings w).length) (Nat.mod_lt _ (by omega))]⟩
      obtain ⟨id, hid, hid_eq⟩ := List.mem_map.mp (hpm.mem_iff.mpr hmem_re)
      have hwt : triHasVert w P.tris[id]! := by
        simp only [List.mem_filter, triHasVertBool_eq_true] at hid; exact hid.2
      refine ⟨id, hid, ?_⟩
      rw [← (rotTriTo_geom P.verts w P.tris[id]!).2.1, rotTriTo_fst hwt,
        congrArg Prod.fst hid_eq, congrArg Prod.snd hid_eq]
      simpa [List.getElem_map, List.length_map] using hqk
    · rintro ⟨id, hid, hqid⟩
      have hwt : triHasVert w P.tris[id]! := by
        simp only [incIds, List.mem_filter, triHasVertBool_eq_true] at hid; exact hid.2
      have hmem_re := hpm.mem_iff.mp (List.mem_map.mpr ⟨id, hid, rfl⟩)
      simp only [ringDirectedEdges_eq, List.mem_map, List.mem_range] at hmem_re
      obtain ⟨k, hk, hkeq⟩ := hmem_re
      refine ⟨⟨k, by simp [hk]⟩, ?_⟩
      rw [← (rotTriTo_geom P.verts w P.tris[id]!).2.1, rotTriTo_fst hwt] at hqid
      rw [← congrArg Prod.fst hkeq, ← congrArg Prod.snd hkeq,
        getElem!_pos (rings w) k hk,
        getElem!_pos (rings w) ((k + 1) % (rings w).length) (Nat.mod_lt _ (by omega))] at hqid
      simpa [List.getElem_map, List.length_map] using hqid
  -- Helper: triangle count `newTris.size = 2 * active'.length - 5`:
  have hnew_sz : newTris.size = 2 * active'.length - 5 := by
    have hsum_len : ∀ (L : List ℕ), (∀ w ∈ L, w ∈ I) →
        (L.flatMap repTris).length + 2 * L.length = (L.flatMap incIds).length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons w ws ih =>
        intro hsub
        have hw : w ∈ I := hsub w (List.mem_cons_self ..)
        have hlen_w : (incIds w).length = (rings w).length := by
          have := (hrings w hw).2.2.2.2.length_eq
          simp only [List.length_map, ringDirectedEdges_eq, List.length_range] at this; exact this
        have hrep_w : (repTris w).length = (rings w).length - 2 := (hrep_spec w hw).1
        have h3_w := (hrings w hw).2.1
        have hrec := ih fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)
        simp only [List.flatMap_cons, List.length_append, List.length_cons] at hrec ⊢
        omega
    have h1 := hnew_perm.length_eq
    have h2 := hpart_ids.length_eq
    have h3 := hsum_len I fun _ h ↦ h
    simp only [Array.length_toList, List.length_append, List.length_map, List.length_range] at h1 h2
    have hP_sz := hP.2.2.2.2.2.2.2.2.1
    have hact_ge3 : 3 ≤ active'.length := by
      have hsub3 : ([0, 1, 2] : List ℕ) ⊆ active' := by
        intro x hx; rw [hact'_iff]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨hP.2.2.2.2.1.1, fun h ↦ (hI_int 0 h).2.1 rfl⟩
        · exact ⟨hP.2.2.2.2.1.2.1, fun h ↦ (hI_int 1 h).2.2.1 rfl⟩
        · exact ⟨hP.2.2.2.2.1.2.2, fun h ↦ (hI_int 2 h).2.2.2 rfl⟩
      exact List.Nodup.length_le_of_subset (by decide) hsub3
    omega
  -- Helper: `EdgeBalanced [0, 1, 2] newTris.toList`:
  have hconf' : EdgeBalanced [0, 1, 2] newTris.toList :=
    coarsen_edgeBalanced hP rings repTris
      (fun w hw ↦ ⟨(hrings w hw).2.1, (hrings w hw).2.2.2.2⟩)
      (fun w hw ↦ (hrep_spec w hw).2.2.2.2) hpart_ids hnew_perm
  -- Now prove every surviving vertex `v ∈ active'` still appears in some triangle of `newTris`:
  have hact_cov : ∀ v ∈ active', ∃ i < newTris.size, triHasVert v newTris[i]! := by
    intro v hv
    obtain ⟨hv_act, hv_notI⟩ := (hact'_iff v).mp hv
    obtain ⟨id, hid, hvid⟩ := hP.2.2.2.2.2.2.2.1 v hv_act
    by_cases hsurv : id ∈ survIds
    · have hmem : P.tris[id]! ∈ newTris.toList :=
        hnew_perm.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨id, hsurv, rfl⟩))
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
      have hkeq' : newTris[k]! = P.tris[id]! := by
        rw [getElem!_pos newTris k (by simpa using hk)]; exact hkeq
      exact ⟨k, by simpa using hk, by rw [hkeq']; exact hvid⟩
    · have hid_in : id ∈ I.flatMap incIds := by
        rcases List.mem_append.mp (hpart_ids.mem_iff.mp (List.mem_range.mpr hid)) with h | h
        · exact (hsurv h).elim
        · exact h
      obtain ⟨w, hwI, hidw⟩ := List.mem_flatMap.mp hid_in
      -- `v ∈ rings w` (since `v ≠ w` and `v` is a vertex of `P.tris[id]!` which contains `w`)!
      have hvw : v ≠ w := fun h ↦ hv_notI (h ▸ hwI)
      have hwt : triHasVert w P.tris[id]! := by
        simp only [incIds, List.mem_filter, triHasVertBool_eq_true] at hidw; exact hidw.2
      have hpm := (hrings w hwI).2.2.2.2
      have hmem_re := hpm.mem_iff.mp (List.mem_map.mpr ⟨id, hidw, rfl⟩)
      have hv_in_ring : v ∈ rings w := by
        have hv_mem3 : v ∈ [(rotTriTo w P.tris[id]!).1, (rotTriTo w P.tris[id]!).2.1,
            (rotTriTo w P.tris[id]!).2.2] := by
          rw [(rotTriTo_dirEdges_perm w P.tris[id]!).1.mem_iff]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases hvid with h | h | h <;> simp [h]
        rw [rotTriTo_fst hwt] at hv_mem3
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_mem3
        simp only [ringDirectedEdges_eq, List.mem_map, List.mem_range] at hmem_re
        obtain ⟨k, hk, hkeq⟩ := hmem_re
        rcases hv_mem3 with h | h | h
        · exact (hvw h).elim
        · rw [← congrArg Prod.fst hkeq] at h; rw [h, getElem!_pos (rings w) k hk]
          exact List.getElem_mem ..
        · rw [← congrArg Prod.snd hkeq] at h
          rw [h, getElem!_pos (rings w) ((k + 1) % (rings w).length)
            (Nat.mod_lt _ (by have := (hrings w hwI).2.1; omega))]
          exact List.getElem_mem ..
      -- Every vertex `v ∈ rings w` has an outgoing boundary edge `(v, u) ∈ ringDirectedEdges (rings
      -- w)`,
      -- so by `ConformsToRing (rings w) (repTris w)`, `(v, u)` appears in `trisDirectedEdges
      -- (repTris w)`!
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv_in_ring
      have h3_r := (hrings w hwI).2.1
      set u := (rings w)[(k + 1) % (rings w).length]'(Nat.mod_lt _ (by omega))
      have hbal := (hrep_spec w hwI).2.2.2.2.2 (rings w)[k] u
      have hre_pos : 1 ≤ (ringDirectedEdges (rings w)).count ((rings w)[k], u) := by
        refine List.count_pos_iff.mpr ?_
        simp only [ringDirectedEdges_eq, List.mem_map, List.mem_range]
        exact ⟨k, hk, by
          rw [getElem!_pos (rings w) k hk,
            getElem!_pos (rings w) ((k + 1) % (rings w).length) (Nat.mod_lt _ (by omega))]⟩
      have hrev0 : (ringDirectedEdges (rings w)).count (u, (rings w)[k]) = 0 := by
        refine List.count_eq_zero.mpr fun hm ↦ ?_
        simp only [ringDirectedEdges_eq, List.mem_map, List.mem_range] at hm
        obtain ⟨j, hj, hjeq⟩ := hm
        have hnd_r := (hrings w hwI).1
        have h3_r := (hrings w hwI).2.1
        rw [Prod.mk.injEq, getElem!_pos (rings w) j hj,
          getElem!_pos (rings w) ((j + 1) % (rings w).length) (Nat.mod_lt _ (by omega))] at hjeq
        have hj_eq : j = (k + 1) % (rings w).length := (List.Nodup.getElem_inj_iff hnd_r).mp hjeq.1
        have hk_eq : (j + 1) % (rings w).length = k := (List.Nodup.getElem_inj_iff hnd_r).mp hjeq.2
        rw [hj_eq, Nat.mod_add_mod] at hk_eq
        by_cases h1 : k + 2 < (rings w).length
        · rw [Nat.mod_eq_of_lt h1] at hk_eq; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hk_eq; omega
      have htri_pos : 1 ≤ (trisDirectedEdges (repTris w)).count ((rings w)[k], u) := by omega
      have htri_mem : ((rings w)[k], u) ∈ trisDirectedEdges (repTris w) :=
        List.count_pos_iff.mp htri_pos
      rw [trisDirectedEdges_eq, List.mem_flatMap] at htri_mem
      obtain ⟨t, ht_rep, ht_edge⟩ := htri_mem
      have ht_new : t ∈ newTris.toList :=
        hnew_perm.mem_iff.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, hwI, ht_rep⟩))
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem ht_new
      have hidx_eq' : newTris[idx]! = t := by
        rw [getElem!_pos newTris idx (by simpa using hidx)]; exact hidx_eq
      refine ⟨idx, by simpa using hidx, ?_⟩
      rw [hidx_eq']
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht_edge
      rcases ht_edge with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inl h1.symm)
      · exact Or.inr (Or.inr h1.symm)
  -- Assemble all conjuncts of `P'.Valid`:
  refine ⟨hP.1, hP.2.1, hP.2.2.1.filter _,
    fun v hv ↦ hP.2.2.2.1 v ((hact'_iff v).mp hv).1,
    ⟨(hact'_iff 0).mpr ⟨hP.2.2.2.2.1.1, fun h ↦ (hI_int 0 h).2.1 rfl⟩,
     (hact'_iff 1).mpr ⟨hP.2.2.2.2.1.2.1, fun h ↦ (hI_int 1 h).2.2.1 rfl⟩,
     (hact'_iff 2).mpr ⟨hP.2.2.2.2.1.2.2, fun h ↦ (hI_int 2 h).2.2.2 rfl⟩⟩,
    fun u hu v hv heq ↦ hP.2.2.2.2.2.1 u ((hact'_iff u).mp hu).1 v ((hact'_iff v).mp hv).1 heq,
    fun v hv h0 h1 h2 ↦ hP.2.2.2.2.2.2.1 v ((hact'_iff v).mp hv).1 h0 h1 h2,
    hact_cov, hnew_sz, ?_, ?_, ?_, hconf'⟩
  · -- Every triangle in `newTris` has vertices in `active'`, pairwise distinct, and `0 < cross2D`:
    intro i hi
    have hmem : newTris[i]! ∈ newTris.toList := by
      rw [getElem!_pos newTris i hi]; exact Array.mem_toList_iff.mpr (Array.getElem_mem ..)
    rcases List.mem_append.mp (hnew_perm.mem_iff.mp hmem) with hs | hr
    · obtain ⟨id, hid, hid_eq⟩ := List.mem_map.mp hs
      simp only [survIds, List.mem_filter, List.mem_range, List.all_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, triHasVertBool_eq_true] at hid
      have htv := hP.2.2.2.2.2.2.2.2.2.1 id hid.1
      rw [← hid_eq]
      refine ⟨(hact'_iff _).mpr ⟨htv.1, fun hw ↦ hid.2 _ hw (Or.inl rfl)⟩,
        (hact'_iff _).mpr ⟨htv.2.1, fun hw ↦ hid.2 _ hw (Or.inr (Or.inl rfl))⟩,
        (hact'_iff _).mpr ⟨htv.2.2.1, fun hw ↦ hid.2 _ hw (Or.inr (Or.inr rfl))⟩,
        htv.2.2.2.1, htv.2.2.2.2.1, htv.2.2.2.2.2.1, htv.2.2.2.2.2.2⟩
    · obtain ⟨w, hwI, htw⟩ := List.mem_flatMap.mp hr
      have hsp := hrep_spec w hwI
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsp.2.2.2.2.1 _ htw
      have hact := (hrings w hwI).2.2.1
      exact ⟨(hact'_iff _).mpr ⟨(hact _ h1).1, hring_disj_I w hwI _ h1⟩,
        (hact'_iff _).mpr ⟨(hact _ h2).1, hring_disj_I w hwI _ h2⟩,
        (hact'_iff _).mpr ⟨(hact _ h3).1, hring_disj_I w hwI _ h3⟩,
        h4, h5, h6, hsp.2.1 _ htw⟩
  · exact coarsen_openTri_disj hP hI_nd hI_indep rings repTris
      (fun w hw ↦ (hrep_spec w hw).2.1)
      (fun w hw ↦ (hrep_spec w hw).2.2.1)
      (fun w hw ↦ (hrep_spec w hw).2.2.2.1)
      hstar_eq_inc hnew_perm
  · -- Exact covering of `ClosedTri Ω`:
    intro q hqO
    obtain ⟨id, hid, hqid⟩ := hP.2.2.2.2.2.2.2.2.2.2.2.1 q hqO
    rcases List.mem_append.mp (hpart_ids.mem_iff.mp (List.mem_range.mpr hid)) with hsurv | hinc
    · have hmem : P.tris[id]! ∈ newTris.toList :=
        hnew_perm.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨id, hsurv, rfl⟩))
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
      have hkeq' : newTris[k]! = P.tris[id]! := by
        rw [getElem!_pos newTris k (by simpa using hk)]; exact hkeq
      exact ⟨k, by simpa using hk, by rwa [hkeq']⟩
    · obtain ⟨w, hwI, hidw⟩ := List.mem_flatMap.mp hinc
      have hst : q ∈ StarUnion P.verts[w]! ((rings w).map fun u ↦ P.verts[u]!) :=
        (hstar_eq_inc w hwI q).mpr ⟨id, hidw, hqid⟩
      obtain ⟨t, ht_rep, hqt⟩ := (hrep_spec w hwI).2.2.2.1 q |>.mpr hst
      have hmem : t ∈ newTris.toList :=
        hnew_perm.mem_iff.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, hwI, ht_rep⟩))
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
      have hkeq' : newTris[k]! = t := by
        rw [getElem!_pos newTris k (by simpa using hk)]; exact hkeq
      exact ⟨k, by simpa using hk, by rwa [hkeq']⟩

end

end Papers.arxiv_2007_08123
