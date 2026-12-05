module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.PointLocationValid
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Star-Ring Recovery for Interior Vertices of Conforming Triangulations

Proves `valid_starRing_of_interior`: in any conforming planar triangulation `P : PlanarTri`
satisfying `PlanarTri.Valid`, the incident triangles around any interior active vertex
`w ∈ P.active \ {0, 1, 2}` automatically form a unique simple cyclic `StarRing`.

## Main results
* `valid_starRing_of_interior`: recovers the cyclic star ring and directed-arc permutation around
  any interior vertex of a valid triangulation.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-- Any nonzero vector `z` strictly between `u` and `v` in cyclic `angLt` order with
`0 < cross0 u v` satisfies both `0 < cross0 u z` and `0 < cross0 z v`. -/
private theorem angLt_cyc_in_cone {u z v : Point2D} (hu : u ≠ (0, 0)) (hz : z ≠ (0, 0))
    (hv : v ≠ (0, 0)) (huv : 0 < cross0 u v)
    (hord : (angLt u z ∧ angLt z v) ∨ (angLt z v ∧ angLt v u) ∨ (angLt v u ∧ angLt u z)) :
    0 < cross0 u z ∧ 0 < cross0 z v := by
  have hcase : ∀ a b c : Point2D, a ≠ (0, 0) → b ≠ (0, 0) → c ≠ (0, 0) →
      0 < cross0 a c → angLt a b → angLt b c → 0 < cross0 a b ∧ 0 < cross0 b c := by
    intro a b c ha hb hc hac hab hbc
    have h1 : cross0 a c * b.1 = cross0 b c * a.1 + cross0 a b * c.1 := by simp [cross0_eq]; ring
    have h2 : cross0 a c * b.2 = cross0 b c * a.2 + cross0 a b * c.2 := by simp [cross0_eq]; ring
    rcases hab with ⟨haU, hbL⟩ | ⟨haU, hbU, hab'⟩ | ⟨haL, hbL, hab'⟩
    · rcases hbc with ⟨hbU, _⟩ | ⟨hbU, _, _⟩ | ⟨_, hcL, hbc'⟩
      · exact (hbL hbU).elim
      · exact (hbL hbU).elim
      · refine ⟨?_, hbc'⟩
        by_contra hle; push Not at hle
        have ha' : 0 ≤ a.2 := by rcases haU with h | ⟨h, _⟩ <;> linarith
        have hc' : c.2 ≤ 0 ∧ (c.2 = 0 → c.1 ≤ 0) := by
          simp only [isUpperVec_iff, not_or, not_and, not_lt] at hcL; exact hcL
        have hb' : b.2 ≤ 0 ∧ (b.2 = 0 → b.1 ≤ 0) := by
          simp only [isUpperVec_iff, not_or, not_and, not_lt] at hbL; exact hbL
        rcases lt_or_eq_of_le hb'.1 with hb2 | hb2
        · nlinarith
        · have hb1 : b.1 < 0 := lt_of_le_of_ne (hb'.2 hb2) (fun h0 ↦ hb (Prod.ext h0 hb2))
          have hc2 : c.2 < 0 := by
            have hbc_e := hbc'; simp only [cross0_eq, hb2] at hbc_e; nlinarith
          rcases haU with ha2 | ⟨ha2, ha1⟩
          · rw [hb2, mul_zero] at h2; nlinarith
          · have hac_e := hac; simp only [cross0_eq, ha2] at hac_e; nlinarith
    · rcases hbc with ⟨_, hcL⟩ | ⟨_, _, hbc'⟩ | ⟨hbL, _, _⟩
      · refine ⟨hab', ?_⟩
        by_contra hle; push Not at hle
        have ha' : 0 ≤ a.2 := by rcases haU with h | ⟨h, _⟩ <;> linarith
        have hc' : c.2 ≤ 0 ∧ (c.2 = 0 → c.1 ≤ 0) := by
          simp only [isUpperVec_iff, not_or, not_and, not_lt] at hcL; exact hcL
        rcases hbU with hb2 | ⟨hb2, hb1⟩
        · nlinarith
        · have hab_e := hab'; simp only [cross0_eq, hb2] at hab_e; nlinarith
      · exact ⟨hab', hbc'⟩
      · exact (hbL hbU).elim
    · rcases hbc with ⟨hbU, _⟩ | ⟨hbU, _, _⟩ | ⟨_, _, hbc'⟩
      · exact (hbL hbU).elim
      · exact (hbL hbU).elim
      · exact ⟨hab', hbc'⟩
  have hcase_wrap : ∀ a b c : Point2D, a ≠ (0, 0) → b ≠ (0, 0) → c ≠ (0, 0) →
      0 < cross0 a c → angLt c a → (angLt a b ∨ angLt b c) →
      0 < cross0 a b ∧ 0 < cross0 b c := by
    intro a b c ha hb hc hac hca hor
    have hca_hl : isUpperVec c ∧ ¬ isUpperVec a := by
      rcases hca with ⟨h1, h2⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact ⟨h1, h2⟩
      · simp only [cross0_eq] at h hac; linarith
      · simp only [cross0_eq] at h hac; linarith
    have h1 : cross0 a c * b.1 = cross0 b c * a.1 + cross0 a b * c.1 := by simp [cross0_eq]; ring
    have h2 : cross0 a c * b.2 = cross0 b c * a.2 + cross0 a b * c.2 := by simp [cross0_eq]; ring
    have ha' : a.2 ≤ 0 ∧ (a.2 = 0 → a.1 ≤ 0) := by
      simp only [isUpperVec_iff, not_or, not_and, not_lt] at hca_hl; exact hca_hl.2
    rcases hor with hab | hbc
    · rcases hab with ⟨haU, _⟩ | ⟨haU, _, _⟩ | ⟨_, hbL, hab'⟩
      · exact (hca_hl.2 haU).elim
      · exact (hca_hl.2 haU).elim
      · refine ⟨hab', ?_⟩
        by_contra hle; push Not at hle
        have hb' : b.2 ≤ 0 ∧ (b.2 = 0 → b.1 ≤ 0) := by
          simp only [isUpperVec_iff, not_or, not_and, not_lt] at hbL; exact hbL
        rcases hca_hl.1 with hc2 | ⟨hc2, hc1⟩
        · rcases lt_or_eq_of_le hb'.1 with hb2 | hb2
          · nlinarith
          · have hb1 : b.1 < 0 := lt_of_le_of_ne (hb'.2 hb2) (fun h0 ↦ hb (Prod.ext h0 hb2))
            have hle_e := hle; simp only [cross0_eq, hb2] at hle_e; nlinarith
        · have hac_e := hac; simp only [cross0_eq, hc2] at hac_e
          have ha2 : a.2 < 0 := by nlinarith
          rcases lt_or_eq_of_le hb'.1 with hb2 | hb2
          · have hle_e := hle; simp only [cross0_eq, hc2] at hle_e; nlinarith
          · have hb1 : b.1 < 0 := lt_of_le_of_ne (hb'.2 hb2) (fun h0 ↦ hb (Prod.ext h0 hb2))
            have hab_e := hab'; simp only [cross0_eq, hb2] at hab_e; nlinarith
    · rcases hbc with ⟨hbU, hcL⟩ | ⟨hbU, _, hbc'⟩ | ⟨_, hcL, _⟩
      · exact (hcL hca_hl.1).elim
      · refine ⟨?_, hbc'⟩
        by_contra hle; push Not at hle
        rcases hbU with hb2 | ⟨hb2, hb1⟩
        · rcases hca_hl.1 with hc2 | ⟨hc2, hc1⟩
          · nlinarith
          · have hbc_e := hbc'; simp only [cross0_eq, hc2] at hbc_e; nlinarith
        · have hle_e := hle; simp only [cross0_eq, hb2] at hle_e
          rcases lt_or_eq_of_le ha'.1 with ha2' | ha2'
          · nlinarith
          · have ha1 : a.1 < 0 := lt_of_le_of_ne (ha'.2 ha2') (fun h0 ↦ ha (Prod.ext h0 ha2'))
            have hac_e := hac; simp only [cross0_eq, ha2'] at hac_e
            rcases hca_hl.1 with hc2 | ⟨hc2, hc1⟩
            · nlinarith
            · simp only [hc2] at hac_e; linarith
      · exact (hcL hca_hl.1).elim
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hcase u z v hu hz hv huv h1 h2
  · exact hcase_wrap u z v hu hz hv huv h2 (Or.inr h1)
  · exact hcase_wrap u z v hu hz hv huv h1 (Or.inl h2)

/-- Out-degree and in-degree balance around an interior vertex `w`, plus `Nodup` of starting
vertices of the incident arcs. -/
private theorem starRing_deg_eq {P : PlanarTri} (hP : P.Valid)
    {w : ℕ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hw2 : w ≠ 2)
    {incIds : List ℕ} (hnd_id : incIds.Nodup)
    (hinc_iff : ∀ id, id ∈ incIds ↔ id < P.tris.size ∧ triHasVert w P.tris[id]!) :
    let arcs := incIds.map fun id ↦ ((rotTriTo w P.tris[id]!).2.1, (rotTriTo w P.tris[id]!).2.2)
    (∀ u : ℕ,
      (arcs.countP fun p ↦ p.1 == u) ≤ 1 ∧
      (arcs.countP fun p ↦ p.1 == u) = (arcs.countP fun p ↦ p.2 == u)) ∧
    (arcs.map Prod.fst).Nodup := by
  classical
  set arcs := incIds.map fun id ↦ ((rotTriTo w P.tris[id]!).2.1, (rotTriTo w P.tris[id]!).2.2)
  have hcnt_in : ∀ (a b u : ℕ), a ≠ w → b ≠ w →
      ([(w, a), (a, b), (b, w)] : List (ℕ × ℕ)).count (w, u) = (if a = u then 1 else 0) ∧
      ([(w, a), (a, b), (b, w)] : List (ℕ × ℕ)).count (u, w) = (if b = u then 1 else 0) := by
    intro a b u ha hb
    have h1 : ((a, b) == (w, u)) = false := by simp [ha]
    have h2 : ((b, w) == (w, u)) = false := by simp [hb]
    have h3 : ((w, a) == (u, w)) = false := by simp [ha]
    have h4 : ((a, b) == (u, w)) = false := by simp [hb]
    constructor
    · simp only [List.count_cons, List.count_nil, h1, h2, Bool.false_eq_true, ↓reduceIte,
        add_zero, beq_iff_eq, Prod.mk.injEq, true_and]
      by_cases h : a = u <;> simp [h]
    · simp only [List.count_cons, List.count_nil, h3, h4, Bool.false_eq_true, ↓reduceIte,
        add_zero, zero_add, beq_iff_eq, Prod.mk.injEq, and_true]
  have hcnt_out : ∀ (a b c u : ℕ), a ≠ w → b ≠ w → c ≠ w →
      ([(a, b), (b, c), (c, a)] : List (ℕ × ℕ)).count (w, u) = 0 ∧
      ([(a, b), (b, c), (c, a)] : List (ℕ × ℕ)).count (u, w) = 0 := by
    intro a b c u ha hb hc
    have h1 : ((a, b) == (w, u)) = false := by simp [ha]
    have h2 : ((b, c) == (w, u)) = false := by simp [hb]
    have h3 : ((c, a) == (w, u)) = false := by simp [hc]
    have h4 : ((a, b) == (u, w)) = false := by simp [hb]
    have h5 : ((b, c) == (u, w)) = false := by simp [hc]
    have h6 : ((c, a) == (u, w)) = false := by simp [ha]
    constructor
    · simp only [List.count_cons, List.count_nil, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    · simp only [List.count_cons, List.count_nil, h4, h5, h6, Bool.false_eq_true, ↓reduceIte]
  have hout_in : ∀ u : ℕ,
      (arcs.countP fun p ↦ p.1 == u) = (trisDirectedEdges P.tris.toList).count (w, u) ∧
      (arcs.countP fun p ↦ p.2 == u) = (trisDirectedEdges P.tris.toList).count (u, w) := by
    intro u
    have htri_cnt : ∀ id (hid : id < P.tris.size),
        let t := P.tris[id]!
        let es : List (ℕ × ℕ) := [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
        es.count (w, u) = (if triHasVert w t ∧ (rotTriTo w t).2.1 = u then 1 else 0) ∧
        es.count (u, w) = (if triHasVert w t ∧ (rotTriTo w t).2.2 = u then 1 else 0) := by
      intro id hid
      set t := P.tris[id]!
      have htv := hP.2.2.2.2.2.2.2.2.2.1 id hid
      dsimp only at htv ⊢
      by_cases hwt : triHasVert w t
      · have hpm := (rotTriTo_dirEdges_perm w t).2
        have hf := rotTriTo_fst hwt
        have hnd3 : ([(rotTriTo w t).1, (rotTriTo w t).2.1,
          (rotTriTo w t).2.2] : List ℕ).Nodup := by
          rw [(rotTriTo_dirEdges_perm w t).1.nodup_iff]
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨?_, htv.2.2.2.2.1⟩
          rintro (h | h)
          · exact htv.2.2.2.1 h
          · exact htv.2.2.2.2.2.1 h.symm
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          not_false_eq_true, and_true, hf] at hnd3
        rw [← hpm.count_eq, ← hpm.count_eq, hf]
        have hne1 : (rotTriTo w t).2.1 ≠ w := fun h ↦ hnd3.1 (Or.inl h.symm)
        have hne2 : (rotTriTo w t).2.2 ≠ w := fun h ↦ hnd3.1 (Or.inr h.symm)
        obtain ⟨hc1, hc2⟩ := hcnt_in (rotTriTo w t).2.1 (rotTriTo w t).2.2 u hne1 hne2
        simp only [hwt, true_and]
        exact ⟨hc1, hc2⟩
      · simp only [hwt, false_and, ↓reduceIte]
        have h1 : t.1 ≠ w := fun h ↦ hwt (Or.inl h)
        have h2 : t.2.1 ≠ w := fun h ↦ hwt (Or.inr (Or.inl h))
        have h3 : t.2.2 ≠ w := fun h ↦ hwt (Or.inr (Or.inr h))
        exact hcnt_out t.1 t.2.1 t.2.2 u h1 h2 h3
    have hsum_all : ∀ (p : ℕ × ℕ),
        (trisDirectedEdges P.tris.toList).count p =
        ((List.range P.tris.size).map fun id ↦
          let t := P.tris[id]!
          ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (ℕ × ℕ)).count p).sum := by
      intro p
      have hmap_eq : (List.range P.tris.size).map (fun id ↦ P.tris[id]!) = P.tris.toList := by
        apply List.ext_getElem (by simp)
        intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_range]
        rw [getElem!_pos P.tris k (by simpa using hk1)]; rfl
      have hcnt_flat : ∀ (L : List (ℕ × ℕ × ℕ)),
          (trisDirectedEdges L).count p =
          (L.map fun t ↦ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2,
            t.1)] : List (ℕ × ℕ)).count p).sum := by
        intro L; induction L with
        | nil => rfl
        | cons x xs ih =>
          rw [trisDirectedEdges_eq] at ih ⊢
          simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
      rw [hcnt_flat, ← hmap_eq, List.map_map]; rfl
    have hperm_inc : incIds.Perm
        ((List.range P.tris.size).filter fun id ↦ triHasVertBool w P.tris[id]!) := by
      refine List.perm_ext_iff_of_nodup hnd_id (List.nodup_range.filter _) |>.mpr fun id ↦ ?_
      rw [hinc_iff, List.mem_filter, List.mem_range, triHasVertBool_eq_true]
    have hsum_filter : ∀ (f : ℕ → ℕ) (pred : ℕ → Bool) (L : List ℕ),
        (∀ x ∈ L, pred x = false → f x = 0) →
        (L.map f).sum = ((L.filter pred).map f).sum := by
      intro f pred L; induction L with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro h0
        cases hp : pred x with
        | false =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, Bool.false_eq_true,
            ↓reduceIte, h0 x (List.mem_cons_self ..) hp, zero_add]
          exact ih fun y hy ↦ h0 y (List.mem_cons_of_mem _ hy)
        | true =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, ↓reduceIte]
          rw [ih fun y hy ↦ h0 y (List.mem_cons_of_mem _ hy)]
    have hcntP_sum : ∀ (g : ℕ × ℕ → Bool) (L : List (ℕ × ℕ)),
        L.countP g = (L.map fun x ↦ if g x then 1 else 0).sum := by
      intro g L; induction L with
      | nil => rfl
      | cons x xs ih => simp [List.countP_cons, ih]; split_ifs <;> omega
    constructor
    · rw [hsum_all (w, u),
        hsum_filter _ (fun id ↦ triHasVertBool w P.tris[id]!) (List.range P.tris.size)
        (fun id hid hf ↦ by
          have hn : ¬ triHasVert w P.tris[id]! := by
            rw [← triHasVertBool_eq_true, hf]; exact Bool.false_ne_true
          have htc := (htri_cnt id (List.mem_range.mp hid)).1
          rw [htc, ite_eq_right (fun h ↦ hn h.1)])]
      rw [← (hperm_inc.map _).sum_eq, hcntP_sum]
      simp only [arcs, List.map_map]
      congr 1; apply List.map_congr_left
      intro id hid
      obtain ⟨hlt, hwt⟩ := (hinc_iff id).mp hid
      have htc := (htri_cnt id hlt).1
      rw [htc]; simp only [Function.comp_apply, hwt, true_and, beq_iff_eq]
    · rw [hsum_all (u, w),
        hsum_filter _ (fun id ↦ triHasVertBool w P.tris[id]!) (List.range P.tris.size)
        (fun id hid hf ↦ by
          have hn : ¬ triHasVert w P.tris[id]! := by
            rw [← triHasVertBool_eq_true, hf]; exact Bool.false_ne_true
          have htc := (htri_cnt id (List.mem_range.mp hid)).2
          rw [htc, ite_eq_right (fun h ↦ hn h.1)])]
      rw [← (hperm_inc.map _).sum_eq, hcntP_sum]
      simp only [arcs, List.map_map]
      congr 1; apply List.map_congr_left
      intro id hid
      obtain ⟨hlt, hwt⟩ := (hinc_iff id).mp hid
      have htc := (htri_cnt id hlt).2
      rw [htc]; simp only [Function.comp_apply, hwt, true_and, beq_iff_eq]
  have hdeg_eq : ∀ u : ℕ,
      (arcs.countP fun p ↦ p.1 == u) ≤ 1 ∧
      (arcs.countP fun p ↦ p.1 == u) = (arcs.countP fun p ↦ p.2 == u) := by
    intro u
    rw [(hout_in u).1, (hout_in u).2]
    refine ⟨valid_dirEdge_count_le_one hP w u, ?_⟩
    have hbal := hP.2.2.2.2.2.2.2.2.2.2.2.2 w u
    have hr012 : ringDirectedEdges [0, 1, 2] = [(0, 1), (1, 2), (2, 0)] := by decide
    have hno1 : (ringDirectedEdges [0, 1, 2]).count (w, u) = 0 := by
      rw [hr012]; refine List.count_eq_zero.mpr fun h ↦ ?_
      simp [hw0, hw1, hw2] at h
    have hno2 : (ringDirectedEdges [0, 1, 2]).count (u, w) = 0 := by
      rw [hr012]; refine List.count_eq_zero.mpr fun h ↦ ?_
      simp [hw0, hw1, hw2] at h
    omega
  refine ⟨hdeg_eq, ?_⟩
  rw [List.nodup_iff_count_le_one]
  intro u
  have : (arcs.map Prod.fst).count u = arcs.countP (fun p ↦ p.1 == u) := by
    induction arcs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.count_cons, List.countP_cons, ih, beq_iff_eq]
  rw [this]; exact (hdeg_eq u).1

/-- Open angular sectors of distinct incident triangles around `w` are pairwise disjoint. -/
private theorem starRing_open_sector_disj {P : PlanarTri} (hP : P.Valid) {w : ℕ}
    {incIds : List ℕ} (hnd_id : incIds.Nodup)
    (hinc_iff : ∀ id, id ∈ incIds ↔ id < P.tris.size ∧ triHasVert w P.tris[id]!)
    {a b : ℕ} (ha : a < incIds.length) (hb : b < incIds.length) (hne : a ≠ b) (d : Point2D) :
    let pa := ((rotTriTo w P.tris[incIds[a]]!).2.1, (rotTriTo w P.tris[incIds[a]]!).2.2)
    let pb := ((rotTriTo w P.tris[incIds[b]]!).2.1, (rotTriTo w P.tris[incIds[b]]!).2.2)
    ¬ (0 < cross0 (P.verts[pa.1]!.1 - P.verts[w]!.1, P.verts[pa.1]!.2 - P.verts[w]!.2) d ∧
       0 < cross0 d (P.verts[pa.2]!.1 - P.verts[w]!.1, P.verts[pa.2]!.2 - P.verts[w]!.2) ∧
       0 < cross0 (P.verts[pb.1]!.1 - P.verts[w]!.1, P.verts[pb.1]!.2 - P.verts[w]!.2) d ∧
       0 < cross0 d (P.verts[pb.2]!.1 - P.verts[w]!.1, P.verts[pb.2]!.2 - P.verts[w]!.2)) := by
  intro pa pb ⟨h1, h2, h3, h4⟩
  have hid_a := (hinc_iff incIds[a]).mp (List.getElem_mem ..)
  have hid_b := (hinc_iff incIds[b]).mp (List.getElem_mem ..)
  have hne_id : incIds[a] ≠ incIds[b] := fun h ↦ hne ((List.Nodup.getElem_inj_iff hnd_id).mp h)
  have hca : 0 < cross2D P.verts[w]! P.verts[pa.1]! P.verts[pa.2]! := by
    have h1' := (rotTriTo_geom P.verts w P.tris[incIds[a]]!).1
    rw [rotTriTo_fst hid_a.2] at h1'
    rw [h1']; exact (hP.2.2.2.2.2.2.2.2.2.1 incIds[a] hid_a.1).2.2.2.2.2.2
  have hcb : 0 < cross2D P.verts[w]! P.verts[pb.1]! P.verts[pb.2]! := by
    have h1' := (rotTriTo_geom P.verts w P.tris[incIds[b]]!).1
    rw [rotTriTo_fst hid_b.2] at h1'
    rw [h1']; exact (hP.2.2.2.2.2.2.2.2.2.1 incIds[b] hid_b.1).2.2.2.2.2.2
  have hmem_open : ∀ u v : Point2D, 0 < cross2D P.verts[w]! u v →
      0 < cross0 (u.1 - P.verts[w]!.1, u.2 - P.verts[w]!.2) d →
      0 < cross0 d (v.1 - P.verts[w]!.1, v.2 - P.verts[w]!.2) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
        (P.verts[w]!.1 + ε * d.1, P.verts[w]!.2 + ε * d.2) ∈ OpenTri P.verts[w]! u v := by
    intro u v huv h1' h2'
    let s := (v.1 - u.1) * d.2 - (v.2 - u.2) * d.1
    refine ⟨cross2D P.verts[w]! u v / (1 +
      |s|), div_pos huv (by positivity), fun ε h0 hlt ↦ ⟨?_, ?_, ?_⟩⟩
    · have : cross2D P.verts[w]! u (P.verts[w]!.1 + ε * d.1, P.verts[w]!.2 + ε * d.2) =
          ε * cross0 (u.1 - P.verts[w]!.1, u.2 - P.verts[w]!.2) d := by
        simp only [cross2D_eq, cross0_eq]; ring
      rw [this]; positivity
    · have : cross2D u v (P.verts[w]!.1 + ε * d.1, P.verts[w]!.2 + ε * d.2) =
          cross2D P.verts[w]! u v + ε * s := by simp only [cross2D_eq, s]; ring
      rw [this]
      have hεs : ε * (1 + |s|) < cross2D P.verts[w]! u v := (lt_div_iff₀ (by positivity)).mp hlt
      have hs' : -(1 + |s|) ≤ s := by linarith [neg_abs_le s]
      nlinarith
    · have : cross2D v P.verts[w]! (P.verts[w]!.1 + ε * d.1, P.verts[w]!.2 + ε * d.2) =
          ε * cross0 d (v.1 - P.verts[w]!.1, v.2 - P.verts[w]!.2) := by
        simp only [cross2D_eq, cross0_eq]; ring
      rw [this]; positivity
  obtain ⟨δa, hδa, hba⟩ := hmem_open P.verts[pa.1]! P.verts[pa.2]! hca h1 h2
  obtain ⟨δb, hδb, hbb⟩ := hmem_open P.verts[pb.1]! P.verts[pb.2]! hcb h3 h4
  let ε := min δa δb / 2
  have hε0 : 0 < ε := by positivity
  have hε_lt : ε < min δa δb := by simp only [ε]; linarith [lt_min hδa hδb]
  have hqa := hba ε hε0 (lt_of_lt_of_le hε_lt (min_le_left ..))
  have hqb := hbb ε hε0 (lt_of_lt_of_le hε_lt (min_le_right ..))
  have hqa' : (P.verts[w]!.1 + ε * d.1, P.verts[w]!.2 + ε * d.2) ∈
      OpenTri P.verts[P.tris[incIds[a]]!.1]! P.verts[P.tris[incIds[a]]!.2.1]!
        P.verts[P.tris[incIds[a]]!.2.2]! := by
    rw [← (rotTriTo_geom P.verts w P.tris[incIds[a]]!).2.2, rotTriTo_fst hid_a.2]; exact hqa
  have hqb' : (P.verts[w]!.1 + ε * d.1, P.verts[w]!.2 + ε * d.2) ∈
      OpenTri P.verts[P.tris[incIds[b]]!.1]! P.verts[P.tris[incIds[b]]!.2.1]!
        P.verts[P.tris[incIds[b]]!.2.2]! := by
    rw [← (rotTriTo_geom P.verts w P.tris[incIds[b]]!).2.2, rotTriTo_fst hid_b.2]; exact hqb
  exact Set.notMem_empty _
    (by rw [← hP.2.2.2.2.2.2.2.2.2.2.1 incIds[a] incIds[b] hid_a.1 hid_b.1 hne_id]
        exact ⟨hqa', hqb'⟩)

/-- Angular sorting of the starting vertices of all incident arcs around an interior vertex `w`. -/
private theorem starRing_sort_arcs {P : PlanarTri} (hP : P.Valid) {w : ℕ}
    {incIds : List ℕ} (hnd_id : incIds.Nodup)
    (hinc_iff : ∀ id, id ∈ incIds ↔ id < P.tris.size ∧ triHasVert w P.tris[id]!)
    (hU0_nd : ((incIds.map fun id ↦
      ((rotTriTo w P.tris[id]!).2.1, (rotTriTo w P.tris[id]!).2.2)).map Prod.fst).Nodup) :
    let arcs := incIds.map fun id ↦ ((rotTriTo w P.tris[id]!).2.1, (rotTriTo w P.tris[id]!).2.2)
    let vec : ℕ → Point2D := fun u ↦ (P.verts[u]!.1 - P.verts[w]!.1, P.verts[u]!.2 - P.verts[w]!.2)
    (∀ u ∈ arcs.map Prod.fst, vec u ≠ (0, 0)) ∧
    ∃ ring : List ℕ, ring.Perm (arcs.map Prod.fst) ∧ (ring.map vec).Pairwise angLt := by
  classical
  set arcs := incIds.map fun id ↦ ((rotTriTo w P.tris[id]!).2.1, (rotTriTo w P.tris[id]!).2.2)
  set vec : ℕ → Point2D := fun u ↦ (P.verts[u]!.1 - P.verts[w]!.1, P.verts[u]!.2 - P.verts[w]!.2)
  have harc_ccw : ∀ p ∈ arcs, 0 < cross2D P.verts[w]! P.verts[p.1]! P.verts[p.2]! := by
    intro p hp
    obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hlt, hwt⟩ := (hinc_iff id).mp hid
    have h1 := (rotTriTo_geom P.verts w P.tris[id]!).1
    rw [rotTriTo_fst hwt] at h1
    rw [h1]; exact (hP.2.2.2.2.2.2.2.2.2.1 id hlt).2.2.2.2.2.2
  have hno_same_ray : ∀ a b (ha : a < incIds.length) (hb : b < incIds.length), a ≠ b →
      let ua := (rotTriTo w P.tris[incIds[a]]!).2.1
      let ub := (rotTriTo w P.tris[incIds[b]]!).2.1
      let da : Point2D := (P.verts[ua]!.1 - P.verts[w]!.1, P.verts[ua]!.2 - P.verts[w]!.2)
      let db : Point2D := (P.verts[ub]!.1 - P.verts[w]!.1, P.verts[ub]!.2 - P.verts[w]!.2)
      ¬ (cross0 da db = 0 ∧ 0 < da.1 * db.1 + da.2 * db.2) := by
    intro a b ha hb hne ua ub da db ⟨hcr0, hdot⟩
    have hpa := harc_ccw ((rotTriTo w P.tris[incIds[a]]!).2.1, (rotTriTo w P.tris[incIds[a]]!).2.2)
      (List.mem_map.mpr ⟨incIds[a], List.getElem_mem .., rfl⟩)
    have hpb := harc_ccw ((rotTriTo w P.tris[incIds[b]]!).2.1, (rotTriTo w P.tris[incIds[b]]!).2.2)
      (List.mem_map.mpr ⟨incIds[b], List.getElem_mem .., rfl⟩)
    have hda_pos : 0 < da.1 * da.1 + da.2 * da.2 := by
      by_contra h; push Not at h
      have h1 : da.1 = 0 := by nlinarith [sq_nonneg da.1, sq_nonneg da.2]
      have h2 : da.2 = 0 := by nlinarith [sq_nonneg da.1, sq_nonneg da.2]
      have h1' : P.verts[ua]!.1 - P.verts[w]!.1 = 0 := h1
      have h2' : P.verts[ua]!.2 - P.verts[w]!.2 = 0 := h2
      have : cross2D P.verts[w]! P.verts[ua]!
          P.verts[(rotTriTo w P.tris[incIds[a]]!).2.2]! = 0 := by
        simp only [cross2D_eq, h1', h2']; ring
      linarith
    let lam := (da.1 * db.1 + da.2 * db.2) / (da.1 * da.1 + da.2 * da.2)
    have hlam : 0 < lam := div_pos hdot hda_pos
    have hdb_eq : db.1 = lam * da.1 ∧ db.2 = lam * da.2 := by
      simp only [lam]
      have h1 : db.1 * (da.1 * da.1 + da.2 * da.2) = (da.1 * db.1 + da.2 * db.2) * da.1 := by
        simp only [cross0_eq] at hcr0; linear_combination -da.2 * hcr0
      have h2 : db.2 * (da.1 * da.1 + da.2 * da.2) = (da.1 * db.1 + da.2 * db.2) * da.2 := by
        simp only [cross0_eq] at hcr0; linear_combination da.1 * hcr0
      constructor <;> (rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hda_pos)]; linarith)
    set va : Point2D := (P.verts[(rotTriTo w P.tris[incIds[a]]!).2.2]!.1 - P.verts[w]!.1,
      P.verts[(rotTriTo w P.tris[incIds[a]]!).2.2]!.2 - P.verts[w]!.2)
    set vb : Point2D := (P.verts[(rotTriTo w P.tris[incIds[b]]!).2.2]!.1 - P.verts[w]!.1,
      P.verts[(rotTriTo w P.tris[incIds[b]]!).2.2]!.2 - P.verts[w]!.2)
    have hca : 0 < cross0 da va := by simpa [cross0_eq, cross2D_eq, da, va] using hpa
    have hcb : 0 < cross0 db vb := by simpa [cross0_eq, cross2D_eq, db, vb] using hpb
    have hcb' : 0 < cross0 da vb := by
      have : cross0 db vb = lam * cross0 da vb := by simp only [cross0_eq, hdb_eq.1, hdb_eq.2]; ring
      nlinarith
    let perp : Point2D := (-da.2, da.1)
    let M := 1 + |cross0 perp va| + |cross0 perp vb|
    let ε := min (cross0 da va) (cross0 da vb) / (2 * M)
    have hε0 : 0 < ε := div_pos (lt_min hca hcb') (by positivity)
    let dir : Point2D := (da.1 + ε * perp.1, da.2 + ε * perp.2)
    have h1 : 0 < cross0 da dir := by
      have : cross0 da dir = ε * (da.1 * da.1 + da.2 * da.2) := by
        simp only [cross0_eq, dir, perp]; ring
      rw [this]; positivity
    have h3 : 0 < cross0 db dir := by
      have : cross0 db dir = lam * cross0 da dir := by
        simp only [cross0_eq, hdb_eq.1, hdb_eq.2]; ring
      rw [this]; positivity
    have hεM1 : ε * M ≤ cross0 da va / 2 := by
      have hM : 0 < M := by positivity
      calc ε * M = min (cross0 da va) (cross0 da vb) / 2 := by
            simp only [ε]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hM)]
        _ ≤ cross0 da va / 2 := div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
    have hεM2 : ε * M ≤ cross0 da vb / 2 := by
      have hM : 0 < M := by positivity
      calc ε * M = min (cross0 da va) (cross0 da vb) / 2 := by
            simp only [ε]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hM)]
        _ ≤ cross0 da vb / 2 := div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)
    have h2 : 0 < cross0 dir va := by
      have : cross0 dir va = cross0 da va + ε * cross0 perp va := by
        simp only [cross0_eq, dir]; ring
      rw [this]
      have hbd : -M ≤ cross0 perp va := by
        have := neg_abs_le (cross0 perp va)
        simp only [M] at *; linarith [abs_nonneg (cross0 perp vb)]
      nlinarith
    have h4 : 0 < cross0 dir vb := by
      have : cross0 dir vb = cross0 da vb + ε * cross0 perp vb := by
        simp only [cross0_eq, dir]; ring
      rw [this]
      have hbd : -M ≤ cross0 perp vb := by
        have := neg_abs_le (cross0 perp vb)
        simp only [M] at *; linarith [abs_nonneg (cross0 perp va)]
      nlinarith
    exact starRing_open_sector_disj (a := a) (b := b) hP hnd_id hinc_iff ha hb hne dir
      ⟨h1, h2, h3, h4⟩
  have hvec_ne : ∀ u ∈ arcs.map Prod.fst, vec u ≠ (0, 0) := by
    intro u hu heq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    have hc := harc_ccw p hp
    have h1 : P.verts[p.1]!.1 - P.verts[w]!.1 = 0 := congrArg Prod.fst heq
    have h2 : P.verts[p.1]!.2 - P.verts[w]!.2 = 0 := congrArg Prod.snd heq
    have : cross2D P.verts[w]! P.verts[p.1]! P.verts[p.2]! = 0 := by
      simp only [cross2D_eq, h1, h2]; ring
    linarith
  have htrich : ∀ u ∈ arcs.map Prod.fst, ∀ v ∈ arcs.map Prod.fst, u ≠ v →
      angLt (vec u) (vec v) ∨ angLt (vec v) (vec u) := by
    intro u hu v hv huv
    obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp hu
    obtain ⟨ia, hia, hpa_eq⟩ := List.mem_map.mp hpa
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hia
    obtain ⟨pb, hpb, rfl⟩ := List.mem_map.mp hv
    obtain ⟨ib, hib, hpb_eq⟩ := List.mem_map.mp hpb
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hib
    have hab : a ≠ b := by intro h; subst h; rw [← hpa_eq, ← hpb_eq] at huv; exact huv rfl
    have hnr := hno_same_ray a b ha hb hab
    dsimp only at hnr
    rw [show (rotTriTo w P.tris[incIds[a]]!).2.1 = pa.1 from congrArg Prod.fst hpa_eq,
      show (rotTriTo w P.tris[incIds[b]]!).2.1 = pb.1 from congrArg Prod.fst hpb_eq] at hnr
    by_cases hU : isUpperVec (vec pa.1) <;> by_cases hV : isUpperVec (vec pb.1)
    · rcases lt_trichotomy (cross0 (vec pa.1) (vec pb.1)) 0 with h | h | h
      · exact Or.inr (Or.inr (Or.inl ⟨hV, hU, by simp only [cross0_eq] at h ⊢; linarith⟩))
      · exfalso; apply hnr; refine ⟨h, ?_⟩
        change 0 < (vec pa.1).1 * (vec pb.1).1 + (vec pa.1).2 * (vec pb.1).2
        rcases hU with hu2 | ⟨hu2, hu1⟩ <;> rcases hV with hv2 | ⟨hv2, hv1⟩
        · simp only [cross0_eq] at h
          have hid : ((vec pa.1).1 * (vec pb.1).1 + (vec pa.1).2 * (vec pb.1).2) * (vec pa.1).2 =
              (vec pb.1).2 * ((vec pa.1).1 ^ 2 + (vec pa.1).2 ^ 2) := by
            linear_combination -(vec pa.1).1 * h
          nlinarith [sq_nonneg (vec pa.1).1, sq_pos_of_pos hu2]
        · simp only [cross0_eq, hv2] at h; nlinarith
        · simp only [cross0_eq, hu2] at h; nlinarith
        · rw [hu2, hv2]; nlinarith
      · exact Or.inl (Or.inr (Or.inl ⟨hU, hV, h⟩))
    · exact Or.inl (Or.inl ⟨hU, hV⟩)
    · exact Or.inr (Or.inl ⟨hV, hU⟩)
    · rcases lt_trichotomy (cross0 (vec pa.1) (vec pb.1)) 0 with h | h | h
      · exact Or.inr (Or.inr (Or.inr ⟨hV, hU, by simp only [cross0_eq] at h ⊢; linarith⟩))
      · exfalso; apply hnr; refine ⟨h, ?_⟩
        change 0 < (vec pa.1).1 * (vec pb.1).1 + (vec pa.1).2 * (vec pb.1).2
        have hle : ∀ p : Point2D, p ≠ (0, 0) → ¬ isUpperVec p → p.2 < 0 ∨ (p.2 = 0 ∧ p.1 < 0) := by
          intro p hp hn; simp only [isUpperVec_iff, not_or, not_and, not_lt] at hn
          rcases lt_or_eq_of_le hn.1 with h' | h'
          · exact Or.inl h'
          · exact Or.inr ⟨h', lt_of_le_of_ne (hn.2 h') (fun h0 ↦ hp (Prod.ext h0 h'))⟩
        have hneA := hvec_ne pa.1 (List.mem_map.mpr ⟨pa, hpa, rfl⟩)
        have hneB := hvec_ne pb.1 (List.mem_map.mpr ⟨pb, hpb, rfl⟩)
        rcases hle _ hneA hU with hu2 | ⟨hu2, hu1⟩ <;> rcases hle _ hneB hV with hv2 | ⟨hv2, hv1⟩
        · simp only [cross0_eq] at h
          have hid : ((vec pa.1).1 * (vec pb.1).1 + (vec pa.1).2 * (vec pb.1).2) * (vec pa.1).2 =
              (vec pb.1).2 * ((vec pa.1).1 ^ 2 + (vec pa.1).2 ^ 2) := by
            linear_combination -(vec pa.1).1 * h
          nlinarith [sq_nonneg (vec pa.1).1, sq_pos_of_neg hu2]
        · simp only [cross0_eq, hv2] at h; nlinarith
        · simp only [cross0_eq, hu2] at h; nlinarith
        · rw [hu2, hv2]; nlinarith
      · exact Or.inl (Or.inr (Or.inr ⟨hU, hV, h⟩))
  have hex_sort : ∀ L : List ℕ, L.Nodup → (∀ u ∈ L, u ∈ arcs.map Prod.fst) →
      ∃ S : List ℕ, S.Perm L ∧ (S.map vec).Pairwise angLt := by
    intro L; induction L with
    | nil => intro _ _; exact ⟨[], List.Perm.refl _, by simp⟩
    | cons x xs ih =>
      intro hnd hsub
      obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
      obtain ⟨S, hSp, hSpw⟩ := ih hnd_xs (fun u hu ↦ hsub u (List.mem_cons_of_mem _ hu))
      have hx_in : x ∈ arcs.map Prod.fst := hsub x (List.mem_cons_self ..)
      have hins : ∀ T : List ℕ, (∀ u ∈ T, u ∈ arcs.map Prod.fst ∧ u ≠ x) →
        (T.map vec).Pairwise angLt →
          ∃ T' : List ℕ, T'.Perm (x :: T) ∧ (T'.map vec).Pairwise angLt := by
        intro T; induction T with
        | nil => intro _ _; exact ⟨[x], List.Perm.refl _, by simp⟩
        | cons y ys iht =>
          intro hT hTpw
          have hy := hT y (List.mem_cons_self ..)
          have hTpw_c := List.pairwise_cons.mp (by rw [List.map_cons] at hTpw; exact hTpw)
          rcases htrich x hx_in y hy.1 hy.2.symm with hxy | hyx
          · refine ⟨x :: y :: ys, List.Perm.refl _, ?_⟩
            rw [List.map_cons, List.pairwise_cons]
            refine ⟨fun z hz ↦ ?_, hTpw⟩
            rw [List.mem_map] at hz; obtain ⟨u, hu, rfl⟩ := hz
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hxy
            · exact angLt_trans (hvec_ne x hx_in) (hvec_ne y hy.1)
                (hvec_ne u (hT u (List.mem_cons_of_mem _ hu')).1) hxy
                (hTpw_c.1 (vec u) (List.mem_map.mpr ⟨u, hu', rfl⟩))
          · obtain ⟨T', hTp', hTpw'⟩ := iht (fun u hu ↦ hT u (List.mem_cons_of_mem _ hu)) hTpw_c.2
            refine ⟨y :: T', (List.Perm.cons y hTp').trans (List.Perm.swap x y ys), ?_⟩
            rw [List.map_cons, List.pairwise_cons]
            refine ⟨fun z hz ↦ ?_, hTpw'⟩
            rw [List.mem_map] at hz; obtain ⟨u, hu, rfl⟩ := hz
            rcases List.mem_cons.mp (hTp'.mem_iff.mp hu) with rfl | hu'
            · exact hyx
            · exact hTpw_c.1 (vec u) (List.mem_map.mpr ⟨u, hu', rfl⟩)
      obtain ⟨T', hTp', hTpw'⟩ :=
        hins S (fun u hu ↦ ⟨hsub u (List.mem_cons_of_mem _ (hSp.mem_iff.mp hu)),
        fun h ↦ hx_not (h ▸ hSp.mem_iff.mp hu)⟩) hSpw
      exact ⟨T', hTp'.trans (List.Perm.cons x hSp), hTpw'⟩
  exact ⟨hvec_ne, hex_sort (arcs.map Prod.fst) hU0_nd (fun _ h ↦ h)⟩

/-- **Star-Ring Recovery for Interior Vertices**:
Given any interior vertex `w ∈ P.active \ {0, 1, 2}` of a valid `PlanarTri`, let `incIds` be a
duplicate-free list of all triangle indices containing `w`. Then there exists a cyclic vertex ring
`ring : List ℕ` (`ring.length = incIds.length`, `3 ≤ ring.length`, `ring.Nodup`, all vertices in
`P.active \ {w}`) such that:
1. `StarRing P.verts[w]! (ring.map fun idx ↦ P.verts[idx]!)`,
2. the pairs `((rotTriTo w P.tris[id]!).2.1, (rotTriTo w P.tris[id]!).2.2)` for `id ∈ incIds` are
   a permutation of `ringDirectedEdges ring` (so `incIds` is literally the cyclic fan around `w`!).
-/
theorem valid_starRing_of_interior {P : PlanarTri} (hP : P.Valid)
    {w : ℕ} (hw : w ∈ P.active) (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hw2 : w ≠ 2)
    {incIds : List ℕ} (hnd_id : incIds.Nodup)
    (hinc_iff : ∀ id, id ∈ incIds ↔ id < P.tris.size ∧ triHasVert w P.tris[id]!) :
    ∃ ring : List ℕ,
      ring.length = incIds.length ∧
      3 ≤ ring.length ∧
      ring.Nodup ∧
      (∀ u ∈ ring, u ∈ P.active ∧ u ≠ w) ∧
      StarRing P.verts[w]! (ring.map fun u ↦ P.verts[u]!) ∧
      (incIds.map fun id ↦
        ((rotTriTo w P.tris[id]!).2.1, (rotTriTo w P.tris[id]!).2.2)).Perm
        (ringDirectedEdges ring) := by
  -- Extract the list of directed arcs `(u, v)` around `w`:
  set arcs := incIds.map fun id ↦ ((rotTriTo w P.tris[id]!).2.1, (rotTriTo w P.tris[id]!).2.2)
  have harcs_ne : arcs ≠ [] := by
    obtain ⟨i0, hi0, hw0'⟩ := hP.2.2.2.2.2.2.2.1 w hw
    intro hnil
    have hmem : i0 ∈ incIds := (hinc_iff i0).mpr ⟨hi0, hw0'⟩
    have : ((rotTriTo w P.tris[i0]!).2.1, (rotTriTo w P.tris[i0]!).2.2) ∈ arcs :=
      List.mem_map.mpr ⟨i0, hmem, rfl⟩
    simp [hnil] at this
  -- Every arc `(u, v) ∈ arcs` has `u, v ∈ P.active`, `u ≠ w`, `v ≠ w`, `u ≠ v`,
  -- `0 < cross2D P.verts[w]! P.verts[u]! P.verts[v]!`:
  have harc_info : ∀ p ∈ arcs, p.1 ∈ P.active ∧ p.2 ∈ P.active ∧ p.1 ≠ w ∧ p.2 ≠ w ∧ p.1 ≠ p.2 ∧
      0 < cross2D P.verts[w]! P.verts[p.1]! P.verts[p.2]! := by
    intro p hp
    obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hlt, hwt⟩ := (hinc_iff id).mp hid
    have htv := hP.2.2.2.2.2.2.2.2.2.1 id hlt
    have hf := rotTriTo_fst hwt
    have hg := rotTriTo_geom P.verts w P.tris[id]!
    have hpm := (rotTriTo_dirEdges_perm w P.tris[id]!).1
    have hmem_a : ∀ x ∈ [(rotTriTo w P.tris[id]!).1, (rotTriTo w P.tris[id]!).2.1,
        (rotTriTo w P.tris[id]!).2.2], x ∈ P.active := by
      intro x hx
      have hx' := hpm.mem_iff.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact htv.1
      · exact htv.2.1
      · exact htv.2.2.1
    have hnd3 : ([(rotTriTo w P.tris[id]!).1, (rotTriTo w P.tris[id]!).2.1,
        (rotTriTo w P.tris[id]!).2.2] : List ℕ).Nodup := by
      rw [hpm.nodup_iff]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]
      refine ⟨?_, htv.2.2.2.2.1⟩
      rintro (h | h)
      · exact htv.2.2.2.1 h
      · exact htv.2.2.2.2.2.1 h.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, hf] at hnd3
    refine ⟨hmem_a _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      hmem_a _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
      fun h ↦ hnd3.1 (Or.inl h.symm), fun h ↦ hnd3.1 (Or.inr h.symm), hnd3.2, ?_⟩
    have h1 := hg.1; rw [hf] at h1; rw [h1]; exact htv.2.2.2.2.2.2
  obtain ⟨hdeg_eq, hU0_nd⟩ := starRing_deg_eq hP hw0 hw1 hw2 hnd_id hinc_iff
  change ∀ u : ℕ, (arcs.countP fun p ↦ p.1 == u) ≤ 1 ∧
      (arcs.countP fun p ↦ p.1 == u) = (arcs.countP fun p ↦ p.2 == u) at hdeg_eq
  change (arcs.map Prod.fst).Nodup at hU0_nd
  have hsector_disj := fun (a b : ℕ) ha hb hne d ↦
    starRing_open_sector_disj (a := a) (b := b) hP hnd_id hinc_iff ha hb hne d
  let vec : ℕ → Point2D := fun u ↦ (P.verts[u]!.1 - P.verts[w]!.1, P.verts[u]!.2 - P.verts[w]!.2)
  obtain ⟨hvec_ne, ring, hring_perm, hring_pw⟩ := starRing_sort_arcs hP hnd_id hinc_iff hU0_nd
  change ∀ u ∈ arcs.map Prod.fst, vec u ≠ (0, 0) at hvec_ne
  change ring.Perm (arcs.map Prod.fst) at hring_perm
  change (ring.map vec).Pairwise angLt at hring_pw
  have hring_nd : ring.Nodup := hring_perm.nodup_iff.mpr hU0_nd
  have hring_len : ring.length = incIds.length := by
    rw [hring_perm.length_eq, List.length_map, List.length_map]
  have hring_mem : ∀ u, u ∈ ring ↔ ∃ v, (u, v) ∈ arcs := by
    intro u; rw [hring_perm.mem_iff, List.mem_map]
    exact ⟨fun ⟨p, hp, h1⟩ ↦ ⟨p.2, h1 ▸ hp⟩, fun ⟨v, hv⟩ ↦ ⟨(u, v), hv, rfl⟩⟩
  have hring_v : ∀ u ∈ ring, u ∈ P.active ∧ u ≠ w := by
    intro u hu; obtain ⟨v, hv⟩ := (hring_mem u).mp hu
    have hi := harc_info (u, v) hv; exact ⟨hi.1, hi.2.2.1⟩
  -- For each `k < ring.length`, let `(ring[k], v_k) ∈ arcs` be the unique arc starting at
  -- `ring[k]`.
  -- Prove `v_k = ring[(k + 1) % ring.length]`!
  have hsucc_eq : ∀ k (hk : k < ring.length),
      (ring[k], ring[(k + 1) % ring.length]'(Nat.mod_lt _ (by omega))) ∈ arcs := by
    intro k hk
    obtain ⟨vk, hvk_arc⟩ := (hring_mem ring[k]).mp (List.getElem_mem ..)
    -- Since `out-deg = in-deg`, `vk` ALSO belongs to `ring`!
    have hvk_in : vk ∈ ring := by
      have hin_pos : 1 ≤ arcs.countP (fun p ↦ p.2 == vk) :=
        List.countP_pos_iff.mpr ⟨(ring[k], vk), hvk_arc, by simp⟩
      have hout_pos : 1 ≤ arcs.countP (fun p ↦ p.1 == vk) := by
        have := (hdeg_eq vk).2; omega
      obtain ⟨p, hp, hp1⟩ := List.countP_pos_iff.mp hout_pos
      exact (hring_mem vk).mpr ⟨p.2, by rw [← beq_iff_eq.mp hp1]; exact hp⟩
    obtain ⟨j, hj, hvk_eq⟩ := List.getElem_of_mem hvk_in
    -- Show `j = (k + 1) % ring.length`!
    -- Otherwise there is `m = (k + 1) % ring.length` with `m ≠ k`, `m ≠ j`, and `vec ring[m]`
    -- strictly inside the open angular sector `(vec ring[k], vec ring[j])`!
    suffices hjeq : j = (k + 1) % ring.length by
      have heq : ring[(k + 1) % ring.length]'(Nat.mod_lt _ (by omega)) = vk := by
        rw [← hvk_eq]; congr 1; exact hjeq.symm
      rw [heq]; exact hvk_arc
    by_contra hjne
    set m := (k + 1) % ring.length
    have hm_lt : m < ring.length := Nat.mod_lt _ (by omega)
    have hne_kj : k ≠ j := by
      intro h; subst h
      have hkk : (ring[k], ring[k]) ∈ arcs := by rw [← hvk_eq] at hvk_arc; exact hvk_arc
      exact (harc_info (ring[k], ring[k]) hkk).2.2.2.2.1 rfl
    have hne_km : k ≠ m := by
      intro h
      by_cases h1 : ring.length = 1
      · omega
      · simp only [m] at h
        by_cases hl : k + 1 < ring.length
        · rw [Nat.mod_eq_of_lt hl] at h; omega
        · rw [show k + 1 = ring.length by omega, Nat.mod_self] at h; omega
    -- Show `vec ring[m]` lies strictly inside open sector `(vec ring[k], vec ring[j])`,
    -- i.e. `0 < cross0 (vec ring[k]) (vec ring[m]) ∧ 0 < cross0 (vec ring[m]) (vec ring[j])`!
    have hkj_cr : 0 < cross0 (vec ring[k]) (vec ring[j]) := by
      have hi := harc_info (ring[k], ring[j]) (hvk_eq ▸ hvk_arc)
      simpa [cross0_eq, cross2D_eq, vec] using hi.2.2.2.2.2
    -- Check `(k, m, j)` is in strict cyclic order in `ring`:
    have hord_kmj : (angLt (vec ring[k]) (vec ring[m]) ∧ angLt (vec ring[m]) (vec ring[j])) ∨
        (angLt (vec ring[m]) (vec ring[j]) ∧ angLt (vec ring[j]) (vec ring[k])) ∨
        (angLt (vec ring[j]) (vec ring[k]) ∧ angLt (vec ring[k]) (vec ring[m])) := by
      have hpw_g := fun x y (hx : x < ring.length) (hy : y < ring.length) (hxy : x < y) ↦ by
        have := (List.pairwise_iff_getElem.mp hring_pw) x y (by simp; omega) (by simp; omega) hxy
        simpa using this
      by_cases hkl : k + 1 < ring.length
      · have hm_eq : m = k + 1 := Nat.mod_eq_of_lt hkl
        rcases lt_or_gt_of_ne hne_kj with hlt | hgt
        · exact Or.inl ⟨hpw_g k m hk hm_lt (by omega), hpw_g m j hm_lt hj (by omega)⟩
        · exact Or.inr (Or.inr ⟨hpw_g j k hj hk hgt, hpw_g k m hk hm_lt (by omega)⟩)
      · have hm_eq : m = 0 := by simp only [m, show k + 1 = ring.length by omega, Nat.mod_self]
        exact Or.inr (Or.inl ⟨hpw_g m j hm_lt hj (by omega), hpw_g j k hj hk (by omega)⟩)
    have hcone_m := angLt_cyc_in_cone
      (hvec_ne _ (hring_perm.mem_iff.mp (List.getElem_mem ..)))
      (hvec_ne _ (hring_perm.mem_iff.mp (List.getElem_mem ..)))
      (hvec_ne _ (hring_perm.mem_iff.mp (List.getElem_mem ..)))
      hkj_cr hord_kmj
    -- Now `vec ring[m]` lies STRICTLY INSIDE the open sector `(vec ring[k], vec ring[j])`!
    -- Take the arc `(ring[m], vm) ∈ arcs` starting at `ring[m]`: for tiny `ε > 0`,
    -- `vec ring[m] + ε * (vec vm)` lies in BOTH open sectors `(ring[k], ring[j])` AND `(ring[m],
    -- vm)`,
    -- contradicting `hsector_disj`!!
    obtain ⟨vm, hvm_arc⟩ := (hring_mem ring[m]).mp (List.getElem_mem ..)
    obtain ⟨idk, hidk, hidk_eq⟩ := List.mem_map.mp (hvk_eq ▸ hvk_arc)
    obtain ⟨idm, hidm, hidm_eq⟩ := List.mem_map.mp hvm_arc
    obtain ⟨ak, hak, rfl⟩ := List.getElem_of_mem hidk
    obtain ⟨am, ham, rfl⟩ := List.getElem_of_mem hidm
    have hak_ne_am : ak ≠ am := by
      intro h; subst h
      have h1 : ring[k] = ring[m] := by
        have := congrArg Prod.fst (hidk_eq.symm.trans hidm_eq); exact this
      exact hne_km ((List.Nodup.getElem_inj_iff hring_nd).mp h1)
    have hcm : 0 < cross0 (vec ring[m]) (vec vm) := by
      have hi := harc_info (ring[m], vm) hvm_arc
      simpa [cross0_eq, cross2D_eq, vec] using hi.2.2.2.2.2
    set c1 := cross0 (vec ring[k]) (vec ring[m])
    set c2 := cross0 (vec ring[m]) (vec ring[j])
    set M := 1 + |cross0 (vec ring[k]) (vec vm)| + |cross0 (vec vm) (vec ring[j])|
    have hM : 0 < M := by positivity
    set ε := min c1 c2 / (2 * M)
    have hε0 : 0 < ε := div_pos (lt_min hcone_m.1 hcone_m.2) (by linarith)
    set dir : Point2D := ((vec ring[m]).1 + ε * (vec vm).1, (vec ring[m]).2 + ε * (vec vm).2)
    have hεM1 : ε * M ≤ c1 / 2 := by
      calc ε * M = min c1 c2 / 2 := by
            simp only [ε]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hM)]
        _ ≤ c1 / 2 := div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
    have hεM2 : ε * M ≤ c2 / 2 := by
      calc ε * M = min c1 c2 / 2 := by
            simp only [ε]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hM)]
        _ ≤ c2 / 2 := div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)
    have h1 : 0 < cross0 (vec ring[k]) dir := by
      have : cross0 (vec ring[k]) dir = c1 + ε * cross0 (vec ring[k]) (vec vm) := by
        simp only [cross0_eq, dir, c1]; ring
      rw [this]
      have hbd1 := neg_abs_le (cross0 (vec ring[k]) (vec vm))
      have hbd2 := abs_nonneg (cross0 (vec vm) (vec ring[j]))
      have hbd : -M ≤ cross0 (vec ring[k]) (vec vm) := by simp only [M]; linarith
      nlinarith [hcone_m.1]
    have h2 : 0 < cross0 dir (vec ring[j]) := by
      have : cross0 dir (vec ring[j]) = c2 + ε * cross0 (vec vm) (vec ring[j]) := by
        simp only [cross0_eq, dir, c2]; ring
      rw [this]
      have hbd1 := neg_abs_le (cross0 (vec vm) (vec ring[j]))
      have hbd2 := abs_nonneg (cross0 (vec ring[k]) (vec vm))
      have hbd : -M ≤ cross0 (vec vm) (vec ring[j]) := by simp only [M]; linarith
      nlinarith [hcone_m.2]
    have h3 : 0 < cross0 (vec ring[m]) dir := by
      have : cross0 (vec ring[m]) dir = ε * cross0 (vec ring[m]) (vec vm) := by
        simp only [cross0_eq, dir]; ring
      rw [this]; positivity
    have h4 : 0 < cross0 dir (vec vm) := by
      have : cross0 dir (vec vm) = cross0 (vec ring[m]) (vec vm) := by
        simp only [cross0_eq, dir]; ring
      rw [this]; exact hcm
    have hbad := hsector_disj ak am hak ham hak_ne_am dir
    dsimp only at hbad
    rw [show (rotTriTo w P.tris[incIds[ak]]!).2.1 = ring[k] from congrArg Prod.fst hidk_eq,
      show (rotTriTo w P.tris[incIds[ak]]!).2.2 = ring[j] from congrArg Prod.snd hidk_eq,
      show (rotTriTo w P.tris[incIds[am]]!).2.1 = ring[m] from congrArg Prod.fst hidm_eq,
      show (rotTriTo w P.tris[incIds[am]]!).2.2 = vm from congrArg Prod.snd hidm_eq] at hbad
    exact hbad ⟨h1, h2, h3, h4⟩
  -- Deduce `3 ≤ ring.length` in 4 lines!
  have hring_ge3 : 3 ≤ ring.length := by
    have hpos : 0 < ring.length := by
      cases h : ring with
      | nil =>
        rw [h] at hring_perm
        exact (harcs_ne (List.map_eq_nil_iff.mp hring_perm.symm.eq_nil)).elim
      | cons _ _ => simp
    by_contra hlt3; push Not at hlt3
    rcases (show ring.length = 1 ∨ ring.length = 2 by omega) with h1 | h2
    · have ha0 := hsucc_eq 0 (by omega)
      simp only [h1, Nat.mod_self] at ha0
      exact (harc_info _ ha0).2.2.2.2.1 rfl
    · have ha0 := hsucc_eq 0 (by omega)
      have ha1 := hsucc_eq 1 (by omega)
      simp only [h2, Nat.mod_eq_of_lt (show 1 < 2 by omega), Nat.mod_self] at ha0 ha1
      have hc0 := (harc_info _ ha0).2.2.2.2.2
      have hc1 := (harc_info _ ha1).2.2.2.2.2
      rw [cross2D_swap23] at hc1; linarith
  -- Deduce `arcs.Perm (ringDirectedEdges ring)`!
  have hperm_edges : arcs.Perm (ringDirectedEdges ring) := by
    have harcs_nd : arcs.Nodup := List.Nodup.of_map Prod.fst hU0_nd
    have hre_nd : (ringDirectedEdges ring).Nodup := by
      refine List.Nodup.of_map Prod.fst ?_
      have heq : (ringDirectedEdges ring).map Prod.fst = ring := by
        apply List.ext_getElem (by simp [ringDirectedEdges_eq])
        intro k hk1 hk2
        simp only [ringDirectedEdges_eq, List.getElem_map, List.getElem_range]
        rw [getElem!_pos ring k (by simpa [ringDirectedEdges_eq] using hk1)]
      rwa [heq]
    have hsub : ringDirectedEdges ring ⊆ arcs := by
      intro p hp
      simp only [ringDirectedEdges_eq, List.mem_map, List.mem_range] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      rw [getElem!_pos ring k hk, getElem!_pos ring ((k +
        1) % ring.length) (Nat.mod_lt _ (by omega))]
      exact hsucc_eq k hk
    have hlen_eq : (ringDirectedEdges ring).length = arcs.length := by
      simp [ringDirectedEdges_eq, arcs, hring_len]
    exact ((List.perm_iff_count.mpr fun p ↦ by
      by_cases hm : p ∈ ringDirectedEdges ring
      · have hm2 := hsub hm
        rw [List.Nodup.count hre_nd, List.Nodup.count harcs_nd, ite_eq_left hm, ite_eq_left hm2]
      · have hnot2 : p ∉ arcs := by
          intro hm2
          have hsub_nd := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨hm, hre_nd⟩)
            (fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hm2
              · exact hsub hx')
          simp only [List.length_cons] at hsub_nd; omega
        rw [List.count_eq_zero.mpr hm, List.count_eq_zero.mpr hnot2])).symm
  -- Assemble `StarRing P.verts[w]! (ring.map fun u ↦ P.verts[u]!)`:
  refine ⟨ring, hring_len, hring_ge3, hring_nd, hring_v, ?_, hperm_edges⟩
  refine ⟨by simp [hring_ge3], fun i hi ↦ ?_, 0, by simp; omega, ?_⟩
  · have hi' : i < ring.length := by simpa using hi
    have ha := hsucc_eq i hi'
    have hc := (harc_info _ ha).2.2.2.2.2
    simpa [List.getElem_map, List.length_map] using hc
  · simp only [List.rotate_zero, List.map_map]
    exact hring_pw


end

end Papers.arxiv_2007_08123
