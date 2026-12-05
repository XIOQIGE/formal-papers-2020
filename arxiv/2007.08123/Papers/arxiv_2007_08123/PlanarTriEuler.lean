module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.PlanarTriAngle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Angle-Sum Euler Count for Conforming Planar Triangulations

Proves `planarTri_euler_count`: any conforming triangulation `P : PlanarTri` of a super-triangle
`Ω = (verts[0], verts[1], verts[2])` satisfies `P.tris.size = 2 * P.active.length - 5`.

## Main results
* `planarTri_euler_count`: double-counting interior triangle angles yields
  `P.tris.size = 2 * P.active.length - 5`.
-/

namespace Papers.arxiv_2007_08123

public section

private theorem list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map fun a ↦ (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem list_nodup_flatMap {α β : Type*} {L : List α} {f : α → List β}
    (hnd : L.Nodup) (hf : ∀ a ∈ L, (f a).Nodup)
    (hdisj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf hd List.mem_cons_self,
      ih hnd.2 (fun a ha ↦ hf a (List.mem_cons_of_mem _ ha))
        (fun a ha b hb ↦ hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)), ?_⟩
    intro x hx y hy hxy; subst hxy
    simp only [List.mem_flatMap] at hy
    obtain ⟨b, hb, hxb⟩ := hy
    have hne : hd ≠ b := fun h ↦ hnd.1 (h ▸ hb)
    exact hdisj hd List.mem_cons_self b (List.mem_cons_of_mem _ hb) hne x hx hxb

private theorem arg0_one : arg0 1 = 0 := by
  have hp := toC_polar 1
  have hb := arg0_bounds 1
  simp only [Complex.one_re, Complex.one_im, norm_one, one_mul] at hp
  have hexp : Complex.exp ((arg0 1 : ℂ) * Complex.I) = Complex.exp ((0 : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← hp.1, ← hp.2]
    simp
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  simp [Complex.mul_im] at him
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [Real.pi_pos, hb.1, hb.2]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      nlinarith [Real.pi_pos, hb.1, hb.2]
  subst hk0; simp at him; linarith

/-- **Universal Angle-Sum Euler Count**: any conforming triangulation `P` of super-triangle `Ω`
satisfies Euler's triangle count `P.tris.size = 2 * P.active.length - 5`. -/
theorem planarTri_euler_count {P : PlanarTri}
    (hΩ : (0 : ℝ) < cross2D P.verts[0]! P.verts[1]! P.verts[2]!)
    (hnd : P.active.Nodup)
    (h012 : 0 ∈ P.active ∧ 1 ∈ P.active ∧ 2 ∈ P.active)
    (hinj : ∀ u ∈ P.active, ∀ v ∈ P.active, P.verts[u]! = P.verts[v]! → u = v)
    (hint : ∀ v ∈ P.active, v ≠ 0 → v ≠ 1 → v ≠ 2 →
      P.verts[v]! ∈ OpenTri P.verts[0]! P.verts[1]! P.verts[2]!)
    (hused : ∀ v ∈ P.active, ∃ i < P.tris.size, triHasVert v P.tris[i]!)
    (htris : ∀ i < P.tris.size,
      let t := P.tris[i]!
      t.1 ∈ P.active ∧ t.2.1 ∈ P.active ∧ t.2.2 ∈ P.active ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      0 < cross2D P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]!)
    (hdisj : ∀ i j, i < P.tris.size → j < P.tris.size → i ≠ j →
      OpenTri P.verts[P.tris[i]!.1]! P.verts[P.tris[i]!.2.1]! P.verts[P.tris[i]!.2.2]! ∩
      OpenTri P.verts[P.tris[j]!.1]! P.verts[P.tris[j]!.2.1]! P.verts[P.tris[j]!.2.2]! = ∅)
    (hcov : ∀ q ∈ ClosedTri P.verts[0]! P.verts[1]! P.verts[2]!,
      ∃ i < P.tris.size,
        q ∈ ClosedTri P.verts[P.tris[i]!.1]! P.verts[P.tris[i]!.2.1]! P.verts[P.tris[i]!.2.2]!)
    (hbal : EdgeBalanced [0, 1, 2] P.tris.toList) :
    P.tris.size = 2 * P.active.length - 5 := by
  classical
  -- Angle contribution of triangle `i` at vertex `v` (`0` if `v ∉ P.tris[i]!`):
  let angAt (v : ℕ) (i : Fin P.tris.size) : ℝ :=
    let t := P.tris[i.1]!
    if t.1 = v then ccwAngle P.verts[t.1]! P.verts[t.2.1]! P.verts[t.2.2]!
    else if t.2.1 = v then ccwAngle P.verts[t.2.1]! P.verts[t.2.2]! P.verts[t.1]!
    else if t.2.2 = v then ccwAngle P.verts[t.2.2]! P.verts[t.1]! P.verts[t.2.1]!
    else 0
  -- 1. Sum over `v ∈ P.active` for a fixed triangle `i` equals `π`:
  have hsum_tri : ∀ i : Fin P.tris.size, (P.active.map fun v ↦ angAt v i).sum = Real.pi := by
    intro i
    have hti := htris i.1 i.2
    set t := P.tris[i.1]!
    have h1 := hti.2.2.2.1; have h2 := hti.2.2.2.2.1; have h3 := hti.2.2.2.2.2.1
    rw [← List.sum_toFinset _ hnd]
    have hsub : ({t.1, t.2.1, t.2.2} : Finset ℕ) ⊆ P.active.toFinset := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [List.mem_toFinset]
      rcases hx with rfl | rfl | rfl
      · exact hti.1
      · exact hti.2.1
      · exact hti.2.2.1
    rw [← Finset.sum_subset hsub (fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [angAt, t, Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2, ↓reduceIte])]
    rw [Finset.sum_insert (by simp [h1, Ne.symm h3]),
      Finset.sum_insert (by simp [h2]), Finset.sum_singleton]
    simp only [angAt, t, ↓reduceIte, h1, h2, Ne.symm h3]
    have := ccwAngle_tri_sum hti.2.2.2.2.2.2
    linarith
  -- 2. Sum over `i : Fin P.tris.size` for any interior vertex `v ∈ P.active \ {0, 1, 2}` = `2π`:
  have hsum_int : ∀ v ∈ P.active, v ≠ 0 → v ≠ 1 → v ≠ 2 →
      (∑ i : Fin P.tris.size, angAt v i) = 2 * Real.pi := by
    intro v hv hv0 hv1 hv2
    set Q := P.verts[v]!
    have hQΩ := hint v hv hv0 hv1 hv2
    obtain ⟨rΩ, hrΩ, hballΩ⟩ := exists_radius_openTri hQΩ
    -- For every triangle `i`, get a positive margin `r_i > 0`:
    have hex_r : ∀ i : Fin P.tris.size, ∃ r > 0,
        (triHasVert v P.tris[i.1]! →
          let rv := rotTriTo v P.tris[i.1]!
          let αA := arg0 (toC P.verts[rv.2.1]! - toC Q)
          let α := ccwAngle Q P.verts[rv.2.1]! P.verts[rv.2.2]!
          ∀ θ : ℝ, 0 < θ → θ < 2 * Real.pi → ∀ ε : ℝ, 0 < ε → ε < r →
            let p : Point2D := (Q.1 + ε * Real.cos θ, Q.2 + ε * Real.sin θ)
            (((αA < θ ∧ θ < min (2 * Real.pi) (αA + α)) ∨
              (2 * Real.pi < αA + α ∧ 0 < θ ∧ θ < αA + α - 2 * Real.pi)) →
                p ∈ OpenTri P.verts[P.tris[i.1]!.1]! P.verts[P.tris[i.1]!.2.1]!
                  P.verts[P.tris[i.1]!.2.2]!) ∧
            (p ∈ ClosedTri P.verts[P.tris[i.1]!.1]! P.verts[P.tris[i.1]!.2.1]!
                P.verts[P.tris[i.1]!.2.2]! →
              (αA ≤ θ ∧ θ ≤ min (2 * Real.pi) (αA + α)) ∨
              (2 * Real.pi < αA + α ∧ 0 ≤ θ ∧ θ ≤ αA + α - 2 * Real.pi))) ∧
        (¬triHasVert v P.tris[i.1]! →
          ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε → ε < r →
            (Q.1 + ε * Real.cos θ, Q.2 + ε * Real.sin θ) ∉
              ClosedTri P.verts[P.tris[i.1]!.1]! P.verts[P.tris[i.1]!.2.1]!
                P.verts[P.tris[i.1]!.2.2]!) := by
      intro i
      by_cases hvi : triHasVert v P.tris[i.1]!
      · have hrg := rotTriTo_geom P.verts v P.tris[i.1]!
        have hr1 : (rotTriTo v P.tris[i.1]!).1 = v := rotTriTo_fst hvi
        set rv := rotTriTo v P.tris[i.1]!
        have hpos : 0 < cross2D Q P.verts[rv.2.1]! P.verts[rv.2.2]! := by
          have h1 : cross2D P.verts[rv.1]! P.verts[rv.2.1]! P.verts[rv.2.2]! =
              cross2D P.verts[P.tris[i.1]!.1]! P.verts[P.tris[i.1]!.2.1]!
                P.verts[P.tris[i.1]!.2.2]! := hrg.1
          rw [hr1] at h1
          change 0 < cross2D P.verts[v]! P.verts[rv.2.1]! P.verts[rv.2.2]!
          rw [h1]; exact (htris i.1 i.2).2.2.2.2.2.2
        obtain ⟨r, hr, hst⟩ := sector_trig_strict hpos
        refine ⟨r, hr, fun _ θ hθ0 hθ2 ε hε0 hεr ↦ ?_, fun hno ↦ (hno hvi).elim⟩
        have hs := hst θ hθ0 hθ2 ε hε0 hεr
        have hop : OpenTri P.verts[P.tris[i.1]!.1]! P.verts[P.tris[i.1]!.2.1]!
            P.verts[P.tris[i.1]!.2.2]! = OpenTri Q P.verts[rv.2.1]! P.verts[rv.2.2]! := by
          have := hrg.2.2; rw [hr1] at this; exact this.symm
        have hcl : ClosedTri P.verts[P.tris[i.1]!.1]! P.verts[P.tris[i.1]!.2.1]!
            P.verts[P.tris[i.1]!.2.2]! = ClosedTri Q P.verts[rv.2.1]! P.verts[rv.2.2]! := by
          have := hrg.2.1; rw [hr1] at this; exact this.symm
        rw [hop, hcl]
        exact hs
      · have hnot := no_t_junction hΩ hinj hint hused htris hdisj hbal hv i.2 hvi
        obtain ⟨r, hr, hnr⟩ := exists_radius_not_closedTri hnot
        refine ⟨r, hr, fun hy ↦ (hvi hy).elim, fun _ θ ε hε0 hεr ↦
          hnr (Real.cos θ, Real.sin θ) (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) ε hε0 hεr⟩
    choose rf hrf_pos hrf_in hrf_out using hex_r
    -- Common small radius `ε₀ > 0` below `rΩ` and all `rf i`:
    have hex_ε : ∃ ε > 0, ε < rΩ ∧ ∀ i : Fin P.tris.size, ε < rf i := by
      have hmin : ∀ s : Finset (Fin P.tris.size), ∃ ε > 0, ε < rΩ ∧ ∀ i ∈ s, ε < rf i := by
        intro s; induction s using Finset.induction with
        | empty => exact ⟨rΩ / 2, by linarith, by linarith, fun _ h ↦ by simp at h⟩
        | @insert a s _ ih =>
          obtain ⟨ε, hε0, hεΩ, hεs⟩ := ih
          refine ⟨min ε (rf a / 2), lt_min hε0 (by linarith [hrf_pos a]),
            lt_of_le_of_lt (min_le_left _ _) hεΩ, fun i hi ↦ ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hrf_pos i])
          · exact lt_of_le_of_lt (min_le_left _ _) (hεs i hi')
      obtain ⟨ε, h0, hΩ', hall⟩ := hmin Finset.univ
      exact ⟨ε, h0, hΩ', fun i ↦ hall i (Finset.mem_univ i)⟩
    obtain ⟨ε, hε0, hεΩ, hεf⟩ := hex_ε
    -- Collect intervals for all triangles incident to `v`:
    let incList : List (Fin P.tris.size) :=
      (List.finRange P.tris.size).filter (fun i ↦ triHasVertBool v P.tris[i.1]!)
    let triIv (i : Fin P.tris.size) : List (ℝ × ℝ) :=
      let rv := rotTriTo v P.tris[i.1]!
      triIntervals Q P.verts[rv.2.1]! P.verts[rv.2.2]!
    let tagged : List (Fin P.tris.size × (ℝ × ℝ)) :=
      incList.flatMap (fun i ↦ (triIv i).map (fun p ↦ (i, p)))
    let ivs : List (ℝ × ℝ) := tagged.map Prod.snd
    have hsum_eq : (ivs.map fun p ↦ p.2 - p.1).sum = ∑ i : Fin P.tris.size, angAt v i := by
      have h1 : (ivs.map fun p ↦ p.2 - p.1).sum =
          (incList.map fun i ↦ ((triIv i).map fun p ↦ p.2 - p.1).sum).sum := by
        simp only [ivs, tagged, List.map_flatMap, List.map_map]
        rw [list_sum_flatMap]
        congr 1
      rw [h1]
      have h2 : ∀ i ∈ incList, ((triIv i).map fun p ↦ p.2 - p.1).sum = angAt v i := by
        intro i hi
        have hvi : triHasVert v P.tris[i.1]! :=
          (triHasVertBool_eq_true v P.tris[i.1]!).mp (List.mem_filter.mp hi).2
        have hti := htris i.1 i.2
        have h1' := hti.2.2.2.1; have h2' := hti.2.2.2.2.1; have h3' := hti.2.2.2.2.2.1
        simp only [triIv, triIntervals_sum, rotTriTo_eq, angAt, Q]
        rcases hvi with hv1' | hv2' | hv3'
        · rw [hv1']; simp only [↓reduceIte]
        · rw [← hv2']; simp only [h1', ↓reduceIte]
        · rw [← hv3']; simp only [Ne.symm h3', h2', ↓reduceIte]
      rw [List.map_congr_left h2]
      have hnd_inc : incList.Nodup := (List.nodup_finRange P.tris.size).filter _
      rw [← List.sum_toFinset _ hnd_inc]
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hni ↦ ?_)
      have hnot : ¬triHasVert v P.tris[i.1]! := fun hy ↦ hni (List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨List.mem_finRange i, (triHasVertBool_eq_true v _).mpr hy⟩))
      simp only [triHasVert_iff, not_or] at hnot
      simp only [hnot.1, hnot.2.1, hnot.2.2, ↓reduceIte]
    rw [← hsum_eq]
    refine interval_partition_sum_open (by positivity : 0 < 2 * Real.pi) ivs ?_ ?_ ?_
    · intro p hp
      simp only [ivs, tagged, List.mem_map, List.mem_flatMap] at hp
      obtain ⟨⟨i, p'⟩, ⟨i', hi, q, hq, hqe⟩, rfl⟩ := hp
      have hi_eq : i = i' := congrArg Prod.fst hqe.symm; subst hi_eq
      have hpe : p' = q := congrArg Prod.snd hqe.symm; subst hpe
      have hvi : triHasVert v P.tris[i.1]! :=
        (triHasVertBool_eq_true v _).mp (List.mem_filter.mp hi).2
      have hrg := rotTriTo_geom P.verts v P.tris[i.1]!
      have hr1 := rotTriTo_fst hvi
      have hpos : 0 < cross2D Q P.verts[(rotTriTo v P.tris[i.1]!).2.1]!
          P.verts[(rotTriTo v P.tris[i.1]!).2.2]! := by
        have := hrg.1; rw [hr1] at this; rw [this]; exact (htris i.1 i.2).2.2.2.2.2.2
      exact triIntervals_valid hpos _ hq
    · intro a b ha hb hab x ⟨hx1, hx2, hx3, hx4⟩
      have ha' : a < tagged.length := by simpa [ivs] using ha
      have hb' : b < tagged.length := by simpa [ivs] using hb
      have hta : ivs[a] = tagged[a].2 := by simp [ivs]
      have htb : ivs[b] = tagged[b].2 := by simp [ivs]
      rw [hta] at hx1 hx2; rw [htb] at hx3 hx4
      have hmem_t : ∀ k (hk : k < tagged.length),
          tagged[k].1 ∈ incList ∧ tagged[k].2 ∈ triIv tagged[k].1 := by
        intro k hk
        have hm := List.getElem_mem hk
        simp only [tagged, List.mem_flatMap, List.mem_map] at hm
        obtain ⟨i, hi, p, hp, heq⟩ := hm
        have h1 : tagged[k].1 = i := congrArg Prod.fst heq.symm
        have h2 : tagged[k].2 = p := congrArg Prod.snd heq.symm
        rw [h1, h2]; exact ⟨hi, hp⟩
      obtain ⟨hia, hpa⟩ := hmem_t a ha'
      obtain ⟨hib, hpb⟩ := hmem_t b hb'
      by_cases hi_eq : tagged[a].1 = tagged[b].1
      · -- Same triangle: `triIv i` has at most 2 disjoint intervals `[(αA, 2π), (0, αA + α - 2π)]`!
        have hnodup_t : tagged.Nodup := by
          refine list_nodup_flatMap ((List.nodup_finRange P.tris.size).filter _) (fun i hi ↦ ?_) ?_
          · refine List.Nodup.map (fun _ _ h ↦ congrArg Prod.snd h) ?_
            have hvi : triHasVert v P.tris[i.1]! :=
              (triHasVertBool_eq_true v _).mp (List.mem_filter.mp hi).2
            have hrg := rotTriTo_geom P.verts v P.tris[i.1]!
            have hr1 := rotTriTo_fst hvi
            have hpos : 0 < cross2D Q P.verts[(rotTriTo v P.tris[i.1]!).2.1]!
                P.verts[(rotTriTo v P.tris[i.1]!).2.2]! := by
              have := hrg.1; rw [hr1] at this; rw [this]; exact (htris i.1 i.2).2.2.2.2.2.2
            have hαA := arg0_bounds (toC P.verts[(rotTriTo v P.tris[i.1]!).2.1]! - toC Q)
            have hα := ccwAngle_bounds hpos
            simp only [triIv, triIntervals_eq]; split_ifs with hle
            · exact List.nodup_singleton _
            · rw [List.nodup_cons]; refine ⟨?_, List.nodup_singleton _⟩
              simp only [List.mem_singleton, Prod.mk.injEq, not_and]
              intro h0 _; linarith [Real.pi_pos]
          · intro i _ j _ hij x hx1' hx2'
            simp only [List.mem_map] at hx1' hx2'
            obtain ⟨_, _, rfl⟩ := hx1'; obtain ⟨_, _, h2⟩ := hx2'
            exact hij (congrArg Prod.fst h2).symm
        have hne_p : tagged[a].2 ≠ tagged[b].2 := fun h ↦
          hab ((List.Nodup.getElem_inj_iff hnodup_t).mp (Prod.ext hi_eq h))
        rw [hi_eq] at hpa
        set i0 := tagged[b].1
        have hvi : triHasVert v P.tris[i0.1]! :=
          (triHasVertBool_eq_true v _).mp (List.mem_filter.mp hib).2
        have hrg := rotTriTo_geom P.verts v P.tris[i0.1]!
        have hr1 := rotTriTo_fst hvi
        have hpos : 0 < cross2D Q P.verts[(rotTriTo v P.tris[i0.1]!).2.1]!
            P.verts[(rotTriTo v P.tris[i0.1]!).2.2]! := by
          have := hrg.1; rw [hr1] at this; rw [this]; exact (htris i0.1 i0.2).2.2.2.2.2.2
        have hαA := arg0_bounds (toC P.verts[(rotTriTo v P.tris[i0.1]!).2.1]! - toC Q)
        have hα := ccwAngle_bounds hpos
        simp only [triIv, triIntervals_eq] at hpa hpb
        split_ifs at hpa hpb with hle
        · simp only [List.mem_singleton] at hpa hpb
          exact hne_p (hpa.trans hpb.symm)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpa hpb
          rcases hpa with hpa | hpa <;> rcases hpb with hpb | hpb
          · exact hne_p (hpa.trans hpb.symm)
          · rw [hpa] at hx1 hx2; rw [hpb] at hx3 hx4; linarith [Real.pi_pos]
          · rw [hpa] at hx1 hx2; rw [hpb] at hx3 hx4; linarith [Real.pi_pos]
          · exact hne_p (hpa.trans hpb.symm)
      · -- Distinct triangles `i1 ≠ i2`: `Q + ε * (cos x, sin x)` lies in BOTH `OpenTri`s!
        have hv_a : triHasVert v P.tris[tagged[a].1.1]! :=
          (triHasVertBool_eq_true v _).mp (List.mem_filter.mp hia).2
        have hv_b : triHasVert v P.tris[tagged[b].1.1]! :=
          (triHasVertBool_eq_true v _).mp (List.mem_filter.mp hib).2
        have hmem_open : ∀ (i : Fin P.tris.size) (hvi : triHasVert v P.tris[i.1]!) (p : ℝ × ℝ),
            p ∈ triIv i → p.1 < x → x < p.2 →
            0 < x ∧ x < 2 * Real.pi ∧
            (Q.1 + ε * Real.cos x, Q.2 + ε * Real.sin x) ∈
              OpenTri P.verts[P.tris[i.1]!.1]! P.verts[P.tris[i.1]!.2.1]!
                P.verts[P.tris[i.1]!.2.2]! := by
          intro i hvi p hp h1 h2
          have hrg := rotTriTo_geom P.verts v P.tris[i.1]!
          have hr1 := rotTriTo_fst hvi
          have hpos : 0 < cross2D Q P.verts[(rotTriTo v P.tris[i.1]!).2.1]!
              P.verts[(rotTriTo v P.tris[i.1]!).2.2]! := by
            have := hrg.1; rw [hr1] at this; rw [this]; exact (htris i.1 i.2).2.2.2.2.2.2
          have hvp := triIntervals_valid hpos p hp
          have hx0 : 0 < x := lt_of_le_of_lt hvp.1 h1
          have hx2π : x < 2 * Real.pi := lt_of_lt_of_le h2 hvp.2.2
          refine ⟨hx0, hx2π, (hrf_in i hvi x hx0 hx2π ε hε0 (hεf i)).1 ?_⟩
          simp only [triIv, triIntervals_eq] at hp
          split_ifs at hp with hle
          · simp only [List.mem_singleton] at hp; rw [hp] at h1 h2
            left; exact ⟨h1, lt_of_lt_of_le h2 (le_min hle le_rfl)⟩
          · push Not at hle
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · left; exact ⟨h1, lt_of_lt_of_le h2 (le_min le_rfl hle.le)⟩
            · right; exact ⟨hle, h1, h2⟩
        have h1 := hmem_open tagged[a].1 hv_a tagged[a].2 hpa hx1 hx2
        have h2 := hmem_open tagged[b].1 hv_b tagged[b].2 hpb hx3 hx4
        have hne_i : tagged[a].1.1 ≠ tagged[b].1.1 := fun h ↦ hi_eq (Fin.ext h)
        have hne_em : (OpenTri P.verts[P.tris[tagged[a].1.1]!.1]!
            P.verts[P.tris[tagged[a].1.1]!.2.1]! P.verts[P.tris[tagged[a].1.1]!.2.2]! ∩
            OpenTri P.verts[P.tris[tagged[b].1.1]!.1]!
            P.verts[P.tris[tagged[b].1.1]!.2.1]! P.verts[P.tris[tagged[b].1.1]!.2.2]!).Nonempty :=
          ⟨_, h1.2.2, h2.2.2⟩
        rw [hdisj _ _ tagged[a].1.2 tagged[b].1.2 hne_i] at hne_em
        exact Set.not_nonempty_empty hne_em
    · -- Closed cover on `(0, 2π)`:
      intro θ hθ0 hθ2
      set p : Point2D := (Q.1 + ε * Real.cos θ, Q.2 + ε * Real.sin θ)
      have hpΩ : p ∈ ClosedTri P.verts[0]! P.verts[1]! P.verts[2]! :=
        openTri_subset_closedTri _ _ _
          (hballΩ (Real.cos θ, Real.sin θ) (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)
            ε hε0 hεΩ)
      obtain ⟨i, hi, hp_i⟩ := hcov p hpΩ
      have hvi : triHasVert v P.tris[i]! := by
        by_contra hno
        exact hrf_out ⟨i, hi⟩ hno θ ε hε0 (hεf ⟨i, hi⟩) hp_i
      have hsec := (hrf_in ⟨i, hi⟩ hvi θ hθ0 hθ2 ε hε0 (hεf ⟨i, hi⟩)).2 hp_i
      have hi_inc : (⟨i, hi⟩ : Fin P.tris.size) ∈ incList :=
        List.mem_filter.mpr ⟨List.mem_finRange _, (triHasVertBool_eq_true v _).mpr hvi⟩
      have hmem_ivs : ∀ q ∈ triIv ⟨i, hi⟩, q ∈ ivs := fun q hq ↦ by
        simp only [ivs, tagged, List.mem_map, List.mem_flatMap]
        exact ⟨(⟨i, hi⟩, q), ⟨⟨i, hi⟩, hi_inc, q, hq, rfl⟩, rfl⟩
      let rv := rotTriTo v P.tris[i]!
      let αA := arg0 (toC P.verts[rv.2.1]! - toC Q)
      let α := ccwAngle Q P.verts[rv.2.1]! P.verts[rv.2.2]!
      by_cases hle : αA + α ≤ 2 * Real.pi
      · refine ⟨(αA, αA + α), hmem_ivs _ ?_, ?_⟩
        · dsimp only [triIv, triIntervals_eq]
          split_ifs with h'
          · exact List.mem_singleton_self _
          · exact (h' hle).elim
        · rcases hsec with ⟨h1, h2⟩ | ⟨hwrap, _, _⟩
          · exact ⟨h1, le_trans h2 (min_le_right _ _)⟩
          · exact (not_lt_of_ge hle hwrap).elim
      · push Not at hle
        rcases hsec with ⟨h1, h2⟩ | ⟨_, h1, h2⟩
        · refine ⟨(αA, 2 * Real.pi), hmem_ivs _ ?_, h1, le_trans h2 (min_le_left _ _)⟩
          dsimp only [triIv, triIntervals_eq]
          split_ifs with h'
          · exact (not_lt_of_ge h' hle).elim
          · exact List.mem_cons_self
        · refine ⟨(0, αA + α - 2 * Real.pi), hmem_ivs _ ?_, h1, h2⟩
          dsimp only [triIv, triIntervals_eq]
          split_ifs with h'
          · exact (not_lt_of_ge h' hle).elim
          · exact List.mem_cons_of_mem _ List.mem_cons_self
  -- 3. Sum over `i : Fin P.tris.size` for each outer corner `c₀ ∈ {0, 1, 2}` = `ccwAngle c₀ c₁ c₂`:
  have hsum_corner : ∀ c₀ c₁ c₂ : ℕ, c₀ ∈ P.active →
      0 < cross2D P.verts[c₀]! P.verts[c₁]! P.verts[c₂]! →
      (ClosedTri P.verts[c₀]! P.verts[c₁]! P.verts[c₂]! =
        ClosedTri P.verts[0]! P.verts[1]! P.verts[2]!) →
      (∀ u ∈ P.active, P.verts[u]! ∈ ClosedTri P.verts[c₀]! P.verts[c₁]! P.verts[c₂]!) →
      (∑ i : Fin P.tris.size, angAt c₀ i) =
        ccwAngle P.verts[c₀]! P.verts[c₁]! P.verts[c₂]! := by
    intro c₀ c₁ c₂ hc₀ hΩc hΩ_eq hsubΩ
    set O := P.verts[c₀]!; set A₀ := P.verts[c₁]!; set B₀ := P.verts[c₂]!
    have hA₀_ne : toC A₀ - toC O ≠ 0 := (toC_sub_ne_zero hΩc).1
    have hden_pos : 0 < (A₀.1 - O.1) ^ 2 + (A₀.2 - O.2) ^ 2 := by
      by_contra hle
      exact hA₀_ne (Complex.ext
        (by simp only [toC_eq, Complex.sub_re, Complex.zero_re]
            nlinarith [sq_nonneg (A₀.1 - O.1), sq_nonneg (A₀.2 - O.2)])
        (by simp only [toC_eq, Complex.sub_im, Complex.zero_im]
            nlinarith [sq_nonneg (A₀.1 - O.1), sq_nonneg (A₀.2 - O.2)]))
    -- Rotate coordinates so `O ↦ (0, 0)` and `A₀ ↦ (1, 0)`!
    let rot (X : Point2D) : Point2D := rotAround O A₀ X
    have hrot_O : rot O = (0, 0) := by simp [rot, rotAround_eq]
    have hrot_A₀ : rot A₀ = (1, 0) := by
      simp only [rot, rotAround_eq, div_self hA₀_ne, Complex.one_re, Complex.one_im]
    have hrot_Ω : 0 < cross2D (rot O) (rot A₀) (rot B₀) := by
      rw [rotAround_cross2D hA₀_ne]; exact div_pos hΩc hden_pos
    set β := ccwAngle O A₀ B₀
    have hβ_eq : β = ccwAngle (rot O) (rot A₀) (rot B₀) := (rotAround_ccwAngle hA₀_ne).symm
    have hβ := ccwAngle_bounds hΩc
    have harg_A₀ : arg0 (toC (rot A₀) - toC (rot O)) = 0 := by
      have h1 : toC (rot A₀) - toC (rot O) = 1 := by
        rw [hrot_A₀, hrot_O]; exact Complex.ext (by simp [toC_eq]) (by simp [toC_eq])
      rw [h1]; exact arg0_one
    have hrot_open : ∀ X Y Z p : Point2D,
        p ∈ OpenTri X Y Z ↔ rot p ∈ OpenTri (rot X) (rot Y) (rot Z) := fun X Y Z p ↦ by
      simp only [openTri_eq, Set.mem_ofPred_eq, rot, rotAround_cross2D hA₀_ne,
        div_pos_iff_of_pos_right hden_pos]
    have hrot_closed : ∀ X Y Z p : Point2D,
        p ∈ ClosedTri X Y Z ↔ rot p ∈ ClosedTri (rot X) (rot Y) (rot Z) := fun X Y Z p ↦ by
      simp only [closedTri_eq, Set.mem_ofPred_eq, rot, rotAround_cross2D hA₀_ne, div_nonneg_iff]
      constructor
      · intro ⟨h1, h2, h3⟩; exact ⟨Or.inl ⟨h1, hden_pos.le⟩, Or.inl ⟨h2, hden_pos.le⟩,
          Or.inl ⟨h3, hden_pos.le⟩⟩
      · intro ⟨h1, h2, h3⟩
        exact ⟨by rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith,
          by rcases h2 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith,
          by rcases h3 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith⟩
    -- Inverse rotation `invRot(q) = O + q * (A₀ - O)`:
    let invRot (q : Point2D) : Point2D :=
      let z := toC O + toC q * (toC A₀ - toC O)
      (z.re, z.im)
    have hrot_inv : ∀ q : Point2D, rot (invRot q) = q := fun q ↦ by
      have h1 : toC (invRot q) - toC O = toC q * (toC A₀ - toC O) := by
        apply Complex.ext <;> simp [invRot, toC_eq]
      simp only [rot, rotAround_eq]; rw [h1, mul_div_cancel_right₀ _ hA₀_ne]; rfl
    -- Every `rot (P.verts[u]!)` for `u ≠ c₀` lies in `[0, β]` in `arg0`!
    have harg_in_β : ∀ u ∈ P.active, u ≠ c₀ →
        arg0 (toC (rot P.verts[u]!) - toC (rot O)) ≤ β := by
      intro u hu hne
      have hmem : rot P.verts[u]! ∈ ClosedTri (rot O) (rot A₀) (rot B₀) :=
        (hrot_closed O A₀ B₀ P.verts[u]!).mp (hsubΩ u hu)
      have hz_ne : toC (rot P.verts[u]!) - toC (rot O) ≠ 0 := by
        intro h0
        have heq : rot P.verts[u]! = rot O := Prod.ext
          (sub_eq_zero.mp (congrArg Complex.re h0))
          (sub_eq_zero.mp (congrArg Complex.im h0))
        have h1 : (toC P.verts[u]! - toC O) / (toC A₀ - toC O) = 0 := by
          have hr : (rot P.verts[u]!).1 = 0 := by rw [heq, hrot_O]
          have hi : (rot P.verts[u]!).2 = 0 := by rw [heq, hrot_O]
          exact Complex.ext hr hi
        have h2 : toC P.verts[u]! - toC O = 0 := (div_eq_zero_iff.mp h1).resolve_right hA₀_ne
        exact hne (hinj u hu c₀ hc₀ (Prod.ext (sub_eq_zero.mp (congrArg Complex.re h2))
          (sub_eq_zero.mp (congrArg Complex.im h2))))
      set z := toC (rot P.verts[u]!) - toC (rot O)
      have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      set θu := arg0 z
      have hθu := arg0_bounds z
      have hpz := toC_polar z
      have hz_pt : rot P.verts[u]! = (‖z‖ * Real.cos θu, ‖z‖ * Real.sin θu) := by
        have h1 : (rot P.verts[u]!).1 = z.re := by simp [z, toC_eq, hrot_O]
        have h2 : (rot P.verts[u]!).2 = z.im := by simp [z, toC_eq, hrot_O]
        exact Prod.ext (h1.trans hpz.1) (h2.trans hpz.2)
      -- Use `cross2D (0,0) (1,0) (rot u) ≥ 0` and `cross2D (rot B₀) (0,0) (rot u) ≥ 0`:
      have hs1 : 0 ≤ Real.sin θu := by
        have h1 := hmem.1; rw [hrot_O, hrot_A₀, hz_pt] at h1
        simp only [cross2D_eq] at h1
        have : 0 ≤ ‖z‖ * Real.sin θu := by linarith
        exact nonneg_of_mul_nonneg_right this hnorm_pos
      have hs2 : 0 ≤ Real.sin (β - θu) := by
        have h1 := hmem.2.2; rw [hrot_O, hz_pt] at h1
        have hpB := toC_polar_rot hrot_Ω
        rw [harg_A₀, zero_add, ← hβ_eq, hrot_O] at hpB
        have hid : cross2D (rot B₀) (0, 0) (‖z‖ * Real.cos θu, ‖z‖ * Real.sin θu) =
            ‖z‖ * ‖toC (rot B₀) - toC (0, 0)‖ * Real.sin (β - θu) := by
          rw [Real.sin_sub]; simp only [cross2D_eq]
          linear_combination ‖z‖ * Real.cos θu * hpB.2 - ‖z‖ * Real.sin θu * hpB.1
        rw [hid] at h1
        have hnB : 0 < ‖toC (rot B₀) - toC (0, 0)‖ := norm_pos_iff.mpr (by
          rw [← hrot_O]; exact (toC_sub_ne_zero hrot_Ω).2)
        exact nonneg_of_mul_nonneg_right h1 (mul_pos hnorm_pos hnB)
      have hθu_le_pi : θu ≤ Real.pi := by
        by_contra hgt; push Not at hgt
        have h1 : θu = (θu - Real.pi) + Real.pi := by ring
        rw [h1, Real.sin_add_pi] at hs1
        have hp : 0 < Real.sin (θu - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        linarith
      by_contra hgt; push Not at hgt
      have hsn : Real.sin (β - θu) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      linarith
    -- Every triangle `i` incident to `c₀` has its single interval `[αA, αA + α] ⊆ [0, β]`:
    have htri_in_β : ∀ i : Fin P.tris.size, triHasVert c₀ P.tris[i.1]! →
        let rv := rotTriTo c₀ P.tris[i.1]!
        let αA := arg0 (toC (rot P.verts[rv.2.1]!) - toC (rot O))
        let α := ccwAngle (rot O) (rot P.verts[rv.2.1]!) (rot P.verts[rv.2.2]!)
        0 ≤ αA ∧ 0 < α ∧ αA + α ≤ β := by
      intro i hvi
      have hrg := rotTriTo_geom P.verts c₀ P.tris[i.1]!
      have hr1 := rotTriTo_fst hvi
      have hti := htris i.1 i.2
      set rv := rotTriTo c₀ P.tris[i.1]!
      have hrv_pos : 0 < cross2D O P.verts[rv.2.1]! P.verts[rv.2.2]! := by
        have h1 : cross2D P.verts[rv.1]! P.verts[rv.2.1]! P.verts[rv.2.2]! =
            cross2D P.verts[P.tris[i.1]!.1]! P.verts[P.tris[i.1]!.2.1]!
              P.verts[P.tris[i.1]!.2.2]! := hrg.1
        rw [hr1] at h1
        change 0 < cross2D P.verts[c₀]! P.verts[rv.2.1]! P.verts[rv.2.2]!
        rw [h1]; exact hti.2.2.2.2.2.2
      have hrot_pos : 0 < cross2D (rot O) (rot P.verts[rv.2.1]!) (rot P.verts[rv.2.2]!) := by
        rw [rotAround_cross2D hA₀_ne]; exact div_pos hrv_pos hden_pos
      have hαA := arg0_bounds (toC (rot P.verts[rv.2.1]!) - toC (rot O))
      have hα := ccwAngle_bounds hrot_pos
      -- Check `rv.2.1, rv.2.2 ∈ P.active` and `≠ c₀`:
      have hrv_act : rv.2.1 ∈ P.active ∧ rv.2.2 ∈ P.active ∧ rv.2.1 ≠ c₀ ∧ rv.2.2 ≠ c₀ := by
        simp only [rv, rotTriTo_eq]
        rcases hvi with h | h | h
        · rw [← h]; simp only [↓reduceIte]
          exact ⟨hti.2.1, hti.2.2.1, hti.2.2.2.1.symm, hti.2.2.2.2.2.1⟩
        · rw [← h]; simp only [hti.2.2.2.1, ↓reduceIte]
          exact ⟨hti.2.2.1, hti.1, hti.2.2.2.2.1.symm, hti.2.2.2.1⟩
        · rw [← h]; simp only [Ne.symm hti.2.2.2.2.2.1, hti.2.2.2.2.1, ↓reduceIte]
          exact ⟨hti.1, hti.2.1, hti.2.2.2.2.2.1.symm, hti.2.2.2.2.1⟩
      have hB_le := harg_in_β rv.2.2 hrv_act.2.1 hrv_act.2.2.2
      -- Since `αA ≤ β < π` and `0 < α < π`, `αA + α < 2π`, so `arg0(rot rv.2.2 - rot O) = αA + α`!
      have hA_le := harg_in_β rv.2.1 hrv_act.1 hrv_act.2.2.1
      set αA := arg0 (toC (rot P.verts[rv.2.1]!) - toC (rot O))
      set α := ccwAngle (rot O) (rot P.verts[rv.2.1]!) (rot P.verts[rv.2.2]!)
      set αB := arg0 (toC (rot P.verts[rv.2.2]!) - toC (rot O))
      have heq_αB : αB = αA + α := by
        have hp1 := toC_polar (toC (rot P.verts[rv.2.2]!) - toC (rot O))
        have hp2 := toC_polar_rot hrot_pos
        have hn : 0 < ‖toC (rot P.verts[rv.2.2]!) - toC (rot O)‖ :=
          norm_pos_iff.mpr (toC_sub_ne_zero hrot_pos).2
        have hcos : Real.cos αB = Real.cos (αA + α) := by
          have : ‖toC (rot P.verts[rv.2.2]!) - toC (rot O)‖ * Real.cos αB =
              ‖toC (rot P.verts[rv.2.2]!) - toC (rot O)‖ * Real.cos (αA + α) := by
            rw [← hp1.1, ← hp2.1]; simp [toC_eq]
          exact mul_left_cancel₀ hn.ne' this
        have hsin : Real.sin αB = Real.sin (αA + α) := by
          have : ‖toC (rot P.verts[rv.2.2]!) - toC (rot O)‖ * Real.sin αB =
              ‖toC (rot P.verts[rv.2.2]!) - toC (rot O)‖ * Real.sin (αA + α) := by
            rw [← hp1.2, ← hp2.2]; simp [toC_eq]
          exact mul_left_cancel₀ hn.ne' this
        have hexp : Complex.exp ((αB : ℂ) * Complex.I) =
            Complex.exp (((αA + α : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
        have him := congrArg Complex.im hk
        simp [Complex.add_im, Complex.mul_im] at him
        have hαB := arg0_bounds (toC (rot P.verts[rv.2.2]!) - toC (rot O))
        have hk0 : k = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            nlinarith [Real.pi_pos, hαB.1, hαB.2, hA_le, hβ.2, hα.1, hα.2]
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
            nlinarith [Real.pi_pos, hαB.1, hαB.2, hA_le, hβ.2, hα.1, hα.2]
        subst hk0; simp at him; linarith
      exact ⟨hαA.1, hα.1, by linarith⟩
    -- Obtain common small radius `ε > 0` for `rot Ω` and all rotated triangles:
    obtain ⟨rΩ, hrΩ, hsecΩ⟩ := sector_trig_strict hrot_Ω
    have hex_r : ∀ i : Fin P.tris.size, ∃ r > 0,
        (triHasVert c₀ P.tris[i.1]! →
          let rv := rotTriTo c₀ P.tris[i.1]!
          let αA := arg0 (toC (rot P.verts[rv.2.1]!) - toC (rot O))
          let α := ccwAngle (rot O) (rot P.verts[rv.2.1]!) (rot P.verts[rv.2.2]!)
          ∀ θ : ℝ, 0 < θ → θ < β → ∀ ε : ℝ, 0 < ε → ε < r →
            let p : Point2D := (ε * Real.cos θ, ε * Real.sin θ)
            ((αA < θ ∧ θ < αA + α) →
              p ∈ OpenTri (rot P.verts[P.tris[i.1]!.1]!) (rot P.verts[P.tris[i.1]!.2.1]!)
                (rot P.verts[P.tris[i.1]!.2.2]!)) ∧
            (p ∈ ClosedTri (rot P.verts[P.tris[i.1]!.1]!) (rot P.verts[P.tris[i.1]!.2.1]!)
                (rot P.verts[P.tris[i.1]!.2.2]!) →
              αA ≤ θ ∧ θ ≤ αA + α)) ∧
        (¬triHasVert c₀ P.tris[i.1]! →
          ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε → ε < r →
            (ε * Real.cos θ, ε * Real.sin θ) ∉
              ClosedTri (rot P.verts[P.tris[i.1]!.1]!) (rot P.verts[P.tris[i.1]!.2.1]!)
                (rot P.verts[P.tris[i.1]!.2.2]!)) := by
      intro i
      by_cases hvi : triHasVert c₀ P.tris[i.1]!
      · have hrg := rotTriTo_geom P.verts c₀ P.tris[i.1]!
        have hr1 : (rotTriTo c₀ P.tris[i.1]!).1 = c₀ := rotTriTo_fst hvi
        set rv := rotTriTo c₀ P.tris[i.1]!
        have hpos : 0 < cross2D (rot O) (rot P.verts[rv.2.1]!) (rot P.verts[rv.2.2]!) := by
          rw [rotAround_cross2D hA₀_ne]
          have h1 : cross2D P.verts[rv.1]! P.verts[rv.2.1]! P.verts[rv.2.2]! =
              cross2D P.verts[P.tris[i.1]!.1]! P.verts[P.tris[i.1]!.2.1]!
                P.verts[P.tris[i.1]!.2.2]! := hrg.1
          rw [hr1] at h1
          exact div_pos (by change 0 < cross2D P.verts[c₀]! P.verts[rv.2.1]! P.verts[rv.2.2]!
                            rw [h1]; exact (htris i.1 i.2).2.2.2.2.2.2) hden_pos
        obtain ⟨r, hr, hst⟩ := sector_trig_strict hpos
        have hb := htri_in_β i hvi
        refine ⟨r, hr, fun _ θ hθ0 hθβ ε hε0 hεr ↦ ?_, fun hno ↦ (hno hvi).elim⟩
        have hs := hst θ hθ0 (by linarith [hβ.2, Real.pi_pos]) ε hε0 hεr
        have hp_eq : ((rot O).1 + ε * Real.cos θ, (rot O).2 + ε * Real.sin θ) =
            (ε * Real.cos θ, ε * Real.sin θ) := by rw [hrot_O]; simp
        rw [hp_eq] at hs
        have hle2 : arg0 (toC (rot P.verts[rv.2.1]!) - toC (rot O)) +
            ccwAngle (rot O) (rot P.verts[rv.2.1]!) (rot P.verts[rv.2.2]!) ≤ 2 * Real.pi := by
          linarith [hb.2.2, hβ.2, Real.pi_pos]
        have hop_eq : OpenTri (rot P.verts[P.tris[i.1]!.1]!) (rot P.verts[P.tris[i.1]!.2.1]!)
            (rot P.verts[P.tris[i.1]!.2.2]!) =
            OpenTri (rot O) (rot P.verts[rv.2.1]!) (rot P.verts[rv.2.2]!) := by
          have hop0 : OpenTri P.verts[P.tris[i.1]!.1]! P.verts[P.tris[i.1]!.2.1]!
              P.verts[P.tris[i.1]!.2.2]! = OpenTri O P.verts[rv.2.1]! P.verts[rv.2.2]! := by
            have := hrg.2.2; rw [hr1] at this; exact this.symm
          ext q; rw [← hrot_inv q, ← hrot_open, ← hrot_open, hop0]
        have hcl_eq : ClosedTri (rot P.verts[P.tris[i.1]!.1]!) (rot P.verts[P.tris[i.1]!.2.1]!)
            (rot P.verts[P.tris[i.1]!.2.2]!) =
            ClosedTri (rot O) (rot P.verts[rv.2.1]!) (rot P.verts[rv.2.2]!) := by
          have hcl0 : ClosedTri P.verts[P.tris[i.1]!.1]! P.verts[P.tris[i.1]!.2.1]!
              P.verts[P.tris[i.1]!.2.2]! = ClosedTri O P.verts[rv.2.1]! P.verts[rv.2.2]! := by
            have := hrg.2.1; rw [hr1] at this; exact this.symm
          ext q; rw [← hrot_inv q, ← hrot_closed, ← hrot_closed, hcl0]
        rw [hop_eq, hcl_eq]
        constructor
        · intro h12; exact hs.1 (Or.inl ⟨h12.1, lt_of_lt_of_le h12.2 (le_min hle2 le_rfl)⟩)
        · intro hcl
          rcases hs.2 hcl with ⟨h1, h2⟩ | ⟨hwrap, _, _⟩
          · exact ⟨h1, le_trans h2 (min_le_right _ _)⟩
          · exact (not_lt_of_ge hle2 hwrap).elim
      · have hnot : rot O ∉ ClosedTri (rot P.verts[P.tris[i.1]!.1]!)
            (rot P.verts[P.tris[i.1]!.2.1]!) (rot P.verts[P.tris[i.1]!.2.2]!) := fun h ↦
          no_t_junction hΩ hinj hint hused htris hdisj hbal hc₀ i.2 hvi ((hrot_closed ..).mpr h)
        obtain ⟨r, hr, hnr⟩ := exists_radius_not_closedTri hnot
        refine ⟨r, hr, fun hy ↦ (hvi hy).elim, fun _ θ ε hε0 hεr ↦ ?_⟩
        have h := hnr (Real.cos θ, Real.sin θ) (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)
          ε hε0 hεr
        rwa [hrot_O, zero_add, zero_add] at h
    choose rf hrf_pos hrf_in hrf_out using hex_r
    have hex_ε : ∃ ε > 0, ε < rΩ ∧ ∀ i : Fin P.tris.size, ε < rf i := by
      have hmin : ∀ s : Finset (Fin P.tris.size), ∃ ε > 0, ε < rΩ ∧ ∀ i ∈ s, ε < rf i := by
        intro s; induction s using Finset.induction with
        | empty => exact ⟨rΩ / 2, by linarith, by linarith, fun _ h ↦ by simp at h⟩
        | @insert a s _ ih =>
          obtain ⟨ε, hε0, hεΩ, hεs⟩ := ih
          refine ⟨min ε (rf a / 2), lt_min hε0 (by linarith [hrf_pos a]),
            lt_of_le_of_lt (min_le_left _ _) hεΩ, fun i hi ↦ ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hrf_pos i])
          · exact lt_of_le_of_lt (min_le_left _ _) (hεs i hi')
      obtain ⟨ε, h0, hΩ', hall⟩ := hmin Finset.univ
      exact ⟨ε, h0, hΩ', fun i ↦ hall i (Finset.mem_univ i)⟩
    obtain ⟨ε, hε0, hεΩ, hεf⟩ := hex_ε
    let incList : List (Fin P.tris.size) :=
      (List.finRange P.tris.size).filter (fun i ↦ triHasVertBool c₀ P.tris[i.1]!)
    let ivOf (i : Fin P.tris.size) : ℝ × ℝ :=
      let rv := rotTriTo c₀ P.tris[i.1]!
      let αA := arg0 (toC (rot P.verts[rv.2.1]!) - toC (rot O))
      (αA, αA + ccwAngle (rot O) (rot P.verts[rv.2.1]!) (rot P.verts[rv.2.2]!))
    let ivs := incList.map ivOf
    have hsum_eq : (ivs.map fun p ↦ p.2 - p.1).sum = ∑ i : Fin P.tris.size, angAt c₀ i := by
      rw [List.map_map]
      have hcongr : ∀ i ∈ incList, ((fun p : ℝ × ℝ ↦ p.2 - p.1) ∘ ivOf) i = angAt c₀ i := by
        intro i hi
        have hvi : triHasVert c₀ P.tris[i.1]! :=
          (triHasVertBool_eq_true c₀ _).mp (List.mem_filter.mp hi).2
        have hti := htris i.1 i.2
        have h1' := hti.2.2.2.1; have h2' := hti.2.2.2.2.1; have h3' := hti.2.2.2.2.2.1
        simp only [Function.comp_apply, ivOf, add_sub_cancel_left, rot, rotAround_ccwAngle hA₀_ne,
          rotTriTo_eq, angAt, O]
        rcases hvi with hv1' | hv2' | hv3'
        · rw [hv1']; simp only [↓reduceIte]
        · rw [← hv2']; simp only [h1', ↓reduceIte]
        · rw [← hv3']; simp only [Ne.symm h3', h2', ↓reduceIte]
      rw [List.map_congr_left hcongr]
      have hnd_inc : incList.Nodup := (List.nodup_finRange P.tris.size).filter _
      rw [← List.sum_toFinset _ hnd_inc]
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hni ↦ ?_)
      have hnot : ¬triHasVert c₀ P.tris[i.1]! := fun hy ↦ hni (List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨List.mem_finRange i, (triHasVertBool_eq_true c₀ _).mpr hy⟩))
      simp only [triHasVert_iff, not_or] at hnot
      simp only [hnot.1, hnot.2.1, hnot.2.2, ↓reduceIte]
    rw [← hsum_eq]
    refine interval_partition_sum_open hβ.1 ivs ?_ ?_ ?_
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hvi := (triHasVertBool_eq_true c₀ _).mp (List.mem_filter.mp hi).2
      have hb := htri_in_β i hvi
      exact ⟨hb.1, by linarith [hb.2.1], hb.2.2⟩
    · intro a b ha hb hab x ⟨hx1, hx2, hx3, hx4⟩
      have ha' : a < incList.length := by simpa [ivs] using ha
      have hb' : b < incList.length := by simpa [ivs] using hb
      have hia := List.getElem_mem ha'
      have hib := List.getElem_mem hb'
      have hv_a := (triHasVertBool_eq_true c₀ _).mp (List.mem_filter.mp hia).2
      have hv_b := (triHasVertBool_eq_true c₀ _).mp (List.mem_filter.mp hib).2
      have hba := htri_in_β incList[a] hv_a
      have hta : ivs[a] = ivOf incList[a] := by simp [ivs]
      have htb : ivs[b] = ivOf incList[b] := by simp [ivs]
      rw [hta] at hx1 hx2; rw [htb] at hx3 hx4
      have hx0 : 0 < x := lt_of_le_of_lt hba.1 hx1
      have hxβ : x < β := lt_of_lt_of_le hx2 hba.2.2
      have h1 := (hrf_in incList[a] hv_a x hx0 hxβ ε hε0 (hεf incList[a])).1 ⟨hx1, hx2⟩
      have h2 := (hrf_in incList[b] hv_b x hx0 hxβ ε hε0 (hεf incList[b])).1 ⟨hx3, hx4⟩
      have hnd_inc : incList.Nodup := (List.nodup_finRange P.tris.size).filter _
      have hne_i : incList[a].1 ≠ incList[b].1 := fun h ↦
        hab ((List.Nodup.getElem_inj_iff hnd_inc).mp (Fin.ext h))
      set p := invRot (ε * Real.cos x, ε * Real.sin x)
      have hp1 : p ∈ OpenTri P.verts[P.tris[incList[a].1]!.1]!
          P.verts[P.tris[incList[a].1]!.2.1]! P.verts[P.tris[incList[a].1]!.2.2]! :=
        (hrot_open ..).mpr (by rwa [hrot_inv])
      have hp2 : p ∈ OpenTri P.verts[P.tris[incList[b].1]!.1]!
          P.verts[P.tris[incList[b].1]!.2.1]! P.verts[P.tris[incList[b].1]!.2.2]! :=
        (hrot_open ..).mpr (by rwa [hrot_inv])
      have hne_em : (OpenTri P.verts[P.tris[incList[a].1]!.1]!
          P.verts[P.tris[incList[a].1]!.2.1]! P.verts[P.tris[incList[a].1]!.2.2]! ∩
          OpenTri P.verts[P.tris[incList[b].1]!.1]!
          P.verts[P.tris[incList[b].1]!.2.1]! P.verts[P.tris[incList[b].1]!.2.2]!).Nonempty :=
        ⟨p, hp1, hp2⟩
      rw [hdisj _ _ incList[a].2 incList[b].2 hne_i] at hne_em
      exact Set.not_nonempty_empty hne_em
    · intro θ hθ0 hθβ
      set q : Point2D := (ε * Real.cos θ, ε * Real.sin θ)
      have hqΩ : q ∈ OpenTri (rot O) (rot A₀) (rot B₀) := by
        have hs := (hsecΩ θ hθ0 (by linarith [hβ.2, Real.pi_pos]) ε hε0 hεΩ).1
        rw [harg_A₀, zero_add, ← hβ_eq] at hs
        have hq_eq : ((rot O).1 + ε * Real.cos θ, (rot O).2 + ε * Real.sin θ) = q := by
          rw [hrot_O]; simp [q]
        rw [hq_eq] at hs
        exact hs (Or.inl ⟨hθ0,
          lt_of_lt_of_le hθβ (le_min (by linarith [hβ.2, Real.pi_pos]) le_rfl)⟩)
      have hpΩ : invRot q ∈ ClosedTri P.verts[0]! P.verts[1]! P.verts[2]! := by
        rw [← hΩ_eq]
        exact (hrot_closed ..).mpr (by rw [hrot_inv]; exact openTri_subset_closedTri _ _ _ hqΩ)
      obtain ⟨i, hi, hp_i⟩ := hcov (invRot q) hpΩ
      have hq_i : q ∈ ClosedTri (rot P.verts[P.tris[i]!.1]!)
          (rot P.verts[P.tris[i]!.2.1]!) (rot P.verts[P.tris[i]!.2.2]!) := by
        have := (hrot_closed ..).mp hp_i; rwa [hrot_inv] at this
      have hvi : triHasVert c₀ P.tris[i]! := by
        by_contra hno
        exact hrf_out ⟨i, hi⟩ hno θ ε hε0 (hεf ⟨i, hi⟩) hq_i
      have hsec := (hrf_in ⟨i, hi⟩ hvi θ hθ0 hθβ ε hε0 (hεf ⟨i, hi⟩)).2 hq_i
      exact ⟨ivOf ⟨i, hi⟩, List.mem_map.mpr ⟨⟨i, hi⟩,
        List.mem_filter.mpr ⟨List.mem_finRange _, (triHasVertBool_eq_true c₀ _).mpr hvi⟩, rfl⟩,
        hsec⟩
  -- 4. Double-count `∑_{i} ∑_{v ∈ active} angAt v i`:
  have hvert_in_Ω : ∀ u ∈ P.active,
      P.verts[u]! ∈ ClosedTri P.verts[0]! P.verts[1]! P.verts[2]! := by
    intro u hu
    by_cases h0 : u = 0
    · subst h0
      exact ⟨by simp only [cross2D_eq]; linarith, by rw [← cross2D_cyc]; exact hΩ.le,
        by simp only [cross2D_eq]; linarith⟩
    by_cases h1 : u = 1
    · subst h1
      exact ⟨by simp only [cross2D_eq]; linarith, by simp only [cross2D_eq]; linarith,
        by rw [cross2D_cyc]; exact hΩ.le⟩
    by_cases h2 : u = 2
    · subst h2
      exact ⟨hΩ.le, by simp only [cross2D_eq]; linarith, by simp only [cross2D_eq]; linarith⟩
    exact openTri_subset_closedTri _ _ _ (hint u hu h0 h1 h2)
  have hlhs : (∑ i : Fin P.tris.size, ∑ v ∈ P.active.toFinset, angAt v i) =
      (P.tris.size : ℝ) * Real.pi := by
    have h1 : ∀ i : Fin P.tris.size, (∑ v ∈ P.active.toFinset, angAt v i) = Real.pi := fun i ↦ by
      rw [List.sum_toFinset _ hnd]; exact hsum_tri i
    simp [h1]
  have hc0 := hsum_corner 0 1 2 h012.1 hΩ rfl hvert_in_Ω
  have hc1 := hsum_corner 1 2 0 h012.2.1 (by rw [← cross2D_cyc]; exact hΩ)
    (by ext q; simp only [closedTri_eq, Set.mem_ofPred_eq]; tauto)
    (fun u hu ↦ by have h := hvert_in_Ω u hu; exact ⟨h.2.1, h.2.2, h.1⟩)
  have hc2 := hsum_corner 2 0 1 h012.2.2 (by rw [cross2D_cyc]; exact hΩ)
    (by ext q; simp only [closedTri_eq, Set.mem_ofPred_eq]; tauto)
    (fun u hu ↦ by have h := hvert_in_Ω u hu; exact ⟨h.2.2, h.1, h.2.1⟩)
  have h012_sub : ({0, 1, 2} : Finset ℕ) ⊆ P.active.toFinset := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [List.mem_toFinset]
    rcases hx with rfl | rfl | rfl
    · exact h012.1
    · exact h012.2.1
    · exact h012.2.2
  have hcard_ge3 : 3 ≤ P.active.length := by
    have h1 := Finset.card_le_card h012_sub
    rw [List.toFinset_card_of_nodup hnd] at h1
    have h2 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
    omega
  have hrhs : (∑ v ∈ P.active.toFinset, ∑ i : Fin P.tris.size, angAt v i) =
      ((2 * P.active.length - 5 : ℕ) : ℝ) * Real.pi := by
    rw [← Finset.sum_sdiff h012_sub]
    have h1 : (∑ v ∈ ({0, 1, 2} : Finset ℕ), ∑ i : Fin P.tris.size, angAt v i) = Real.pi := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hc0, hc1, hc2]
      linarith [ccwAngle_tri_sum hΩ]
    have h2 : (∑ v ∈ P.active.toFinset \ {0, 1, 2}, ∑ i : Fin P.tris.size, angAt v i) =
        ((P.active.length - 3 : ℕ) : ℝ) * (2 * Real.pi) := by
      have hcongr : ∀ v ∈ P.active.toFinset \ {0, 1, 2},
          (∑ i : Fin P.tris.size, angAt v i) = 2 * Real.pi := by
        intro v hv
        simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hv
        exact hsum_int v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
      have hcd : (P.active.toFinset \ {0, 1, 2}).card = P.active.length - 3 := by
        have hadd := Finset.card_sdiff_add_card_eq_card h012_sub
        rw [List.toFinset_card_of_nodup hnd] at hadd
        have h3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
        omega
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcd]
    rw [h1, h2]
    have hnat : (2 * P.active.length - 5 : ℕ) = 2 * (P.active.length - 3) + 1 := by omega
    rw [hnat]; push_cast; ring
  rw [Finset.sum_comm] at hlhs
  have heq : (P.tris.size : ℝ) * Real.pi = ((2 * P.active.length - 5 : ℕ) : ℝ) * Real.pi := by
    linarith
  have hcast : (P.tris.size : ℝ) = ((2 * P.active.length - 5 : ℕ) : ℝ) :=
    mul_right_cancel₀ Real.pi_ne_zero heq
  exact_mod_cast hcast


end

end Papers.arxiv_2007_08123
