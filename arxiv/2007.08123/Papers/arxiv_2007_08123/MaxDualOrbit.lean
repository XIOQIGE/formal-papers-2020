module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxProjGeom
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual-Star Single-Orbit Completeness & Bisector Step Direction

Proves that around every site `i < R.size` of a maximal chain `R`, the CCW dual-star transition
`starStep twins f e := twins[3 * f + (e + 2) % 3]!` forms a single complete orbit (one simple path
for boundary sites, one simple cycle for interior sites), and proves the exact `lam ≤ 0` bisector
step direction across every twin edge.

## Main definitions
* `starStep`, `starSlots`, `starTri`: dual-star transition, slot set, and rotated triangle triple.

## Main results
* `dual_star_total_angle_le`, `dual_star_cycle_angle_ge`, `dual_star_single_orbit`.
* `bisector_step_nonpos`: exact `lam ≤ 0` bisector direction across any `starStep` twin edge.
-/

namespace Papers.arxiv_2007_08123

public section
/-! ### Section 1: Dual-star transition `starStep`, slot set, and basic properties -/

/-- CCW dual-star transition around the source site `(triEdge fplus[f]! e).1`: cross the incoming
edge `(e + 2) % 3` to its twin `(f', e')`, whose outgoing edge starts at the same site. -/
@[expose] def starStep (twins : Array (Option (ℕ × ℕ))) (f e : ℕ) : Option (ℕ × ℕ) :=
  twins[3 * f + (e + 2) % 3]!

/-- Finite set of outgoing Type F+ half-edge slots `(f, e)` incident to site `i`. -/
@[expose] def starSlots (fplus : Array (ℕ × ℕ × ℕ)) (i : ℕ) :
    Finset (Fin fplus.size × Fin 3) :=
  Finset.univ.filter (fun p ↦ (triEdge fplus[p.1.1]! p.2.1).1 = i)

/-- Rotated vertex triple `(i, a, b)` of face `f` anchored at half-edge `e`: outgoing edge `(i, a)`
and incoming edge `(b, i)`. -/
@[expose] def starTri (fplus : Array (ℕ × ℕ × ℕ)) (f e : ℕ) : ℕ × ℕ × ℕ :=
  ((triEdge fplus[f]! e).1, (triEdge fplus[f]! e).2, (triEdge fplus[f]! ((e + 2) % 3)).1)

/-- Formula for `starStep twins f e`. -/
theorem starStep_eq (twins : Array (Option (ℕ × ℕ))) (f e : ℕ) :
    starStep twins f e = twins[3 * f + (e + 2) % 3]! := rfl

/-- Filter formula for `starSlots fplus i`. -/
theorem starSlots_eq (fplus : Array (ℕ × ℕ × ℕ)) (i : ℕ) :
    starSlots fplus i = Finset.univ.filter (fun p ↦ (triEdge fplus[p.1.1]! p.2.1).1 = i) := rfl

/-- Tuple formula for `starTri fplus f e`. -/
theorem starTri_eq (fplus : Array (ℕ × ℕ × ℕ)) (f e : ℕ) :
    starTri fplus f e =
      ((triEdge fplus[f]! e).1, (triEdge fplus[f]! e).2,
        (triEdge fplus[f]! ((e + 2) % 3)).1) := rfl

/-- `starTri fplus f e` is a cyclic rotation of `fplus[f]!`, preserving `cross2D` and `OpenTri`. -/
theorem starTri_geom (R : Array Point2D) (fplus : Array (ℕ × ℕ × ℕ)) (f : ℕ) {e : ℕ} (he : e < 3) :
    let st := starTri fplus f e
    let t := fplus[f]!
    cross2D (dual2D R[st.1]!) (dual2D R[st.2.1]!) (dual2D R[st.2.2]!) =
      cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) ∧
    OpenTri (dual2D R[st.1]!) (dual2D R[st.2.1]!) (dual2D R[st.2.2]!) =
      OpenTri (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) ∧
    triEdge fplus[f]! ((e + 2) % 3) = (st.2.2, st.1) ∧
    (st.1 = t.1 ∧ st.2.1 = t.2.1 ∧ st.2.2 = t.2.2 ∨
     st.1 = t.2.1 ∧ st.2.1 = t.2.2 ∧ st.2.2 = t.1 ∨
     st.1 = t.2.2 ∧ st.2.1 = t.1 ∧ st.2.2 = t.2.1) := by
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl
  · refine ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · refine ⟨(cross2D_cyc ..).symm, ?_, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    ext p; simp only [openTri_eq, Set.mem_ofPred_eq, starTri, triEdge_eq]; tauto
  · refine ⟨?_, ?_, rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    · simp only [starTri, triEdge_eq]; rw [cross2D_cyc, cross2D_cyc]
    · ext p; simp only [openTri_eq, Set.mem_ofPred_eq, starTri, triEdge_eq]; tauto

/-- For any twin map `twins`, `starStep` preserves membership in `starSlots fplus i` and matches
the outgoing ray of the next slot to the incoming ray of the current slot. -/
theorem starStep_mem {fplus : Array (ℕ × ℕ × ℕ)} {twins : Array (Option (ℕ × ℕ))}
    (htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    {i f e f' e' : ℕ} (hf : f < fplus.size) (he : e < 3)
    (hi : (triEdge fplus[f]! e).1 = i) (hstep : starStep twins f e = some (f', e')) :
    f' < fplus.size ∧ e' < 3 ∧
    (triEdge fplus[f']! e').1 = i ∧
    (triEdge fplus[f']! e').2 = (triEdge fplus[f]! ((e + 2) % 3)).1 := by
  have he2 : (e + 2) % 3 < 3 := Nat.mod_lt _ (by omega)
  have h1 := htw_fwd f hf ((e + 2) % 3) he2 f' e' hstep
  have hinc : (triEdge fplus[f]! ((e + 2) % 3)).2 = i := by
    rw [← hi]; rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;> rfl
  refine ⟨h1.1, h1.2.1, ?_, ?_⟩
  · rw [h1.2.2]; exact hinc
  · rw [h1.2.2]

/-- `starStep` is injective on valid slots `(f, e)`. -/
theorem starStep_inj {fplus : Array (ℕ × ℕ × ℕ)} {twins : Array (Option (ℕ × ℕ))}
    (htw_symm : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      twins[3 * f' + e']! = some (f, e))
    {f₁ e₁ f₂ e₂ f' e' : ℕ} (hf₁ : f₁ < fplus.size) (he₁ : e₁ < 3)
    (hf₂ : f₂ < fplus.size) (he₂ : e₂ < 3)
    (h1 : starStep twins f₁ e₁ = some (f', e'))
    (h2 : starStep twins f₂ e₂ = some (f', e')) :
    f₁ = f₂ ∧ e₁ = e₂ := by
  have hs1 := htw_symm f₁ hf₁ ((e₁ + 2) % 3) (Nat.mod_lt _ (by omega)) f' e' h1
  have hs2 := htw_symm f₂ hf₂ ((e₂ + 2) % 3) (Nat.mod_lt _ (by omega)) f' e' h2
  rw [hs1] at hs2
  simp only [Option.some.injEq, Prod.mk.injEq] at hs2
  exact ⟨hs2.1, by omega⟩

/-- Distinct elements of `starSlots fplus i` belong to distinct faces `f₁ ≠ f₂`. -/
theorem starSlots_face_inj {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    {i : ℕ} {p₁ p₂ : Fin fplus.size × Fin 3}
    (hp₁ : p₁ ∈ starSlots fplus i) (hp₂ : p₂ ∈ starSlots fplus i) (hf_eq : p₁.1 = p₂.1) :
    p₁ = p₂ := by
  simp only [starSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
  have htf := hHull.2.2.2.2.2.1 fplus[p₁.1.1]! (hf_in p₁.1.1 p₁.1.2)
  have hne : fplus[p₁.1.1]!.1 ≠ fplus[p₁.1.1]!.2.1 ∧ fplus[p₁.1.1]!.2.1 ≠ fplus[p₁.1.1]!.2.2 ∧
      fplus[p₁.1.1]!.2.2 ≠ fplus[p₁.1.1]!.1 := ⟨htf.2.2.2.1, htf.2.2.2.2.1, htf.2.2.2.2.2.1⟩
  rw [← hf_eq] at hp₂
  have he_eq : p₁.2.1 = p₂.2.1 := by
    rcases (show p₁.2.1 = 0 ∨ p₁.2.1 = 1 ∨ p₁.2.1 = 2 by omega) with h1 | h1 | h1 <;>
      rcases (show p₂.2.1 = 0 ∨ p₂.2.1 = 1 ∨ p₂.2.1 = 2 by omega) with h2 | h2 | h2 <;>
      simp only [h1, h2, triEdge_eq] at hp₁ hp₂ <;> omega
  exact Prod.ext hf_eq (Fin.ext he_eq)

/-- Helper: two distinct `fplus` faces have disjoint `OpenTri`s in `dual2D`. -/
theorem fplus_idx_openTri_disjoint {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_nodup : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, f₁ ≠ f₂ → ¬triCycEq fplus[f₁]! fplus[f₂]!)
    {f₁ f₂ : ℕ} (hf₁ : f₁ < fplus.size) (hf₂ : f₂ < fplus.size) (hne : f₁ ≠ f₂) :
    OpenTri (dual2D R[fplus[f₁]!.1]!) (dual2D R[fplus[f₁]!.2.1]!) (dual2D R[fplus[f₁]!.2.2]!) ∩
      OpenTri (dual2D R[fplus[f₂]!.1]!) (dual2D R[fplus[f₂]!.2.1]!)
        (dual2D R[fplus[f₂]!.2.2]!) = ∅ := by
  ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hp1 hp2
  obtain ⟨i₁, hi₁', h1eq⟩ := List.mem_iff_getElem.mp (hf_in f₁ hf₁)
  obtain ⟨i₂, hi₂', h2eq⟩ := List.mem_iff_getElem.mp (hf_in f₂ hf₂)
  have hi₁ : i₁ < tris.size := by simpa using hi₁'
  have hi₂ : i₂ < tris.size := by simpa using hi₂'
  have ht₁ : tris[i₁]! = fplus[f₁]! := by rw [getElem!_pos tris i₁ hi₁]; exact h1eq
  have ht₂ : tris[i₂]! = fplus[f₂]! := by rw [getElem!_pos tris i₂ hi₂]; exact h2eq
  have hne_i : i₁ ≠ i₂ := by
    intro heq; subst heq
    exact hf_nodup f₁ hf₁ f₂ hf₂ hne (Or.inl (ht₁.symm.trans ht₂))
  exact fplus_openTri_disjoint hHull hi₁ hi₂ hne_i
    (by rw [ht₁]; exact hf_pos f₁ hf₁) (by rw [ht₂]; exact hf_pos f₂ hf₂)
    (by rw [ht₁]; exact hp1) (by rw [ht₂]; exact hp2)

/-! ### Section 2: Angular bounds & single-orbit dual-star completeness -/

private theorem list_sum_flatMap_s {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map fun a ↦ (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem list_nodup_flatMap_s {α β : Type*} {L : List α} {f : α → List β}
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
    exact hdisj hd List.mem_cons_self b (List.mem_cons_of_mem _ hb)
      (fun h ↦ hnd.1 (h ▸ hb)) x hx hxb

/-- Total interior angle of all Type F+ faces incident to site `i` is at most `2π`. -/
theorem dual_star_total_angle_le {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_nodup : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, f₁ ≠ f₂ → ¬triCycEq fplus[f₁]! fplus[f₂]!)
    (i : ℕ) :
    (∑ p ∈ starSlots fplus i,
      ccwAngle (dual2D R[i]!) (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
        (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)) ≤ 2 * Real.pi := by
  classical
  set O := dual2D R[i]!
  have hpos_p : ∀ p ∈ starSlots fplus i,
      0 < cross2D O (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
        (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!) := by
    intro p hp
    have hi_eq : (starTri fplus p.1.1 p.2.1).1 = i := (Finset.mem_filter.mp hp).2
    have hg := (starTri_geom R fplus p.1.1 p.2.2).1
    rw [hi_eq] at hg; change 0 < cross2D (dual2D R[i]!) _ _
    rw [hg]; exact hf_pos p.1.1 p.1.2
  have hex_r : ∀ p : Fin fplus.size × Fin 3, ∃ r > 0,
      p ∈ starSlots fplus i →
      let st := starTri fplus p.1.1 p.2.1
      let αA := arg0 (toC (dual2D R[st.2.1]!) - toC O)
      let α := ccwAngle O (dual2D R[st.2.1]!) (dual2D R[st.2.2]!)
      ∀ θ : ℝ, 0 < θ → θ < 2 * Real.pi → ∀ ε : ℝ, 0 < ε → ε < r →
        ((αA < θ ∧ θ < min (2 * Real.pi) (αA + α)) ∨
          (2 * Real.pi < αA + α ∧ 0 < θ ∧ θ < αA + α - 2 * Real.pi)) →
        (O.1 + ε * Real.cos θ, O.2 + ε * Real.sin θ) ∈
          OpenTri (dual2D R[fplus[p.1.1]!.1]!) (dual2D R[fplus[p.1.1]!.2.1]!)
            (dual2D R[fplus[p.1.1]!.2.2]!) := by
    intro p
    by_cases hp : p ∈ starSlots fplus i
    · obtain ⟨r, hr, hst⟩ := sector_trig_strict (hpos_p p hp)
      refine ⟨r, hr, fun _ θ hθ0 hθ2 ε hε0 hεr hcond ↦ ?_⟩
      have h1 := (hst θ hθ0 hθ2 ε hε0 hεr).1 hcond
      have hi_eq : (starTri fplus p.1.1 p.2.1).1 = i := (Finset.mem_filter.mp hp).2
      have hop := (starTri_geom R fplus p.1.1 p.2.2).2.1
      rw [hi_eq] at hop; rw [← hop]; exact h1
    · exact ⟨1, one_pos, fun h ↦ (hp h).elim⟩
  choose rf hrf_pos hrf_in using hex_r
  have hex_ε : ∃ ε > 0, ∀ p ∈ starSlots fplus i, ε < rf p := by
    have hmin : ∀ s : Finset (Fin fplus.size × Fin 3), ∃ ε > 0, ∀ p ∈ s, ε < rf p := by
      intro s; induction s using Finset.induction with
      | empty => exact ⟨1, one_pos, fun _ h ↦ by simp at h⟩
      | @insert a s _ ih =>
        obtain ⟨ε, hε0, hεs⟩ := ih
        refine ⟨min ε (rf a / 2), lt_min hε0 (by linarith [hrf_pos a]), fun p hp ↦ ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hrf_pos p])
        · exact lt_of_le_of_lt (min_le_left _ _) (hεs p hp')
    exact hmin (starSlots fplus i)
  obtain ⟨ε, hε0, hεf⟩ := hex_ε
  let slotList := (starSlots fplus i).toList
  have hnd_s : slotList.Nodup := Finset.nodup_toList _
  let slotIv (p : Fin fplus.size × Fin 3) : List (ℝ × ℝ) :=
    triIntervals O (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
      (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)
  let tagged : List ((Fin fplus.size × Fin 3) × (ℝ × ℝ)) :=
    slotList.flatMap (fun p ↦ (slotIv p).map (fun iv ↦ (p, iv)))
  let ivs : List (ℝ × ℝ) := tagged.map Prod.snd
  have hsum_eq : (ivs.map fun iv ↦ iv.2 - iv.1).sum =
      ∑ p ∈ starSlots fplus i,
        ccwAngle O (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
          (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!) := by
    have h1 : (ivs.map fun iv ↦ iv.2 - iv.1).sum =
        (slotList.map fun p ↦ ((slotIv p).map fun iv ↦ iv.2 - iv.1).sum).sum := by
      simp only [ivs, tagged, List.map_flatMap, List.map_map]
      rw [list_sum_flatMap_s]; congr 1
    rw [h1]
    have h2 : ∀ p ∈ slotList, ((slotIv p).map fun iv ↦ iv.2 - iv.1).sum =
        ccwAngle O (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
          (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!) :=
      fun p _ ↦ triIntervals_sum
    rw [List.map_congr_left h2, ← List.sum_toFinset _ hnd_s]
    simp [slotList]
  rw [← hsum_eq]
  refine open_intervals_sum_le (by positivity) ivs ?_ ?_
  · intro iv hiv
    simp only [ivs, tagged, List.mem_map, List.mem_flatMap] at hiv
    obtain ⟨⟨p, iv'⟩, ⟨p', hp', q, hq, hqe⟩, rfl⟩ := hiv
    rcases Prod.mk.inj hqe with ⟨rfl, rfl⟩
    exact triIntervals_valid (hpos_p p' (Finset.mem_toList.mp hp')) q hq
  · intro a b ha hb hab x ⟨hx1, hx2, hx3, hx4⟩
    have ha' : a < tagged.length := by simpa [ivs] using ha
    have hb' : b < tagged.length := by simpa [ivs] using hb
    have hta : ivs[a] = tagged[a].2 := by simp [ivs]
    have htb : ivs[b] = tagged[b].2 := by simp [ivs]
    rw [hta] at hx1 hx2; rw [htb] at hx3 hx4
    have hmem_t : ∀ k (hk : k < tagged.length),
        tagged[k].1 ∈ starSlots fplus i ∧ tagged[k].2 ∈ slotIv tagged[k].1 := by
      intro k hk
      have hm := List.getElem_mem hk
      simp only [tagged, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨p, hp, iv, hiv, heq⟩ := hm
      have h1 : tagged[k].1 = p := congrArg Prod.fst heq.symm
      have h2 : tagged[k].2 = iv := congrArg Prod.snd heq.symm
      rw [h1, h2]; exact ⟨Finset.mem_toList.mp hp, hiv⟩
    obtain ⟨hpa, hiva⟩ := hmem_t a ha'
    obtain ⟨hpb, hivb⟩ := hmem_t b hb'
    by_cases hp_eq : tagged[a].1 = tagged[b].1
    · have hnd_t : tagged.Nodup := by
        refine list_nodup_flatMap_s hnd_s (fun p hp ↦ ?_) ?_
        · refine List.Nodup.map (fun _ _ h ↦ congrArg Prod.snd h) ?_
          have hpos := hpos_p p (Finset.mem_toList.mp hp)
          have hαA := arg0_bounds (toC (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!) - toC O)
          have hα := ccwAngle_bounds hpos
          simp only [slotIv, triIntervals_eq]; split_ifs
          · exact List.nodup_singleton _
          · rw [List.nodup_cons]; refine ⟨?_, List.nodup_singleton _⟩
            simp only [List.mem_singleton, Prod.mk.injEq, not_and]
            intro h0 _; linarith [Real.pi_pos]
        · intro p _ q _ hpq y hy1 hy2
          simp only [List.mem_map] at hy1 hy2
          obtain ⟨_, _, rfl⟩ := hy1; obtain ⟨_, _, h2⟩ := hy2
          exact hpq (congrArg Prod.fst h2).symm
      have hne_iv : tagged[a].2 ≠ tagged[b].2 := fun h ↦
        hab ((List.Nodup.getElem_inj_iff hnd_t).mp (Prod.ext hp_eq h))
      rw [hp_eq] at hiva
      set p0 := tagged[b].1
      have hαA := arg0_bounds (toC (dual2D R[(starTri fplus p0.1.1 p0.2.1).2.1]!) - toC O)
      have hα := ccwAngle_bounds (hpos_p p0 hpb)
      simp only [slotIv, triIntervals_eq] at hiva hivb
      split_ifs at hiva hivb
      · simp only [List.mem_singleton] at hiva hivb
        exact hne_iv (hiva.trans hivb.symm)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hiva hivb
        rcases hiva with h1 | h1 <;> rcases hivb with h2 | h2
        · exact hne_iv (h1.trans h2.symm)
        · rw [h1] at hx1 hx2; rw [h2] at hx3 hx4; linarith [Real.pi_pos]
        · rw [h1] at hx1 hx2; rw [h2] at hx3 hx4; linarith [Real.pi_pos]
        · exact hne_iv (h1.trans h2.symm)
    · have hne_f : tagged[a].1.1.1 ≠ tagged[b].1.1.1 := fun hf ↦
        hp_eq (starSlots_face_inj hHull hf_in hpa hpb (Fin.ext hf))
      have hmem_op : ∀ (p : Fin fplus.size × Fin 3) (hp : p ∈ starSlots fplus i) (iv : ℝ × ℝ),
          iv ∈ slotIv p → iv.1 < x → x < iv.2 →
          (O.1 + ε * Real.cos x, O.2 + ε * Real.sin x) ∈
            OpenTri (dual2D R[fplus[p.1.1]!.1]!) (dual2D R[fplus[p.1.1]!.2.1]!)
              (dual2D R[fplus[p.1.1]!.2.2]!) := by
        intro p hp iv hiv h1 h2
        have hv := triIntervals_valid (hpos_p p hp) iv hiv
        have hx0 : 0 < x := lt_of_le_of_lt hv.1 h1
        have hx2π : x < 2 * Real.pi := lt_of_lt_of_le h2 hv.2.2
        refine hrf_in p hp x hx0 hx2π ε hε0 (hεf p hp) ?_
        simp only [slotIv, triIntervals_eq] at hiv
        split_ifs at hiv with hle
        · simp only [List.mem_singleton] at hiv; rw [hiv] at h1 h2
          left; exact ⟨h1, lt_of_lt_of_le h2 (le_min hle le_rfl)⟩
        · push Not at hle
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
          rcases hiv with rfl | rfl
          · left; exact ⟨h1, lt_of_lt_of_le h2 (le_min le_rfl hle.le)⟩
          · right; exact ⟨hle, h1, h2⟩
      have h1 := hmem_op tagged[a].1 hpa tagged[a].2 hiva hx1 hx2
      have h2 := hmem_op tagged[b].1 hpb tagged[b].2 hivb hx3 hx4
      have hne_em : (OpenTri (dual2D R[fplus[tagged[a].1.1.1]!.1]!)
          (dual2D R[fplus[tagged[a].1.1.1]!.2.1]!) (dual2D R[fplus[tagged[a].1.1.1]!.2.2]!) ∩
          OpenTri (dual2D R[fplus[tagged[b].1.1.1]!.1]!)
          (dual2D R[fplus[tagged[b].1.1.1]!.2.1]!)
            (dual2D R[fplus[tagged[b].1.1.1]!.2.2]!)).Nonempty
        := ⟨_, h1, h2⟩
      rw [fplus_idx_openTri_disjoint hHull hf_in hf_pos hf_nodup tagged[a].1.1.2 tagged[b].1.1.2
        hne_f] at hne_em
      exact Set.not_nonempty_empty hne_em

/-- Complex telescoping helper: along any nonempty closed chain of nonzero complex numbers
`z_0, ..., z_{m-1}`, the sum of `arg (z_{(j+1) % m} / z_j)` equals `2π * k` for some `k : ℤ`. -/
private theorem complex_cycle_arg_sum {m : ℕ} (hm : 0 < m) (z : Fin m → ℂ)
    (hz : ∀ j : Fin m, z j ≠ 0) :
    ∃ k : ℤ, (∑ j : Fin m, (z ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩ / z j).arg) =
      (k : ℝ) * (2 * Real.pi) := by
  let w : Fin m → ℂ := fun j ↦ z ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩ / z j
  have hprod : (∏ j : Fin m, w j) = 1 := by
    have hstep : ∀ n (hn : n ≤ m),
        (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < n), w j) =
          if hn0 : n = 0 then 1 else z ⟨n % m, Nat.mod_lt _ hm⟩ / z ⟨0, hm⟩ := by
      intro n; induction n with
      | zero =>
        intro _
        have hem : Finset.univ.filter (fun j : Fin m ↦ j.1 < 0) = ∅ := by
          ext j; simp
        rw [hem, Finset.prod_empty]; simp
      | succ n ih =>
        intro hn
        have hflt : Finset.univ.filter (fun j : Fin m ↦ j.1 < n + 1) =
            insert ⟨n, by omega⟩ (Finset.univ.filter (fun j : Fin m ↦ j.1 < n)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot : (⟨n, by omega⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m ↦ j.1 < n) := by
          simp
        rw [hflt, Finset.prod_insert hnot, ih (by omega)]
        simp only [Nat.succ_ne_zero, ↓reduceDIte]
        by_cases hn0 : n = 0
        · subst hn0; simp [w]
        · simp only [hn0, ↓reduceDIte]
          have hmod : n % m = n := Nat.mod_eq_of_lt (by omega)
          have hzn : z ⟨n % m, Nat.mod_lt _ hm⟩ = z ⟨n, by omega⟩ := by congr 1; exact Fin.ext hmod
          rw [hzn]
          dsimp only [w]
          have hzn0 : z ⟨n, by omega⟩ ≠ 0 := hz ⟨n, by omega⟩
          have hz0 : z ⟨0, hm⟩ ≠ 0 := hz ⟨0, hm⟩
          field_simp [hzn0, hz0]
    have hall : Finset.univ.filter (fun j : Fin m ↦ j.1 < m) = Finset.univ := by
      ext j; simp
    have h1 := hstep m le_rfl
    rw [hall] at h1
    simp only [Nat.ne_of_gt hm, ↓reduceDIte, Nat.mod_self, div_self (hz ⟨0, hm⟩)] at h1
    exact h1
  have hnorm : (∏ j : Fin m, (‖w j‖ : ℂ)) = 1 := by
    have hr : (∏ j : Fin m, ‖w j‖) = 1 := by
      rw [← norm_prod, hprod, norm_one]
    exact_mod_cast hr
  have hexp : Complex.exp (((∑ j : Fin m, (w j).arg : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((0 : ℂ) * Complex.I) := by
    have h1 : (∏ j : Fin m, (‖w j‖ : ℂ) * Complex.exp (((w j).arg : ℂ) * Complex.I)) = 1 := by
      calc (∏ j : Fin m, (‖w j‖ : ℂ) * Complex.exp (((w j).arg : ℂ) * Complex.I))
          = ∏ j : Fin m, w j := Finset.prod_congr rfl fun j _ ↦ Complex.norm_mul_exp_arg_mul_I (w j)
        _ = 1 := hprod
    rw [Finset.prod_mul_distrib, hnorm, one_mul, ← Complex.exp_sum] at h1
    rw [zero_mul, Complex.exp_zero, ← h1]
    congr 1
    rw [Complex.ofReal_sum, Finset.sum_mul]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  simp [Complex.mul_im] at him
  exact ⟨k, by linarith⟩

/-- Any nonempty closed `starStep`-cycle in `starSlots fplus i` has interior angle sum `≥ 2π`. -/
theorem dual_star_cycle_angle_ge {R : Array Point2D} {fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    {i : ℕ} {L : List (Fin fplus.size × Fin 3)} (hne : 0 < L.length)
    (hmem : ∀ p ∈ L, p ∈ starSlots fplus i)
    (hcyc : ∀ j (hj : j < L.length),
      starStep twins L[j].1.1 L[j].2.1 =
        some ((L[(j + 1) % L.length]'(Nat.mod_lt _ hne)).1.1,
          (L[(j + 1) % L.length]'(Nat.mod_lt _ hne)).2.1)) :
    2 * Real.pi ≤ (L.map fun p ↦
      ccwAngle (dual2D R[i]!) (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
        (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)).sum := by
  set O := dual2D R[i]!
  let z : Fin L.length → ℂ := fun j ↦
    toC (dual2D R[(starTri fplus L[j.1].1.1 L[j.1].2.1).2.1]!) - toC O
  have hpos_j : ∀ j : Fin L.length,
      0 < cross2D O (dual2D R[(starTri fplus L[j.1].1.1 L[j.1].2.1).2.1]!)
        (dual2D R[(starTri fplus L[j.1].1.1 L[j.1].2.1).2.2]!) := by
    intro j
    have hp := hmem L[j.1] (List.getElem_mem j.2)
    have hi_eq : (starTri fplus L[j.1].1.1 L[j.1].2.1).1 = i := (Finset.mem_filter.mp hp).2
    have hg := (starTri_geom R fplus L[j.1].1.1 L[j.1].2.2).1
    rw [hi_eq] at hg; change 0 < cross2D (dual2D R[i]!) _ _
    rw [hg]; exact hf_pos L[j.1].1.1 L[j.1].1.2
  have hz_ne : ∀ j : Fin L.length, z j ≠ 0 := fun j ↦ (toC_sub_ne_zero (hpos_j j)).1
  have hnext : ∀ j : Fin L.length,
      toC (dual2D R[(starTri fplus L[j.1].1.1 L[j.1].2.1).2.2]!) - toC O =
        z ⟨(j.1 + 1) % L.length, Nat.mod_lt _ hne⟩ := by
    intro j
    have hp := hmem L[j.1] (List.getElem_mem j.2)
    have hi_eq : (triEdge fplus[L[j.1].1.1]! L[j.1].2.1).1 = i := (Finset.mem_filter.mp hp).2
    have hst := starStep_mem htw_fwd L[j.1].1.2 L[j.1].2.2 hi_eq (hcyc j.1 j.2)
    dsimp only [z, starTri]; rw [hst.2.2.2]
  have hsum_eq : (L.map fun p ↦
        ccwAngle O (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
          (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!)).sum =
      ∑ j : Fin L.length, (z ⟨(j.1 + 1) % L.length, Nat.mod_lt _ hne⟩ / z j).arg := by
    rw [← Fin.sum_univ_getElem (l := L.map _)]
    refine Finset.sum_bij
      (fun (j : Fin (L.map _).length) _ ↦ (⟨j.1, by simpa using j.2⟩ : Fin L.length))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨⟨b.1, by simp [b.2]⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ ?_)
    simp only [List.getElem_map, ccwAngle_eq]
    rw [hnext ⟨j.1, by simpa using j.2⟩]
  obtain ⟨k, hk⟩ := complex_cycle_arg_sum hne z hz_ne
  rw [hsum_eq, hk]
  have hsum_pos : 0 < ∑ j : Fin L.length, (z ⟨(j.1 +
    1) % L.length, Nat.mod_lt _ hne⟩ / z j).arg := by
    refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, hne⟩, Finset.mem_univ _⟩
    have h1 := (ccwAngle_bounds (hpos_j j)).1
    dsimp only [ccwAngle_eq] at h1; rwa [hnext j] at h1
  have hk_pos : 0 < k := by
    by_contra hle; push Not at hle
    have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast hle
    nlinarith [Real.pi_pos]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  nlinarith [Real.pi_pos]

/-- Pure finite functional-graph theorem: for an injective partial map `step : α → Option α` on a
finite set `S : Finset α`, starting at any element `x ∈ S` either hits `none` or closes a cycle in
at most `S.card` steps; and every element of `S` with no predecessor is a path root while every
element not reachable from any root lies on a closed cycle. -/
private theorem finset_inj_step_orbit {α : Type*} {S : Finset α}
    {step : α → Option α}
    (hclosed : ∀ x ∈ S, ∀ y, step x = some y → y ∈ S)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, ∀ z, step x = some z → step y = some z → x = y) :
    -- 1. Starting from a root (no predecessor in `S`), there is a `Nodup` maximal path ending at
    -- `none`:
    (∀ r ∈ S, (∀ x ∈ S, step x ≠ some r) →
      ∃ L : List α, L.Nodup ∧ ∃ hLpos : 0 < L.length, (∀ x ∈ L, x ∈ S) ∧
        L[0]'hLpos = r ∧
        (∀ j (hj : j + 1 < L.length), step L[j] = some L[j + 1]) ∧
        step (L[L.length - 1]'(by omega)) = none) ∧
    -- 2. Any `x ∈ S` NOT in any root-path lies on a `Nodup` closed cycle in `S`:
    (∀ x ∈ S, (∀ r ∈ S, (∀ y ∈ S, step y ≠ some r) →
        ∀ L : List α, (∀ j (hj : j + 1 < L.length), step L[j] = some L[j + 1]) →
          L.head? = some r → x ∉ L) →
      ∃ C : List α, C.Nodup ∧ ∃ hCpos : 0 < C.length, x ∈ C ∧ (∀ y ∈ C, y ∈ S) ∧
        (∀ j (hj : j < C.length),
          step C[j] = some (C[(j + 1) % C.length]'(Nat.mod_lt _ hCpos)))) := by
  classical
  -- Helper: trace forward from `x` avoiding already-visited `vis` until hitting `none` or `vis`:
  have htrace : ∀ (fuel : ℕ) (x : α) (vis : List α),
      x ∈ S → vis.Nodup → (∀ y ∈ vis, y ∈ S) → x ∉ vis →
      (∀ j (hj : j + 1 < vis.length), step vis[j] = some vis[j + 1]) →
      (∀ (hv : 0 < vis.length), step (vis[vis.length - 1]'(by omega)) = some x) →
      S.card - vis.length ≤ fuel →
      (∃ L : List α, L.Nodup ∧ ∃ hLlen : vis.length < L.length, (∀ y ∈ L, y ∈ S) ∧
        (∀ j (hj : j < vis.length), L[j]'(by omega) = vis[j]) ∧
        L[vis.length]'hLlen = x ∧
        (∀ j (hj : j + 1 < L.length), step L[j] = some L[j + 1]) ∧
        step (L[L.length - 1]'(by omega)) = none) ∨
      (∃ L : List α, L.Nodup ∧ ∃ hLlen : vis.length < L.length, (∀ y ∈ L, y ∈ S) ∧
        (∀ j (hj : j < vis.length), L[j]'(by omega) = vis[j]) ∧
        L[vis.length]'hLlen = x ∧
        (∀ j (hj : j + 1 < L.length), step L[j] = some L[j + 1]) ∧
        ∃ (k : ℕ) (hk : k < L.length), step (L[L.length - 1]'(by omega)) = some L[k]) := by
    intro fuel; induction fuel with
    | zero =>
      intro x vis hx hnd hvis hxn _ _ hfuel
      exfalso
      have hsub : (x :: vis).toFinset ⊆ S := by
        intro y hy; simp only [List.mem_toFinset, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact hx
        · exact hvis y hy'
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hxn, hnd⟩), List.length_cons] at hcard
      omega
    | succ fuel ih =>
      intro x vis hx hnd hvis hxn hchain hlast hfuel
      let vis' := vis ++ [x]
      have hlen' : vis'.length = vis.length + 1 := by simp [vis']
      have hnd' : vis'.Nodup := by
        rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton x, fun a ha b hb h ↦ by
          simp only [List.mem_singleton] at hb; subst hb; subst h; exact hxn ha⟩
      have hvis' : ∀ y ∈ vis', y ∈ S := by
        intro y hy; simp only [vis', List.mem_append, List.mem_singleton] at hy
        rcases hy with h | rfl
        · exact hvis y h
        · exact hx
      have hpre' : ∀ j (hj : j < vis.length), vis'[j]'(by omega) = vis[j] := fun j hj ↦ by
        simp [vis', List.getElem_append_left hj]
      have hlast_x : vis'[vis.length]'(by omega) = x := by
        simp [vis', List.getElem_append_right le_rfl]
      have hchain' : ∀ j (hj : j + 1 < vis'.length), step vis'[j] = some vis'[j + 1] := by
        intro j hj
        by_cases hlt : j + 1 < vis.length
        · rw [hpre' j (by omega), hpre' (j + 1) hlt]; exact hchain j hlt
        · have hje : j + 1 = vis.length := by omega
          have hpos : 0 < vis.length := by omega
          have hv1 : vis'[j] = vis[vis.length - 1]'(by omega) := by
            rw [hpre' j (by omega)]; congr 1; omega
          have hv2 : vis'[j + 1] = x := by convert hlast_x using 2
          rw [hv1, hv2]; exact hlast hpos
      cases hsx : step x with
      | none =>
        left
        refine ⟨vis', hnd', by omega, hvis', hpre', hlast_x, hchain', ?_⟩
        have : vis'[vis'.length - 1]'(by omega) = x := by
          convert hlast_x using 2; omega
        rw [this]; exact hsx
      | some y =>
        have hyS : y ∈ S := hclosed x hx y hsx
        by_cases hy_in : y ∈ vis'
        · right
          obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hy_in
          refine ⟨vis', hnd', by omega, hvis', hpre', hlast_x, hchain', k, hk, ?_⟩
          have : vis'[vis'.length - 1]'(by omega) = x := by
            convert hlast_x using 2; omega
          rw [this, hky]; exact hsx
        · have hrec := ih y vis' hyS hnd' hvis' hy_in hchain' (fun _ ↦ by
            have : vis'[vis'.length - 1]'(by omega) = x := by convert hlast_x using 2; omega
            rw [this]; exact hsx) (by omega)
          rcases hrec with ⟨L, hLnd, hLlen, hLS, hLpre, _, hLch, hLend⟩ |
            ⟨L, hLnd, hLlen, hLS, hLpre, _, hLch, k, hk, hLend⟩
          · left
            refine ⟨L, hLnd, by omega, hLS, fun j hj ↦ ?_, ?_, hLch, hLend⟩
            · rw [hLpre j (by omega), hpre' j hj]
            · rw [hLpre vis.length (by omega), hlast_x]
          · right
            refine ⟨L, hLnd, by omega, hLS, fun j hj ↦ ?_, ?_, hLch, k, hk, hLend⟩
            · rw [hLpre j (by omega), hpre' j hj]
            · rw [hLpre vis.length (by omega), hlast_x]
  constructor
  · -- Part 1: Root path cannot hit a cycle (by injectivity + root has no predecessor)!
    intro r hr hroot
    have htr := htrace S.card r [] hr List.nodup_nil (fun _ h ↦ by simp at h) (by simp)
      (fun _ h ↦ by simp at h) (fun h ↦ by simp at h) (by simp)
    rcases htr with ⟨L, hLnd, hLlen, hLS, _, hL0, hLch, hLend⟩ |
      ⟨L, hLnd, hLlen, hLS, _, hL0, hLch, k, hk, hLend⟩
    · exact ⟨L, hLnd, hLlen, hLS, hL0, hLch, hLend⟩
    · exfalso
      cases k with
      | zero =>
        dsimp only [List.length_nil] at hL0
        rw [hL0] at hLend
        exact hroot L[L.length - 1] (hLS _ (List.getElem_mem (by omega))) hLend
      | succ m =>
        have hprev := hLch m (by omega)
        have heq := hinj L[m] (hLS _ (List.getElem_mem (by omega)))
          L[L.length - 1] (hLS _ (List.getElem_mem (by omega))) L[m + 1] hprev hLend
        have hidx := (List.Nodup.getElem_inj_iff hLnd).mp heq
        omega
  · -- Part 2: Non-root-reachable element `x` must close a cycle back to `x`!
    -- Walk backwards is not needed: just walk forwards from `x`, and note every `z ∈ S` on a
    -- finite `none`-ending path would backtrack to a root (by stepping backward ≤ S.card times)!
    -- Even simpler: prove by induction on `S.card` that every `z ∈ S` with a predecessor has
    -- either a root-path to `z` or a cycle through `z`!
    intro x hx hno_root
    -- First show `x` cannot have `step` hitting `none`? Actually `x` could hit `none` ONLY if we
    -- trace backward from `x`! Wait: let's prove backward reachability to a root or a cycle!
    have hback : ∀ (fuel : ℕ) (cur : α) (vis : List α),
        cur ∈ S → vis.Nodup → (∀ y ∈ vis, y ∈ S) → cur ∉ vis →
        (∀ j (hj : j + 1 < vis.length), step vis[j + 1] = some vis[j]) →
        (∀ (hv : 0 < vis.length), step cur = some (vis[vis.length - 1]'(by omega))) →
        S.card - vis.length ≤ fuel →
        (∃ L : List α, L.Nodup ∧ (∀ y ∈ L, y ∈ S) ∧
          (∀ j (hj : j + 1 < L.length), step L[j] = some L[j + 1]) ∧
          ∃ r, L.head? = some r ∧ r ∈ S ∧ (∀ y ∈ S, step y ≠ some r) ∧
          (∀ y ∈ vis, y ∈ L) ∧ cur ∈ L) ∨
        (∃ C : List α, C.Nodup ∧ ∃ hCpos : 0 < C.length, (∀ y ∈ C, y ∈ S) ∧
          (∀ j (hj : j < C.length),
            step C[j] = some (C[(j + 1) % C.length]'(Nat.mod_lt _ hCpos))) ∧
          (∀ y ∈ vis, y ∈ C) ∧ cur ∈ C) := by
      intro fuel; induction fuel with
      | zero =>
        intro cur vis hcur hnd hvis hcn _ _ hfuel
        exfalso
        have hsub : (cur :: vis).toFinset ⊆ S := by
          intro y hy; simp only [List.mem_toFinset, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact hcur
          · exact hvis y hy'
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hcn, hnd⟩), List.length_cons] at hcard
        omega
      | succ fuel ih =>
        intro cur vis hcur hnd hvis hcn hch hlast hfuel
        by_cases hpred : ∃ p ∈ S, step p = some cur
        · obtain ⟨p, hpS, hp_step⟩ := hpred
          by_cases hp_in : p ∈ cur :: vis
          · -- `p` is already in `cur :: vis`! By injectivity of `step`, `p` MUST be `vis[0]`
            -- (unless `vis = []` and `p = cur`)!
            right
            let C := (cur :: vis).reverse
            have hC_len : C.length = vis.length + 1 := by simp [C]
            have hC_nd : C.Nodup := List.nodup_reverse.mpr (List.nodup_cons.mpr ⟨hcn, hnd⟩)
            have hC_S : ∀ y ∈ C, y ∈ S := by
              intro y hy; simp only [C, List.mem_reverse, List.mem_cons] at hy
              rcases hy with rfl | hy'
              · exact hcur
              · exact hvis y hy'
            -- Wait: let's prove `p = (cur :: vis)[vis.length]` = `C[0]` directly!
            -- Look at `vis' := vis ++ [cur]`: `step vis'[j + 1] = some vis'[j]` for all `j`,
            -- so `C = vis'.reverse` has `step C[j] = some C[j + 1]` for `j + 1 < C.length`!
            -- Wait: `(cur :: vis)` has `vis[0]` at the END! So `(cur :: vis)` itself goes
            -- `cur → vis[last] → ... → vis[0]`, i.e., `step (cur :: vis)[j] = some (cur :: vis)[j +
            -- 1]`
            -- ONLY IF `vis` is reversed! Let's check:
            -- `vis` has `step vis[j + 1] = some vis[j]`, and `step cur = some vis[last]`.
            -- So `cur :: vis.reverse` goes `cur → vis[last] → vis[last-1] → ... → vis[0]`!
            let D := cur :: vis.reverse
            have hD_len : D.length = vis.length + 1 := by simp [D]
            have hD_nd : D.Nodup := List.nodup_cons.mpr
              ⟨by simp [hcn], List.nodup_reverse.mpr hnd⟩
            have hD_S : ∀ y ∈ D, y ∈ S := by
              intro y hy; simp only [D, List.mem_cons, List.mem_reverse] at hy
              rcases hy with rfl | hy'
              · exact hcur
              · exact hvis y hy'
            have hD_get : ∀ j (hj : j < vis.length),
                D[j + 1]'(by omega) = vis[vis.length - 1 - j]'(by omega) := by
              intro j hj; simp [D, List.getElem_reverse]
            have hD_ch : ∀ j (hj : j + 1 < D.length), step D[j] = some D[j + 1] := by
              intro j hj
              cases j with
              | zero =>
                have hpos : 0 < vis.length := by omega
                simp only [D, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_reverse,
                  Nat.sub_zero]
                exact hlast hpos
              | succ m =>
                rw [hD_get m (by omega), hD_get (m + 1) (by omega)]
                have hveq : vis[(vis.length - 1 - (m + 1)) + 1]'(by omega) =
                    vis[vis.length - 1 - m]'(by omega) := by congr 1; omega
                have := hch (vis.length - 1 - (m + 1)) (by omega)
                rwa [hveq] at this
            have hp_D : p ∈ D := by simpa [D] using hp_in
            obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp_D
            -- `step D[k] = some cur = some D[0]`! If `k + 1 < D.length`, then `step D[k] = some
            -- D[k+1]`,
            -- so `D[k+1] = D[0]`, contradicting `hD_nd`! Thus `k = D.length - 1`!
            have hk_last : k = D.length - 1 := by
              by_contra hne
              have h1 := hD_ch k (by omega)
              rw [hpk, hp_step] at h1
              simp only [Option.some.injEq] at h1
              have h0 : D[0]'(by omega) = cur := rfl
              rw [← h0] at h1
              have := (List.Nodup.getElem_inj_iff hD_nd).mp h1
              omega
            refine ⟨D, hD_nd, by omega, hD_S, fun j hj ↦ ?_,
              fun y hy ↦ by simp [D, hy], List.mem_cons_self⟩
            by_cases hlt : j + 1 < D.length
            · have hDeq : D[(j + 1) % D.length]'(Nat.mod_lt _ (by omega)) = D[j + 1] := by
                congr 1; exact Nat.mod_eq_of_lt hlt
              rw [hDeq]; exact hD_ch j hlt
            · have hDeq : D[(j + 1) % D.length]'(Nat.mod_lt _ (by omega)) = cur := by
                have hmod : (j + 1) % D.length = 0 := by
                  rw [show j + 1 = D.length by omega, Nat.mod_self]
                have h0 : D[0]'(by omega) = cur := rfl
                rw [← h0]; congr 1
              have hDj : D[j] = p := by rw [← hpk]; congr 1; omega
              rw [hDeq, hDj]; exact hp_step
          · -- `p ∉ cur :: vis`: recurse backwards with `cur' := p`, `vis' := vis ++ [cur]`!
            let vis' := vis ++ [cur]
            have hlen' : vis'.length = vis.length + 1 := by simp [vis']
            have hnd' : vis'.Nodup := by
              rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton cur, fun a ha b hb h ↦ by
                simp only [List.mem_singleton] at hb; subst hb; subst h; exact hcn ha⟩
            have hvis' : ∀ y ∈ vis', y ∈ S := by
              intro y hy; simp only [vis', List.mem_append, List.mem_singleton] at hy
              rcases hy with h | rfl
              · exact hvis y h
              · exact hcur
            have hp_not : p ∉ vis' := by
              intro h; simp only [vis', List.mem_append, List.mem_singleton] at h
              rcases h with h | rfl
              · exact hp_in (List.mem_cons_of_mem _ h)
              · exact hp_in List.mem_cons_self
            have hch' : ∀ j (hj : j + 1 < vis'.length), step vis'[j + 1] = some vis'[j] := by
              intro j hj
              by_cases hlt : j + 1 < vis.length
              · rw [show vis'[j + 1] = vis[j + 1] by simp [vis', List.getElem_append_left hlt],
                  show vis'[j] =
                    vis[j] by simp [vis', List.getElem_append_left (by omega : j < vis.length)]]
                exact hch j hlt
              · have hje : j + 1 = vis.length := by omega
                have hpos : 0 < vis.length := by omega
                have h1 : vis'[j + 1] = cur := by
                  simp [vis', hje, List.getElem_append_right le_rfl]
                have h2 : vis'[j] = vis[vis.length - 1]'(by omega) := by
                  simp [vis', List.getElem_append_left (by omega : j < vis.length)]
                  congr 1; omega
                rw [h1, h2]; exact hlast hpos
            have hlast' : ∀ (hv : 0 < vis'.length), step p = some vis'[vis'.length - 1] := by
              intro _
              have : vis'[vis'.length - 1]'(by omega) = cur := by
                simp [vis', List.getElem_append_right le_rfl]
              rw [this]; exact hp_step
            have hrec := ih p vis' hpS hnd' hvis' hp_not hch' hlast' (by omega)
            rcases hrec with ⟨L, hLnd, hLS, hLch, r, hLr, hrS, hroot, hLvis', _⟩ |
              ⟨C, hCnd, hClen, hCS, hCch, hCvis', _⟩
            · left
              exact ⟨L, hLnd, hLS, hLch, r, hLr, hrS, hroot,
                fun y hy ↦ hLvis' y (by simp [vis', hy]), hLvis' cur (by simp [vis'])⟩
            · right
              exact ⟨C, hCnd, hClen, hCS, hCch,
                fun y hy ↦ hCvis' y (by simp [vis', hy]), hCvis' cur (by simp [vis'])⟩
        · -- `cur` has NO predecessor in `S` -> `cur` is a root!
          left
          let D := cur :: vis.reverse
          have hD_nd : D.Nodup := List.nodup_cons.mpr ⟨by simp [hcn], List.nodup_reverse.mpr hnd⟩
          have hD_S : ∀ y ∈ D, y ∈ S := by
            intro y hy; simp only [D, List.mem_cons, List.mem_reverse] at hy
            rcases hy with rfl | hy'
            · exact hcur
            · exact hvis y hy'
          have hD_get : ∀ j (hj : j < vis.length),
              D[j + 1]'(by simp [D]; omega) = vis[vis.length - 1 - j]'(by omega) := by
            intro j hj; simp [D, List.getElem_reverse]
          have hD_ch : ∀ j (hj : j + 1 < D.length), step D[j] = some D[j + 1] := by
            intro j hj
            cases j with
            | zero =>
              have hpos : 0 < vis.length := by simp [D] at hj; omega
              simp only [D, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_reverse,
                Nat.sub_zero]
              exact hlast hpos
            | succ m =>
              have hm : m + 1 < vis.length := by simp [D] at hj; omega
              rw [hD_get m (by omega), hD_get (m + 1) hm]
              have hveq : vis[(vis.length - 1 - (m + 1)) + 1]'(by omega) =
                  vis[vis.length - 1 - m]'(by omega) := by congr 1; omega
              have := hch (vis.length - 1 - (m + 1)) (by omega)
              rwa [hveq] at this
          refine ⟨D, hD_nd, hD_S, hD_ch, cur, rfl, hcur, fun y hy hstep ↦ hpred ⟨y, hy, hstep⟩,
            fun y hy ↦ by simp [D, hy], List.mem_cons_self⟩
    have hb := hback S.card x [] hx List.nodup_nil (fun _ h ↦ by simp at h) (by simp)
      (fun _ h ↦ by simp at h) (fun h ↦ by simp at h) (by simp)
    rcases hb with ⟨L, _, _, hLch, r, hLr, hrS, hroot, _, hxL⟩ |
      ⟨C, hCnd, hClen, hCS, hCch, _, hxC⟩
    · exact (hno_root r hrS hroot L hLch hLr hxL).elim
    · exact ⟨C, hCnd, hClen, hxC, hCS, hCch⟩

/-- **Single-Orbit Dual-Star Completeness**:
- For any boundary site `i < R.size` with unique unmatched outgoing slot `s_out` and unique
  unmatched incoming slot `s_in`, `starStep` traces a single `Nodup` path covering ALL of
  `starSlots fplus i` from `s_out` to `s_in`.
- For any interior site `i < R.size` (no unmatched slots at `i`), `starStep` traces a single
  `Nodup` cycle covering ALL of `starSlots fplus i` starting from any `s_0 ∈ starSlots fplus i`. -/
theorem dual_star_single_orbit {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_nodup : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, f₁ ≠ f₂ → ¬triCycEq fplus[f₁]! fplus[f₂]!)
    (htw : ∀ f < fplus.size, ∀ e < 3,
      (∀ f' e', twins[3 * f + e]! = some (f', e') ↔
        f' < fplus.size ∧ e' < 3 ∧
        triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
      (twins[3 * f + e]! = none ↔
        ∀ f' < fplus.size, ∀ e' < 3,
          triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)))
    {i : ℕ} :
    -- Case 1: boundary site with unique unmatched outgoing slot `s_out`:
    (∀ s_out ∈ starSlots fplus i, twins[3 * s_out.1.1 + s_out.2.1]! = none →
      (∀ p ∈ starSlots fplus i, twins[3 * p.1.1 + p.2.1]! = none → p = s_out) →
      ∃ L : List (Fin fplus.size × Fin 3),
        L.Nodup ∧ L.length = (starSlots fplus i).card ∧ ∃ hLpos : 0 < L.length,
        (∀ p, p ∈ L ↔ p ∈ starSlots fplus i) ∧
        L[0]'hLpos = s_out ∧
        (∀ j (hj : j + 1 < L.length),
          starStep twins L[j].1.1 L[j].2.1 = some (L[j + 1].1.1, L[j + 1].2.1)) ∧
        starStep twins (L[L.length - 1]'(by omega)).1.1
          (L[L.length - 1]'(by omega)).2.1 = none) ∧
    -- Case 2: interior site (no unmatched outgoing slots):
    ((∀ p ∈ starSlots fplus i, twins[3 * p.1.1 + p.2.1]! ≠ none) →
      ∀ s₀ ∈ starSlots fplus i,
      ∃ C : List (Fin fplus.size × Fin 3),
        C.Nodup ∧ C.length = (starSlots fplus i).card ∧ ∃ hCpos : 0 < C.length,
        (∀ p, p ∈ C ↔ p ∈ starSlots fplus i) ∧
        C[0]'hCpos = s₀ ∧
        (∀ j (hj : j < C.length),
          starStep twins C[j].1.1 C[j].2.1 =
            some ((C[(j + 1) % C.length]'(Nat.mod_lt _ hCpos)).1.1,
              (C[(j + 1) % C.length]'(Nat.mod_lt _ hCpos)).2.1))) := by
  have htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he f' e' h ↦ (htw f hf e he).1 f' e' |>.mp h
  have htw_symm : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      twins[3 * f' + e']! = some (f, e) := by
    intro f hf e he f' e' h
    have h1 := htw_fwd f hf e he f' e' h
    exact (htw f' h1.1 e' h1.2.1).1 f e |>.mpr ⟨hf, he, by rw [h1.2.2]⟩
  let step : (Fin fplus.size × Fin 3) → Option (Fin fplus.size × Fin 3) := fun p ↦
    match starStep twins p.1.1 p.2.1 with
    | none => none
    | some (f', e') =>
      if h : f' < fplus.size ∧ e' < 3 then some (⟨f', h.1⟩, ⟨e', h.2⟩) else none
  have hstep_some : ∀ p q : Fin fplus.size × Fin 3,
      step p = some q ↔ starStep twins p.1.1 p.2.1 = some (q.1.1, q.2.1) := by
    intro p q; dsimp only [step]
    rcases hs : starStep twins p.1.1 p.2.1 with _ | ⟨f', e'⟩
    · simp
    · by_cases h : f' < fplus.size ∧ e' < 3
      · simp only [dite_eq_left h, Option.some.injEq]
        constructor
        · intro hq; subst hq; rfl
        · intro hfe; simp only [Prod.mk.injEq] at hfe
          exact Prod.ext (Fin.ext hfe.1) (Fin.ext hfe.2)
      · simp only [dite_eq_right h]
        constructor
        · intro h'; simp at h'
        · intro h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'
          exact (h ⟨h'.1 ▸ q.1.2, h'.2 ▸ q.2.2⟩).elim
  have hstep_none : ∀ p : Fin fplus.size × Fin 3,
      step p = none ↔ starStep twins p.1.1 p.2.1 = none := by
    intro p; dsimp only [step]
    cases hs : starStep twins p.1.1 p.2.1 with
    | none => simp
    | some fe =>
      have h1 := htw_fwd p.1.1 p.1.2 ((p.2.1 + 2) % 3) (Nat.mod_lt _ (by omega)) fe.1 fe.2 hs
      simp [h1.1, h1.2.1]
  have hclosed : ∀ p ∈ starSlots fplus i, ∀ q, step p = some q → q ∈ starSlots fplus i := by
    intro p hp q hsq
    have h1 := starStep_mem htw_fwd p.1.2 p.2.2 (Finset.mem_filter.mp hp).2
      ((hstep_some p q).mp hsq)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2.2.1⟩
  have hinj : ∀ p ∈ starSlots fplus i, ∀ q ∈ starSlots fplus i, ∀ z,
      step p = some z → step q = some z → p = q := by
    intro p _ q _ z h1 h2
    have heq := starStep_inj htw_symm p.1.2 p.2.2 q.1.2 q.2.2
      ((hstep_some p z).mp h1) ((hstep_some q z).mp h2)
    exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
  have hpred_iff : ∀ p ∈ starSlots fplus i,
      (∀ x ∈ starSlots fplus i, step x ≠ some p) ↔ twins[3 * p.1.1 + p.2.1]! = none := by
    intro p hp
    have hpi : (triEdge fplus[p.1.1]! p.2.1).1 = i := (Finset.mem_filter.mp hp).2
    constructor
    · intro hno
      cases ht : twins[3 * p.1.1 + p.2.1]! with
      | none => rfl
      | some fe =>
        have h1 := htw_fwd p.1.1 p.1.2 p.2.1 p.2.2 fe.1 fe.2 ht
        have hsym := htw_symm p.1.1 p.1.2 p.2.1 p.2.2 fe.1 fe.2 ht
        let ePrev : Fin 3 := ⟨(fe.2 + 1) % 3, Nat.mod_lt _ (by omega)⟩
        have he_prev : (ePrev.1 + 2) % 3 = fe.2 := by dsimp only [ePrev]; omega
        have hx_i : (triEdge fplus[fe.1]! ePrev.1).1 = i := by
          have hed : (triEdge fplus[fe.1]! fe.2).2 = i := by rw [h1.2.2]; exact hpi
          rw [← hed]
          rcases (show fe.2 = 0 ∨ fe.2 = 1 ∨ fe.2 = 2 by omega) with h | h | h <;>
            simp [ePrev, h, triEdge_eq]
        have hxS : (⟨fe.1, h1.1⟩, ePrev) ∈ starSlots fplus i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_i⟩
        have hstep_x : step (⟨fe.1, h1.1⟩, ePrev) = some p := by
          rw [hstep_some]; dsimp only [starStep]; rw [he_prev]; exact hsym
        exact (hno _ hxS hstep_x).elim
    · intro hnone x _ hstep
      have hs := (hstep_some x p).mp hstep
      have hsym := htw_symm x.1.1 x.1.2 ((x.2.1 + 2) % 3) (Nat.mod_lt _ (by omega)) p.1.1 p.2.1 hs
      rw [hnone] at hsym; simp at hsym
  have hang_pos : ∀ p ∈ starSlots fplus i,
      0 < ccwAngle (dual2D R[i]!) (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
        (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!) := by
    intro p hp
    have hi_eq : (starTri fplus p.1.1 p.2.1).1 = i := (Finset.mem_filter.mp hp).2
    have hg := (starTri_geom R fplus p.1.1 p.2.2).1
    rw [hi_eq] at hg
    have hpos : 0 < cross2D (dual2D R[i]!) (dual2D R[(starTri fplus p.1.1 p.2.1).2.1]!)
        (dual2D R[(starTri fplus p.1.1 p.2.1).2.2]!) := by
      rw [hg]; exact hf_pos p.1.1 p.1.2
    exact (ccwAngle_bounds hpos).1
  have htot := dual_star_total_angle_le hHull hf_in hf_pos hf_nodup i
  obtain ⟨hroot_path, hnonroot_cyc⟩ := finset_inj_step_orbit hclosed hinj
  constructor
  · -- Case 1: boundary site!
    intro s_out hs_out hnone_out huniq_out
    obtain ⟨L, hLnd, hLpos, hLS, hL0, hLch, hLend⟩ :=
      hroot_path s_out hs_out ((hpred_iff s_out hs_out).mpr hnone_out)
    have hL_all : ∀ p, p ∈ L ↔ p ∈ starSlots fplus i := by
      intro p; constructor
      · exact hLS p
      · intro hpS
        by_contra hpL
        -- `p` is NOT in any root path (since `s_out` is the ONLY root, and `L` is the unique
        -- maximal path from `s_out`!).
        have hno_r : ∀ r ∈ starSlots fplus i, (∀ y ∈ starSlots fplus i, step y ≠ some r) →
            ∀ M : List (Fin fplus.size × Fin 3),
              (∀ j (hj : j + 1 < M.length), step M[j] = some M[j + 1]) →
              M.head? = some r → p ∉ M := by
          intro r hrS hroot M hMch hMhd hpM
          have hr_eq : r = s_out := huniq_out r hrS ((hpred_iff r hrS).mp hroot)
          rw [hr_eq] at hMhd
          obtain ⟨idx, hidx, hMp⟩ := List.mem_iff_getElem.mp hpM
          have hM_eq : ∀ k (hk : k < M.length), ∃ hL : k < L.length, M[k] = L[k] := by
            intro k; induction k with
            | zero =>
              intro hk
              have hM0 : M[0] = s_out := by
                cases M with
                | nil => simp at hk
                | cons hd tl => simpa using hMhd
              exact ⟨hLpos, hM0.trans hL0.symm⟩
            | succ k ihk =>
              intro hk
              obtain ⟨hkL, heq⟩ := ihk (by omega)
              have hs1 := hMch k hk; rw [heq] at hs1
              by_cases hlt : k + 1 < L.length
              · have hs2 := hLch k hlt; rw [hs1] at hs2
                exact ⟨hlt, Option.some.inj hs2⟩
              · have hk_end : k = L.length - 1 := by omega
                have hle_eq : L[k] = L[L.length - 1]'(by omega) := by congr 1
                rw [hle_eq, hLend] at hs1; simp at hs1
          obtain ⟨hidxL, hMeq⟩ := hM_eq idx hidx
          rw [← hMp, hMeq] at hpL
          exact hpL (List.getElem_mem hidxL)
        obtain ⟨C, hCnd, hCpos, hpC, hCS, hCch⟩ := hnonroot_cyc p hpS hno_r
        have hC_ge := dual_star_cycle_angle_ge hf_pos htw_fwd hCpos hCS
          (fun j hj ↦ (hstep_some _ _).mp (hCch j hj))
        -- `s_out ∉ C` because every element of `C` has a `step`-predecessor!
        have hs_notC : s_out ∉ C := by
          intro hm
          obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hm
          let prev := (j + C.length - 1) % C.length
          have hpv_lt : prev < C.length := Nat.mod_lt _ hCpos
          have hstep_p := hCch prev hpv_lt
          have hmod : (prev + 1) % C.length = j := by
            dsimp only [prev]
            by_cases hj0 : j = 0
            · subst hj0
              have h1 : 0 + C.length - 1 = C.length - 1 := by omega
              have h2 : (C.length - 1) % C.length = C.length - 1 := Nat.mod_eq_of_lt (by omega)
              rw [h1, h2, show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
            · have h1 : j + C.length - 1 = j - 1 + C.length := by omega
              have h2 : (j - 1) % C.length = j - 1 := Nat.mod_eq_of_lt (by omega)
              rw [h1, Nat.add_mod_right, h2, show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
          have hC_eq : C[(prev + 1) % C.length]'(Nat.mod_lt _ hCpos) = s_out := by
            rw [← hj_eq]; congr 1
          rw [hC_eq] at hstep_p
          exact ((hpred_iff s_out hs_out).mpr hnone_out) C[prev]
            (hCS _ (List.getElem_mem hpv_lt)) hstep_p
        have hsub : insert s_out C.toFinset ⊆ starSlots fplus i := by
          intro q hq; simp only [Finset.mem_insert, List.mem_toFinset] at hq
          rcases hq with rfl | hq'
          · exact hs_out
          · exact hCS q hq'
        let ang : (Fin fplus.size × Fin 3) → ℝ := fun q ↦
          ccwAngle (dual2D R[i]!) (dual2D R[(starTri fplus q.1.1 q.2.1).2.1]!)
            (dual2D R[(starTri fplus q.1.1 q.2.1).2.2]!)
        have hle : (∑ q ∈ insert s_out C.toFinset, ang q) ≤ ∑ q ∈ starSlots fplus i, ang q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ ↦ (hang_pos q hq).le
        rw [Finset.sum_insert (by simp [hs_notC]), List.sum_toFinset _ hCnd] at hle
        have hpos_out := hang_pos s_out hs_out
        linarith
    have hL_len : L.length = (starSlots fplus i).card := by
      have hset : L.toFinset = starSlots fplus i := by ext p; simp [hL_all]
      rw [← hset, List.toFinset_card_of_nodup hLnd]
    exact ⟨L, hLnd, hL_len, hLpos, hL_all, hL0,
      fun j hj ↦ (hstep_some _ _).mp (hLch j hj), (hstep_none _).mp hLend⟩
  · -- Case 2: interior site!
    intro hno_unm s₀ hs₀
    have hno_root : ∀ x ∈ starSlots fplus i,
        ∀ r ∈ starSlots fplus i, (∀ y ∈ starSlots fplus i, step y ≠ some r) →
          ∀ L : List (Fin fplus.size × Fin 3),
            (∀ j (hj : j + 1 < L.length), step L[j] = some L[j + 1]) →
            L.head? = some r → x ∉ L := fun _ _ r hr hroot _ _ _ _ ↦
      hno_unm r hr ((hpred_iff r hr).mp hroot)
    obtain ⟨C, hCnd, hCpos, hs₀C, hCS, hCch⟩ := hnonroot_cyc s₀ hs₀ (hno_root s₀ hs₀)
    -- Rotate `C` so `s₀` is at index `0`!
    obtain ⟨idx, hidx, hs₀_eq⟩ := List.mem_iff_getElem.mp hs₀C
    let Cr := C.rotate idx
    have hCr_len : Cr.length = C.length := List.length_rotate C idx
    have hCr_nd : Cr.Nodup := List.nodup_rotate.mpr hCnd
    have hCr_mem : ∀ p, p ∈ Cr ↔ p ∈ C := fun p ↦ List.mem_rotate
    have hCr_0 : Cr[0]'(by omega) = s₀ := by
      simp only [Cr, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hidx]; exact hs₀_eq
    have hCr_ch : ∀ j (hj : j < Cr.length),
        step Cr[j] = some (Cr[(j + 1) % Cr.length]'(Nat.mod_lt _ (by omega))) := by
      intro j hj
      have hj' : (j + idx) % C.length < C.length := Nat.mod_lt _ hCpos
      have h1 : Cr[j] = C[(j + idx) % C.length]'hj' := by simp [Cr, List.getElem_rotate]
      have h2 : Cr[(j + 1) % Cr.length]'(Nat.mod_lt _ (by omega)) =
        C[((j + idx) % C.length + 1) % C.length]'(Nat.mod_lt _ hCpos) := by
        rw [List.getElem_rotate]
        congr 1; rw [hCr_len, Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
      rw [h1, h2]; exact hCch _ hj'
    -- Prove `Cr` covers 100% of `starSlots fplus i` (otherwise a 2nd disjoint cycle gives ≥ 4π)!
    have hCr_all : ∀ p, p ∈ Cr ↔ p ∈ starSlots fplus i := by
      intro p; constructor
      · intro hp; exact hCS p ((hCr_mem p).mp hp)
      · intro hpS
        by_contra hpCr
        obtain ⟨C2, hC2nd, hC2pos, hpC2, hC2S, hC2ch⟩ := hnonroot_cyc p hpS (hno_root p hpS)
        -- `C2` and `Cr` are completely disjoint (if they shared any element, stepping forward
        -- would make `Cr` contain all of `C2`, including `p`!).
        have hdisj : Disjoint Cr.toFinset C2.toFinset := by
          rw [Finset.disjoint_left]
          intro q hq1 hq2
          rw [List.mem_toFinset] at hq1 hq2
          -- Any element reachable by `step` from `Cr` stays in `Cr`!
          have hstep_Cr : ∀ x ∈ Cr, ∀ y, step x = some y → y ∈ Cr := by
            intro x hx y hxy
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
            have h := hCr_ch j hj; rw [hxy] at h
            rw [Option.some.inj h]; exact List.getElem_mem (Nat.mod_lt _ (by omega))
          obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hq2
          obtain ⟨b, hb, hp_eq⟩ := List.mem_iff_getElem.mp hpC2
          have hwalk : ∀ d : ℕ, C2[(a + d) % C2.length]'(Nat.mod_lt _ hC2pos) ∈ Cr := by
            intro d; induction d with
            | zero => simpa [Nat.mod_eq_of_lt ha] using hq1
            | succ d ihd =>
              have hstep_d := hC2ch ((a + d) % C2.length) (Nat.mod_lt _ hC2pos)
              have hmod : ((a + d) % C2.length + 1) % C2.length = (a + (d + 1)) % C2.length := by
                rw [Nat.mod_add_mod, Nat.add_assoc]
              have hC2_eq : C2[((a + d) % C2.length + 1) % C2.length]'(Nat.mod_lt _ hC2pos) =
                  C2[(a + (d + 1)) % C2.length]'(Nat.mod_lt _ hC2pos) := by
                congr 1
              rw [hC2_eq] at hstep_d
              exact hstep_Cr _ ihd _ hstep_d
          have hreach := hwalk ((b + C2.length - a) % C2.length)
          have hmod_b : (a + (b + C2.length - a) % C2.length) % C2.length = b := by
            rw [Nat.add_mod_mod, show a + (b + C2.length - a) = b + C2.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hb]
          have : C2[(a + (b + C2.length - a) % C2.length) % C2.length]'(Nat.mod_lt _ hC2pos) =
            p := by
            rw [← hp_eq]; congr 1
          rw [this] at hreach; exact hpCr hreach
        let ang : (Fin fplus.size × Fin 3) → ℝ := fun q ↦
          ccwAngle (dual2D R[i]!) (dual2D R[(starTri fplus q.1.1 q.2.1).2.1]!)
            (dual2D R[(starTri fplus q.1.1 q.2.1).2.2]!)
        have hsub : Cr.toFinset ∪ C2.toFinset ⊆ starSlots fplus i := by
          intro q hq; simp only [Finset.mem_union, List.mem_toFinset] at hq
          rcases hq with h | h
          · exact hCS q ((hCr_mem q).mp h)
          · exact hC2S q h
        have hle : (∑ q ∈ Cr.toFinset ∪ C2.toFinset, ang q) ≤ ∑ q ∈ starSlots fplus i, ang q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ ↦ (hang_pos q hq).le
        rw [Finset.sum_union hdisj, List.sum_toFinset _ hCr_nd, List.sum_toFinset _ hC2nd] at hle
        have hge1 := dual_star_cycle_angle_ge hf_pos htw_fwd (by omega)
          (fun q hq ↦ hCS q ((hCr_mem q).mp hq)) (fun j hj ↦ (hstep_some _ _).mp (hCr_ch j hj))
        have hge2 := dual_star_cycle_angle_ge hf_pos htw_fwd hC2pos hC2S
          (fun j hj ↦ (hstep_some _ _).mp (hC2ch j hj))
        linarith [Real.pi_pos]
    have hCr_len' : Cr.length = (starSlots fplus i).card := by
      have hset : Cr.toFinset = starSlots fplus i := by ext p; simp [hCr_all]
      rw [← hset, List.toFinset_card_of_nodup hCr_nd]
    exact ⟨Cr, hCr_nd, hCr_len', by omega, hCr_all, hCr_0,
      fun j hj ↦ (hstep_some _ _).mp (hCr_ch j hj)⟩

/-! ### Section 3: Bisector step direction & coplanar arc contiguity -/

/-- **Bisector Step Direction**: across any twin transition `starStep twins f e = some (f', e')`
around site `i = (triEdge fplus[f]! e).1` sharing edge `(b, i) = triEdge fplus[f]! ((e + 2) % 3)`,
the dual vertex moves along the bisector ray `q' = q + lam * (x_i - x_b, y_b - y_i)` with
`lam ≤ 0`, and `lam < 0` iff `q' ≠ q`. -/
theorem bisector_step_nonpos {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    {i f e f' e' : ℕ} (hf : f < fplus.size) (he : e < 3)
    (hi : (triEdge fplus[f]! e).1 = i) (hstep : starStep twins f e = some (f', e')) :
    let b := (triEdge fplus[f]! ((e + 2) % 3)).1
    let q := triDualVert R fplus[f]!
    let q' := triDualVert R fplus[f']!
    b < R.size ∧ b ≠ i ∧ diagramFn R[i]! q = diagramFn R[b]! q ∧
    ∃ lam : ℝ, lam ≤ 0 ∧
      q' = (q.1 + lam * (R[i]!.1 - R[b]!.1), q.2 + lam * (R[b]!.2 - R[i]!.2)) ∧
      (q' ≠ q → lam < 0) := by
  have hst := starStep_mem htw_fwd hf he hi hstep
  have hf' : f' < fplus.size := hst.1
  have htf := hHull.2.2.2.2.2.1 fplus[f]! (hf_in f hf)
  have htf' := hHull.2.2.2.2.2.1 fplus[f']! (hf_in f' hf')
  set a := (starTri fplus f e).2.1
  set b := (triEdge fplus[f]! ((e + 2) % 3)).1
  have hab_eq : (starTri fplus f e).1 = i ∧ (starTri fplus f e).2.2 = b := ⟨hi, rfl⟩
  have hrot := (starTri_geom R fplus f he).2.2.2
  have hlt_iab : i < R.size ∧ a < R.size ∧ b < R.size ∧ i ≠ a ∧ a ≠ b ∧ b ≠ i := by
    rcases hrot with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [hab_eq.1] at h1; rw [hab_eq.2] at h3
      exact ⟨by rw [h1]; exact htf.1, by rw [show a = fplus[f]!.2.1 from h2]; exact htf.2.1,
        by rw [h3]; exact htf.2.2.1, by rw [h1, show a = fplus[f]!.2.1 from h2]; exact htf.2.2.2.1,
        by rw [show a = fplus[f]!.2.1 from h2, h3]; exact htf.2.2.2.2.1,
        by rw [h3, h1]; exact htf.2.2.2.2.2.1⟩
    · rw [hab_eq.1] at h1; rw [hab_eq.2] at h3
      exact ⟨by rw [h1]; exact htf.2.1, by rw [show a = fplus[f]!.2.2 from h2]; exact htf.2.2.1,
        by rw [h3]; exact htf.1, by rw [h1, show a = fplus[f]!.2.2 from h2]; exact htf.2.2.2.2.1,
        by rw [show a = fplus[f]!.2.2 from h2, h3]; exact htf.2.2.2.2.2.1,
        by rw [h3, h1]; exact htf.2.2.2.1⟩
    · rw [hab_eq.1] at h1; rw [hab_eq.2] at h3
      exact ⟨by rw [h1]; exact htf.2.2.1, by rw [show a = fplus[f]!.1 from h2]; exact htf.1,
        by rw [h3]; exact htf.2.1, by rw [h1, show a = fplus[f]!.1 from h2]; exact htf.2.2.2.2.2.1,
        by rw [show a = fplus[f]!.1 from h2, h3]; exact htf.2.2.2.1,
        by rw [h3, h1]; exact htf.2.2.2.2.1⟩
  set q := triDualVert R fplus[f]!
  set q' := triDualVert R fplus[f']!
  have hD_iab : 0 < cross2D (dual2D R[i]!) (dual2D R[a]!) (dual2D R[b]!) := by
    have hg := (starTri_geom R fplus f he).1
    rw [hab_eq.1, hab_eq.2] at hg; rw [hg]; exact hf_pos f hf
  -- At `q`, sites `i, a, b` are all tied:
  have hq_tie : diagramFn R[i]! q = diagramFn R[a]! q ∧ diagramFn R[i]! q = diagramFn R[b]! q := by
    have heq := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos f hf))
    change diagramFn R[fplus[f]!.2.1]! q = diagramFn R[fplus[f]!.1]! q ∧
      diagramFn R[fplus[f]!.2.2]! q = diagramFn R[fplus[f]!.1]! q at heq
    rcases hrot with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [hab_eq.1] at h1; rw [hab_eq.2] at h3
      rw [h1, show a = fplus[f]!.2.1 from h2, h3]; exact ⟨heq.1.symm, heq.2.symm⟩
    · rw [hab_eq.1] at h1; rw [hab_eq.2] at h3
      rw [h1, show a = fplus[f]!.2.2 from h2, h3]; exact ⟨by linarith, by linarith⟩
    · rw [hab_eq.1] at h1; rw [hab_eq.2] at h3
      rw [h1, show a = fplus[f]!.1 from h2, h3]; exact ⟨by linarith, by linarith⟩
  -- At `q'`, sites `i` and `b` are tied, and `diagramFn R[a]! q' ≤ diagramFn R[i]! q'`:
  have hq'_tie : diagramFn R[i]! q' = diagramFn R[b]! q' := by
    have heq := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos f' hf'))
    change diagramFn R[fplus[f']!.2.1]! q' = diagramFn R[fplus[f']!.1]! q' ∧
      diagramFn R[fplus[f']!.2.2]! q' = diagramFn R[fplus[f']!.1]! q' at heq
    have hed : triEdge fplus[f']! e' = (i, b) := Prod.ext hst.2.2.1 hst.2.2.2
    rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by omega) with h | h | h <;>
      simp only [h, triEdge_eq, Prod.mk.injEq] at hed
    · rw [← hed.1, ← hed.2]; exact heq.1.symm
    · rw [← hed.1, ← hed.2]; linarith
    · rw [← hed.1, ← hed.2]; exact heq.2
  have hq'_max : diagramFn R[a]! q' ≤ diagramFn R[i]! q' := by
    have hgm := dualVert_global_max hHull (hf_in f' hf') (hf_pos f' hf') a hlt_iab.2.1
    change diagramFn R[a]! q' ≤ diagramFn R[fplus[f']!.1]! q' at hgm
    have heq := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos f' hf'))
    change diagramFn R[fplus[f']!.2.1]! q' = diagramFn R[fplus[f']!.1]! q' ∧
      diagramFn R[fplus[f']!.2.2]! q' = diagramFn R[fplus[f']!.1]! q' at heq
    have hi_in : i = fplus[f']!.1 ∨ i = fplus[f']!.2.1 ∨ i = fplus[f']!.2.2 := by
      have h1 := hst.2.2.1
      rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by omega) with h | h | h <;>
        simp only [h, triEdge_eq] at h1
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inl h1.symm)
      · exact Or.inr (Or.inr h1.symm)
    rcases hi_in with h | h | h
    · rw [h]; exact hgm
    · rw [h]; linarith
    · rw [h]; linarith
  have hxb_ne : R[i]!.1 ≠ R[b]!.1 :=
    isMaximalChain_hx_inj hHull.2.1 i b hlt_iab.1 hlt_iab.2.2.1 hlt_iab.2.2.2.2.2.symm
  have hd_ne : R[i]!.1 - R[b]!.1 ≠ 0 := sub_ne_zero.mpr hxb_ne
  set lam := (q'.1 - q.1) / (R[i]!.1 - R[b]!.1)
  have hqx : q'.1 = q.1 + lam * (R[i]!.1 - R[b]!.1) := by
    dsimp only [lam]; field_simp [hd_ne]; ring
  have hqy : q'.2 = q.2 + lam * (R[b]!.2 - R[i]!.2) := by
    have hdiff : (R[b]!.2 - R[i]!.2) * (q'.1 - q.1) + (R[b]!.1 - R[i]!.1) * (q'.2 - q.2) = 0 := by
      have h1 := hq_tie.2; have h2 := hq'_tie
      simp only [diagramFn_eq] at h1 h2; linarith
    have : (R[i]!.1 - R[b]!.1) * (q'.2 - (q.2 + lam * (R[b]!.2 - R[i]!.2))) = 0 := by
      dsimp only [lam]; field_simp [hd_ne]; linear_combination -hdiff
    have hzero := (mul_eq_zero.mp this).resolve_left hd_ne
    linarith
  have hprod_le : 0 ≤ (-lam) * cross2D (dual2D R[i]!) (dual2D R[a]!) (dual2D R[b]!) := by
    have hid : (diagramFn R[i]! q' - diagramFn R[a]! q') -
        (diagramFn R[i]! q - diagramFn R[a]! q) =
        (-lam) * cross2D (dual2D R[i]!) (dual2D R[a]!) (dual2D R[b]!) := by
      simp only [diagramFn_eq, cross2D_eq, dual2D_eq, hqx, hqy]; ring
    linarith [hq_tie.1]
  have hlam_le : lam ≤ 0 := by
    by_contra hgt; push Not at hgt
    have : (-lam) * cross2D (dual2D R[i]!) (dual2D R[a]!) (dual2D R[b]!) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hD_iab
    linarith
  refine ⟨hlt_iab.2.2.1, hlt_iab.2.2.2.2.2, hq_tie.2, lam, hlam_le, Prod.ext hqx hqy, fun hne ↦ ?_⟩
  refine lt_of_le_of_ne hlam_le (fun h0 ↦ hne (Prod.ext ?_ ?_))
  · rw [hqx, h0]; ring
  · rw [hqy, h0]; ring


end

end Papers.arxiv_2007_08123
