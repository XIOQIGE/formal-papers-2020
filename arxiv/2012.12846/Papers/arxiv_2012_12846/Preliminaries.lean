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

public import Papers.arxiv_2012_12846.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 2 Preliminaries: `S_min`, `S_max`, 26 Regions, Candidate Boxes, and Observations 1–3

Formalizes all sound structural results of Section 2 (`main.tex`,
lines 136–224):

* Enclosing bounds `minEnclosingBox_le_of_isSeparatingBox` and
  `le_maxEnclosingBox_of_isSeparatingBox` (`S_min ≤ S ≤ S_max`, `main.tex:139-140`).
* Side-region emptiness `openSideRegion_disjoint_blue` (`main.tex:162`).
* Exact 26-region partition (`6` side + `12` edge + `8` corner) of `S_max.interior \ S_min`
  (`main.tex:141-151`).
* Equivalence `isCandidateBox_iff_maximal_extension` between 6-face blue support and
  non-extendability (`main.tex:165-166`), plus finiteness of candidate boxes and existence of a
  candidate MBSB (`exists_mbsb_candidate`).
* **Observation 1 (`obs:prelim-1`, `main.tex:184-188`)**: `obs_prelim_1` (all 4 adjacent faces
  uniquely determine the `f`-face coordinate of a candidate box) and
  `obs_prelim_1_two_adjacent_not_unique` (showing 2 adjacent faces alone do not suffice).
* **Observations 2–3 (`obs:prelim-2`, `obs:prelim-3`, `main.tex:197-214`)**: `mem_maxRectPoly_iff`,
  `obs_prelim_2_prism` + `obs_prelim_2_staircase_card_le` (edge-region 2D staircase prism), and
  `obs_prelim_3_staircase` (corner-region 3D downward-closed staircase).
-/

public section

namespace Papers.arxiv_2012_12846

/-! ### `S_min` and `S_max` Structural Properties (`main.tex:139-162`) -/

/-- Every red point `r ∈ R` lies in `minEnclosingBox R hR`. -/
theorem mem_minEnclosingBox_of_mem {R : Finset Point3} (hR : R.Nonempty) {r : Point3}
    (hr : r ∈ R) : r ∈ minEnclosingBox R hR := by
  rw [AxisBox.mem_iff]
  intro i
  rw [minEnclosingBox_lower, minEnclosingBox_upper]
  exact ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem (fun p : Point3 => p i) hr),
    Finset.le_max' _ _ (Finset.mem_image_of_mem (fun p : Point3 => p i) hr)⟩

/-- `minEnclosingBox R hR` is the least axis-aligned box containing all of `R`. -/
theorem minEnclosingBox_le_of_enclosing {R : Finset Point3} (hR : R.Nonempty) {S : AxisBox}
    (hS : ∀ r ∈ R, r ∈ S) : minEnclosingBox R hR ≤ S := by
  rw [AxisBox.le_iff]
  intro i
  rw [minEnclosingBox_lower, minEnclosingBox_upper]
  constructor
  · exact Finset.le_min' _ _ _ fun y hy => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
      exact ((AxisBox.mem_iff.mp (hS r hr)) i).1
  · exact Finset.max'_le _ _ _ fun y hy => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
      exact ((AxisBox.mem_iff.mp (hS r hr)) i).2

/-- Every separating box contains `S_min`. -/
theorem minEnclosingBox_le_of_isSeparatingBox {R B : Finset Point3} {hR : R.Nonempty}
    {S : AxisBox} (hS : IsSeparatingBox R B hR S) : minEnclosingBox R hR ≤ S :=
  minEnclosingBox_le_of_enclosing hR (isSeparatingBox_iff.mp hS).1

/-- `S_min` itself is a separating box for `R` and `B`. -/
theorem isSeparatingBox_minEnclosingBox (R B : Finset Point3) (hR : R.Nonempty) :
    IsSeparatingBox R B hR (minEnclosingBox R hR) := by
  rw [isSeparatingBox_iff]
  exact ⟨fun r hr => mem_minEnclosingBox_of_mem hR hr,
    fun _ _ hbInt => AxisBox.interior_subset _ hbInt⟩

/-- Under `StandingHyps`, no blue point shares any coordinate with a face of `S_min`. -/
theorem blue_coord_ne_minEnclosingBox {R B : Finset Point3} (h : StandingHyps R B)
    {b : Point3} (hb : b ∈ B) (i : Fin 3) :
    b i ≠ (minEnclosingBox R h.red_nonempty).lower i ∧
      b i ≠ (minEnclosingBox R h.red_nonempty).upper i := by
  rw [minEnclosingBox_lower, minEnclosingBox_upper]
  have hlo_mem := Finset.min'_mem (R.image fun p : Point3 => p i) (h.red_nonempty.image _)
  have hhi_mem := Finset.max'_mem (R.image fun p : Point3 => p i) (h.red_nonempty.image _)
  obtain ⟨r₁, hr₁, hr₁_eq⟩ := Finset.mem_image.mp hlo_mem
  obtain ⟨r₂, hr₂, hr₂_eq⟩ := Finset.mem_image.mp hhi_mem
  have hne₁ : b ≠ r₁ := fun heq =>
    h.blue_disjoint_minBox b hb (heq ▸ mem_minEnclosingBox_of_mem h.red_nonempty hr₁)
  have hne₂ : b ≠ r₂ := fun heq =>
    h.blue_disjoint_minBox b hb (heq ▸ mem_minEnclosingBox_of_mem h.red_nonempty hr₂)
  rw [← hr₁_eq, ← hr₂_eq]
  have hgp := isGeneralPosition_iff.mp h.general_position
  exact ⟨hgp b (Finset.mem_union_right R hb) r₁ (Finset.mem_union_left B hr₁) hne₁ i,
    hgp b (Finset.mem_union_right R hb) r₂ (Finset.mem_union_left B hr₂) hne₂ i⟩

/-- Under `StandingHyps`, any blue point in `openHalfPrism S_min f` lies strictly inside the
other two coordinate intervals of `S_min`. -/
theorem strict_of_mem_openHalfPrism {R B : Finset Point3} (h : StandingHyps R B)
    {f : Face} {b : Point3} (hb : b ∈ B)
    (hbp : b ∈ openHalfPrism (minEnclosingBox R h.red_nonempty) f) :
    ∀ j : Fin 3, j ≠ f.axis →
      (minEnclosingBox R h.red_nonempty).lower j < b j ∧
        b j < (minEnclosingBox R h.red_nonempty).upper j := by
  intro j hj
  have hle := (mem_openHalfPrism_iff.mp hbp).2 j hj
  have hne := blue_coord_ne_minEnclosingBox h hb j
  exact ⟨lt_of_le_of_ne hle.1 hne.1.symm, lt_of_le_of_ne hle.2 hne.2⟩

/-- Under `StandingHyps`, `S_min` has strictly positive extent on every axis (since each
`openHalfPrism` contains a blue point whose coordinates on the other two axes lie strictly
between `S_min.lower` and `S_min.upper`). -/
theorem minEnclosingBox_lower_lt_upper {R B : Finset Point3} (h : StandingHyps R B) (i : Fin 3) :
    (minEnclosingBox R h.red_nonempty).lower i < (minEnclosingBox R h.red_nonempty).upper i := by
  let f : Face := if i = 0 then .front else .right
  have hf_ne : i ≠ f.axis := by
    fin_cases i <;> decide
  obtain ⟨b, hbB, hbp⟩ := hasFiniteMaxBox_iff.mp h.finite_maxBox f
  have hstr := strict_of_mem_openHalfPrism h hbB hbp i hf_ne
  exact hstr.1.trans hstr.2

/-- `S_max` strictly contains `S_min` on every coordinate axis (`main.tex:140`). -/
theorem minEnclosingBox_lt_maxEnclosingBox (R B : Finset Point3) (hR : R.Nonempty)
    (hfin : HasFiniteMaxBox R B hR) (i : Fin 3) :
    (maxEnclosingBox R B hR hfin).lower i < (minEnclosingBox R hR).lower i ∧
      (minEnclosingBox R hR).upper i < (maxEnclosingBox R B hR hfin).upper i := by
  rw [maxEnclosingBox_lower, maxEnclosingBox_upper]
  let fLo : Face := Face.toAxisBool.symm (i, false)
  let fHi : Face := Face.toAxisBool.symm (i, true)
  have hLo_mem := Finset.max'_mem ((facePrismBlue R B hR fLo).image fun p : Point3 => p i)
    ((facePrismBlue_nonempty R B hR hfin fLo).image _)
  have hHi_mem := Finset.min'_mem ((facePrismBlue R B hR fHi).image fun p : Point3 => p i)
    ((facePrismBlue_nonempty R B hR hfin fHi).image _)
  obtain ⟨pLo, hpLo, hpLo_eq⟩ := Finset.mem_image.mp hLo_mem
  obtain ⟨pHi, hpHi, hpHi_eq⟩ := Finset.mem_image.mp hHi_mem
  have hpLo' := (mem_openHalfPrism_iff.mp (mem_facePrismBlue_iff.mp hpLo).2).1
  have hpHi' := (mem_openHalfPrism_iff.mp (mem_facePrismBlue_iff.mp hpHi).2).1
  have haxLo : fLo.axis = i := by simp [fLo]
  have hisLo : fLo.isUpper = false := by simp [fLo]
  have haxHi : fHi.axis = i := by simp [fHi]
  have hisHi : fHi.isUpper = true := by simp [fHi]
  simp only [mem_halfspace_iff, haxLo, hisLo, Bool.false_eq_true, ↓reduceIte] at hpLo'
  simp only [mem_halfspace_iff, haxHi, hisHi, ↓reduceIte] at hpHi'
  rw [← hpLo_eq, ← hpHi_eq]
  exact ⟨hpLo', hpHi'⟩

/-- `S_min ≤ S_max`. -/
theorem minEnclosingBox_le_maxEnclosingBox (R B : Finset Point3) (hR : R.Nonempty)
    (hfin : HasFiniteMaxBox R B hR) :
    minEnclosingBox R hR ≤ maxEnclosingBox R B hR hfin := by
  rw [AxisBox.le_iff]
  intro i
  have h := minEnclosingBox_lt_maxEnclosingBox R B hR hfin i
  exact ⟨h.1.le, h.2.le⟩

/-- Side regions contain no blue points (`main.tex:162`). -/
theorem openSideRegion_disjoint_blue (R B : Finset Point3) (hR : R.Nonempty)
    (hfin : HasFiniteMaxBox R B hR) {r : Region26} (hr : r.isSide) {b : Point3} (hb : b ∈ B) :
    b ∉ Region26.regionSet (minEnclosingBox R hR) (maxEnclosingBox R B hR hfin) r := by
  intro hmem
  obtain ⟨hbInt, hbZone⟩ := Region26.mem_regionSet_iff.mp hmem
  have hcard : (Finset.univ.filter fun i : Fin 3 => r.sign i ≠ .mid).card = 1 := hr
  obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcard
  have hi_mem : i ∈ Finset.univ.filter (fun j : Fin 3 => r.sign j ≠ .mid) := by
    rw [hi_eq]; exact Finset.mem_singleton_self i
  have hi_ne : r.sign i ≠ .mid := (Finset.mem_filter.mp hi_mem).2
  have hother : ∀ j : Fin 3, j ≠ i → r.sign j = .mid := by
    intro j hj
    by_contra hne
    have hj_mem : j ∈ Finset.univ.filter (fun k : Fin 3 => r.sign k ≠ .mid) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    rw [hi_eq, Finset.mem_singleton] at hj_mem
    exact hj hj_mem
  have hzone := Region26.mem_zone_iff.mp hbZone
  have hint := AxisBox.mem_interior_iff.mp hbInt i
  cases hs : r.sign i with
  | mid => exact hi_ne hs
  | neg =>
    let f : Face := Face.toAxisBool.symm (i, false)
    have hax : f.axis = i := by simp [f]
    have his : f.isUpper = false := by simp [f]
    have hbp : b ∈ openHalfPrism (minEnclosingBox R hR) f := by
      rw [mem_openHalfPrism_iff]
      refine ⟨?_, ?_⟩
      · rw [mem_halfspace_iff, hax, his]
        simpa [hs, Region26.coordInSign_neg] using hzone i
      · intro j hj
        rw [hax] at hj
        have hjm := hother j hj
        simpa [hjm, Region26.coordInSign_mid] using hzone j
    have hbF : b ∈ facePrismBlue R B hR f := mem_facePrismBlue_iff.mpr ⟨hb, hbp⟩
    have hle : b i ≤ (maxEnclosingBox R B hR hfin).lower i := by
      rw [maxEnclosingBox_lower]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun p : Point3 => p i) hbF)
    linarith [hint.1]
  | pos =>
    let f : Face := Face.toAxisBool.symm (i, true)
    have hax : f.axis = i := by simp [f]
    have his : f.isUpper = true := by simp [f]
    have hbp : b ∈ openHalfPrism (minEnclosingBox R hR) f := by
      rw [mem_openHalfPrism_iff]
      refine ⟨?_, ?_⟩
      · rw [mem_halfspace_iff, hax, his]
        simpa [hs, Region26.coordInSign_pos] using hzone i
      · intro j hj
        rw [hax] at hj
        have hjm := hother j hj
        simpa [hjm, Region26.coordInSign_mid] using hzone j
    have hbF : b ∈ facePrismBlue R B hR f := mem_facePrismBlue_iff.mpr ⟨hb, hbp⟩
    have hle : (maxEnclosingBox R B hR hfin).upper i ≤ b i := by
      rw [maxEnclosingBox_upper]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun p : Point3 => p i) hbF)
    linarith [hint.2]

/-- Under `StandingHyps`, every separating box satisfies `S_min ≤ S ≤ S_max`
(`main.tex:139-140`). -/
theorem le_maxEnclosingBox_of_isSeparatingBox {R B : Finset Point3} (h : StandingHyps R B)
    {S : AxisBox} (hS : IsSeparatingBox R B h.red_nonempty S) :
    S ≤ maxEnclosingBox R B h.red_nonempty h.finite_maxBox := by
  have hminS := minEnclosingBox_le_of_isSeparatingBox hS
  rw [AxisBox.le_iff]
  intro i
  rw [maxEnclosingBox_lower, maxEnclosingBox_upper]
  constructor
  · let f : Face := Face.toAxisBool.symm (i, false)
    have hmem := Finset.max'_mem
      ((facePrismBlue R B h.red_nonempty f).image fun p : Point3 => p i)
      ((facePrismBlue_nonempty R B h.red_nonempty h.finite_maxBox f).image _)
    obtain ⟨b, hbF, hb_eq⟩ := Finset.mem_image.mp hmem
    obtain ⟨hbB, hbp⟩ := mem_facePrismBlue_iff.mp hbF
    rw [← hb_eq]
    by_contra hlt
    push Not at hlt
    have hax : f.axis = i := by simp [f]
    have his : f.isUpper = false := by simp [f]
    have hbi_lt : b i < (minEnclosingBox R h.red_nonempty).lower i := by
      have hp := (mem_openHalfPrism_iff.mp hbp).1
      rw [mem_halfspace_iff, hax, his] at hp
      simpa using hp
    have hb_in : b ∈ S.interior := by
      rw [AxisBox.mem_interior_iff]
      intro j
      by_cases hji : j = i
      · subst hji
        exact ⟨hlt, hbi_lt.trans_le (((minEnclosingBox R h.red_nonempty).hle j).trans
          ((AxisBox.le_iff.mp hminS j).2))⟩
      · have hstrict := strict_of_mem_openHalfPrism h hbB hbp j (by rw [hax]; exact hji)
        exact ⟨((AxisBox.le_iff.mp hminS j).1).trans_lt hstrict.1,
          hstrict.2.trans_le ((AxisBox.le_iff.mp hminS j).2)⟩
    exact h.blue_disjoint_minBox b hbB ((isSeparatingBox_iff.mp hS).2 b hbB hb_in)
  · let f : Face := Face.toAxisBool.symm (i, true)
    have hmem := Finset.min'_mem
      ((facePrismBlue R B h.red_nonempty f).image fun p : Point3 => p i)
      ((facePrismBlue_nonempty R B h.red_nonempty h.finite_maxBox f).image _)
    obtain ⟨b, hbF, hb_eq⟩ := Finset.mem_image.mp hmem
    obtain ⟨hbB, hbp⟩ := mem_facePrismBlue_iff.mp hbF
    rw [← hb_eq]
    by_contra hlt
    push Not at hlt
    have hax : f.axis = i := by simp [f]
    have his : f.isUpper = true := by simp [f]
    have hbi_gt : (minEnclosingBox R h.red_nonempty).upper i < b i := by
      have hp := (mem_openHalfPrism_iff.mp hbp).1
      rw [mem_halfspace_iff, hax, his] at hp
      simpa using hp
    have hb_in : b ∈ S.interior := by
      rw [AxisBox.mem_interior_iff]
      intro j
      by_cases hji : j = i
      · subst hji
        exact ⟨(((AxisBox.le_iff.mp hminS j).1).trans
          ((minEnclosingBox R h.red_nonempty).hle j)).trans_lt hbi_gt, hlt⟩
      · have hstrict := strict_of_mem_openHalfPrism h hbB hbp j (by rw [hax]; exact hji)
        exact ⟨((AxisBox.le_iff.mp hminS j).1).trans_lt hstrict.1,
          hstrict.2.trans_le ((AxisBox.le_iff.mp hminS j).2)⟩
    exact h.blue_disjoint_minBox b hbB ((isSeparatingBox_iff.mp hS).2 b hbB hb_in)

/-! ### Exact 26-Region Partition (`main.tex:141-151`) -/

/-- There are exactly 26 non-central regions around `S_min`. -/
theorem card_region26 : Fintype.card Region26 = 26 := by decide

/-- Exactly 6 of the 26 regions are side regions (`main.tex:148`). -/
theorem card_sideRegions : (Finset.univ.filter Region26.isSide).card = 6 := by decide

/-- Exactly 12 of the 26 regions are edge regions (`main.tex:150`). -/
theorem card_edgeRegions : (Finset.univ.filter Region26.isEdge).card = 12 := by decide

/-- Exactly 8 of the 26 regions are corner regions (`main.tex:145`). -/
theorem card_cornerRegions : (Finset.univ.filter Region26.isCorner).card = 8 := by decide

/-- Every region of `Region26` is a side, edge, or corner region. -/
theorem region26_trichotomy (r : Region26) : r.isSide ∨ r.isEdge ∨ r.isCorner := by
  have hpos : 0 < r.nonMidCount := by
    rw [Region26.nonMidCount_eq, Finset.card_pos]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply r.ne_mid
    funext i
    by_contra hne
    have : i ∈ Finset.univ.filter (fun j : Fin 3 => r.sign j ≠ .mid) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hemp] at this
    exact Finset.notMem_empty i this
  have hle : r.nonMidCount ≤ 3 :=
    (Finset.card_filter_le _ _).trans (by simp)
  simp only [Region26.isSide_iff, Region26.isEdge_iff, Region26.isCorner_iff]
  omega

/-- Distinct regions in `Region26` have disjoint unbounded zones (and hence disjoint bounded
regions in `S_max`). -/
theorem region26_zones_disjoint (Smin : AxisBox) {r₁ r₂ : Region26} (hne : r₁ ≠ r₂) :
    Disjoint (Region26.zone Smin r₁) (Region26.zone Smin r₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  apply hne
  have hsign : r₁.sign = r₂.sign := by
    funext i
    have h1 := Region26.mem_zone_iff.mp hp₁ i
    have h2 := Region26.mem_zone_iff.mp hp₂ i
    have hle := Smin.hle i
    cases hs₁ : r₁.sign i <;> cases hs₂ : r₂.sign i
    · rfl
    · simp only [hs₁, Region26.coordInSign_neg] at h1
      simp only [hs₂, Region26.coordInSign_mid] at h2
      linarith
    · simp only [hs₁, Region26.coordInSign_neg] at h1
      simp only [hs₂, Region26.coordInSign_pos] at h2
      linarith
    · simp only [hs₁, Region26.coordInSign_mid] at h1
      simp only [hs₂, Region26.coordInSign_neg] at h2
      linarith
    · rfl
    · simp only [hs₁, Region26.coordInSign_mid] at h1
      simp only [hs₂, Region26.coordInSign_pos] at h2
      linarith
    · simp only [hs₁, Region26.coordInSign_pos] at h1
      simp only [hs₂, Region26.coordInSign_neg] at h2
      linarith
    · simp only [hs₁, Region26.coordInSign_pos] at h1
      simp only [hs₂, Region26.coordInSign_mid] at h2
      linarith
    · rfl
  cases r₁; cases r₂
  simp_all

/-- `interior(S_max) \ S_min` is partitioned into the 26 regions (`main.tex:141-151`). -/
theorem region26_partition_sdiff (Smin Smax : AxisBox) :
    Smax.interior \ (Smin : Set Point3) =
      ⋃ r : Region26, Region26.regionSet Smin Smax r := by
  ext p
  simp only [Set.mem_sdiff, Set.mem_iUnion, Region26.mem_regionSet_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨hpInt, hpNotMin⟩
    classical
    let s : Fin 3 → SideSign := fun i =>
      if p i < Smin.lower i then .neg
      else if Smin.upper i < p i then .pos
      else .mid
    have hs_ne : s ≠ fun _ => .mid := by
      intro hEq
      apply hpNotMin
      rw [AxisBox.mem_iff]
      intro i
      have hi : s i = .mid := congr_fun hEq i
      simp only [s] at hi
      split_ifs at hi with h1 h2
      exact ⟨not_lt.mp h1, not_lt.mp h2⟩
    refine ⟨⟨s, hs_ne⟩, hpInt, ?_⟩
    rw [Region26.mem_zone_iff]
    intro i
    change Region26.coordInSign (Smin.lower i) (Smin.upper i) (p i) (s i)
    simp only [s]
    split_ifs with h1 h2
    · exact (Region26.coordInSign_neg _ _ _).mpr h1
    · exact (Region26.coordInSign_pos _ _ _).mpr h2
    · exact (Region26.coordInSign_mid _ _ _).mpr ⟨not_lt.mp h1, not_lt.mp h2⟩
  · rintro ⟨r, hpInt, hpZone⟩
    refine ⟨hpInt, ?_⟩
    intro hpMin
    apply r.ne_mid
    funext i
    have h1 := Region26.mem_zone_iff.mp hpZone i
    have h2 := AxisBox.mem_iff.mp hpMin i
    cases hs : r.sign i
    · simp only [hs, Region26.coordInSign_neg] at h1; linarith
    · rfl
    · simp only [hs, Region26.coordInSign_pos] at h1; linarith

/-! ### Candidate Box Characterization and MBSB Existence (`main.tex:165-166`) -/

/-- Extending face `f` of `S` outward by `ε ≥ 0`. -/
def extendFace (S : AxisBox) (f : Face) (ε : ℝ) (hε : 0 ≤ ε) : AxisBox :=
  S.withFace f (if f.isUpper then S.faceCoord f + ε else S.faceCoord f - ε) <| by
    cases hu : f.isUpper <;>
      simp only [AxisBox.faceCoord_eq_ite, hu, Bool.false_eq_true, ↓reduceIte]
    · linarith [S.hle f.axis]
    · linarith [S.hle f.axis]

private theorem extendFace_faceCoord_self (S : AxisBox) (f : Face) (ε : ℝ) (hε : 0 ≤ ε) :
    (extendFace S f ε hε).faceCoord f =
      if f.isUpper then S.faceCoord f + ε else S.faceCoord f - ε :=
  AxisBox.withFace_faceCoord_self S f _ _

private theorem extendFace_faceCoord_ne (S : AxisBox) (f g : Face) (ε : ℝ) (hε : 0 ≤ ε)
    (hfg : g ≠ f) : (extendFace S f ε hε).faceCoord g = S.faceCoord g :=
  AxisBox.withFace_faceCoord_ne S f g _ _ hfg

private theorem faceCoord_eq_lower (S : AxisBox) (i : Fin 3) :
    S.faceCoord (Face.toAxisBool.symm (i, false)) = S.lower i := by
  fin_cases i <;> rfl

private theorem faceCoord_eq_upper (S : AxisBox) (i : Fin 3) :
    S.faceCoord (Face.toAxisBool.symm (i, true)) = S.upper i := by
  fin_cases i <;> rfl

private theorem extendFace_lower (S : AxisBox) (f : Face) (ε : ℝ) (hε : 0 ≤ ε) (i : Fin 3) :
    (extendFace S f ε hε).lower i =
      if ¬f.isUpper ∧ i = f.axis then S.lower i - ε else S.lower i := by
  rw [← faceCoord_eq_lower]
  let g := Face.toAxisBool.symm (i, false)
  by_cases hgf : g = f
  · subst hgf
    have hu : g.isUpper = false := by simp [g]
    have hax : g.axis = i := by simp [g]
    rw [extendFace_faceCoord_self, faceCoord_eq_lower]
    simp [hu, hax]
  · rw [extendFace_faceCoord_ne _ _ _ _ _ hgf, faceCoord_eq_lower]
    have hnot : ¬ (¬f.isUpper ∧ i = f.axis) := by
      rintro ⟨hu, hax⟩
      apply hgf
      exact Face.ext_axis_isUpper (by simp [g, hax]) (by simp [g, hu])
    simp only [hnot, ↓reduceIte]

private theorem extendFace_upper (S : AxisBox) (f : Face) (ε : ℝ) (hε : 0 ≤ ε) (i : Fin 3) :
    (extendFace S f ε hε).upper i =
      if f.isUpper ∧ i = f.axis then S.upper i + ε else S.upper i := by
  rw [← faceCoord_eq_upper]
  let g := Face.toAxisBool.symm (i, true)
  by_cases hgf : g = f
  · subst hgf
    have hu : g.isUpper = true := by simp [g]
    have hax : g.axis = i := by simp [g]
    rw [extendFace_faceCoord_self, faceCoord_eq_upper]
    simp [hu, hax]
  · rw [extendFace_faceCoord_ne _ _ _ _ _ hgf, faceCoord_eq_upper]
    have hnot : ¬ (f.isUpper ∧ i = f.axis) := by
      rintro ⟨hu, hax⟩
      apply hgf
      exact Face.ext_axis_isUpper (by simp [g, hax]) (by simp [g, hu])
    simp only [hnot, ↓reduceIte]

theorem le_extendFace (S : AxisBox) (f : Face) (ε : ℝ) (hε : 0 ≤ ε) :
    S ≤ extendFace S f ε hε := by
  rw [AxisBox.le_iff]
  intro i
  rw [extendFace_lower, extendFace_upper]
  split_ifs <;> constructor <;> linarith

/-- A separating box (with blue points outside `S_min`) is a candidate box iff extending any face
outward by any `ε > 0` ceases to be a separating box (`main.tex:165-166`). -/
theorem isCandidateBox_iff_maximal_extension {R B : Finset Point3} {hR : R.Nonempty}
    (hdisj : ∀ b ∈ B, b ∉ minEnclosingBox R hR) {S : AxisBox} :
    IsCandidateBox R B hR S ↔
      IsSeparatingBox R B hR S ∧
        ∀ (f : Face) (ε : ℝ) (hε : 0 < ε),
          ¬ IsSeparatingBox R B hR (extendFace S f ε hε.le) := by
  rw [isCandidateBox_iff]
  constructor
  · rintro ⟨hSep, hPos, hSup⟩
    refine ⟨hSep, fun f ε hε hExt => ?_⟩
    obtain ⟨p, hpB, hpSup⟩ := hSup f
    obtain ⟨hpEq, hpMid⟩ := supportsFace_iff.mp hpSup
    have hpInt : p ∈ (extendFace S f ε hε.le).interior := by
      rw [AxisBox.mem_interior_iff]
      intro j
      rw [extendFace_lower, extendFace_upper]
      by_cases hj : j = f.axis
      · subst hj
        cases hu : f.isUpper
        · simp only [Bool.false_eq_true, not_false_eq_true, and_self, ↓reduceIte, false_and]
          rw [AxisBox.faceCoord_of_not_isUpper hu] at hpEq
          exact ⟨by linarith, by rw [hpEq]; exact hPos f.axis⟩
        · simp only [not_true_eq_false, false_and, ↓reduceIte, and_self]
          rw [AxisBox.faceCoord_of_isUpper hu] at hpEq
          exact ⟨by rw [hpEq]; exact hPos f.axis, by linarith⟩
      · simp only [hj, and_false, ↓reduceIte]
        exact hpMid j hj
    exact hdisj p hpB ((isSeparatingBox_iff.mp hExt).2 p hpB hpInt)
  · rintro ⟨hSep, hMax⟩
    have hPos : ∀ i : Fin 3, S.lower i < S.upper i := by
      intro i
      by_contra hnot
      have heq : S.lower i = S.upper i := le_antisymm (S.hle i) (not_lt.mp hnot)
      let f : Face := Face.toAxisBool.symm (i, false)
      have hax : f.axis = i := by simp [f]
      have hu : f.isUpper = false := by simp [f]
      classical
      let G : Finset ℝ := (B.filter (fun b => b i < S.lower i)).image (fun b => S.lower i - b i)
      obtain ⟨ε, hεpos, hεle⟩ : ∃ ε > 0, ∀ b ∈ B, b i < S.lower i → ε ≤ S.lower i - b i := by
        by_cases hG : G.Nonempty
        · refine ⟨G.min' hG, ?_, ?_⟩
          · obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp (Finset.min'_mem G hG)
            have hlt := (Finset.mem_filter.mp hb).2
            linarith
          · intro b hbB hlt
            exact Finset.min'_le G _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hbB, hlt⟩))
        · refine ⟨1, zero_lt_one, fun b hbB hlt => ?_⟩
          exfalso
          exact hG ⟨S.lower i - b i, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hbB, hlt⟩)⟩
      apply hMax f ε hεpos
      rw [isSeparatingBox_iff]
      refine ⟨fun r hr => AxisBox.le_iff_subset.mp (le_extendFace S f ε hεpos.le)
          ((isSeparatingBox_iff.mp hSep).1 r hr), fun b hbB hbInt => ?_⟩
      have hi := AxisBox.mem_interior_iff.mp hbInt i
      rw [extendFace_lower, extendFace_upper] at hi
      simp only [hu, hax, Bool.false_eq_true, not_false_eq_true, and_self, ↓reduceIte,
        false_and] at hi
      rw [← heq] at hi
      have hgap := hεle b hbB hi.2
      linarith [hi.1]
    refine ⟨hSep, hPos, fun f => ?_⟩
    by_contra hno
    push Not at hno
    classical
    let bad : Finset Point3 := B.filter fun b =>
      (∀ j : Fin 3, j ≠ f.axis → S.lower j < b j ∧ b j < S.upper j) ∧
        if f.isUpper then S.upper f.axis < b f.axis else b f.axis < S.lower f.axis
    let gap : Point3 → ℝ := fun b =>
      if f.isUpper then b f.axis - S.upper f.axis else S.lower f.axis - b f.axis
    obtain ⟨ε, hεpos, hεle⟩ : ∃ ε > 0, ∀ b ∈ bad, ε ≤ gap b := by
      by_cases hne : bad.Nonempty
      · refine ⟨(bad.image gap).min' (hne.image _), ?_, ?_⟩
        · obtain ⟨b, hb, hbeq⟩ :=
            Finset.mem_image.mp (Finset.min'_mem (bad.image gap) (hne.image _))
          have hb2 := (Finset.mem_filter.mp hb).2.2
          rw [← hbeq]
          dsimp only [gap]
          split_ifs at hb2 ⊢ <;> linarith
        · intro b hb
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem gap hb)
      · exact ⟨1, zero_lt_one, fun b hb => absurd ⟨b, hb⟩ hne⟩
    apply hMax f ε hεpos
    rw [isSeparatingBox_iff]
    refine ⟨fun r hr => AxisBox.le_iff_subset.mp (le_extendFace S f ε hεpos.le)
        ((isSeparatingBox_iff.mp hSep).1 r hr), fun b hbB hbInt => ?_⟩
    have hmid : ∀ j : Fin 3, j ≠ f.axis → S.lower j < b j ∧ b j < S.upper j := by
      intro j hj
      have hbj := AxisBox.mem_interior_iff.mp hbInt j
      rw [extendFace_lower, extendFace_upper] at hbj
      simpa [hj] using hbj
    have hax := AxisBox.mem_interior_iff.mp hbInt f.axis
    rw [extendFace_lower, extendFace_upper] at hax
    by_cases hInS : b ∈ S.interior
    · exact (isSeparatingBox_iff.mp hSep).2 b hbB hInS
    · exfalso
      have hnot_eq : b f.axis ≠ S.faceCoord f := fun heq =>
        hno b hbB (supportsFace_iff.mpr ⟨heq, hmid⟩)
      cases hu : f.isUpper
      · simp only [hu, Bool.false_eq_true, not_false_eq_true, and_self, ↓reduceIte,
          false_and] at hax
        rw [AxisBox.faceCoord_of_not_isUpper hu] at hnot_eq
        have hlt : b f.axis < S.lower f.axis := by
          by_contra hge
          push Not at hge
          have hgt : S.lower f.axis < b f.axis := lt_of_le_of_ne hge hnot_eq.symm
          apply hInS
          rw [AxisBox.mem_interior_iff]
          intro j
          by_cases hj : j = f.axis
          · subst hj; exact ⟨hgt, hax.2⟩
          · exact hmid j hj
        have hbad : b ∈ bad := Finset.mem_filter.mpr ⟨hbB, hmid, by simpa [hu] using hlt⟩
        have hle := hεle b hbad
        simp only [gap, hu, Bool.false_eq_true, ↓reduceIte] at hle
        linarith [hax.1]
      · simp only [hu, not_true_eq_false, false_and, ↓reduceIte, and_self] at hax
        rw [AxisBox.faceCoord_of_isUpper hu] at hnot_eq
        have hgt : S.upper f.axis < b f.axis := by
          by_contra hle
          push Not at hle
          have hlt : b f.axis < S.upper f.axis := lt_of_le_of_ne hle hnot_eq
          apply hInS
          rw [AxisBox.mem_interior_iff]
          intro j
          by_cases hj : j = f.axis
          · subst hj; exact ⟨hax.1, hlt⟩
          · exact hmid j hj
        have hbad : b ∈ bad := Finset.mem_filter.mpr ⟨hbB, hmid, by simpa [hu] using hgt⟩
        have hle := hεle b hbad
        simp only [gap, hu, ↓reduceIte] at hle
        linarith [hax.2]

/-- Push a single face `f` of a separating box `S` outward to the nearest blocking blue point. -/
private theorem exists_extend_to_support {R B : Finset Point3} (h : StandingHyps R B)
    {S : AxisBox} (hSep : IsSeparatingBox R B h.red_nonempty S) (f : Face) :
    ∃ S' : AxisBox, S ≤ S' ∧ IsSeparatingBox R B h.red_nonempty S' ∧
      (∃ p ∈ B, SupportsFace S' f p) ∧
      (∀ g : Face, g ≠ f → ∀ p, SupportsFace S g p → SupportsFace S' g p) := by
  classical
  have hminS := minEnclosingBox_le_of_isSeparatingBox hSep
  let slab : Finset Point3 := B.filter fun b =>
    (∀ j : Fin 3, j ≠ f.axis → S.lower j < b j ∧ b j < S.upper j) ∧
      if f.isUpper then S.upper f.axis ≤ b f.axis else b f.axis ≤ S.lower f.axis
  have hslab_ne : slab.Nonempty := by
    obtain ⟨b, hbB, hbp⟩ := hasFiniteMaxBox_iff.mp h.finite_maxBox f
    refine ⟨b, Finset.mem_filter.mpr ⟨hbB, ?_, ?_⟩⟩
    · intro j hj
      have hstr := strict_of_mem_openHalfPrism h hbB hbp j hj
      exact ⟨((AxisBox.le_iff.mp hminS j).1).trans_lt hstr.1,
        hstr.2.trans_le ((AxisBox.le_iff.mp hminS j).2)⟩
    · have hSmax := le_maxEnclosingBox_of_isSeparatingBox h hSep
      have hbF : b ∈ facePrismBlue R B h.red_nonempty f := mem_facePrismBlue_iff.mpr ⟨hbB, hbp⟩
      cases hu : f.isUpper
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfEq : f = Face.toAxisBool.symm (f.axis, false) :=
          Face.ext_axis_isUpper (by simp) (by simp [hu])
        have hle1 : b f.axis ≤
            (maxEnclosingBox R B h.red_nonempty h.finite_maxBox).lower f.axis := by
          rw [maxEnclosingBox_lower]
          exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun p : Point3 => p f.axis)
            (hfEq ▸ hbF))
        exact hle1.trans (AxisBox.le_iff.mp hSmax f.axis).1
      · simp only [↓reduceIte]
        have hfEq : f = Face.toAxisBool.symm (f.axis, true) :=
          Face.ext_axis_isUpper (by simp) (by simp [hu])
        have hle1 : (maxEnclosingBox R B h.red_nonempty h.finite_maxBox).upper f.axis ≤
            b f.axis := by
          rw [maxEnclosingBox_upper]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun p : Point3 => p f.axis)
            (hfEq ▸ hbF))
        exact ((AxisBox.le_iff.mp hSmax f.axis).2).trans hle1
  let t : ℝ := if f.isUpper then
      (slab.image fun p : Point3 => p f.axis).min' (hslab_ne.image _)
    else
      (slab.image fun p : Point3 => p f.axis).max' (hslab_ne.image _)
  have ht_ext : if f.isUpper then S.upper f.axis ≤ t else t ≤ S.lower f.axis := by
    cases hu : f.isUpper
    · simp only [t, hu, Bool.false_eq_true, ↓reduceIte]
      exact Finset.max'_le _ _ _ fun y hy => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        simpa [hu] using (Finset.mem_filter.mp hb).2.2
    · simp only [t, hu, ↓reduceIte]
      exact Finset.le_min' _ _ _ fun y hy => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        simpa [hu] using (Finset.mem_filter.mp hb).2.2
  have hε : 0 ≤ if f.isUpper then t - S.faceCoord f else S.faceCoord f - t := by
    cases hu : f.isUpper <;>
      simp only [AxisBox.faceCoord_eq_ite, hu, Bool.false_eq_true, ↓reduceIte] at ht_ext ⊢ <;>
      linarith
  let S' := extendFace S f (if f.isUpper then t - S.faceCoord f else S.faceCoord f - t) hε
  have hS'_self : S'.faceCoord f = t := by
    rw [extendFace_faceCoord_self]
    cases hu : f.isUpper <;> simp
  have hS'_ne : ∀ g : Face, g ≠ f → S'.faceCoord g = S.faceCoord g :=
    fun g hgf => extendFace_faceCoord_ne S f g _ hε hgf
  have hS'_other : ∀ j : Fin 3, j ≠ f.axis → S'.lower j = S.lower j ∧ S'.upper j = S.upper j := by
    intro j hj
    rw [extendFace_lower, extendFace_upper]
    simp [hj]
  refine ⟨S', le_extendFace S f _ hε, ?_, ?_, ?_⟩
  · -- IsSeparatingBox
    rw [isSeparatingBox_iff]
    refine ⟨fun r hr => AxisBox.le_iff_subset.mp (le_extendFace S f _ hε)
        ((isSeparatingBox_iff.mp hSep).1 r hr), fun b hbB hbInt => ?_⟩
    by_cases hInS : b ∈ S.interior
    · exact (isSeparatingBox_iff.mp hSep).2 b hbB hInS
    · exfalso
      have hmid : ∀ j : Fin 3, j ≠ f.axis → S.lower j < b j ∧ b j < S.upper j := by
        intro j hj
        have hbj := AxisBox.mem_interior_iff.mp hbInt j
        rw [(hS'_other j hj).1, (hS'_other j hj).2] at hbj
        exact hbj
      have hax := AxisBox.mem_interior_iff.mp hbInt f.axis
      cases hu : f.isUpper
      · have hS'lo : S'.lower f.axis = t := by
          simpa [AxisBox.faceCoord_of_not_isUpper hu] using hS'_self
        have hS'hi : S'.upper f.axis = S.upper f.axis := by
          rw [extendFace_upper]; simp [hu]
        rw [hS'lo, hS'hi] at hax
        have hle_lo : b f.axis ≤ S.lower f.axis := by
          by_contra hgt
          push Not at hgt
          apply hInS
          rw [AxisBox.mem_interior_iff]
          intro j
          by_cases hj : j = f.axis
          · subst hj; exact ⟨hgt, hax.2⟩
          · exact hmid j hj
        have hbslab : b ∈ slab := Finset.mem_filter.mpr ⟨hbB, hmid, by simpa [hu] using hle_lo⟩
        have hle_t : b f.axis ≤ t := by
          simp only [t, hu, Bool.false_eq_true, ↓reduceIte]
          exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun p : Point3 => p f.axis) hbslab)
        linarith [hax.1]
      · have hS'hi : S'.upper f.axis = t := by
          simpa [AxisBox.faceCoord_of_isUpper hu] using hS'_self
        have hS'lo : S'.lower f.axis = S.lower f.axis := by
          rw [extendFace_lower]; simp [hu]
        rw [hS'lo, hS'hi] at hax
        have hge_hi : S.upper f.axis ≤ b f.axis := by
          by_contra hlt
          push Not at hlt
          apply hInS
          rw [AxisBox.mem_interior_iff]
          intro j
          by_cases hj : j = f.axis
          · subst hj; exact ⟨hax.1, hlt⟩
          · exact hmid j hj
        have hbslab : b ∈ slab := Finset.mem_filter.mpr ⟨hbB, hmid, by simpa [hu] using hge_hi⟩
        have hge_t : t ≤ b f.axis := by
          simp only [t, hu, ↓reduceIte]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun p : Point3 => p f.axis) hbslab)
        linarith [hax.2]
  · -- SupportsFace S' f p
    cases hu : f.isUpper
    · have hmem := Finset.max'_mem (slab.image fun p : Point3 => p f.axis) (hslab_ne.image _)
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem
      refine ⟨p, (Finset.mem_filter.mp hp).1, supportsFace_iff.mpr ⟨?_, ?_⟩⟩
      · rw [hS'_self]; simp only [t, hu, Bool.false_eq_true, ↓reduceIte]; exact hpeq
      · intro j hj
        rw [(hS'_other j hj).1, (hS'_other j hj).2]
        exact (Finset.mem_filter.mp hp).2.1 j hj
    · have hmem := Finset.min'_mem (slab.image fun p : Point3 => p f.axis) (hslab_ne.image _)
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem
      refine ⟨p, (Finset.mem_filter.mp hp).1, supportsFace_iff.mpr ⟨?_, ?_⟩⟩
      · rw [hS'_self]; simp only [t, hu, ↓reduceIte]; exact hpeq
      · intro j hj
        rw [(hS'_other j hj).1, (hS'_other j hj).2]
        exact (Finset.mem_filter.mp hp).2.1 j hj
  · -- Preserves existing supports on g ≠ f
    intro g hgf p hpSup
    obtain ⟨hpEq, hpMid⟩ := supportsFace_iff.mp hpSup
    rw [supportsFace_iff]
    refine ⟨by rw [hS'_ne g hgf]; exact hpEq, fun j hj => ?_⟩
    have hle := AxisBox.le_iff.mp (le_extendFace S f _ hε) j
    exact ⟨hle.1.trans_lt (hpMid j hj).1, (hpMid j hj).2.trans_le hle.2⟩

/-- Under `StandingHyps`, every separating box is contained in a candidate box. -/
theorem exists_candidateBox_ge {R B : Finset Point3} (h : StandingHyps R B)
    {S : AxisBox} (hSep : IsSeparatingBox R B h.red_nonempty S) :
    ∃ S' : AxisBox, S ≤ S' ∧ IsCandidateBox R B h.red_nonempty S' := by
  obtain ⟨S₁, h01, hSep₁, hL₁, _⟩ := exists_extend_to_support h hSep .left
  obtain ⟨S₂, h12, hSep₂, hR₂, hPres₂⟩ := exists_extend_to_support h hSep₁ .right
  obtain ⟨S₃, h23, hSep₃, hK₃, hPres₃⟩ := exists_extend_to_support h hSep₂ .back
  obtain ⟨S₄, h34, hSep₄, hF₄, hPres₄⟩ := exists_extend_to_support h hSep₃ .front
  obtain ⟨S₅, h45, hSep₅, hB₅, hPres₅⟩ := exists_extend_to_support h hSep₄ .bottom
  obtain ⟨S₆, h56, hSep₆, hT₆, hPres₆⟩ := exists_extend_to_support h hSep₅ .top
  refine ⟨S₆, h01.trans (h12.trans (h23.trans (h34.trans (h45.trans h56)))), ?_⟩
  rw [isCandidateBox_iff]
  refine ⟨hSep₆, fun i => ?_, fun f => ?_⟩
  · have hmin6 := AxisBox.le_iff.mp (minEnclosingBox_le_of_isSeparatingBox hSep₆) i
    exact hmin6.1.trans_lt ((minEnclosingBox_lower_lt_upper h i).trans_le hmin6.2)
  · cases f with
    | left =>
      obtain ⟨p, hpB, hp⟩ := hL₁
      exact ⟨p, hpB, hPres₆ .left (by decide) p <| hPres₅ .left (by decide) p <|
        hPres₄ .left (by decide) p <| hPres₃ .left (by decide) p <|
        hPres₂ .left (by decide) p hp⟩
    | right =>
      obtain ⟨p, hpB, hp⟩ := hR₂
      exact ⟨p, hpB, hPres₆ .right (by decide) p <| hPres₅ .right (by decide) p <|
        hPres₄ .right (by decide) p <| hPres₃ .right (by decide) p hp⟩
    | back =>
      obtain ⟨p, hpB, hp⟩ := hK₃
      exact ⟨p, hpB, hPres₆ .back (by decide) p <| hPres₅ .back (by decide) p <|
        hPres₄ .back (by decide) p hp⟩
    | front =>
      obtain ⟨p, hpB, hp⟩ := hF₄
      exact ⟨p, hpB, hPres₆ .front (by decide) p <| hPres₅ .front (by decide) p hp⟩
    | bottom =>
      obtain ⟨p, hpB, hp⟩ := hB₅
      exact ⟨p, hpB, hPres₆ .bottom (by decide) p hp⟩
    | top =>
      exact hT₆

/-- The set of all candidate boxes for `(R, B)` is finite (with at most `|B|⁶` boxes). -/
theorem candidateBoxes_finite (R B : Finset Point3) (hR : R.Nonempty) :
    { S : AxisBox | IsCandidateBox R B hR S }.Finite := by
  classical
  let coords : Finset (Face → ℝ) :=
    Fintype.piFinset fun f : Face => B.image fun p : Point3 => p f.axis
  refine Set.Finite.of_finite_image (f := fun S : AxisBox => fun f : Face => S.faceCoord f) ?_ ?_
  · refine coords.finite_toSet.subset ?_
    rintro _ ⟨S, hS, rfl⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro f
    obtain ⟨p, hpB, hpSup⟩ := (isCandidateBox_iff.mp hS).2.2 f
    dsimp only
    rw [← (supportsFace_iff.mp hpSup).1]
    exact Finset.mem_image_of_mem (fun q : Point3 => q f.axis) hpB
  · intro S₁ _ S₂ _ hEq
    exact AxisBox.eq_of_faceCoord_eq (congr_fun hEq)

/-- Under `StandingHyps`, there exists a candidate box that is an MBSB (`main.tex:49, 165-166`). -/
theorem exists_mbsb_candidate {R B : Finset Point3} (h : StandingHyps R B) :
    ∃ S : AxisBox, IsMBSB R B h.red_nonempty S ∧ IsCandidateBox R B h.red_nonempty S := by
  classical
  have hfin := candidateBoxes_finite R B h.red_nonempty
  let C : Finset AxisBox := hfin.toFinset
  have hC_ne : C.Nonempty := by
    obtain ⟨S₀, _, hCand₀⟩ := exists_candidateBox_ge h
      (isSeparatingBox_minEnclosingBox R B h.red_nonempty)
    exact ⟨S₀, hfin.mem_toFinset.mpr hCand₀⟩
  obtain ⟨S, hSC, hSmax⟩ := Finset.exists_max_image C AxisBox.volume hC_ne
  have hCand : IsCandidateBox R B h.red_nonempty S := hfin.mem_toFinset.mp hSC
  refine ⟨S, isMBSB_iff.mpr ⟨(isCandidateBox_iff.mp hCand).1, fun T hT => ?_⟩, hCand⟩
  obtain ⟨T', hTT', hCand'⟩ := exists_candidateBox_ge h hT
  exact (AxisBox.volume_mono hTT').trans (hSmax T' (hfin.mem_toFinset.mpr hCand'))

/-! ### Observation 1 (`obs:prelim-1`, `main.tex:184-188`) -/

/-- **Observation 1 (`obs:prelim-1`, `main.tex:184-188`)**: For any face `f`, once all four
adjacent face coordinates (`Face.Perp f g`) of a candidate box are established (and `S_min` has
positive extent along `f.axis`, as guaranteed by `StandingHyps`), the `f`-face coordinate is
uniquely determined. -/
theorem obs_prelim_1 {R B : Finset Point3} {hR : R.Nonempty}
    (hdisj : ∀ b ∈ B, b ∉ minEnclosingBox R hR) {f : Face}
    (hmin_pos : (minEnclosingBox R hR).lower f.axis < (minEnclosingBox R hR).upper f.axis)
    {S₁ S₂ : AxisBox} (h₁ : IsCandidateBox R B hR S₁) (h₂ : IsCandidateBox R B hR S₂)
    (hadj : ∀ g : Face, Face.Perp f g → S₁.faceCoord g = S₂.faceCoord g) :
    S₁.faceCoord f = S₂.faceCoord f := by
  have hother : ∀ j : Fin 3, j ≠ f.axis → S₁.lower j = S₂.lower j ∧ S₁.upper j = S₂.upper j := by
    intro j hj
    have hlo : S₁.faceCoord (Face.toAxisBool.symm (j, false)) =
        S₂.faceCoord (Face.toAxisBool.symm (j, false)) :=
      hadj _ (by simp only [Face.perp_iff, Face.axis_toAxisBool_symm]; exact hj.symm)
    have hhi : S₁.faceCoord (Face.toAxisBool.symm (j, true)) =
        S₂.faceCoord (Face.toAxisBool.symm (j, true)) :=
      hadj _ (by simp only [Face.perp_iff, Face.axis_toAxisBool_symm]; exact hj.symm)
    rw [faceCoord_eq_lower, faceCoord_eq_lower] at hlo
    rw [faceCoord_eq_upper, faceCoord_eq_upper] at hhi
    exact ⟨hlo, hhi⟩
  have hAux : ∀ {A C : AxisBox},
      IsCandidateBox R B hR A → IsCandidateBox R B hR C →
      (∀ j : Fin 3, j ≠ f.axis → A.lower j = C.lower j ∧ A.upper j = C.upper j) →
      ¬ (if f.isUpper then A.faceCoord f < C.faceCoord f else C.faceCoord f < A.faceCoord f) := by
    intro A C hA hC hEq hlt
    obtain ⟨p, hpB, hpSup⟩ := (isCandidateBox_iff.mp hA).2.2 f
    obtain ⟨hpEq, hpMid⟩ := supportsFace_iff.mp hpSup
    have hminA := AxisBox.le_iff.mp
      (minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hA).1) f.axis
    have hminC := AxisBox.le_iff.mp
      (minEnclosingBox_le_of_isSeparatingBox (isCandidateBox_iff.mp hC).1) f.axis
    have hpIntC : p ∈ C.interior := by
      rw [AxisBox.mem_interior_iff]
      intro j
      by_cases hj : j = f.axis
      · subst hj
        cases hu : f.isUpper
        · simp only [hu, Bool.false_eq_true, ↓reduceIte, AxisBox.faceCoord_eq_ite] at hlt hpEq
          rw [hpEq]
          exact ⟨hlt, by linarith [hminA.1, hmin_pos, hminC.2]⟩
        · simp only [hu, ↓reduceIte, AxisBox.faceCoord_eq_ite] at hlt hpEq
          rw [hpEq]
          exact ⟨by linarith [hminC.1, hmin_pos, hminA.2], hlt⟩
      · rw [← (hEq j hj).1, ← (hEq j hj).2]
        exact hpMid j hj
    exact hdisj p hpB ((isSeparatingBox_iff.mp (isCandidateBox_iff.mp hC).1).2 p hpB hpIntC)
  have h12 := hAux h₁ h₂ hother
  have h21 := hAux h₂ h₁ (fun j hj => ⟨(hother j hj).1.symm, (hother j hj).2.symm⟩)
  cases hu : f.isUpper <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at h12 h21 <;> linarith

/-- Helper for verifying `SupportsFace` on an explicit `AxisBox.mk6` and `mkPt`. -/
theorem supportsFace_mk6_mkPt {xL xR yK yF zB zT x y z : ℝ} {hx hy hz} {f : Face}
    (heq : (mkPt x y z) f.axis = (AxisBox.mk6 xL xR yK yF zB zT hx hy hz).faceCoord f)
    (h0 : (0 : Fin 3) ≠ f.axis → xL < x ∧ x < xR)
    (h1 : (1 : Fin 3) ≠ f.axis → yK < y ∧ y < yF)
    (h2 : (2 : Fin 3) ≠ f.axis → zB < z ∧ z < zT) :
    SupportsFace (AxisBox.mk6 xL xR yK yF zB zT hx hy hz) f (mkPt x y z) := by
  rw [supportsFace_iff]
  refine ⟨heq, fun j hj => ?_⟩
  fin_cases j
  · exact h0 hj
  · exact h1 hj
  · exact h2 hj

/-- Witness illustrating the precision needed in Observation 1 (`main.tex:187`): fixing only two
adjacent faces (top and back) does *not* uniquely determine the right support of a candidate box;
all four adjacent faces are needed (as proved in `obs_prelim_1`). -/
theorem obs_prelim_1_two_adjacent_not_unique :
    ∃ (R B : Finset Point3) (hR : R.Nonempty) (S₁ S₂ : AxisBox),
      IsCandidateBox R B hR S₁ ∧ IsCandidateBox R B hR S₂ ∧
        S₁.faceCoord .top = S₂.faceCoord .top ∧
        S₁.faceCoord .back = S₂.faceCoord .back ∧
        S₁.faceCoord .right ≠ S₂.faceCoord .right := by
  let R : Finset Point3 := {mkPt (-1) (-1) (-1), mkPt 1 1 1}
  have hR : R.Nonempty := ⟨mkPt (-1) (-1) (-1), by simp [R]⟩
  let pL := mkPt (-10) 0 0
  let pK := mkPt 0 (-10) 0
  let pF := mkPt 0 10 0
  let pT := mkPt 0 0 10
  let b1 := mkPt 5 0 (-5)
  let b2 := mkPt 2 0 (-10)
  let b3 := mkPt 10 0 0
  let b4 := mkPt 6 0 (-4)
  let B : Finset Point3 := {pL, pK, pF, pT, b1, b2, b3, b4}
  let S₁ := AxisBox.mk6 (-10) 5 (-10) 10 (-10) 10 (by norm_num) (by norm_num) (by norm_num)
  let S₂ := AxisBox.mk6 (-10) 10 (-10) 10 (-4) 10 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨R, B, hR, S₁, S₂, ?_, ?_, by rfl, by rfl, by
    change (5 : ℝ) ≠ 10; norm_num⟩
  · rw [isCandidateBox_iff]
    refine ⟨isSeparatingBox_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro r hr
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;>
        · rw [AxisBox.mem_iff]; intro i
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [S₁] <;> norm_num
    · intro b hb hbInt
      rw [AxisBox.mem_interior_iff] at hbInt
      have h0 := hbInt 0; have h1 := hbInt 1; have h2 := hbInt 2
      simp only [S₁, AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero,
        AxisBox.mk6_lower_one, AxisBox.mk6_upper_one,
        AxisBox.mk6_lower_two, AxisBox.mk6_upper_two] at h0 h1 h2
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [pL, pK, pF, pT, b1, b2, b3, b4] at h0 h1 h2 <;> linarith
    · intro i; fin_cases i <;> (dsimp [S₁]; norm_num)
    · intro f
      cases f with
      | left =>
        exact ⟨pL, by simp [B], supportsFace_mk6_mkPt (by rfl)
          (fun h => absurd rfl h) (fun _ => by norm_num) (fun _ => by norm_num)⟩
      | right =>
        exact ⟨b1, by simp [B], supportsFace_mk6_mkPt (by rfl)
          (fun h => absurd rfl h) (fun _ => by norm_num) (fun _ => by norm_num)⟩
      | back =>
        exact ⟨pK, by simp [B], supportsFace_mk6_mkPt (by rfl)
          (fun _ => by norm_num) (fun h => absurd rfl h) (fun _ => by norm_num)⟩
      | front =>
        exact ⟨pF, by simp [B], supportsFace_mk6_mkPt (by rfl)
          (fun _ => by norm_num) (fun h => absurd rfl h) (fun _ => by norm_num)⟩
      | bottom =>
        exact ⟨b2, by simp [B], supportsFace_mk6_mkPt (by rfl)
          (fun _ => by norm_num) (fun _ => by norm_num) (fun h => absurd rfl h)⟩
      | top =>
        exact ⟨pT, by simp [B], supportsFace_mk6_mkPt (by rfl)
          (fun _ => by norm_num) (fun _ => by norm_num) (fun h => absurd rfl h)⟩
  · rw [isCandidateBox_iff]
    refine ⟨isSeparatingBox_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro r hr
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;>
        · rw [AxisBox.mem_iff]; intro i
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [S₂] <;> norm_num
    · intro b hb hbInt
      rw [AxisBox.mem_interior_iff] at hbInt
      have h0 := hbInt 0; have h1 := hbInt 1; have h2 := hbInt 2
      simp only [S₂, AxisBox.mk6_lower_zero, AxisBox.mk6_upper_zero,
        AxisBox.mk6_lower_one, AxisBox.mk6_upper_one,
        AxisBox.mk6_lower_two, AxisBox.mk6_upper_two] at h0 h1 h2
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [pL, pK, pF, pT, b1, b2, b3, b4] at h0 h1 h2 <;> linarith
    · intro i; fin_cases i <;> (dsimp [S₂]; norm_num)
    · intro f
      cases f with
      | left =>
        exact ⟨pL, by simp [B], supportsFace_mk6_mkPt (by rfl)
          (fun h => absurd rfl h) (fun _ => by norm_num) (fun _ => by norm_num)⟩
      | right =>
        exact ⟨b3, by simp [B], supportsFace_mk6_mkPt (by rfl)
          (fun h => absurd rfl h) (fun _ => by norm_num) (fun _ => by norm_num)⟩
      | back =>
        exact ⟨pK, by simp [B], supportsFace_mk6_mkPt (by rfl)
          (fun _ => by norm_num) (fun h => absurd rfl h) (fun _ => by norm_num)⟩
      | front =>
        exact ⟨pF, by simp [B], supportsFace_mk6_mkPt (by rfl)
          (fun _ => by norm_num) (fun h => absurd rfl h) (fun _ => by norm_num)⟩
      | bottom =>
        exact ⟨b4, by simp [B], supportsFace_mk6_mkPt (by rfl)
          (fun _ => by norm_num) (fun _ => by norm_num) (fun h => absurd rfl h)⟩
      | top =>
        exact ⟨pT, by simp [B], supportsFace_mk6_mkPt (by rfl)
          (fun _ => by norm_num) (fun _ => by norm_num) (fun h => absurd rfl h)⟩

/-! ### Maximal Rectilinear Polyhedron `RP` and Observations 2–3 (`main.tex:176, 197-214`) -/

/-- A point `q` belongs to the maximal rectilinear polyhedron `RP` iff the hull of `S_min` and
`q` is a separating box (`main.tex:176`). -/
theorem mem_maxRectPoly_iff {R B : Finset Point3} {hR : R.Nonempty} {q : Point3} :
    q ∈ maxRectPoly R B hR ↔ IsSeparatingBox R B hR ((minEnclosingBox R hR).hull q) := by
  rw [mem_maxRectPoly_exists_iff]
  constructor
  · rintro ⟨S, hSep, hqS⟩
    have hle : (minEnclosingBox R hR).hull q ≤ S :=
      AxisBox.hull_le_of_le_of_mem (minEnclosingBox_le_of_isSeparatingBox hSep) hqS
    rw [isSeparatingBox_iff]
    exact ⟨fun r hr => AxisBox.le_iff_subset.mp (AxisBox.le_hull _ _)
        (mem_minEnclosingBox_of_mem hR hr),
      fun b hbB hbInt => (isSeparatingBox_iff.mp hSep).2 b hbB (AxisBox.interior_mono hle hbInt)⟩
  · intro hSep
    exact ⟨(minEnclosingBox R hR).hull q, hSep, AxisBox.mem_hull_self _ _⟩

/-- Coordinate domination toward `S_min` in region `r`: point `q'` is no further from `S_min` than
`q` along every non-mid axis of `r`. -/
def closerToMinBox (r : Region26) (q' q : Point3) : Prop :=
  ∀ i : Fin 3, match r.sign i with
    | .pos => q' i ≤ q i
    | .neg => q i ≤ q' i
    | .mid => True

/-- **Observation 2 (`obs:prelim-2`, `main.tex:197-200`)**: For every edge region `E`, the portion
`RP_E = RP ∩ zone(E)` has the shape of a prism with a 2D staircase base:
1. *(Prism)* Membership of `q ∈ zone(E)` in `RP` is invariant under changing the mid-axis
   coordinate within `S_min` (equivalently, `hull(S_min, q)` depends only on the two non-mid
   coordinates of `q`).
2. *(Staircase)* `RP_E` is downward-closed toward `S_min` in both non-mid coordinates. -/
theorem obs_prelim_2_prism {R B : Finset Point3} {hR : R.Nonempty}
    {E : Region26} {q q' : Point3}
    (hq : q ∈ Region26.zone (minEnclosingBox R hR) E)
    (hq' : q' ∈ Region26.zone (minEnclosingBox R hR) E)
    (hdom : closerToMinBox E q' q)
    (hqRP : q ∈ maxRectPoly R B hR) :
    q' ∈ maxRectPoly R B hR := by
  rw [mem_maxRectPoly_iff] at hqRP ⊢
  have hle : (minEnclosingBox R hR).hull q' ≤ (minEnclosingBox R hR).hull q := by
    rw [AxisBox.le_iff]
    intro i
    simp only [AxisBox.hull_lower, AxisBox.hull_upper]
    have h1 := Region26.mem_zone_iff.mp hq i
    have h2 := Region26.mem_zone_iff.mp hq' i
    have hd := hdom i
    have hbox := (minEnclosingBox R hR).hle i
    cases hs : E.sign i <;> simp only [hs] at h1 h2 hd
    · simp only [Region26.coordInSign_neg] at h1 h2
      constructor
      · exact min_le_min_left _ hd
      · rw [max_eq_left (h2.le.trans hbox), max_eq_left (h1.le.trans hbox)]
    · simp only [Region26.coordInSign_mid] at h1 h2
      rw [min_eq_left h2.1, min_eq_left h1.1, max_eq_left h2.2, max_eq_left h1.2]
      exact ⟨le_rfl, le_rfl⟩
    · simp only [Region26.coordInSign_pos] at h1 h2
      constructor
      · rw [min_eq_left (hbox.trans h2.le), min_eq_left (hbox.trans h1.le)]
      · exact max_le_max_left _ hd
  rw [isSeparatingBox_iff]
  exact ⟨fun r hr => AxisBox.le_iff_subset.mp (AxisBox.le_hull _ _)
      (mem_minEnclosingBox_of_mem hR hr),
    fun b hbB hbInt => (isSeparatingBox_iff.mp hqRP).2 b hbB (AxisBox.interior_mono hle hbInt)⟩

/-- **Observation 3 (`obs:prelim-3`, `main.tex:211-214`)**: For every corner region `C`, the
portion `RP_C = RP ∩ zone(C)` is a 3D staircase (downward-closed toward `S_min` in all three
outward coordinates). -/
theorem obs_prelim_3_staircase {R B : Finset Point3} {hR : R.Nonempty}
    {C : Region26} {q q' : Point3}
    (hq : q ∈ Region26.zone (minEnclosingBox R hR) C)
    (hq' : q' ∈ Region26.zone (minEnclosingBox R hR) C)
    (hdom : closerToMinBox C q' q)
    (hqRP : q ∈ maxRectPoly R B hR) :
    q' ∈ maxRectPoly R B hR :=
  obs_prelim_2_prism hq hq' hdom hqRP

/-- A 2D staircase corner `(x, y)` of a finite planar point set `P ⊂ ℝ²` is supported by one point
at `x` with smaller second coordinate and one point at `y` with smaller first coordinate, with no
point of `P` strictly smaller in both coordinates. -/
def IsStaircase2DCorner (P : Finset (ℝ × ℝ)) (c : ℝ × ℝ) : Prop :=
  (∃ p ∈ P, p.1 = c.1 ∧ p.2 < c.2) ∧
    (∃ q ∈ P, q.1 < c.1 ∧ q.2 = c.2) ∧
    ∀ r ∈ P, ¬ (r.1 < c.1 ∧ r.2 < c.2)

theorem isStaircase2DCorner_iff {P : Finset (ℝ × ℝ)} {c : ℝ × ℝ} :
    IsStaircase2DCorner P c ↔
      (∃ p ∈ P, p.1 = c.1 ∧ p.2 < c.2) ∧
        (∃ q ∈ P, q.1 < c.1 ∧ q.2 = c.2) ∧
        ∀ r ∈ P, ¬ (r.1 < c.1 ∧ r.2 < c.2) := by
  rfl

/-- **Staircase complexity (supporting Observation 2, `main.tex:197-200`)**: A finite set `P` of
points in `ℝ²` determines at most `|P|` 2D staircase corners (each corner's first coordinate
uniquely determines its second coordinate and comes from `P`). -/
theorem staircase2D_corners_card_le (P : Finset (ℝ × ℝ)) :
    ∀ S : Finset (ℝ × ℝ), (∀ c ∈ S, IsStaircase2DCorner P c) → S.card ≤ P.card := by
  intro S hS
  have hinj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) := by
    intro c₁ hc₁ c₂ hc₂ hfst
    obtain ⟨_, ⟨q₁, hq₁P, hq₁1, hq₁2⟩, hno₁⟩ := hS c₁ hc₁
    obtain ⟨_, ⟨q₂, hq₂P, hq₂1, hq₂2⟩, hno₂⟩ := hS c₂ hc₂
    ext
    · exact hfst
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hno₂ q₁ hq₁P ⟨hfst ▸ hq₁1, hq₁2.symm ▸ hlt⟩
      · exact hno₁ q₂ hq₂P ⟨hfst.symm ▸ hq₂1, hq₂2.symm ▸ hgt⟩
  have hsub : S.image Prod.fst ⊆ P.image Prod.fst := by
    intro x hx
    obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨p, hpP, hp1, _⟩, _, _⟩ := hS c hcS
    exact Finset.mem_image.mpr ⟨p, hpP, hp1⟩
  calc
    S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (P.image Prod.fst).card := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le

end Papers.arxiv_2012_12846
