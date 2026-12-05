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
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Shared Base Configuration for Parameterized General-Position Refutations

Provides the shared `S_min = [-D, D]³` red-point pair (`stdRed`), the six outer blue bounding
points (`stdBound`) witnessing `HasFiniteMaxBox`, coordinate-separation helpers for verifying
`IsGeneralPosition` without quadratic case splits, and two reusable staircase families (`refLF`
and `refTRK`) shared across `Section3Refutations` and `Case56Refutations`.
-/

public section

namespace Papers.arxiv_2012_12846

theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i <;> assumption

theorem fin3_eq (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> simp

theorem sup_mk6_left {xL xR yK yF zB zT : ℝ}
    {hx : xL ≤ xR} {hy : yK ≤ yF} {hz : zB ≤ zT} {px py pz : ℝ}
    (h0 : px = xL) (h1 : yK < py ∧ py < yF) (h2 : zB < pz ∧ pz < zT) :
    SupportsFace (AxisBox.mk6 xL xR yK yF zB zT hx hy hz) .left (mkPt px py pz) :=
  supportsFace_mk6_mkPt (by simpa using h0) (fun h => absurd rfl h) (fun _ => h1) (fun _ => h2)

theorem sup_mk6_right {xL xR yK yF zB zT : ℝ}
    {hx : xL ≤ xR} {hy : yK ≤ yF} {hz : zB ≤ zT} {px py pz : ℝ}
    (h0 : px = xR) (h1 : yK < py ∧ py < yF) (h2 : zB < pz ∧ pz < zT) :
    SupportsFace (AxisBox.mk6 xL xR yK yF zB zT hx hy hz) .right (mkPt px py pz) :=
  supportsFace_mk6_mkPt (by simpa using h0) (fun h => absurd rfl h) (fun _ => h1) (fun _ => h2)

theorem sup_mk6_back {xL xR yK yF zB zT : ℝ}
    {hx : xL ≤ xR} {hy : yK ≤ yF} {hz : zB ≤ zT} {px py pz : ℝ}
    (h1 : py = yK) (h0 : xL < px ∧ px < xR) (h2 : zB < pz ∧ pz < zT) :
    SupportsFace (AxisBox.mk6 xL xR yK yF zB zT hx hy hz) .back (mkPt px py pz) :=
  supportsFace_mk6_mkPt (by simpa using h1) (fun _ => h0) (fun h => absurd rfl h) (fun _ => h2)

theorem sup_mk6_front {xL xR yK yF zB zT : ℝ}
    {hx : xL ≤ xR} {hy : yK ≤ yF} {hz : zB ≤ zT} {px py pz : ℝ}
    (h1 : py = yF) (h0 : xL < px ∧ px < xR) (h2 : zB < pz ∧ pz < zT) :
    SupportsFace (AxisBox.mk6 xL xR yK yF zB zT hx hy hz) .front (mkPt px py pz) :=
  supportsFace_mk6_mkPt (by simpa using h1) (fun _ => h0) (fun h => absurd rfl h) (fun _ => h2)

theorem sup_mk6_bottom {xL xR yK yF zB zT : ℝ}
    {hx : xL ≤ xR} {hy : yK ≤ yF} {hz : zB ≤ zT} {px py pz : ℝ}
    (h2 : pz = zB) (h0 : xL < px ∧ px < xR) (h1 : yK < py ∧ py < yF) :
    SupportsFace (AxisBox.mk6 xL xR yK yF zB zT hx hy hz) .bottom (mkPt px py pz) :=
  supportsFace_mk6_mkPt (by simpa using h2) (fun _ => h0) (fun _ => h1) (fun h => absurd rfl h)

theorem sup_mk6_top {xL xR yK yF zB zT : ℝ}
    {hx : xL ≤ xR} {hy : yK ≤ yF} {hz : zB ≤ zT} {px py pz : ℝ}
    (h2 : pz = zT) (h0 : xL < px ∧ px < xR) (h1 : yK < py ∧ py < yF) :
    SupportsFace (AxisBox.mk6 xL xR yK yF zB zT hx hy hz) .top (mkPt px py pz) :=
  supportsFace_mk6_mkPt (by simpa using h2) (fun _ => h0) (fun _ => h1) (fun h => absurd rfl h)

/-- Half-width `D = 10 * (k + 2)` of the shared `S_min` box for parameter `k`. -/
@[expose] def stdD (k : ℕ) : ℝ := 10 * ((k : ℝ) + 2)

/-- Outer bounding scale `M = 1000 * (k + 2)` for the six `HasFiniteMaxBox` witnesses. -/
@[expose] def stdM (k : ℕ) : ℝ := 1000 * ((k : ℝ) + 2)

/-- The 8 base points (2 red corners of `S_min` and 6 blue bounding points witnessing
`HasFiniteMaxBox`), with pairwise distinct coordinates on every axis. -/
@[expose] def basePt (k : ℕ) : Fin 8 → Point3
  | 0 => mkPt (-stdD k) (-stdD k) (-stdD k)
  | 1 => mkPt (stdD k) (stdD k) (stdD k)
  | 2 => mkPt (-stdM k - 1) (-6) (-5)
  | 3 => mkPt (stdM k + 2) (-5) (-4)
  | 4 => mkPt (-4) (-stdM k - 3) (-3)
  | 5 => mkPt (-3) (stdM k + 4) (-2)
  | 6 => mkPt (-2) (-2) (-stdM k - 5)
  | 7 => mkPt (-1) (-1) (stdM k + 6)

/-- Two opposite red corners spanning `S_min = [-stdD k, stdD k]³`. -/
@[expose] noncomputable def stdRed (k : ℕ) : Finset Point3 := {basePt k 0, basePt k 1}

/-- Six outer blue bounding points guaranteeing `HasFiniteMaxBox`. -/
@[expose] noncomputable def stdBound (k : ℕ) : Finset Point3 :=
  (Finset.univ.filter fun i : Fin 8 => 2 ≤ i.val).image (basePt k)

/-- Reusable staircase family in edge region `LF` (`x < -D`, `y > D`, `z ∈ (-D, D)`). -/
@[expose] def refLF (k : ℕ) (i : Fin (k + 1)) : Point3 :=
  mkPt (-40 * ((k : ℝ) + 2) + 2 * i.val) (20 * ((k : ℝ) + 2) + 2 * i.val) (1 + i.val)

/-- Reusable staircase family in corner region `TRK` (`x > D`, `y < -D`, `z > D`). -/
@[expose] def refTRK (k : ℕ) (i : Fin (k + 1)) : Point3 :=
  mkPt (15 * ((k : ℝ) + 2) + 2 * i.val) (-40 * ((k : ℝ) + 2) + 2 * i.val)
    (20 * ((k : ℝ) + 2) + 2 * i.val)

theorem mem_stdRed_iff {k : ℕ} {p : Point3} :
    p ∈ stdRed k ↔ p = basePt k 0 ∨ p = basePt k 1 := by
  simp [stdRed]

theorem mem_stdBound_iff {k : ℕ} {p : Point3} :
    p ∈ stdBound k ↔ ∃ i : Fin 8, 2 ≤ i.val ∧ basePt k i = p := by
  simp [stdBound]

@[simp] theorem refLF_apply_zero (k : ℕ) (i : Fin (k + 1)) :
    refLF k i 0 = -40 * ((k : ℝ) + 2) + 2 * i.val := by rfl
@[simp] theorem refLF_apply_one (k : ℕ) (i : Fin (k + 1)) :
    refLF k i 1 = 20 * ((k : ℝ) + 2) + 2 * i.val := by rfl
@[simp] theorem refLF_apply_two (k : ℕ) (i : Fin (k + 1)) :
    refLF k i 2 = 1 + i.val := by rfl

@[simp] theorem refTRK_apply_zero (k : ℕ) (i : Fin (k + 1)) :
    refTRK k i 0 = 15 * ((k : ℝ) + 2) + 2 * i.val := by rfl
@[simp] theorem refTRK_apply_one (k : ℕ) (i : Fin (k + 1)) :
    refTRK k i 1 = -40 * ((k : ℝ) + 2) + 2 * i.val := by rfl
@[simp] theorem refTRK_apply_two (k : ℕ) (i : Fin (k + 1)) :
    refTRK k i 2 = 20 * ((k : ℝ) + 2) + 2 * i.val := by rfl

theorem basePt_two_apply_zero (k : ℕ) : basePt k 2 0 = -1000 * ((k : ℝ) + 2) - 1 := by
  simp [basePt, stdM]
theorem basePt_two_apply_one (k : ℕ) : basePt k 2 1 = -6 := by rfl
theorem basePt_two_apply_two (k : ℕ) : basePt k 2 2 = -5 := by rfl

theorem stdRed_nonempty (k : ℕ) : (stdRed k).Nonempty :=
  ⟨basePt k 0, by simp [stdRed]⟩

theorem stdBound_card_le (k : ℕ) : (stdBound k).card ≤ 6 := by
  have h6 : (Finset.univ.filter fun i : Fin 8 => 2 ≤ i.val).card = 6 := by decide
  exact Finset.card_image_le.trans h6.le

theorem basePt_mem_stdBound {k : ℕ} {i : Fin 8} (hi : 2 ≤ i.val) :
    basePt k i ∈ stdBound k :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

theorem minEnclosingBox_stdRed (k : ℕ) :
    minEnclosingBox (stdRed k) (stdRed_nonempty k) =
      AxisBox.mk6 (-stdD k) (stdD k) (-stdD k) (stdD k) (-stdD k) (stdD k)
        (by unfold stdD; linarith) (by unfold stdD; linarith) (by unfold stdD; linarith) := by
  have hD : 0 ≤ stdD k := by unfold stdD; positivity
  have h0 : basePt k 0 ∈ stdRed k := by simp [stdRed]
  have h1 : basePt k 1 ∈ stdRed k := by simp [stdRed]
  have hbox : minEnclosingBox (stdRed k) (stdRed_nonempty k) ≤
      AxisBox.mk6 (-stdD k) (stdD k) (-stdD k) (stdD k) (-stdD k) (stdD k)
        (by linarith) (by linarith) (by linarith) :=
    minEnclosingBox_le_of_enclosing (stdRed_nonempty k) fun r hr => by
      simp only [stdRed, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> rw [AxisBox.mem_iff] <;> intro j <;>
        rcases fin3_eq j with rfl | rfl | rfl <;> simp [basePt] <;> linarith
  ext i
  · apply le_antisymm
    · exact (AxisBox.mem_iff.mp (mem_minEnclosingBox_of_mem (stdRed_nonempty k) h0) i).1.trans
        (by rcases fin3_eq i with rfl | rfl | rfl <;> simp [basePt])
    · exact (AxisBox.le_iff.mp hbox i).1
  · apply le_antisymm
    · exact (AxisBox.le_iff.mp hbox i).2
    · exact (by rcases fin3_eq i with rfl | rfl | rfl <;> simp [basePt] :
        (AxisBox.mk6 (-stdD k) (stdD k) (-stdD k) (stdD k) (-stdD k) (stdD k)
          (by linarith) (by linarith) (by linarith)).upper i ≤ basePt k 1 i).trans
        (AxisBox.mem_iff.mp (mem_minEnclosingBox_of_mem (stdRed_nonempty k) h1) i).2

theorem minEnclosingBox_stdRed_lower (k : ℕ) (i : Fin 3) :
    (minEnclosingBox (stdRed k) (stdRed_nonempty k)).lower i = -stdD k := by
  rw [minEnclosingBox_stdRed]; fin_cases i <;> rfl

theorem minEnclosingBox_stdRed_upper (k : ℕ) (i : Fin 3) :
    (minEnclosingBox (stdRed k) (stdRed_nonempty k)).upper i = stdD k := by
  rw [minEnclosingBox_stdRed]; fin_cases i <;> rfl

theorem minEnclosingBox_stdRed_lower_val (k : ℕ) (i : Fin 3) :
    (minEnclosingBox (stdRed k) (stdRed_nonempty k)).lower i = -(10 * ((k : ℝ) + 2)) :=
  minEnclosingBox_stdRed_lower k i

theorem minEnclosingBox_stdRed_upper_val (k : ℕ) (i : Fin 3) :
    (minEnclosingBox (stdRed k) (stdRed_nonempty k)).upper i = 10 * ((k : ℝ) + 2) :=
  minEnclosingBox_stdRed_upper k i

theorem hasFiniteMaxBox_of_stdBound_subset {k : ℕ} {B : Finset Point3}
    (hsub : stdBound k ⊆ B) : HasFiniteMaxBox (stdRed k) B (stdRed_nonempty k) := by
  rw [hasFiniteMaxBox_iff]
  have hD : 10 ≤ stdD k := by unfold stdD; linarith
  have hM : stdD k < stdM k := by unfold stdD stdM; linarith
  intro f
  cases f with
  | left =>
    refine ⟨basePt k 2, hsub (basePt_mem_stdBound (by decide)), ?_⟩
    rw [mem_openHalfPrism_iff, mem_halfspace_iff]
    refine ⟨by simp [minEnclosingBox_stdRed_lower, basePt]; linarith, fun j hj => ?_⟩
    rcases fin3_eq j with rfl | rfl | rfl
    · exact absurd rfl hj
    · simp [minEnclosingBox_stdRed_lower, minEnclosingBox_stdRed_upper, basePt]
      constructor <;> linarith
    · simp [minEnclosingBox_stdRed_lower, minEnclosingBox_stdRed_upper, basePt]
      constructor <;> linarith
  | right =>
    refine ⟨basePt k 3, hsub (basePt_mem_stdBound (by decide)), ?_⟩
    rw [mem_openHalfPrism_iff, mem_halfspace_iff]
    refine ⟨by simp [minEnclosingBox_stdRed_upper, basePt]; linarith, fun j hj => ?_⟩
    rcases fin3_eq j with rfl | rfl | rfl
    · exact absurd rfl hj
    · simp [minEnclosingBox_stdRed_lower, minEnclosingBox_stdRed_upper, basePt]
      constructor <;> linarith
    · simp [minEnclosingBox_stdRed_lower, minEnclosingBox_stdRed_upper, basePt]
      constructor <;> linarith
  | back =>
    refine ⟨basePt k 4, hsub (basePt_mem_stdBound (by decide)), ?_⟩
    rw [mem_openHalfPrism_iff, mem_halfspace_iff]
    refine ⟨by simp [minEnclosingBox_stdRed_lower, basePt]; linarith, fun j hj => ?_⟩
    rcases fin3_eq j with rfl | rfl | rfl
    · simp [minEnclosingBox_stdRed_lower, minEnclosingBox_stdRed_upper, basePt]
      constructor <;> linarith
    · exact absurd rfl hj
    · simp [minEnclosingBox_stdRed_lower, minEnclosingBox_stdRed_upper, basePt]
      constructor <;> linarith
  | front =>
    refine ⟨basePt k 5, hsub (basePt_mem_stdBound (by decide)), ?_⟩
    rw [mem_openHalfPrism_iff, mem_halfspace_iff]
    refine ⟨by simp [minEnclosingBox_stdRed_upper, basePt]; linarith, fun j hj => ?_⟩
    rcases fin3_eq j with rfl | rfl | rfl
    · simp [minEnclosingBox_stdRed_lower, minEnclosingBox_stdRed_upper, basePt]
      constructor <;> linarith
    · exact absurd rfl hj
    · simp [minEnclosingBox_stdRed_lower, minEnclosingBox_stdRed_upper, basePt]
      constructor <;> linarith
  | bottom =>
    refine ⟨basePt k 6, hsub (basePt_mem_stdBound (by decide)), ?_⟩
    rw [mem_openHalfPrism_iff, mem_halfspace_iff]
    refine ⟨by simp [minEnclosingBox_stdRed_lower, basePt]; linarith, fun j hj => ?_⟩
    rcases fin3_eq j with rfl | rfl | rfl
    · simp [minEnclosingBox_stdRed_lower, minEnclosingBox_stdRed_upper, basePt]
      constructor <;> linarith
    · simp [minEnclosingBox_stdRed_lower, minEnclosingBox_stdRed_upper, basePt]
      constructor <;> linarith
    · exact absurd rfl hj
  | top =>
    refine ⟨basePt k 7, hsub (basePt_mem_stdBound (by decide)), ?_⟩
    rw [mem_openHalfPrism_iff, mem_halfspace_iff]
    refine ⟨by simp [minEnclosingBox_stdRed_upper, basePt]; linarith, fun j hj => ?_⟩
    rcases fin3_eq j with rfl | rfl | rfl
    · simp [minEnclosingBox_stdRed_lower, minEnclosingBox_stdRed_upper, basePt]
      constructor <;> linarith
    · simp [minEnclosingBox_stdRed_lower, minEnclosingBox_stdRed_upper, basePt]
      constructor <;> linarith
    · exact absurd rfl hj

theorem basePt_not_mem_minBox {k : ℕ} {i : Fin 8} (hi : 2 ≤ i.val) :
    basePt k i ∉ minEnclosingBox (stdRed k) (stdRed_nonempty k) := by
  intro hm
  have h0 := AxisBox.mem_iff.mp hm 0
  have h1 := AxisBox.mem_iff.mp hm 1
  have h2 := AxisBox.mem_iff.mp hm 2
  rw [minEnclosingBox_stdRed_lower, minEnclosingBox_stdRed_upper] at h0 h1 h2
  have hDM : stdD k < stdM k := by unfold stdD stdM; linarith
  fin_cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · simp [basePt] at h0; linarith
  · simp [basePt] at h0; linarith
  · simp [basePt] at h1; linarith
  · simp [basePt] at h1; linarith
  · simp [basePt] at h2; linarith
  · simp [basePt] at h2; linarith

theorem basePt_not_mem_interior {k : ℕ} {i : Fin 8} (hi : 2 ≤ i.val) {S : AxisBox}
    (hxL : -stdM k ≤ S.lower 0) (hxR : S.upper 0 ≤ stdM k)
    (hyK : -stdM k ≤ S.lower 1) (hyF : S.upper 1 ≤ stdM k)
    (hzB : -stdM k ≤ S.lower 2) (hzT : S.upper 2 ≤ stdM k) :
    basePt k i ∉ S.interior := by
  intro hm
  have h0 := AxisBox.mem_interior_iff.mp hm 0
  have h1 := AxisBox.mem_interior_iff.mp hm 1
  have h2 := AxisBox.mem_interior_iff.mp hm 2
  fin_cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · simp [basePt] at h0; linarith
  · simp [basePt] at h0; linarith
  · simp [basePt] at h1; linarith
  · simp [basePt] at h1; linarith
  · simp [basePt] at h2; linarith
  · simp [basePt] at h2; linarith

theorem basePt_not_mem_interior_bounds {k : ℕ} {i : Fin 8} (hi : 2 ≤ i.val) {S : AxisBox}
    (hxL : -1000 * ((k : ℝ) + 2) ≤ S.lower 0) (hxR : S.upper 0 ≤ 1000 * ((k : ℝ) + 2))
    (hyK : -1000 * ((k : ℝ) + 2) ≤ S.lower 1) (hyF : S.upper 1 ≤ 1000 * ((k : ℝ) + 2))
    (hzB : -1000 * ((k : ℝ) + 2) ≤ S.lower 2) (hzT : S.upper 2 ≤ 1000 * ((k : ℝ) + 2)) :
    basePt k i ∉ S.interior :=
  basePt_not_mem_interior hi (by unfold stdM; linarith) (by unfold stdM; linarith)
    (by unfold stdM; linarith) (by unfold stdM; linarith)
    (by unfold stdM; linarith) (by unfold stdM; linarith)

theorem basePt_not_mem_interior_of_left_bound {k : ℕ} {i : Fin 8} (hi : 2 ≤ i.val) {S : AxisBox}
    (hxL : -1000 * ((k : ℝ) + 2) - 1 ≤ S.lower 0) (hxR : S.upper 0 ≤ 1000 * ((k : ℝ) + 2))
    (hyK : -1000 * ((k : ℝ) + 2) ≤ S.lower 1) (hyF : S.upper 1 ≤ 1000 * ((k : ℝ) + 2))
    (hzB : -1000 * ((k : ℝ) + 2) ≤ S.lower 2) (hzT : S.upper 2 ≤ 1000 * ((k : ℝ) + 2)) :
    basePt k i ∉ S.interior := by
  intro hm
  have h0 := AxisBox.mem_interior_iff.mp hm 0
  have h1 := AxisBox.mem_interior_iff.mp hm 1
  have h2 := AxisBox.mem_interior_iff.mp hm 2
  fin_cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · simp [basePt, stdM] at h0; linarith
  · simp [basePt, stdM] at h0; linarith
  · simp [basePt, stdM] at h1; linarith
  · simp [basePt, stdM] at h1; linarith
  · simp [basePt, stdM] at h2; linarith
  · simp [basePt, stdM] at h2; linarith

theorem basePt_coord_inj {k : ℕ} (c : Fin 3) {i j : Fin 8}
    (hEq : basePt k i c = basePt k j c) : i = j := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rcases fin3_eq c with rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp [basePt, stdD, stdM] at hEq ⊢ <;> linarith

theorem basePt_coord_range (k : ℕ) (i : Fin 8) (c : Fin 3) :
    basePt k i c ≤ -stdM k ∨ basePt k i c = -stdD k ∨
      (-6 ≤ basePt k i c ∧ basePt k i c ≤ -1) ∨
      basePt k i c = stdD k ∨ stdM k ≤ basePt k i c := by
  rcases fin3_eq c with rfl | rfl | rfl <;> fin_cases i <;> simp [basePt] <;> norm_num

theorem ne_basePt_of_avoid {k : ℕ} {x : ℝ}
    (h1 : -stdM k < x) (h2 : x < stdM k)
    (h3 : x ≠ -stdD k) (h4 : x ≠ stdD k) (h5 : x < -6 ∨ -1 < x)
    (i : Fin 8) (c : Fin 3) : x ≠ basePt k i c := by
  intro hEq
  rw [hEq] at h1 h2 h3 h4 h5
  rcases basePt_coord_range k i c with h | h | ⟨hl, hu⟩ | h | h
  · linarith
  · exact h3 h
  · rcases h5 with h5 | h5 <;> linarith
  · exact h4 h
  · linarith

theorem ne_basePt_of_bounds {k : ℕ} {x : ℝ}
    (h1 : -1000 * ((k : ℝ) + 2) < x) (h2 : x < 1000 * ((k : ℝ) + 2))
    (h3 : x ≠ -10 * ((k : ℝ) + 2)) (h4 : x ≠ 10 * ((k : ℝ) + 2))
    (h5 : x < -6 ∨ -1 < x) (i : Fin 8) (c : Fin 3) : x ≠ basePt k i c :=
  ne_basePt_of_avoid (by unfold stdM; linarith) (by unfold stdM; linarith)
    (fun h => h3 (by unfold stdD at h; linarith)) h4 h5 i c

theorem refLF_ne_basePt {k : ℕ} (j : Fin (k + 1)) (i : Fin 8) (c : Fin 3) :
    refLF k j c ≠ basePt k i c := by
  have h1 : (j.val : ℝ) < (k : ℝ) + 1 := by exact_mod_cast j.isLt
  have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rcases fin3_eq c with rfl | rfl | rfl <;>
    simp only [refLF_apply_zero, refLF_apply_one, refLF_apply_two] <;>
    exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
      (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith)) i _

theorem refTRK_ne_basePt {k : ℕ} (j : Fin (k + 1)) (i : Fin 8) (c : Fin 3) :
    refTRK k j c ≠ basePt k i c := by
  have h1 : (j.val : ℝ) < (k : ℝ) + 1 := by exact_mod_cast j.isLt
  have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rcases fin3_eq c with rfl | rfl | rfl <;>
    simp only [refTRK_apply_zero, refTRK_apply_one, refTRK_apply_two] <;>
    exact ne_basePt_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)
      (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith)) i _

theorem refLF_coord_inj {k : ℕ} (c : Fin 3) {a b : Fin (k + 1)}
    (h : refLF k a c = refLF k b c) : a = b := by
  ext
  rcases fin3_eq c with rfl | rfl | rfl <;>
    (simp only [refLF_apply_zero, refLF_apply_one, refLF_apply_two] at h;
      exact_mod_cast (by linarith : (a.val : ℝ) = b.val))

theorem refTRK_coord_inj {k : ℕ} (c : Fin 3) {a b : Fin (k + 1)}
    (h : refTRK k a c = refTRK k b c) : a = b := by
  ext
  rcases fin3_eq c with rfl | rfl | rfl <;>
    (simp only [refTRK_apply_zero, refTRK_apply_one, refTRK_apply_two] at h;
      exact_mod_cast (by linarith : (a.val : ℝ) = b.val))

theorem refTRK_ne_refLF {k : ℕ} (c : Fin 3) (a b : Fin (k + 1)) :
    refTRK k a c ≠ refLF k b c := by
  have ha1 : (a.val : ℝ) < (k : ℝ) + 1 := by exact_mod_cast a.isLt
  have hb1 : (b.val : ℝ) < (k : ℝ) + 1 := by exact_mod_cast b.isLt
  have ha0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  intro h
  rcases fin3_eq c with rfl | rfl | rfl <;>
    simp only [refTRK_apply_zero, refTRK_apply_one, refTRK_apply_two,
      refLF_apply_zero, refLF_apply_one, refLF_apply_two] at h <;> linarith

theorem sup_mk6_left_basePt2 {k : ℕ} {xR yK yF zB zT : ℝ}
    {hx : -1000 * ((k : ℝ) + 2) - 1 ≤ xR} {hy : yK ≤ yF} {hz : zB ≤ zT}
    (h1 : yK < -6 ∧ -6 < yF) (h2 : zB < -5 ∧ -5 < zT) :
    SupportsFace (AxisBox.mk6 (-1000 * ((k : ℝ) + 2) - 1) xR yK yF zB zT hx hy hz)
      .left (basePt k 2) :=
  sup_mk6_left (by unfold stdM; linarith) h1 h2

theorem isGeneralPosition_of_coord_inj {ι : Type*} (I : Finset ι)
    (g : ι → Point3) (R B : Finset Point3) (hRB : R ∪ B ⊆ I.image g)
    (hinj : ∀ c : Fin 3, ∀ a b : ι, g a c = g b c → a = b) :
    IsGeneralPosition R B := by
  rw [isGeneralPosition_iff]
  intro p hp q hq hpq c hEq
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hRB hp)
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (hRB hq)
  exact hpq (congr_arg g (hinj c a b hEq))

theorem isGeneralPosition_with_base {ι : Type*} (k : ℕ) (I : Finset ι)
    (g : ι → Point3) (B : Finset Point3)
    (hB : B ⊆ stdBound k ∪ I.image g)
    (havoid : ∀ (c : Fin 3) (i : Fin 8) (a : ι), g a c ≠ basePt k i c)
    (hinj : ∀ (c : Fin 3) (a b : ι), g a c = g b c → a = b) :
    IsGeneralPosition (stdRed k) B := by
  classical
  refine isGeneralPosition_of_coord_inj
    (Finset.univ.image Sum.inl ∪ I.image Sum.inr)
    (Sum.elim (basePt k) g) (stdRed k) B ?_ ?_
  · intro p hp
    rcases Finset.mem_union.mp hp with hr | hb
    · rcases mem_stdRed_iff.mp hr with rfl | rfl
      · exact Finset.mem_image.mpr ⟨Sum.inl 0, by simp, rfl⟩
      · exact Finset.mem_image.mpr ⟨Sum.inl 1, by simp, rfl⟩
    · rcases Finset.mem_union.mp (hB hb) with hsb | hgi
      · obtain ⟨i, _, rfl⟩ := mem_stdBound_iff.mp hsb
        exact Finset.mem_image.mpr ⟨Sum.inl i, by simp, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hgi
        exact Finset.mem_image.mpr ⟨Sum.inr a, by simp [ha], rfl⟩
  · intro c a b hEq
    cases a with
    | inl ia =>
      cases b with
      | inl ib => exact congr_arg Sum.inl (basePt_coord_inj c hEq)
      | inr ib => exact absurd hEq.symm (havoid c ia ib)
    | inr ia =>
      cases b with
      | inl ib => exact absurd hEq (havoid c ib ia)
      | inr ib => exact congr_arg Sum.inr (hinj c ia ib hEq)

theorem unique_support_of_general_position {R B : Finset Point3}
    (hgp : IsGeneralPosition R B) {S : AxisBox} {f : Face} {p q : Point3}
    (hpB : p ∈ B) (hqB : q ∈ B) (hpS : SupportsFace S f p) (hqS : SupportsFace S f q) :
    p = q := by
  by_contra hne
  exact isGeneralPosition_iff.mp hgp p (Finset.mem_union_right R hpB) q
    (Finset.mem_union_right R hqB) hne f.axis
    ((supportsFace_iff.mp hpS).1.trans (supportsFace_iff.mp hqS).1.symm)

theorem mk6_encloses_stdRed {k : ℕ} {xL xR yK yF zB zT : ℝ}
    {hx : xL ≤ xR} {hy : yK ≤ yF} {hz : zB ≤ zT}
    (hxL : xL ≤ -stdD k) (hxR : stdD k ≤ xR)
    (hyK : yK ≤ -stdD k) (hyF : stdD k ≤ yF)
    (hzB : zB ≤ -stdD k) (hzT : stdD k ≤ zT) :
    ∀ r ∈ stdRed k, r ∈ AxisBox.mk6 xL xR yK yF zB zT hx hy hz := by
  have hD : 0 ≤ stdD k := by unfold stdD; positivity
  intro r hr
  simp only [stdRed, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl <;> rw [AxisBox.mem_iff] <;> intro i <;>
    rcases fin3_eq i with rfl | rfl | rfl <;> simp [basePt] <;> constructor <;> linarith

theorem mk6_encloses_stdRed_bounds {k : ℕ} {xL xR yK yF zB zT : ℝ}
    {hx : xL ≤ xR} {hy : yK ≤ yF} {hz : zB ≤ zT}
    (hxL : xL ≤ -10 * ((k : ℝ) + 2)) (hxR : 10 * ((k : ℝ) + 2) ≤ xR)
    (hyK : yK ≤ -10 * ((k : ℝ) + 2)) (hyF : 10 * ((k : ℝ) + 2) ≤ yF)
    (hzB : zB ≤ -10 * ((k : ℝ) + 2)) (hzT : 10 * ((k : ℝ) + 2) ≤ zT) :
    ∀ r ∈ stdRed k, r ∈ AxisBox.mk6 xL xR yK yF zB zT hx hy hz :=
  mk6_encloses_stdRed (by unfold stdD; linarith) (by unfold stdD; linarith)
    (by unfold stdD; linarith) (by unfold stdD; linarith)
    (by unfold stdD; linarith) (by unfold stdD; linarith)

theorem fin_nat_cast_lt {k : ℕ} (i : Fin (k + 1)) : (i.val : ℝ) < (k : ℝ) + 1 := by
  exact_mod_cast i.isLt

theorem fin_nat_cast_lt' {k : ℕ} (i : Fin k) : (i.val : ℝ) < (k : ℝ) := by
  exact_mod_cast i.isLt

theorem even_ne_odd_real {a b : ℕ} : (2 : ℝ) * a ≠ 2 * b + 1 := by
  intro h
  have hnat : 2 * a = 2 * b + 1 := by exact_mod_cast h
  omega

theorem mod3_ne_real {a b r₁ r₂ : ℕ} (h1 : r₁ < 3) (h2 : r₂ < 3) (hne : r₁ ≠ r₂) :
    (3 : ℝ) * a + r₁ ≠ 3 * b + r₂ := by
  intro h
  have hnat : 3 * a + r₁ = 3 * b + r₂ := by exact_mod_cast h
  omega

end Papers.arxiv_2012_12846
