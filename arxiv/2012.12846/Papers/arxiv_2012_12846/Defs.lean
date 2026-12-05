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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for 3D Maximum-Volume Bichromatic Separating Boxes (`arXiv:2012.12846`)

Core geometric definitions from Sections 1–2 of Bogdan Armaselu,
"Improved Algorithm for Computing the Maximum-volume Bichromatic Separating Box"
(`arXiv:2012.12846`, `main.tex`):

* `Point3`: canonical 3D Euclidean points `EuclideanSpace ℝ (Fin 3)` with coordinate conventions
  (`x` = right/left, `y` = front/back, `z` = top/bottom; `main.tex:178-182`).
* `Face`: the 6 oriented faces of an axis-aligned 3D box (`left`, `right`, `back`, `front`,
  `bottom`, `top`), with axis, side orientation, opposite face, and perpendicularity/adjacency.
* `AxisBox`: axis-aligned closed 3D hyper-rectangles `[xL, xR] × [yK, yF] × [zB, zT]` with
  `SetLike` closed membership, open interior, volume, inclusion order, and box hull.
* `minEnclosingBox` (`S_min`), `maxEnclosingBox` (`S_max`), `HasFiniteMaxBox`,
  `IsGeneralPosition`, and `StandingHyps` (`main.tex:139-162`).
* `Region26`: the 26-region partition of `S_max \ S_min` into 6 side regions, 12 edge regions,
  and 8 corner regions (`main.tex:141-151`), together with halfspaces of `S_min`
  (`main.tex:168-172`).
* `IsSeparatingBox`, `SupportsFace`, `IsCandidateBox`, `IsMBSB`, and `maxRectPoly` (`RP`,
  `main.tex:48-50, 165-177`).
-/

public section

namespace Papers.arxiv_2012_12846

/-- Canonical 3D Euclidean point space `ℝ³`. -/
abbrev Point3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Construct a 3D Euclidean point from its `(x, y, z)` coordinates. -/
@[expose] def mkPt (x y z : ℝ) : Point3 :=
  WithLp.toLp 2 ![x, y, z]

@[simp] theorem mkPt_apply_zero (x y z : ℝ) : mkPt x y z 0 = x := by rfl
@[simp] theorem mkPt_apply_one (x y z : ℝ) : mkPt x y z 1 = y := by rfl
@[simp] theorem mkPt_apply_two (x y z : ℝ) : mkPt x y z 2 = z := by rfl

/-- Relative positioning conventions (`main.tex:178-182`): `p` is to the right of `q` iff
`x(p) > x(q)`. -/
def isRightOf (p q : Point3) : Prop := p 0 > q 0

/-- `p` is to the left of `q` iff `x(p) < x(q)` (`main.tex:182`). -/
def isLeftOf (p q : Point3) : Prop := p 0 < q 0

/-- `p` is in front of `q` iff `y(p) > y(q)` (`main.tex:178`). -/
def isInFrontOf (p q : Point3) : Prop := p 1 > q 1

/-- `p` is to the back of `q` iff `y(p) < y(q)` (`main.tex:178`). -/
def isBehind (p q : Point3) : Prop := p 1 < q 1

/-- `p` is above `q` iff `z(p) > z(q)` (`main.tex:181`). -/
def isAbove (p q : Point3) : Prop := p 2 > q 2

/-- `p` is below `q` iff `z(p) < z(q)` (`main.tex:181`). -/
def isBelow (p q : Point3) : Prop := p 2 < q 2

theorem isRightOf_iff (p q : Point3) : isRightOf p q ↔ p 0 > q 0 := by rfl
theorem isLeftOf_iff (p q : Point3) : isLeftOf p q ↔ p 0 < q 0 := by rfl
theorem isInFrontOf_iff (p q : Point3) : isInFrontOf p q ↔ p 1 > q 1 := by rfl
theorem isBehind_iff (p q : Point3) : isBehind p q ↔ p 1 < q 1 := by rfl
theorem isAbove_iff (p q : Point3) : isAbove p q ↔ p 2 > q 2 := by rfl
theorem isBelow_iff (p q : Point3) : isBelow p q ↔ p 2 < q 2 := by rfl

/-- The six oriented faces of a 3D axis-aligned box. -/
inductive Face : Type
  | left
  | right
  | back
  | front
  | bottom
  | top
  deriving DecidableEq, Repr

namespace Face

/-- Equivalence between `Face` and `Fin 3 × Bool` (axis and lower/upper side). -/
@[expose] def toAxisBool : Face ≃ Fin 3 × Bool where
  toFun
    | .left => (0, false)
    | .right => (0, true)
    | .back => (1, false)
    | .front => (1, true)
    | .bottom => (2, false)
    | .top => (2, true)
  invFun
    | (0, false) => .left
    | (0, true) => .right
    | (1, false) => .back
    | (1, true) => .front
    | (2, false) => .bottom
    | (2, true) => .top
  left_inv f := by cases f <;> rfl
  right_inv p := by
    rcases p with ⟨i, b⟩
    fin_cases i <;> cases b <;> rfl

instance : Fintype Face := Fintype.ofEquiv (Fin 3 × Bool) toAxisBool.symm

/-- The coordinate axis (`0 = X`, `1 = Y`, `2 = Z`) normal to face `f`. -/
@[expose] def axis (f : Face) : Fin 3 := (toAxisBool f).1

/-- Whether face `f` is an upper face (`right`, `front`, `top`) or lower face
(`left`, `back`, `bottom`). -/
@[expose] def isUpper (f : Face) : Bool := (toAxisBool f).2

/-- The opposite face along the same coordinate axis. -/
@[expose] def opp : Face → Face
  | .left => .right
  | .right => .left
  | .back => .front
  | .front => .back
  | .bottom => .top
  | .top => .bottom

/-- Two faces (and their associated halfspaces of `S_min`) are perpendicular iff they lie on
distinct coordinate axes (`main.tex:169-170`). -/
@[expose] def Perp (f g : Face) : Prop := f.axis ≠ g.axis

instance (f g : Face) : Decidable (Perp f g) :=
  inferInstanceAs (Decidable (f.axis ≠ g.axis))

@[simp] theorem card_face : Fintype.card Face = 6 := by
  rw [Fintype.card_congr toAxisBool]
  decide

@[simp] theorem axis_left : Face.left.axis = 0 := by rfl
@[simp] theorem axis_right : Face.right.axis = 0 := by rfl
@[simp] theorem axis_back : Face.back.axis = 1 := by rfl
@[simp] theorem axis_front : Face.front.axis = 1 := by rfl
@[simp] theorem axis_bottom : Face.bottom.axis = 2 := by rfl
@[simp] theorem axis_top : Face.top.axis = 2 := by rfl

@[simp] theorem isUpper_left : Face.left.isUpper = false := by rfl
@[simp] theorem isUpper_right : Face.right.isUpper = true := by rfl
@[simp] theorem isUpper_back : Face.back.isUpper = false := by rfl
@[simp] theorem isUpper_front : Face.front.isUpper = true := by rfl
@[simp] theorem isUpper_bottom : Face.bottom.isUpper = false := by rfl
@[simp] theorem isUpper_top : Face.top.isUpper = true := by rfl

@[simp] theorem axis_toAxisBool_symm (i : Fin 3) (b : Bool) :
    (toAxisBool.symm (i, b)).axis = i := by simp [axis]

@[simp] theorem isUpper_toAxisBool_symm (i : Fin 3) (b : Bool) :
    (toAxisBool.symm (i, b)).isUpper = b := by simp [isUpper]

@[simp] theorem opp_opp (f : Face) : f.opp.opp = f := by cases f <;> rfl
@[simp] theorem axis_opp (f : Face) : f.opp.axis = f.axis := by cases f <;> rfl
@[simp] theorem isUpper_opp (f : Face) : f.opp.isUpper = !f.isUpper := by cases f <;> rfl
@[simp] theorem opp_ne_self (f : Face) : f.opp ≠ f := by cases f <;> decide

theorem perp_iff {f g : Face} : Perp f g ↔ f.axis ≠ g.axis := by rfl

theorem ext_axis_isUpper {f g : Face} (h1 : f.axis = g.axis) (h2 : f.isUpper = g.isUpper) :
    f = g :=
  toAxisBool.injective (Prod.ext h1 h2)

theorem perp_symm {f g : Face} (h : Perp f g) : Perp g f := by exact h.symm
theorem not_perp_self (f : Face) : ¬ Perp f f := by intro h; exact h rfl
theorem not_perp_opp (f : Face) : ¬ Perp f f.opp := by simp [Perp]

theorem eq_or_eq_opp_of_axis_eq {f g : Face} (h : f.axis = g.axis) :
    g = f ∨ g = f.opp := by
  cases f <;> cases g <;> simp_all [axis, toAxisBool, opp]

end Face

/-- An axis-aligned closed 3D box `[lower 0, upper 0] × [lower 1, upper 1] × [lower 2, upper 2]`. -/
@[ext] structure AxisBox : Type where
  /-- Lower coordinate bounds `(x_L, y_K, z_B)`. -/
  lower : Fin 3 → ℝ
  /-- Upper coordinate bounds `(x_R, y_F, z_T)`. -/
  upper : Fin 3 → ℝ
  /-- Non-emptiness in each coordinate. -/
  hle : ∀ i : Fin 3, lower i ≤ upper i

namespace AxisBox

/-- Construct an `AxisBox` from explicit `(xL, xR, yK, yF, zB, zT)` bounds. -/
@[expose] def mk6 (xL xR yK yF zB zT : ℝ)
    (hx : xL ≤ xR) (hy : yK ≤ yF) (hz : zB ≤ zT) : AxisBox where
  lower := ![xL, yK, zB]
  upper := ![xR, yF, zT]
  hle i := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz

/-- Left (`-X`) face coordinate. -/
@[expose] def xL (S : AxisBox) : ℝ := S.lower 0
/-- Right (`+X`) face coordinate. -/
@[expose] def xR (S : AxisBox) : ℝ := S.upper 0
/-- Back (`-Y`) face coordinate. -/
@[expose] def yK (S : AxisBox) : ℝ := S.lower 1
/-- Front (`+Y`) face coordinate. -/
@[expose] def yF (S : AxisBox) : ℝ := S.upper 1
/-- Bottom (`-Z`) face coordinate. -/
@[expose] def zB (S : AxisBox) : ℝ := S.lower 2
/-- Top (`+Z`) face coordinate. -/
@[expose] def zT (S : AxisBox) : ℝ := S.upper 2

@[simp] theorem mk6_lower_zero (xL xR yK yF zB zT : ℝ) (hx hy hz) :
    (mk6 xL xR yK yF zB zT hx hy hz).lower 0 = xL := by rfl
@[simp] theorem mk6_lower_one (xL xR yK yF zB zT : ℝ) (hx hy hz) :
    (mk6 xL xR yK yF zB zT hx hy hz).lower 1 = yK := by rfl
@[simp] theorem mk6_lower_two (xL xR yK yF zB zT : ℝ) (hx hy hz) :
    (mk6 xL xR yK yF zB zT hx hy hz).lower 2 = zB := by rfl
@[simp] theorem mk6_upper_zero (xL xR yK yF zB zT : ℝ) (hx hy hz) :
    (mk6 xL xR yK yF zB zT hx hy hz).upper 0 = xR := by rfl
@[simp] theorem mk6_upper_one (xL xR yK yF zB zT : ℝ) (hx hy hz) :
    (mk6 xL xR yK yF zB zT hx hy hz).upper 1 = yF := by rfl
@[simp] theorem mk6_upper_two (xL xR yK yF zB zT : ℝ) (hx hy hz) :
    (mk6 xL xR yK yF zB zT hx hy hz).upper 2 = zT := by rfl

theorem xL_eq_lower (S : AxisBox) : S.xL = S.lower 0 := by rfl
theorem xR_eq_upper (S : AxisBox) : S.xR = S.upper 0 := by rfl
theorem yK_eq_lower (S : AxisBox) : S.yK = S.lower 1 := by rfl
theorem yF_eq_upper (S : AxisBox) : S.yF = S.upper 1 := by rfl
theorem zB_eq_lower (S : AxisBox) : S.zB = S.lower 2 := by rfl
theorem zT_eq_upper (S : AxisBox) : S.zT = S.upper 2 := by rfl

/-- The coordinate value of face `f` of `S`. -/
@[expose] def faceCoord (S : AxisBox) (f : Face) : ℝ :=
  if f.isUpper then S.upper f.axis else S.lower f.axis

theorem faceCoord_eq_ite (S : AxisBox) (f : Face) :
    S.faceCoord f = if f.isUpper then S.upper f.axis else S.lower f.axis := by rfl

theorem faceCoord_of_isUpper {S : AxisBox} {f : Face} (h : f.isUpper = true) :
    S.faceCoord f = S.upper f.axis := by simp [faceCoord, h]

theorem faceCoord_of_not_isUpper {S : AxisBox} {f : Face} (h : f.isUpper = false) :
    S.faceCoord f = S.lower f.axis := by simp [faceCoord, h]

@[simp] theorem faceCoord_left (S : AxisBox) : S.faceCoord .left = S.lower 0 := by rfl
@[simp] theorem faceCoord_right (S : AxisBox) : S.faceCoord .right = S.upper 0 := by rfl
@[simp] theorem faceCoord_back (S : AxisBox) : S.faceCoord .back = S.lower 1 := by rfl
@[simp] theorem faceCoord_front (S : AxisBox) : S.faceCoord .front = S.upper 1 := by rfl
@[simp] theorem faceCoord_bottom (S : AxisBox) : S.faceCoord .bottom = S.lower 2 := by rfl
@[simp] theorem faceCoord_top (S : AxisBox) : S.faceCoord .top = S.upper 2 := by rfl

theorem eq_of_faceCoord_eq {S₁ S₂ : AxisBox} (h : ∀ f : Face, S₁.faceCoord f = S₂.faceCoord f) :
    S₁ = S₂ := by
  ext i
  · fin_cases i
    · exact h .left
    · exact h .back
    · exact h .bottom
  · fin_cases i
    · exact h .right
    · exact h .front
    · exact h .top

/-- Closed point set of an axis-aligned 3D box. -/
def toSet (S : AxisBox) : Set Point3 :=
  { p | ∀ i : Fin 3, S.lower i ≤ p i ∧ p i ≤ S.upper i }

instance : SetLike AxisBox Point3 where
  coe := toSet
  coe_injective S₁ S₂ h := by
    have hmem : ∀ p : Point3, p ∈ S₁.toSet ↔ p ∈ S₂.toSet := fun p => by rw [h]
    have hlo : ∀ i : Fin 3, S₁.lower i = S₂.lower i := fun i => by
      have h1 : (WithLp.toLp 2 S₁.lower : Point3) ∈ S₂.toSet :=
        (hmem _).mp (fun j => ⟨le_rfl, S₁.hle j⟩)
      have h2 : (WithLp.toLp 2 S₂.lower : Point3) ∈ S₁.toSet :=
        (hmem _).mpr (fun j => ⟨le_rfl, S₂.hle j⟩)
      exact le_antisymm (h2 i).1 (h1 i).1
    have hhi : ∀ i : Fin 3, S₁.upper i = S₂.upper i := fun i => by
      have h1 : (WithLp.toLp 2 S₁.upper : Point3) ∈ S₂.toSet :=
        (hmem _).mp (fun j => ⟨S₁.hle j, le_rfl⟩)
      have h2 : (WithLp.toLp 2 S₂.upper : Point3) ∈ S₁.toSet :=
        (hmem _).mpr (fun j => ⟨S₂.hle j, le_rfl⟩)
      exact le_antisymm (h1 i).2 (h2 i).2
    ext i
    · exact hlo i
    · exact hhi i

theorem mem_iff {S : AxisBox} {p : Point3} :
    p ∈ S ↔ ∀ i : Fin 3, S.lower i ≤ p i ∧ p i ≤ S.upper i := by rfl

/-- Open interior `(lower 0, upper 0) × (lower 1, upper 1) × (lower 2, upper 2)`. -/
def interior (S : AxisBox) : Set Point3 :=
  { p | ∀ i : Fin 3, S.lower i < p i ∧ p i < S.upper i }

theorem mem_interior_iff {S : AxisBox} {p : Point3} :
    p ∈ S.interior ↔ ∀ i : Fin 3, S.lower i < p i ∧ p i < S.upper i := by rfl

theorem interior_subset (S : AxisBox) : S.interior ⊆ (S : Set Point3) := by
  intro _ hp i
  exact ⟨(hp i).1.le, (hp i).2.le⟩

/-- Volume `(xR - xL) * (yF - yK) * (zT - zB)` of an axis-aligned 3D box. -/
def volume (S : AxisBox) : ℝ :=
  ∏ i : Fin 3, (S.upper i - S.lower i)

theorem volume_eq_mul (S : AxisBox) :
    S.volume = (S.xR - S.xL) * (S.yF - S.yK) * (S.zT - S.zB) := by
  simp only [volume, Fin.prod_univ_three, xR, xL, yF, yK, zT, zB]

theorem volume_nonneg (S : AxisBox) : 0 ≤ S.volume := by
  exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (S.hle i)

instance : PartialOrder AxisBox where
  le S₁ S₂ := ∀ i : Fin 3, S₂.lower i ≤ S₁.lower i ∧ S₁.upper i ≤ S₂.upper i
  le_refl _ _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ i :=
    ⟨(h₂₃ i).1.trans (h₁₂ i).1, (h₁₂ i).2.trans (h₂₃ i).2⟩
  le_antisymm _ _ h₁₂ h₂₁ := by
    ext i
    · exact le_antisymm (h₂₁ i).1 (h₁₂ i).1
    · exact le_antisymm (h₁₂ i).2 (h₂₁ i).2

theorem le_iff {S₁ S₂ : AxisBox} :
    S₁ ≤ S₂ ↔ ∀ i : Fin 3, S₂.lower i ≤ S₁.lower i ∧ S₁.upper i ≤ S₂.upper i := by rfl

theorem le_iff_subset {S₁ S₂ : AxisBox} : S₁ ≤ S₂ ↔ (S₁ : Set Point3) ⊆ S₂ := by
  constructor
  · intro h p hp i
    exact ⟨(h i).1.trans (hp i).1, (hp i).2.trans (h i).2⟩
  · intro h i
    have hlo : (WithLp.toLp 2 S₁.lower : Point3) ∈ S₂ :=
      h (fun j => ⟨le_rfl, S₁.hle j⟩)
    have hhi : (WithLp.toLp 2 S₁.upper : Point3) ∈ S₂ :=
      h (fun j => ⟨S₁.hle j, le_rfl⟩)
    exact ⟨(hlo i).1, (hhi i).2⟩

theorem interior_mono {S₁ S₂ : AxisBox} (h : S₁ ≤ S₂) : S₁.interior ⊆ S₂.interior := by
  intro _ hp i
  exact ⟨(h i).1.trans_lt (hp i).1, (hp i).2.trans_le (h i).2⟩

@[gcongr] theorem volume_mono {S₁ S₂ : AxisBox} (h : S₁ ≤ S₂) : S₁.volume ≤ S₂.volume := by
  rw [volume_eq_mul, volume_eq_mul]
  simp only [xR, xL, yF, yK, zT, zB]
  have hx1 : 0 ≤ S₁.upper 0 - S₁.lower 0 := sub_nonneg.mpr (S₁.hle 0)
  have hy1 : 0 ≤ S₁.upper 1 - S₁.lower 1 := sub_nonneg.mpr (S₁.hle 1)
  have hz1 : 0 ≤ S₁.upper 2 - S₁.lower 2 := sub_nonneg.mpr (S₁.hle 2)
  have hx : S₁.upper 0 - S₁.lower 0 ≤ S₂.upper 0 - S₂.lower 0 := by linarith [(h 0).1, (h 0).2]
  have hy : S₁.upper 1 - S₁.lower 1 ≤ S₂.upper 1 - S₂.lower 1 := by linarith [(h 1).1, (h 1).2]
  have hz : S₁.upper 2 - S₁.lower 2 ≤ S₂.upper 2 - S₂.lower 2 := by linarith [(h 2).1, (h 2).2]
  have hxy : (S₁.upper 0 - S₁.lower 0) * (S₁.upper 1 - S₁.lower 1) ≤
      (S₂.upper 0 - S₂.lower 0) * (S₂.upper 1 - S₂.lower 1) :=
    mul_le_mul hx hy hy1 (hx1.trans hx)
  exact mul_le_mul hxy hz hz1 (mul_nonneg (hx1.trans hx) (hy1.trans hy))

/-- Replace face `f` of `S` with a new coordinate `t` (when valid). -/
def withFace (S : AxisBox) (f : Face) (t : ℝ)
    (ht : if f.isUpper then S.lower f.axis ≤ t else t ≤ S.upper f.axis) : AxisBox where
  lower i := if h : ¬f.isUpper ∧ i = f.axis then t else S.lower i
  upper i := if h : f.isUpper ∧ i = f.axis then t else S.upper i
  hle i := by
    by_cases hi : i = f.axis
    · subst hi
      cases hu : f.isUpper
      · simp only [Bool.false_eq_true, false_and, ↓reduceDIte, not_false_eq_true, true_and]
        simpa [hu] using ht
      · simp only [not_true_eq_false, false_and, ↓reduceDIte, true_and]
        simpa [hu] using ht
    · simp only [hi, and_false, ↓reduceDIte]
      exact S.hle i

theorem withFace_faceCoord_self (S : AxisBox) (f : Face) (t : ℝ) (ht) :
    (S.withFace f t ht).faceCoord f = t := by
  cases hu : f.isUpper <;> simp [faceCoord, withFace, hu]

theorem withFace_faceCoord_ne (S : AxisBox) (f g : Face) (t : ℝ) (ht) (hfg : g ≠ f) :
    (S.withFace f t ht).faceCoord g = S.faceCoord g := by
  by_cases hax : g.axis = f.axis
  · have hgo : g = f.opp := by
      rcases Face.eq_or_eq_opp_of_axis_eq hax.symm with rfl | h
      · exact absurd rfl hfg
      · exact h
    subst hgo
    cases hu : f.isUpper <;> simp [faceCoord, withFace, hu]
  · cases hu : g.isUpper <;> simp [faceCoord, withFace, hu, hax]

/-- Smallest axis-aligned box containing `S` and a point `q`. -/
def hull (S : AxisBox) (q : Point3) : AxisBox where
  lower i := min (S.lower i) (q i)
  upper i := max (S.upper i) (q i)
  hle i := (min_le_left _ _).trans ((S.hle i).trans (le_max_left _ _))

@[simp] theorem hull_lower (S : AxisBox) (q : Point3) (i : Fin 3) :
    (S.hull q).lower i = min (S.lower i) (q i) := by rfl

@[simp] theorem hull_upper (S : AxisBox) (q : Point3) (i : Fin 3) :
    (S.hull q).upper i = max (S.upper i) (q i) := by rfl

theorem le_hull (S : AxisBox) (q : Point3) : S ≤ S.hull q := by
  intro _
  exact ⟨min_le_left _ _, le_max_left _ _⟩

theorem mem_hull_self (S : AxisBox) (q : Point3) : q ∈ S.hull q := by
  intro _
  exact ⟨min_le_right _ _, le_max_right _ _⟩

theorem hull_le_of_le_of_mem {S T : AxisBox} {q : Point3} (hST : S ≤ T) (hq : q ∈ T) :
    S.hull q ≤ T := by
  intro i
  exact ⟨le_min (hST i).1 (hq i).1, max_le (hST i).2 (hq i).2⟩

end AxisBox

/-! ### Minimum and Maximum Enclosing Boxes (`S_min` and `S_max`) -/

/-- Minimum enclosing axis-aligned box `S_min` of a nonempty finite red point set `R`
(`main.tex:139`). -/
noncomputable def minEnclosingBox (R : Finset Point3) (hR : R.Nonempty) : AxisBox where
  lower i := (R.image fun p : Point3 => p i).min' (hR.image _)
  upper i := (R.image fun p : Point3 => p i).max' (hR.image _)
  hle i := by
    have ⟨r, hr⟩ := hR
    have h1 : (R.image fun p : Point3 => p i).min' (hR.image _) ≤ r i :=
      Finset.min'_le (R.image fun p : Point3 => p i) (r i)
        (Finset.mem_image_of_mem (fun p : Point3 => p i) hr)
    have h2 : r i ≤ (R.image fun p : Point3 => p i).max' (hR.image _) :=
      Finset.le_max' (R.image fun p : Point3 => p i) (r i)
        (Finset.mem_image_of_mem (fun p : Point3 => p i) hr)
    exact h1.trans h2

theorem minEnclosingBox_lower (R : Finset Point3) (hR : R.Nonempty) (i : Fin 3) :
    (minEnclosingBox R hR).lower i =
      (R.image (fun p : Point3 => p i)).min' (hR.image _) := by rfl

theorem minEnclosingBox_upper (R : Finset Point3) (hR : R.Nonempty) (i : Fin 3) :
    (minEnclosingBox R hR).upper i =
      (R.image (fun p : Point3 => p i)).max' (hR.image _) := by rfl

/-- Open halfspace of `S_min` bounded by the plane supporting face `f` and not containing `S_min`
(`main.tex:168`). -/
def halfspace (Smin : AxisBox) (f : Face) : Set Point3 :=
  { p | if f.isUpper then Smin.upper f.axis < p f.axis else p f.axis < Smin.lower f.axis }

theorem mem_halfspace_iff {Smin : AxisBox} {f : Face} {p : Point3} :
    p ∈ halfspace Smin f ↔
      if f.isUpper then Smin.upper f.axis < p f.axis else p f.axis < Smin.lower f.axis := by
  rfl

/-- Complement `C_H` of a halfspace `H` of `S_min` (`main.tex:172`). -/
def complHalfspace (Smin : AxisBox) (f : Face) : Set Point3 :=
  (halfspace Smin f)ᶜ

theorem mem_complHalfspace_iff {Smin : AxisBox} {f : Face} {p : Point3} :
    p ∈ complHalfspace Smin f ↔ p ∉ halfspace Smin f := by rfl

/-- Open infinite half-prism extending face `f` of `S` outward (`main.tex:140`). -/
def openHalfPrism (S : AxisBox) (f : Face) : Set Point3 :=
  { p | p ∈ halfspace S f ∧
      ∀ j : Fin 3, j ≠ f.axis → S.lower j ≤ p j ∧ p j ≤ S.upper j }

theorem mem_openHalfPrism_iff {S : AxisBox} {f : Face} {p : Point3} :
    p ∈ openHalfPrism S f ↔
      p ∈ halfspace S f ∧ ∀ j : Fin 3, j ≠ f.axis → S.lower j ≤ p j ∧ p j ≤ S.upper j := by
  rfl

/-- Condition that extending `S_min` outward in each of the 6 directions hits a blue point,
so `S_max` is finite (`main.tex:140`). -/
def HasFiniteMaxBox (R B : Finset Point3) (hR : R.Nonempty) : Prop :=
  ∀ f : Face, ∃ b ∈ B, b ∈ openHalfPrism (minEnclosingBox R hR) f

theorem hasFiniteMaxBox_iff {R B : Finset Point3} {hR : R.Nonempty} :
    HasFiniteMaxBox R B hR ↔ ∀ f : Face, ∃ b ∈ B, b ∈ openHalfPrism (minEnclosingBox R hR) f := by
  rfl

/-- Strict general position: no two distinct points in `R ∪ B` share an `x`, `y`, or `z`
coordinate. -/
def IsGeneralPosition (R B : Finset Point3) : Prop :=
  ∀ p ∈ R ∪ B, ∀ q ∈ R ∪ B, p ≠ q → ∀ i : Fin 3, p i ≠ q i

theorem isGeneralPosition_iff {R B : Finset Point3} :
    IsGeneralPosition R B ↔ ∀ p ∈ R ∪ B, ∀ q ∈ R ∪ B, p ≠ q → ∀ i : Fin 3, p i ≠ q i := by
  rfl

/-- Standing hypotheses of Sections 1–2 (`main.tex:47, 139-140`): nonempty red set `R`,
inevitable blue points in `S_min` already discarded (`B ∩ S_min = ∅`), finite `S_max`, and
general position. -/
structure StandingHyps (R B : Finset Point3) : Prop where
  /-- Nonempty red point set `R`. -/
  red_nonempty : R.Nonempty
  /-- Inevitable blue points inside `S_min` have been discarded (`main.tex:139`). -/
  blue_disjoint_minBox : ∀ b ∈ B, b ∉ minEnclosingBox R red_nonempty
  /-- Extending `S_min` in every direction hits a blue point (`main.tex:140`). -/
  finite_maxBox : HasFiniteMaxBox R B red_nonempty
  /-- General position: all points in `R ∪ B` have pairwise distinct `x`, `y`, `z` coordinates. -/
  general_position : IsGeneralPosition R B

/-- Blue points in `B` lying in the open half-prism extending face `f` of `S_min`. -/
noncomputable def facePrismBlue (R B : Finset Point3) (hR : R.Nonempty) (f : Face) :
    Finset Point3 := by
  classical
  exact B.filter (fun p => p ∈ openHalfPrism (minEnclosingBox R hR) f)

theorem mem_facePrismBlue_iff {R B : Finset Point3} {hR : R.Nonempty} {f : Face} {p : Point3} :
    p ∈ facePrismBlue R B hR f ↔ p ∈ B ∧ p ∈ openHalfPrism (minEnclosingBox R hR) f := by
  classical
  simp [facePrismBlue]

theorem facePrismBlue_nonempty (R B : Finset Point3) (hR : R.Nonempty)
    (hfin : HasFiniteMaxBox R B hR) (f : Face) :
    (facePrismBlue R B hR f).Nonempty := by
  obtain ⟨b, hbB, hbp⟩ := hfin f
  exact ⟨b, mem_facePrismBlue_iff.mpr ⟨hbB, hbp⟩⟩

/-- Maximum enclosing box `S_max` obtained by extending `S_min` outward in each direction until
hitting a blue point (`main.tex:140`). -/
noncomputable def maxEnclosingBox (R B : Finset Point3) (hR : R.Nonempty)
    (hfin : HasFiniteMaxBox R B hR) : AxisBox where
  lower i :=
    let f : Face := Face.toAxisBool.symm (i, false)
    ((facePrismBlue R B hR f).image fun p : Point3 => p i).max'
      ((facePrismBlue_nonempty R B hR hfin f).image _)
  upper i :=
    let f : Face := Face.toAxisBool.symm (i, true)
    ((facePrismBlue R B hR f).image fun p : Point3 => p i).min'
      ((facePrismBlue_nonempty R B hR hfin f).image _)
  hle i := by
    let fLo : Face := Face.toAxisBool.symm (i, false)
    let fHi : Face := Face.toAxisBool.symm (i, true)
    have hLo_mem := Finset.max'_mem ((facePrismBlue R B hR fLo).image fun p : Point3 => p i)
      ((facePrismBlue_nonempty R B hR hfin fLo).image _)
    have hHi_mem := Finset.min'_mem ((facePrismBlue R B hR fHi).image fun p : Point3 => p i)
      ((facePrismBlue_nonempty R B hR hfin fHi).image _)
    obtain ⟨pLo, hpLo, hpLo_eq⟩ := Finset.mem_image.mp hLo_mem
    obtain ⟨pHi, hpHi, hpHi_eq⟩ := Finset.mem_image.mp hHi_mem
    have hpLo' := (mem_facePrismBlue_iff.mp hpLo).2.1
    have hpHi' := (mem_facePrismBlue_iff.mp hpHi).2.1
    have haxLo : fLo.axis = i := by simp [fLo, Face.axis]
    have hisLo : fLo.isUpper = false := by simp [fLo, Face.isUpper]
    have haxHi : fHi.axis = i := by simp [fHi, Face.axis]
    have hisHi : fHi.isUpper = true := by simp [fHi, Face.isUpper]
    simp only [mem_halfspace_iff, haxLo, hisLo, Bool.false_eq_true, ↓reduceIte] at hpLo'
    simp only [mem_halfspace_iff, haxHi, hisHi, ↓reduceIte] at hpHi'
    rw [← hpLo_eq, ← hpHi_eq]
    exact hpLo'.le.trans (((minEnclosingBox R hR).hle i).trans hpHi'.le)

theorem maxEnclosingBox_lower (R B : Finset Point3) (hR : R.Nonempty)
    (hfin : HasFiniteMaxBox R B hR) (i : Fin 3) :
    (maxEnclosingBox R B hR hfin).lower i =
      ((facePrismBlue R B hR (Face.toAxisBool.symm (i, false))).image fun p : Point3 => p i).max'
        ((facePrismBlue_nonempty R B hR hfin _).image _) := by
  rfl

theorem maxEnclosingBox_upper (R B : Finset Point3) (hR : R.Nonempty)
    (hfin : HasFiniteMaxBox R B hR) (i : Fin 3) :
    (maxEnclosingBox R B hR hfin).upper i =
      ((facePrismBlue R B hR (Face.toAxisBool.symm (i, true))).image fun p : Point3 => p i).min'
        ((facePrismBlue_nonempty R B hR hfin _).image _) := by
  rfl

/-! ### The 26-Region Partition (`main.tex:141-151`) -/

/-- Relative coordinate position with respect to an interval `[a, b]`: below (`neg`), inside
(`mid`), or above (`pos`). -/
inductive SideSign : Type
  | neg
  | mid
  | pos
  deriving DecidableEq, Repr

namespace SideSign

/-- Equivalence `SideSign ≃ Fin 3` for finite enumeration. -/
@[expose] def toFin : SideSign ≃ Fin 3 where
  toFun
    | .neg => 0
    | .mid => 1
    | .pos => 2
  invFun
    | 0 => .neg
    | 1 => .mid
    | 2 => .pos
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype SideSign := Fintype.ofEquiv (Fin 3) toFin.symm

end SideSign

/-- Index type for the 26 regions around `S_min` (`main.tex:141-151`): all triples of coordinate
signs `(s 0, s 1, s 2)` other than `(mid, mid, mid)`. -/
structure Region26 : Type where
  /-- Coordinate sign along each of the 3 axes (`neg`, `mid`, `pos`). -/
  sign : Fin 3 → SideSign
  /-- Excludes the central `S_min` cell `(mid, mid, mid)`. -/
  ne_mid : sign ≠ fun _ => .mid
  deriving DecidableEq

namespace Region26

instance : Fintype Region26 :=
  Fintype.ofEquiv { s : Fin 3 → SideSign // s ≠ fun _ => .mid }
    { toFun := fun s => ⟨s.1, s.2⟩
      invFun := fun r => ⟨r.sign, r.ne_mid⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Number of axes on which region `r` lies strictly outside `S_min`. -/
@[expose] def nonMidCount (r : Region26) : ℕ :=
  (Finset.univ.filter fun i : Fin 3 => r.sign i ≠ .mid).card

/-- A side region has exactly 1 non-mid coordinate (6 total; `main.tex:148`). -/
@[expose] def isSide (r : Region26) : Prop := r.nonMidCount = 1

/-- An edge region has exactly 2 non-mid coordinates (12 total; `main.tex:150`). -/
@[expose] def isEdge (r : Region26) : Prop := r.nonMidCount = 2

/-- A corner region has all 3 coordinates non-mid (8 total; `main.tex:145`). -/
@[expose] def isCorner (r : Region26) : Prop := r.nonMidCount = 3

theorem nonMidCount_eq (r : Region26) :
    r.nonMidCount = (Finset.univ.filter fun i : Fin 3 => r.sign i ≠ .mid).card := by rfl
theorem isSide_iff (r : Region26) : r.isSide ↔ r.nonMidCount = 1 := by rfl
theorem isEdge_iff (r : Region26) : r.isEdge ↔ r.nonMidCount = 2 := by rfl
theorem isCorner_iff (r : Region26) : r.isCorner ↔ r.nonMidCount = 3 := by rfl

instance (r : Region26) : Decidable r.isSide := inferInstanceAs (Decidable (r.nonMidCount = 1))
instance (r : Region26) : Decidable r.isEdge := inferInstanceAs (Decidable (r.nonMidCount = 2))
instance (r : Region26) : Decidable r.isCorner := inferInstanceAs (Decidable (r.nonMidCount = 3))

/-- The opposite region obtained by flipping `neg ↔ pos` on every axis. -/
@[expose] def opp (r : Region26) : Region26 where
  sign i := match r.sign i with
    | .neg => .pos
    | .mid => .mid
    | .pos => .neg
  ne_mid h := r.ne_mid <| funext fun i => by
    have hi := congr_fun h i
    cases hs : r.sign i <;> simp [hs] at hi ⊢

/-- Whether region `r` lies inside the open halfspace of face `f`. -/
@[expose] def inHalfspace (r : Region26) (f : Face) : Prop :=
  if f.isUpper then r.sign f.axis = .pos else r.sign f.axis = .neg

theorem inHalfspace_iff (r : Region26) (f : Face) :
    r.inHalfspace f ↔ if f.isUpper then r.sign f.axis = .pos else r.sign f.axis = .neg := by rfl

instance (r : Region26) (f : Face) : Decidable (r.inHalfspace f) := by
  unfold inHalfspace
  infer_instance

/-- The 1D coordinate constraint imposed by `SideSign` relative to `[a, b]`. -/
def coordInSign (a b x : ℝ) : SideSign → Prop
  | .neg => x < a
  | .mid => a ≤ x ∧ x ≤ b
  | .pos => b < x

theorem coordInSign_neg (a b x : ℝ) : coordInSign a b x .neg ↔ x < a := by rfl
theorem coordInSign_mid (a b x : ℝ) : coordInSign a b x .mid ↔ a ≤ x ∧ x ≤ b := by rfl
theorem coordInSign_pos (a b x : ℝ) : coordInSign a b x .pos ↔ b < x := by rfl

/-- Unbounded zone of region `r` around `S_min` in `ℝ³`. -/
def zone (Smin : AxisBox) (r : Region26) : Set Point3 :=
  { p | ∀ i : Fin 3, coordInSign (Smin.lower i) (Smin.upper i) (p i) (r.sign i) }

theorem mem_zone_iff {Smin : AxisBox} {r : Region26} {p : Point3} :
    p ∈ zone Smin r ↔ ∀ i : Fin 3, coordInSign (Smin.lower i) (Smin.upper i) (p i) (r.sign i) := by
  rfl

/-- Bounded region `r` inside `interior(S_max)` (`main.tex:141-151`). -/
def regionSet (Smin Smax : AxisBox) (r : Region26) : Set Point3 :=
  Smax.interior ∩ zone Smin r

theorem mem_regionSet_iff {Smin Smax : AxisBox} {r : Region26} {p : Point3} :
    p ∈ regionSet Smin Smax r ↔ p ∈ Smax.interior ∧ p ∈ zone Smin r := by rfl

/-- Named corner region `TRK` (top `+Z`, right `+X`, back `-Y`). -/
@[expose] def TRK : Region26 := ⟨![.pos, .neg, .pos], by decide⟩
/-- Named corner region `TRF` (top `+Z`, right `+X`, front `+Y`). -/
@[expose] def TRF : Region26 := ⟨![.pos, .pos, .pos], by decide⟩
/-- Named corner region `BRK` (bottom `-Z`, right `+X`, back `-Y`). -/
@[expose] def BRK : Region26 := ⟨![.pos, .neg, .neg], by decide⟩
/-- Named corner region `BRF` (bottom `-Z`, right `+X`, front `+Y`). -/
@[expose] def BRF : Region26 := ⟨![.pos, .pos, .neg], by decide⟩
/-- Named corner region `BLF` (bottom `-Z`, left `-X`, front `+Y`). -/
@[expose] def BLF : Region26 := ⟨![.neg, .pos, .neg], by decide⟩

/-- Named edge region `TK` (top `+Z`, back `-Y`, `X` mid). -/
@[expose] def TK : Region26 := ⟨![.mid, .neg, .pos], by decide⟩
/-- Named edge region `BR` (bottom `-Z`, right `+X`, `Y` mid). -/
@[expose] def BR : Region26 := ⟨![.pos, .mid, .neg], by decide⟩
/-- Named edge region `LF` (left `-X`, front `+Y`, `Z` mid). -/
@[expose] def LF : Region26 := ⟨![.neg, .pos, .mid], by decide⟩
/-- Named edge region `FR` (front `+Y`, right `+X`, `Z` mid). -/
@[expose] def FR : Region26 := ⟨![.pos, .pos, .mid], by decide⟩
/-- Named edge region `TR` (top `+Z`, right `+X`, `Y` mid). -/
@[expose] def TR : Region26 := ⟨![.pos, .mid, .pos], by decide⟩

@[simp] theorem TRK_sign_zero : TRK.sign 0 = .pos := by rfl
@[simp] theorem TRK_sign_one : TRK.sign 1 = .neg := by rfl
@[simp] theorem TRK_sign_two : TRK.sign 2 = .pos := by rfl
@[simp] theorem TRF_sign_zero : TRF.sign 0 = .pos := by rfl
@[simp] theorem TRF_sign_one : TRF.sign 1 = .pos := by rfl
@[simp] theorem TRF_sign_two : TRF.sign 2 = .pos := by rfl
@[simp] theorem BRF_sign_zero : BRF.sign 0 = .pos := by rfl
@[simp] theorem BRF_sign_one : BRF.sign 1 = .pos := by rfl
@[simp] theorem BRF_sign_two : BRF.sign 2 = .neg := by rfl

end Region26

/-! ### Separating Boxes, Supports, Candidate Boxes, MBSB, and `RP` -/

/-- A separating box for `R` and `B` contains all red points in `R` and no non-inevitable blue
points (i.e. no blue point outside `S_min`) in its open interior (`main.tex:48, 139`). -/
def IsSeparatingBox (R B : Finset Point3) (hR : R.Nonempty) (S : AxisBox) : Prop :=
  (∀ r ∈ R, r ∈ S) ∧ ∀ b ∈ B, b ∈ S.interior → b ∈ minEnclosingBox R hR

theorem isSeparatingBox_iff {R B : Finset Point3} {hR : R.Nonempty} {S : AxisBox} :
    IsSeparatingBox R B hR S ↔
      (∀ r ∈ R, r ∈ S) ∧ ∀ b ∈ B, b ∈ S.interior → b ∈ minEnclosingBox R hR := by
  rfl

/-- Point `p` supports face `f` of `S` iff `p` lies on the open face `f` of `S`
(which is the exact condition blocking outward extension of face `f`; `main.tex:165-166`). -/
def SupportsFace (S : AxisBox) (f : Face) (p : Point3) : Prop :=
  p f.axis = S.faceCoord f ∧
    ∀ j : Fin 3, j ≠ f.axis → S.lower j < p j ∧ p j < S.upper j

theorem supportsFace_iff {S : AxisBox} {f : Face} {p : Point3} :
    SupportsFace S f p ↔
      p f.axis = S.faceCoord f ∧
        ∀ j : Fin 3, j ≠ f.axis → S.lower j < p j ∧ p j < S.upper j := by
  rfl

/-- A candidate box is a positive-extent separating box supported on all 6 faces by blue points
(equivalently, cannot be extended in any direction without including a blue point in its open
interior; `main.tex:165-166`). -/
def IsCandidateBox (R B : Finset Point3) (hR : R.Nonempty) (S : AxisBox) : Prop :=
  IsSeparatingBox R B hR S ∧ (∀ i : Fin 3, S.lower i < S.upper i) ∧
    ∀ f : Face, ∃ p ∈ B, SupportsFace S f p

theorem isCandidateBox_iff {R B : Finset Point3} {hR : R.Nonempty} {S : AxisBox} :
    IsCandidateBox R B hR S ↔
      IsSeparatingBox R B hR S ∧ (∀ i : Fin 3, S.lower i < S.upper i) ∧
        ∀ f : Face, ∃ p ∈ B, SupportsFace S f p := by
  rfl

/-- A maximum-volume bichromatic separating box (MBSB) maximizes volume among all separating
boxes for `R` and `B` (`main.tex:49`). -/
def IsMBSB (R B : Finset Point3) (hR : R.Nonempty) (S : AxisBox) : Prop :=
  IsSeparatingBox R B hR S ∧ ∀ T : AxisBox, IsSeparatingBox R B hR T → T.volume ≤ S.volume

theorem isMBSB_iff {R B : Finset Point3} {hR : R.Nonempty} {S : AxisBox} :
    IsMBSB R B hR S ↔
      IsSeparatingBox R B hR S ∧ ∀ T : AxisBox, IsSeparatingBox R B hR T → T.volume ≤ S.volume := by
  rfl

/-- Maximal rectilinear polyhedron `RP` (`main.tex:176`): the union of all separating boxes for
`R` and `B`. -/
def maxRectPoly (R B : Finset Point3) (hR : R.Nonempty) : Set Point3 :=
  { q | ∃ S : AxisBox, IsSeparatingBox R B hR S ∧ q ∈ S }

theorem mem_maxRectPoly_exists_iff {R B : Finset Point3} {hR : R.Nonempty} {q : Point3} :
    q ∈ maxRectPoly R B hR ↔ ∃ S : AxisBox, IsSeparatingBox R B hR S ∧ q ∈ S := by
  rfl

end Papers.arxiv_2012_12846
