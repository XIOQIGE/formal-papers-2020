module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Function
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Dynamic Products of Ranks (`arXiv:2007.08123`)

This module defines the fundamental objects of David Eppstein's *Dynamic Products of Ranks*
(`arXiv:2007.08123`, Sections 1–2): planar point sets, coordinate ranks and products of ranks,
the quadratic lifting transformation `(x, y) ↦ (x, y, x y)`, linear objective functions,
minimization and maximization diagrams, Pareto maximality and minimality, and rigid subsets
under sequences of point insertions and deletions.

## Main definitions

* `Point2D`, `Point3D`, `HasDistinctCoords`: planar/lifted point carriers and distinct-coordinate
  rankings.
* `rankX`, `rankY`, `rankPair`, `rankProduct`: 1-based coordinate ranks and rank products.
* `shiftedProduct`, `lift3D`, `liftedLinear`, `diagramFn`: shifted product `(x - a)(y - b)`,
  3D lifting map, and equivalent linear functionals.
* `IsMaximal`, `IsMinimal`, `minCell`, `maxCell`, `bisector`: Pareto extrema and diagram cells.
* `UpdateOp`, `applyUpdate`, `applyUpdates`, `IsRigidStep`, `IsRigidSeq`: dynamic point updates
  and rigidity of a subset through a sequence of updates.

## Main results

* `shiftedProduct_eq_add_liftedLinear`, `shiftedProduct_eq_add_diagramFn`: exact algebraic
  reduction of `(x - a)(y - b)` to a linear function on the lifted 3D points.
* `rigidStep_rank_shift`, `rigidSeq_rank_shift`: through any sequence of updates for which a
  subset `S` is rigid, all ranks of points in `S` shift by a common pair of offsets `(a, b)`
  with `a < x_i` and `b < y_i`.
-/

public section

namespace Papers.arxiv_2007_08123

/-- A point in the Cartesian plane `ℝ²`. -/
abbrev Point2D : Type := ℝ × ℝ

/-- A point in three-dimensional Euclidean coordinates `ℝ³`. -/
abbrev Point3D : Type := ℝ × ℝ × ℝ

/-- A set of planar points has distinct `x`-coordinates and distinct `y`-coordinates, so each
coordinate induces a strict total ranking on the set. -/
@[expose] def HasDistinctCoords (S : Set Point2D) : Prop :=
  Set.InjOn Prod.fst S ∧ Set.InjOn Prod.snd S

/-- The 1-based `x`-rank of a point `p` within a finite point set `P`: the number of elements of
`P` with `x`-coordinate at most `p.1`. -/
noncomputable def rankX (P : Finset Point2D) (p : Point2D) : ℕ := by
  classical exact (P.filter (fun q ↦ q.1 ≤ p.1)).card

/-- The 1-based `y`-rank of a point `p` within a finite point set `P`: the number of elements of
`P` with `y`-coordinate at most `p.2`. -/
noncomputable def rankY (P : Finset Point2D) (p : Point2D) : ℕ := by
  classical exact (P.filter (fun q ↦ q.2 ≤ p.2)).card

/-- The pair of real-valued coordinate ranks `(rankX P p, rankY P p)` of `p` in `P`. -/
noncomputable def rankPair (P : Finset Point2D) (p : Point2D) : Point2D :=
  ((rankX P p : ℝ), (rankY P p : ℝ))

/-- The product of the `x`-rank and `y`-rank of `p` in `P`. -/
noncomputable def rankProduct (P : Finset Point2D) (p : Point2D) : ℕ :=
  rankX P p * rankY P p

/-- The shifted rank-product objective `(p.1 - a) * (p.2 - b)` queried with offsets `(a, b)`. -/
@[expose] def shiftedProduct (a b : ℝ) (p : Point2D) : ℝ :=
  (p.1 - a) * (p.2 - b)

/-- The quadratic lifting transformation `(x, y) ↦ (x, y, x * y)` from Section 2.1. -/
@[expose] def lift3D (p : Point2D) : Point3D :=
  (p.1, p.2, p.1 * p.2)

/-- The linear functional `-b * x - a * y + z` on lifted 3D points. -/
@[expose] def liftedLinear (a b : ℝ) (q : Point3D) : ℝ :=
  -b * q.1 - a * q.2.1 + q.2.2

/-- The linear function `g_p(a, b) = -a * p.2 - b * p.1 + p.1 * p.2` defining the minimization
and maximization diagrams (Section 2.3). -/
@[expose] def diagramFn (p q : Point2D) : ℝ :=
  -q.1 * p.2 - q.2 * p.1 + p.1 * p.2

/-- A point `p` is maximal (Pareto-maximal) in `S` if `p ∈ S` and no other point `q ∈ S` has
`p.1 ≤ q.1` and `p.2 ≤ q.2`. -/
@[expose] def IsMaximal (S : Set Point2D) (p : Point2D) : Prop :=
  p ∈ S ∧ ∀ q ∈ S, p.1 ≤ q.1 → p.2 ≤ q.2 → q = p

/-- A point `p` is minimal (Pareto-minimal) in `S` if `p ∈ S` and no other point `q ∈ S` has
`q.1 ≤ p.1` and `q.2 ≤ p.2`. -/
@[expose] def IsMinimal (S : Set Point2D) (p : Point2D) : Prop :=
  p ∈ S ∧ ∀ q ∈ S, q.1 ≤ p.1 → q.2 ≤ p.2 → q = p

/-- The cell of site `p` in the minimization diagram of `S`: all `(a, b)` where `diagramFn p`
minimizes `diagramFn r` over `r ∈ S`. -/
@[expose] def minCell (S : Set Point2D) (p : Point2D) : Set Point2D :=
  {q | ∀ r ∈ S, diagramFn p q ≤ diagramFn r q}

/-- The cell of site `p` in the maximization diagram of `S`: all `(a, b)` where `diagramFn p`
maximizes `diagramFn r` over `r ∈ S`. -/
@[expose] def maxCell (S : Set Point2D) (p : Point2D) : Set Point2D :=
  {q | ∀ r ∈ S, diagramFn r q ≤ diagramFn p q}

/-- The bisector of two sites `p` and `q` in the minimization or maximization diagram: all points
`(a, b)` where `diagramFn p (a, b) = diagramFn q (a, b)`. -/
@[expose] def bisector (p q : Point2D) : Set Point2D :=
  {r | diagramFn p r = diagramFn q r}

/-- Coordinate formula for `shiftedProduct a b p`. -/
theorem shiftedProduct_eq (a b : ℝ) (p : Point2D) :
    shiftedProduct a b p = (p.1 - a) * (p.2 - b) := rfl

/-- Monotonicity of `shiftedProduct a b` in the quadrant `x ≥ a, y ≥ b`. -/
theorem shiftedProduct_mono {a b : ℝ} {p q : Point2D}
    (hap : a ≤ p.1) (hbp : b ≤ p.2) (hx : p.1 ≤ q.1) (hy : p.2 ≤ q.2) :
    shiftedProduct a b p ≤ shiftedProduct a b q := by
  simp only [shiftedProduct]
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

/-- Coordinate formula for `diagramFn p q`. -/
theorem diagramFn_eq (p q : Point2D) :
    diagramFn p q = -q.1 * p.2 - q.2 * p.1 + p.1 * p.2 := rfl

/-- Characterization of membership in `bisector p q` via equality of `diagramFn`. -/
theorem mem_bisector_eq (p q r : Point2D) :
    r ∈ bisector p q ↔ diagramFn p r = diagramFn q r := Iff.rfl

/-- Exact algebraic identity linking the shifted product `(x - a)(y - b)` to the linear functional
on the lifted 3D point `(x, y, x * y)` (Section 2.1, equation in Lemma `lem:rigid`). -/
theorem shiftedProduct_eq_add_liftedLinear (a b : ℝ) (p : Point2D) :
    shiftedProduct a b p = a * b + liftedLinear a b (lift3D p) := by
  simp only [shiftedProduct, liftedLinear, lift3D]
  ring

/-- Exact algebraic identity linking `(x - a)(y - b)` to the linear diagram function
`diagramFn p (a, b)` (Section 2.3). -/
theorem shiftedProduct_eq_add_diagramFn (a b : ℝ) (p : Point2D) :
    shiftedProduct a b p = a * b + diagramFn p (a, b) := by
  simp only [shiftedProduct, diagramFn]
  ring

/-- Comparing `shiftedProduct a b` between two points is equivalent to comparing `liftedLinear a b`
on their 3D lifts. -/
theorem shiftedProduct_le_iff_liftedLinear (a b : ℝ) (p q : Point2D) :
    shiftedProduct a b p ≤ shiftedProduct a b q ↔
      liftedLinear a b (lift3D p) ≤ liftedLinear a b (lift3D q) := by
  rw [shiftedProduct_eq_add_liftedLinear, shiftedProduct_eq_add_liftedLinear]
  exact add_le_add_iff_left (a * b)

/-- Comparing `shiftedProduct a b` between two points is equivalent to comparing `diagramFn` at
`(a, b)`. -/
theorem shiftedProduct_le_iff_diagramFn (a b : ℝ) (p q : Point2D) :
    shiftedProduct a b p ≤ shiftedProduct a b q ↔ diagramFn p (a, b) ≤ diagramFn q (a, b) := by
  rw [shiftedProduct_eq_add_diagramFn, shiftedProduct_eq_add_diagramFn]
  exact add_le_add_iff_left (a * b)

/-- Equality of `shiftedProduct a b` between two points is equivalent to `(a, b) ∈ bisector p q`. -/
theorem shiftedProduct_eq_iff_mem_bisector (a b : ℝ) (p q : Point2D) :
    shiftedProduct a b p = shiftedProduct a b q ↔ (a, b) ∈ bisector p q := by
  rw [shiftedProduct_eq_add_diagramFn, shiftedProduct_eq_add_diagramFn]
  simp only [bisector, Set.mem_ofPred_eq, add_right_inj]

/-- Every element `p ∈ P` has strictly positive `x`-rank (`1 ≤ rankX P p`). -/
theorem rankX_pos_of_mem {P : Finset Point2D} {p : Point2D} (hp : p ∈ P) :
    0 < rankX P p := by
  classical
  unfold rankX
  refine Finset.card_pos.mpr ⟨p, ?_⟩
  exact Finset.mem_filter.mpr ⟨hp, le_rfl⟩

/-- Every element `p ∈ P` has strictly positive `y`-rank (`1 ≤ rankY P p`). -/
theorem rankY_pos_of_mem {P : Finset Point2D} {p : Point2D} (hp : p ∈ P) :
    0 < rankY P p := by
  classical
  unfold rankY
  refine Finset.card_pos.mpr ⟨p, ?_⟩
  exact Finset.mem_filter.mpr ⟨hp, le_rfl⟩

/-- The `x`-rank of any point in `P` is at most `P.card`. -/
theorem rankX_le_card (P : Finset Point2D) (p : Point2D) : rankX P p ≤ P.card := by
  classical
  unfold rankX
  exact Finset.card_filter_le P _

/-- The `y`-rank of any point in `P` is at most `P.card`. -/
theorem rankY_le_card (P : Finset Point2D) (p : Point2D) : rankY P p ≤ P.card := by
  classical
  unfold rankY
  exact Finset.card_filter_le P _

/-- If `p, q ∈ P` satisfy `p.1 < q.1`, then `rankX P p < rankX P q`. -/
theorem rankX_lt_of_fst_lt {P : Finset Point2D} {p q : Point2D}
    (hq : q ∈ P) (h : p.1 < q.1) : rankX P p < rankX P q := by
  classical
  unfold rankX
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, hr.2.trans h.le⟩
  · intro heq
    have hq_mem : q ∈ P.filter (fun r ↦ r.1 ≤ q.1) := Finset.mem_filter.mpr ⟨hq, le_rfl⟩
    rw [← heq, Finset.mem_filter] at hq_mem
    linarith

/-- If `p, q ∈ P` satisfy `p.2 < q.2`, then `rankY P p < rankY P q`. -/
theorem rankY_lt_of_snd_lt {P : Finset Point2D} {p q : Point2D}
    (hq : q ∈ P) (h : p.2 < q.2) : rankY P p < rankY P q := by
  classical
  unfold rankY
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, hr.2.trans h.le⟩
  · intro heq
    have hq_mem : q ∈ P.filter (fun r ↦ r.2 ≤ q.2) := Finset.mem_filter.mpr ⟨hq, le_rfl⟩
    rw [← heq, Finset.mem_filter] at hq_mem
    linarith

/-- The first coordinate of `rankPair P p` is the real cast of `rankX P p`. -/
theorem rankPair_fst (P : Finset Point2D) (p : Point2D) :
    (rankPair P p).1 = (rankX P p : ℝ) := by rfl

/-- The second coordinate of `rankPair P p` is the real cast of `rankY P p`. -/
theorem rankPair_snd (P : Finset Point2D) (p : Point2D) :
    (rankPair P p).2 = (rankY P p : ℝ) := by rfl

/-- Real-valued cast of `rankProduct P p` in terms of `rankPair P p`. -/
theorem rankProduct_cast_eq (P : Finset Point2D) (p : Point2D) :
    (rankProduct P p : ℝ) = (rankPair P p).1 * (rankPair P p).2 := by
  simp only [rankProduct, rankPair, Nat.cast_mul]

/-- The product of ranks equals `rankX P p * rankY P p`. -/
theorem rankProduct_eq (P : Finset Point2D) (p : Point2D) :
    rankProduct P p = rankX P p * rankY P p := by rfl

/-- Monotonicity of `rankX` in the `x`-coordinate. -/
theorem rankX_mono {P : Finset Point2D} {p q : Point2D} (h : p.1 ≤ q.1) :
    rankX P p ≤ rankX P q := by
  classical
  unfold rankX
  refine Finset.card_le_card fun r hr ↦ ?_
  simp only [Finset.mem_filter] at hr ⊢
  exact ⟨hr.1, hr.2.trans h⟩

/-- Monotonicity of `rankY` in the `y`-coordinate. -/
theorem rankY_mono {P : Finset Point2D} {p q : Point2D} (h : p.2 ≤ q.2) :
    rankY P p ≤ rankY P q := by
  classical
  unfold rankY
  refine Finset.card_le_card fun r hr ↦ ?_
  simp only [Finset.mem_filter] at hr ⊢
  exact ⟨hr.1, hr.2.trans h⟩

/-- If `q ∈ P` and `p.1 < q.1`, then `(rankPair P p).1 < (rankPair P q).1`. -/
theorem rankPair_fst_lt_of_fst_lt {P : Finset Point2D} {p q : Point2D}
    (hq : q ∈ P) (h : p.1 < q.1) : (rankPair P p).1 < (rankPair P q).1 := by
  simp only [rankPair, Nat.cast_lt]
  exact rankX_lt_of_fst_lt hq h

/-- If `q ∈ P` and `p.2 < q.2`, then `(rankPair P p).2 < (rankPair P q).2`. -/
theorem rankPair_snd_lt_of_snd_lt {P : Finset Point2D} {p q : Point2D}
    (hq : q ∈ P) (h : p.2 < q.2) : (rankPair P p).2 < (rankPair P q).2 := by
  simp only [rankPair, Nat.cast_lt]
  exact rankY_lt_of_snd_lt hq h

/-- Under `HasDistinctCoords`, the 1-based `x`-rank of `p ∈ P` equals `1` plus the count of
strictly smaller `x`-coordinates in any duplicate-free key list `ks` matching `P`'s `x`-values. -/
theorem rankX_eq_countP_lt_add_one {P : Finset Point2D} {p : Point2D}
    (hdist : HasDistinctCoords (P : Set Point2D)) (hp : p ∈ P)
    (ks : List ℝ) (hnd : ks.Nodup) (hmem : ∀ x, x ∈ ks ↔ ∃ q ∈ P, q.1 = x) :
    rankX P p = ks.countP (fun x ↦ decide (x < p.1)) + 1 := by
  classical
  set S_lt := P.filter (fun q ↦ q.1 < p.1)
  have hle_eq : P.filter (fun q ↦ q.1 ≤ p.1) = insert p S_lt := by
    ext q
    simp only [S_lt, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hqP, hqle⟩
      rcases eq_or_lt_of_le hqle with heq | hlt
      · exact Or.inl (hdist.1 hqP hp heq)
      · exact Or.inr ⟨hqP, hlt⟩
    · rintro (rfl | ⟨hqP, hlt⟩)
      · exact ⟨hp, le_rfl⟩
      · exact ⟨hqP, hlt.le⟩
  have hp_not : p ∉ S_lt := by simp [S_lt]
  have hcard_le : rankX P p = S_lt.card + 1 := by
    unfold rankX; rw [hle_eq, Finset.card_insert_of_notMem hp_not]
  have himg_eq : (ks.filter (fun x ↦ decide (x < p.1))).toFinset = S_lt.image Prod.fst := by
    ext x
    simp only [S_lt, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image,
      Finset.mem_filter, hmem]
    constructor
    · rintro ⟨⟨q, hqP, rfl⟩, hlt⟩; exact ⟨q, ⟨hqP, hlt⟩, rfl⟩
    · rintro ⟨q, ⟨hqP, hlt⟩, rfl⟩; exact ⟨⟨q, hqP, rfl⟩, hlt⟩
  have hinj : Set.InjOn Prod.fst (S_lt : Set Point2D) := fun a ha b hb h ↦
    hdist.1 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h
  have hcnt : ks.countP (fun x ↦ decide (x < p.1)) = S_lt.card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _), himg_eq,
      Finset.card_image_of_injOn hinj]
  omega

/-- Under `HasDistinctCoords`, the 1-based `y`-rank of `p ∈ P` equals `1` plus the count of
strictly smaller `y`-coordinates in any duplicate-free key list `ks` matching `P`'s `y`-values. -/
theorem rankY_eq_countP_lt_add_one {P : Finset Point2D} {p : Point2D}
    (hdist : HasDistinctCoords (P : Set Point2D)) (hp : p ∈ P)
    (ks : List ℝ) (hnd : ks.Nodup) (hmem : ∀ y, y ∈ ks ↔ ∃ q ∈ P, q.2 = y) :
    rankY P p = ks.countP (fun y ↦ decide (y < p.2)) + 1 := by
  classical
  set S_lt := P.filter (fun q ↦ q.2 < p.2)
  have hle_eq : P.filter (fun q ↦ q.2 ≤ p.2) = insert p S_lt := by
    ext q
    simp only [S_lt, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hqP, hqle⟩
      rcases eq_or_lt_of_le hqle with heq | hlt
      · exact Or.inl (hdist.2 hqP hp heq)
      · exact Or.inr ⟨hqP, hlt⟩
    · rintro (rfl | ⟨hqP, hlt⟩)
      · exact ⟨hp, le_rfl⟩
      · exact ⟨hqP, hlt.le⟩
  have hp_not : p ∉ S_lt := by simp [S_lt]
  have hcard_le : rankY P p = S_lt.card + 1 := by
    unfold rankY; rw [hle_eq, Finset.card_insert_of_notMem hp_not]
  have himg_eq : (ks.filter (fun y ↦ decide (y < p.2))).toFinset = S_lt.image Prod.snd := by
    ext y
    simp only [S_lt, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image,
      Finset.mem_filter, hmem]
    constructor
    · rintro ⟨⟨q, hqP, rfl⟩, hlt⟩; exact ⟨q, ⟨hqP, hlt⟩, rfl⟩
    · rintro ⟨q, ⟨hqP, hlt⟩, rfl⟩; exact ⟨⟨q, hqP, rfl⟩, hlt⟩
  have hinj : Set.InjOn Prod.snd (S_lt : Set Point2D) := fun a ha b hb h ↦
    hdist.2 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h
  have hcnt : ks.countP (fun y ↦ decide (y < p.2)) = S_lt.card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _), himg_eq,
      Finset.card_image_of_injOn hinj]
  omega

/-- Expressing `rankProduct P' p` as `shiftedProduct a b (rankPair P p)` from coordinate offsets. -/
theorem rankProduct_eq_shiftedProduct_of_offset {P P' : Finset Point2D} {p : Point2D} {a b : ℝ}
    (hx : (rankX P' p : ℝ) = (rankPair P p).1 - a)
    (hy : (rankY P' p : ℝ) = (rankPair P p).2 - b) :
    (rankProduct P' p : ℝ) = shiftedProduct a b (rankPair P p) := by
  simp only [rankProduct, Nat.cast_mul, shiftedProduct, hx, hy]

/-- When `P` has distinct coordinates, `rankPair P` preserves distinct coordinates on `P`. -/
theorem hasDistinctCoords_rankPair {P : Finset Point2D}
    (hdist : HasDistinctCoords (P : Set Point2D)) :
    HasDistinctCoords (rankPair P '' (P : Set Point2D)) := by
  constructor
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hfst
    have hrx : rankX P p = rankX P q := Nat.cast_injective hfst
    have hpq1 : p.1 = q.1 := by
      rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
      · exact absurd hrx (ne_of_lt (rankX_lt_of_fst_lt hq hlt))
      · exact heq
      · exact absurd hrx.symm (ne_of_lt (rankX_lt_of_fst_lt hp hgt))
    have hpq : p = q := hdist.1 hp hq hpq1
    rw [hpq]
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hsnd
    have hry : rankY P p = rankY P q := Nat.cast_injective hsnd
    have hpq2 : p.2 = q.2 := by
      rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
      · exact absurd hry (ne_of_lt (rankY_lt_of_snd_lt hq hlt))
      · exact heq
      · exact absurd hry.symm (ne_of_lt (rankY_lt_of_snd_lt hp hgt))
    have hpq : p = q := hdist.2 hp hq hpq2
    rw [hpq]

/-- A dynamic update operation on a planar point set: either inserting or deleting a point. -/
inductive UpdateOp : Type where
  /-- Insert a point into the dynamic set. -/
  | insert (p : Point2D) : UpdateOp
  /-- Delete a point from the dynamic set. -/
  | delete (p : Point2D) : UpdateOp

/-- The point acted upon by an `UpdateOp`. -/
@[expose] def UpdateOp.point : UpdateOp → Point2D
  | .insert p => p
  | .delete p => p

/-- Apply a single insertion or deletion to a finite point set. -/
noncomputable def applyUpdate (P : Finset Point2D) : UpdateOp → Finset Point2D
  | .insert p => by classical exact insert p P
  | .delete p => by classical exact P.erase p

/-- Apply a sequence of updates from left to right. -/
noncomputable def applyUpdates (P : Finset Point2D) (ops : List UpdateOp) : Finset Point2D :=
  ops.foldl applyUpdate P

/-- Membership characterization for `applyUpdate P (.insert p)`. -/
theorem mem_applyUpdate_insert (P : Finset Point2D) (p q : Point2D) :
    q ∈ applyUpdate P (.insert p) ↔ q = p ∨ q ∈ P := by
  classical simp [applyUpdate]

/-- Membership characterization for `applyUpdate P (.delete p)`. -/
theorem mem_applyUpdate_delete (P : Finset Point2D) (p q : Point2D) :
    q ∈ applyUpdate P (.delete p) ↔ q ≠ p ∧ q ∈ P := by
  classical simp [applyUpdate]

/-- Applying an empty sequence of updates leaves `P` unchanged. -/
theorem applyUpdates_nil (P : Finset Point2D) : applyUpdates P [] = P := by rfl

/-- Applying a cons update sequence folds `applyUpdate` from left to right. -/
theorem applyUpdates_cons (P : Finset Point2D) (op : UpdateOp) (ops : List UpdateOp) :
    applyUpdates P (op :: ops) = applyUpdates (applyUpdate P op) ops := by rfl

/-- Applying concatenated update sequences equals sequential application. -/
theorem applyUpdates_append (P : Finset Point2D) (ops₁ ops₂ : List UpdateOp) :
    applyUpdates P (ops₁ ++ ops₂) = applyUpdates (applyUpdates P ops₁) ops₂ := by
  simp only [applyUpdates, List.foldl_append]

/-- A single update `op` is rigid with respect to a subset `S ⊆ P` if the updated point `q` is not
in `S` and does not lie in either coordinate interval spanned by `S` (i.e., `q.1` lies strictly
below all `x`-coordinates of `S` or strictly above all `x`-coordinates of `S`, and similarly for
`q.2`; Section 2.1). -/
@[expose] def IsRigidStep (S : Finset Point2D) (op : UpdateOp) : Prop :=
  op.point ∉ S ∧
    ((∀ p ∈ S, op.point.1 < p.1) ∨ (∀ p ∈ S, p.1 < op.point.1)) ∧
    ((∀ p ∈ S, op.point.2 < p.2) ∨ (∀ p ∈ S, p.2 < op.point.2))

/-- A subset `S` is rigid through a sequence of updates `ops` if every update in `ops` satisfies
`IsRigidStep S`. -/
@[expose] def IsRigidSeq (S : Finset Point2D) (ops : List UpdateOp) : Prop :=
  ∀ op ∈ ops, IsRigidStep S op

/-- A rigid update preserves membership of `S` inside the point set `P`. -/
theorem subset_applyUpdate_of_rigidStep {S P : Finset Point2D} {op : UpdateOp}
    (hSP : S ⊆ P) (hrig : IsRigidStep S op) : S ⊆ applyUpdate P op := by
  classical
  cases op with
  | insert q =>
    intro p hp
    simp only [applyUpdate]
    exact Finset.mem_insert_of_mem (hSP hp)
  | delete q =>
    intro p hp
    simp only [applyUpdate]
    refine Finset.mem_erase.mpr ⟨?_, hSP hp⟩
    intro heq
    exact hrig.1 (heq ▸ hp)

/-- Helper: inserting a point `q` shifts `rankX` by `+1` if `q ∉ P ∧ q.1 ≤ p.1`, else `0`. -/
private theorem rankX_insert_eq (P : Finset Point2D) (q p : Point2D) :
    (rankX (applyUpdate P (.insert q)) p : ℤ) =
      (rankX P p : ℤ) + if q ∉ P ∧ q.1 ≤ p.1 then 1 else 0 := by
  classical
  simp only [applyUpdate, rankX]
  by_cases hqP : q ∈ P
  · simp [hqP]
  · by_cases hle : q.1 ≤ p.1
    · have hflt : (insert q P).filter (fun r ↦ r.1 ≤ p.1) =
          insert q (P.filter (fun r ↦ r.1 ≤ p.1)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hr, hrle⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hr, hrle⟩
        · rintro (rfl | ⟨hr, hrle⟩)
          · exact ⟨Or.inl rfl, hle⟩
          · exact ⟨Or.inr hr, hrle⟩
      have hqnot : q ∉ P.filter (fun r ↦ r.1 ≤ p.1) := by simp [hqP]
      rw [hflt, Finset.card_insert_of_notMem hqnot]
      simp [hqP, hle]
    · have hflt : (insert q P).filter (fun r ↦ r.1 ≤ p.1) =
          P.filter (fun r ↦ r.1 ≤ p.1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hr, hrle⟩
          · exact absurd hrle hle
          · exact ⟨hr, hrle⟩
        · rintro ⟨hr, hrle⟩
          exact ⟨Or.inr hr, hrle⟩
      rw [hflt]
      simp [hqP, hle]

/-- Helper: deleting a point `q` shifts `rankX` by `-1` if `q ∈ P ∧ q.1 ≤ p.1`, else `0`. -/
private theorem rankX_delete_eq (P : Finset Point2D) (q p : Point2D) :
    (rankX (applyUpdate P (.delete q)) p : ℤ) =
      (rankX P p : ℤ) - if q ∈ P ∧ q.1 ≤ p.1 then 1 else 0 := by
  classical
  simp only [applyUpdate, rankX]
  by_cases hqP : q ∈ P
  · by_cases hle : q.1 ≤ p.1
    · have hflt : (P.erase q).filter (fun r ↦ r.1 ≤ p.1) =
          (P.filter (fun r ↦ r.1 ≤ p.1)).erase q := by
        ext r; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      have hqmem : q ∈ P.filter (fun r ↦ r.1 ≤ p.1) := Finset.mem_filter.mpr ⟨hqP, hle⟩
      have hcard : ((P.filter (fun r ↦ r.1 ≤ p.1)).erase q).card + 1 =
          (P.filter (fun r ↦ r.1 ≤ p.1)).card :=
        Finset.card_erase_add_one hqmem
      rw [hflt]
      simp only [hqP, hle, and_self, ↓reduceIte]
      omega
    · have hflt : (P.erase q).filter (fun r ↦ r.1 ≤ p.1) =
          P.filter (fun r ↦ r.1 ≤ p.1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
        · rintro ⟨⟨_, hr⟩, hrle⟩; exact ⟨hr, hrle⟩
        · rintro ⟨hr, hrle⟩
          refine ⟨⟨?_, hr⟩, hrle⟩
          rintro rfl
          exact hle hrle
      rw [hflt]
      simp [hqP, hle]
  · rw [Finset.erase_eq_of_notMem hqP]
    simp [hqP]

/-- Helper: inserting a point `q` shifts `rankY` by `+1` if `q ∉ P ∧ q.2 ≤ p.2`, else `0`. -/
private theorem rankY_insert_eq (P : Finset Point2D) (q p : Point2D) :
    (rankY (applyUpdate P (.insert q)) p : ℤ) =
      (rankY P p : ℤ) + if q ∉ P ∧ q.2 ≤ p.2 then 1 else 0 := by
  classical
  simp only [applyUpdate, rankY]
  by_cases hqP : q ∈ P
  · simp [hqP]
  · by_cases hle : q.2 ≤ p.2
    · have hflt : (insert q P).filter (fun r ↦ r.2 ≤ p.2) =
          insert q (P.filter (fun r ↦ r.2 ≤ p.2)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hr, hrle⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hr, hrle⟩
        · rintro (rfl | ⟨hr, hrle⟩)
          · exact ⟨Or.inl rfl, hle⟩
          · exact ⟨Or.inr hr, hrle⟩
      have hqnot : q ∉ P.filter (fun r ↦ r.2 ≤ p.2) := by simp [hqP]
      rw [hflt, Finset.card_insert_of_notMem hqnot]
      simp [hqP, hle]
    · have hflt : (insert q P).filter (fun r ↦ r.2 ≤ p.2) =
          P.filter (fun r ↦ r.2 ≤ p.2) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hr, hrle⟩
          · exact absurd hrle hle
          · exact ⟨hr, hrle⟩
        · rintro ⟨hr, hrle⟩
          exact ⟨Or.inr hr, hrle⟩
      rw [hflt]
      simp [hqP, hle]

/-- Helper: deleting a point `q` shifts `rankY` by `-1` if `q ∈ P ∧ q.2 ≤ p.2`, else `0`. -/
private theorem rankY_delete_eq (P : Finset Point2D) (q p : Point2D) :
    (rankY (applyUpdate P (.delete q)) p : ℤ) =
      (rankY P p : ℤ) - if q ∈ P ∧ q.2 ≤ p.2 then 1 else 0 := by
  classical
  simp only [applyUpdate, rankY]
  by_cases hqP : q ∈ P
  · by_cases hle : q.2 ≤ p.2
    · have hflt : (P.erase q).filter (fun r ↦ r.2 ≤ p.2) =
          (P.filter (fun r ↦ r.2 ≤ p.2)).erase q := by
        ext r; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      have hqmem : q ∈ P.filter (fun r ↦ r.2 ≤ p.2) := Finset.mem_filter.mpr ⟨hqP, hle⟩
      have hcard : ((P.filter (fun r ↦ r.2 ≤ p.2)).erase q).card + 1 =
          (P.filter (fun r ↦ r.2 ≤ p.2)).card :=
        Finset.card_erase_add_one hqmem
      rw [hflt]
      simp only [hqP, hle, and_self, ↓reduceIte]
      omega
    · have hflt : (P.erase q).filter (fun r ↦ r.2 ≤ p.2) =
          P.filter (fun r ↦ r.2 ≤ p.2) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
        · rintro ⟨⟨_, hr⟩, hrle⟩; exact ⟨hr, hrle⟩
        · rintro ⟨hr, hrle⟩
          refine ⟨⟨?_, hr⟩, hrle⟩
          rintro rfl
          exact hle hrle
      rw [hflt]
      simp [hqP, hle]
  · rw [Finset.erase_eq_of_notMem hqP]
    simp [hqP]

/-- A single rigid update shifts the `x`-ranks of all points in `S` by a common integer `dx` and
the `y`-ranks of all points in `S` by a common integer `dy`. -/
theorem rigidStep_rank_shift {S P : Finset Point2D} {op : UpdateOp}
    (hrig : IsRigidStep S op) :
    ∃ dx dy : ℤ, ∀ p ∈ S,
      (rankX (applyUpdate P op) p : ℤ) = (rankX P p : ℤ) + dx ∧
      (rankY (applyUpdate P op) p : ℤ) = (rankY P p : ℤ) + dy := by
  obtain ⟨_, hx, hy⟩ := hrig
  cases op with
  | insert q =>
    dsimp only [UpdateOp.point] at hx hy
    have hdx : ∃ dx : ℤ, ∀ p ∈ S,
        (rankX (applyUpdate P (.insert q)) p : ℤ) = (rankX P p : ℤ) + dx := by
      rcases hx with hlt | hgt
      · refine ⟨if q ∉ P then 1 else 0, fun p hp ↦ ?_⟩
        rw [rankX_insert_eq]
        have hle : q.1 ≤ p.1 := (hlt p hp).le
        by_cases hqP : q ∈ P <;> simp [hqP, hle]
      · refine ⟨0, fun p hp ↦ ?_⟩
        rw [rankX_insert_eq]
        have hnle : ¬ q.1 ≤ p.1 := not_le.mpr (hgt p hp)
        simp [hnle]
    have hdy : ∃ dy : ℤ, ∀ p ∈ S,
        (rankY (applyUpdate P (.insert q)) p : ℤ) = (rankY P p : ℤ) + dy := by
      rcases hy with hlt | hgt
      · refine ⟨if q ∉ P then 1 else 0, fun p hp ↦ ?_⟩
        rw [rankY_insert_eq]
        have hle : q.2 ≤ p.2 := (hlt p hp).le
        by_cases hqP : q ∈ P <;> simp [hqP, hle]
      · refine ⟨0, fun p hp ↦ ?_⟩
        rw [rankY_insert_eq]
        have hnle : ¬ q.2 ≤ p.2 := not_le.mpr (hgt p hp)
        simp [hnle]
    obtain ⟨dx, hdx⟩ := hdx
    obtain ⟨dy, hdy⟩ := hdy
    exact ⟨dx, dy, fun p hp ↦ ⟨hdx p hp, hdy p hp⟩⟩
  | delete q =>
    dsimp only [UpdateOp.point] at hx hy
    have hdx : ∃ dx : ℤ, ∀ p ∈ S,
        (rankX (applyUpdate P (.delete q)) p : ℤ) = (rankX P p : ℤ) + dx := by
      rcases hx with hlt | hgt
      · refine ⟨-(if q ∈ P then 1 else 0), fun p hp ↦ ?_⟩
        rw [rankX_delete_eq]
        have hle : q.1 ≤ p.1 := (hlt p hp).le
        by_cases hqP : q ∈ P <;> simp [hqP, hle, sub_eq_add_neg]
      · refine ⟨0, fun p hp ↦ ?_⟩
        rw [rankX_delete_eq]
        have hnle : ¬ q.1 ≤ p.1 := not_le.mpr (hgt p hp)
        simp [hnle]
    have hdy : ∃ dy : ℤ, ∀ p ∈ S,
        (rankY (applyUpdate P (.delete q)) p : ℤ) = (rankY P p : ℤ) + dy := by
      rcases hy with hlt | hgt
      · refine ⟨-(if q ∈ P then 1 else 0), fun p hp ↦ ?_⟩
        rw [rankY_delete_eq]
        have hle : q.2 ≤ p.2 := (hlt p hp).le
        by_cases hqP : q ∈ P <;> simp [hqP, hle, sub_eq_add_neg]
      · refine ⟨0, fun p hp ↦ ?_⟩
        rw [rankY_delete_eq]
        have hnle : ¬ q.2 ≤ p.2 := not_le.mpr (hgt p hp)
        simp [hnle]
    obtain ⟨dx, hdx⟩ := hdx
    obtain ⟨dy, hdy⟩ := hdy
    exact ⟨dx, dy, fun p hp ↦ ⟨hdx p hp, hdy p hp⟩⟩

/-- Throughout any sequence of updates for which `S ⊆ P` is rigid, `S` remains a subset of
`applyUpdates P ops`, all ranks shift by a common offset pair `(a, b)` satisfying `a < x_i` and
`b < y_i` (hence `a ≤ x_i` and `b ≤ y_i`), and the updated rank products equal
`shiftedProduct a b (rankPair P p)` (Section 2.1). -/
theorem rigidSeq_rank_shift {S P : Finset Point2D} {ops : List UpdateOp}
    (hSP : S ⊆ P) (hrig : IsRigidSeq S ops) :
    S ⊆ applyUpdates P ops ∧
    ∃ a b : ℝ,
      (∀ p ∈ S, a < (rankPair P p).1 ∧ b < (rankPair P p).2) ∧
      (∀ p ∈ S, (rankProduct (applyUpdates P ops) p : ℝ) = shiftedProduct a b (rankPair P p)) := by
  have hshift : ∀ (Q : Finset Point2D) (l : List UpdateOp),
      S ⊆ Q → IsRigidSeq S l →
      S ⊆ applyUpdates Q l ∧
      ∃ dx dy : ℤ, ∀ p ∈ S,
        (rankX (applyUpdates Q l) p : ℤ) = (rankX Q p : ℤ) + dx ∧
        (rankY (applyUpdates Q l) p : ℤ) = (rankY Q p : ℤ) + dy := by
    intro Q l
    induction l generalizing Q with
    | nil =>
      intro hSQ _
      exact ⟨hSQ, 0, 0, fun p _ ↦ by simp [applyUpdates]⟩
    | cons op rest ih =>
      intro hSQ hrigl
      have hstep : IsRigidStep S op := hrigl op List.mem_cons_self
      have hrest : IsRigidSeq S rest := fun o ho ↦ hrigl o (List.mem_cons_of_mem op ho)
      have hsub1 : S ⊆ applyUpdate Q op := subset_applyUpdate_of_rigidStep hSQ hstep
      obtain ⟨dx1, dy1, h1⟩ := rigidStep_rank_shift (P := Q) hstep
      obtain ⟨hsub2, dx2, dy2, h2⟩ := ih (applyUpdate Q op) hsub1 hrest
      have hfold : applyUpdates Q (op :: rest) = applyUpdates (applyUpdate Q op) rest := rfl
      rw [hfold]
      refine ⟨hsub2, dx1 + dx2, dy1 + dy2, ?_⟩
      intro p hp
      obtain ⟨hx1, hy1⟩ := h1 p hp
      obtain ⟨hx2, hy2⟩ := h2 p hp
      exact ⟨by linarith, by linarith⟩
  obtain ⟨hsub, dx, dy, hxy⟩ := hshift P ops hSP hrig
  refine ⟨hsub, (-(dx : ℝ)), (-(dy : ℝ)), ?_, ?_⟩
  · intro p hp
    obtain ⟨hx, hy⟩ := hxy p hp
    have hx_pos : (0 : ℤ) < (rankX (applyUpdates P ops) p : ℤ) :=
      Int.natCast_pos.mpr (rankX_pos_of_mem (hsub hp))
    have hy_pos : (0 : ℤ) < (rankY (applyUpdates P ops) p : ℤ) :=
      Int.natCast_pos.mpr (rankY_pos_of_mem (hsub hp))
    have hx_real : (0 : ℝ) < (rankX P p : ℝ) + (dx : ℝ) := by exact_mod_cast (hx ▸ hx_pos)
    have hy_real : (0 : ℝ) < (rankY P p : ℝ) + (dy : ℝ) := by exact_mod_cast (hy ▸ hy_pos)
    simp only [rankPair]
    exact ⟨by linarith, by linarith⟩
  · intro p hp
    obtain ⟨hx, hy⟩ := hxy p hp
    have hx_real : (rankX (applyUpdates P ops) p : ℝ) = (rankX P p : ℝ) - (-(dx : ℝ)) := by
      have : ((rankX (applyUpdates P ops) p : ℤ) : ℝ) = ((rankX P p : ℤ) + dx : ℤ) := by
        exact_mod_cast hx
      push_cast at this
      linarith
    have hy_real : (rankY (applyUpdates P ops) p : ℝ) = (rankY P p : ℝ) - (-(dy : ℝ)) := by
      have : ((rankY (applyUpdates P ops) p : ℤ) : ℝ) = ((rankY P p : ℤ) + dy : ℤ) := by
        exact_mod_cast hy
      push_cast at this
      linarith
    simp only [rankProduct, Nat.cast_mul, shiftedProduct, rankPair, hx_real, hy_real]

end Papers.arxiv_2007_08123
