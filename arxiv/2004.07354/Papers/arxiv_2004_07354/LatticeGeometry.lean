module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Crombez, Guilherme D. da Fonseca, Yan
   Gerard, "Efficient Algorithms for Battleship", arXiv:2004.07354,
   https://arxiv.org/abs/2004.07354. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_07354.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 2D Lattice Geometry, Unimodular Maps, and Chord Maximizer Lemma

This module provides the foundational 2D integer lattice geometry used throughout Section 4 of
*Efficient Algorithms for Battleship* (`arXiv:2004.07354`):

* Unimodular `GL₂(ℤ)` lattice automorphisms (`UnimodularMap`), Bézout basis completion for
  primitive lattice vectors (`UnimodularMap.sendingToE1`), and invariance of digital convexity,
  lattice width, and lattice diameter.
* **Chord Maximizer at a Vertex** (`exists_mem_shift_mem_convexHull_of_sub_mem`): for any finite
  lattice set `P`, primitive vector `v`, and `t ≥ 0`, if `conv(P)` contains a chord of length `t`
  in direction `v`, then some `a ∈ P` satisfies `a + t v ∈ conv(P)` or `a - t v ∈ conv(P)`.
* Characterization of `latticeDiameter` for digital convex sets via pairwise `gcd`
  (`latticeDiameter_eq_sup_gcd`) and existence of diameter-achieving pairs (`exists_diameter_pair`).
-/

public section

namespace Papers.arxiv_2004_07354

/-! ### Unimodular `GL₂(ℤ)` lattice automorphisms -/

/-- A unimodular `2 × 2` integer linear transformation `(x, y) ↦ (a x + b y, c x + d y)` with
determinant `±1`. -/
@[ext] structure UnimodularMap where
  /-- Top-left entry. -/
  a : ℤ
  /-- Top-right entry. -/
  b : ℤ
  /-- Bottom-left entry. -/
  c : ℤ
  /-- Bottom-right entry. -/
  d : ℤ
  /-- Unimodularity condition `a d - b c = ±1`. -/
  det_eq : a * d - b * c = 1 ∨ a * d - b * c = -1

namespace UnimodularMap

/-- Determinant of a unimodular map (`1` or `-1`). -/
@[expose] def det (M : UnimodularMap) : ℤ := M.a * M.d - M.b * M.c

/-- Action of a unimodular map on `ℤ × ℤ`. -/
@[expose] def apply (M : UnimodularMap) (p : ℤ × ℤ) : ℤ × ℤ :=
  (M.a * p.1 + M.b * p.2, M.c * p.1 + M.d * p.2)

/-- Action of a unimodular map on `ℝ × ℝ` as a linear map. -/
def toRealLinear (M : UnimodularMap) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := ((M.a : ℝ) * p.1 + (M.b : ℝ) * p.2, (M.c : ℝ) * p.1 + (M.d : ℝ) * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring

/-- Inverse unimodular map. -/
def inv (M : UnimodularMap) : UnimodularMap where
  a := M.det * M.d
  b := -(M.det * M.b)
  c := -(M.det * M.c)
  d := M.det * M.a
  det_eq := by
    have hdet : M.det = M.a * M.d - M.b * M.c := rfl
    rcases M.det_eq with h | h
    · left; rw [hdet, h]; nlinarith
    · right; rw [hdet, h]; nlinarith

/-- Transpose unimodular map (acts on dual vectors `u` so that `dot (Mᵀ u) p = dot u (M p)`). -/
def transpose (M : UnimodularMap) : UnimodularMap where
  a := M.a
  b := M.c
  c := M.b
  d := M.d
  det_eq := by
    rcases M.det_eq with h | h
    · left; linarith
    · right; linarith

@[simp] theorem transpose_a (M : UnimodularMap) : M.transpose.a = M.a := by rfl
@[simp] theorem transpose_b (M : UnimodularMap) : M.transpose.b = M.c := by rfl
@[simp] theorem transpose_c (M : UnimodularMap) : M.transpose.c = M.b := by rfl
@[simp] theorem transpose_d (M : UnimodularMap) : M.transpose.d = M.d := by rfl

@[simp] theorem transpose_transpose (M : UnimodularMap) : M.transpose.transpose = M := by
  ext <;> simp

theorem transpose_apply (M : UnimodularMap) (p : ℤ × ℤ) :
    M.transpose.apply p = (M.a * p.1 + M.c * p.2, M.b * p.1 + M.d * p.2) := by
  rfl

theorem apply_fst (M : UnimodularMap) (p : ℤ × ℤ) :
    (M.apply p).1 = M.a * p.1 + M.b * p.2 := by rfl

theorem apply_snd (M : UnimodularMap) (p : ℤ × ℤ) :
    (M.apply p).2 = M.c * p.1 + M.d * p.2 := by rfl

theorem det_ne_zero (M : UnimodularMap) : M.det ≠ 0 := by
  rcases M.det_eq with h | h <;> simp [det, h]

theorem dot_rot90_apply_e1_e2 (M : UnimodularMap) :
    dot (rot90 (M.apply (1, 0))) (M.apply (0, 1)) = M.det := by
  rw [dot_eq_sum]
  simp only [rot90, apply, det]
  ring

theorem apply_add (M : UnimodularMap) (p q : ℤ × ℤ) :
    M.apply (p + q) = M.apply p + M.apply q := by
  ext <;> simp [apply] <;> ring

theorem apply_sub (M : UnimodularMap) (p q : ℤ × ℤ) :
    M.apply (p - q) = M.apply p - M.apply q := by
  ext <;> simp [apply] <;> ring

theorem apply_smul (M : UnimodularMap) (k : ℤ) (p : ℤ × ℤ) :
    M.apply (k • p) = k • M.apply p := by
  ext <;> simp [apply] <;> ring

theorem apply_zero (M : UnimodularMap) : M.apply 0 = 0 := by
  ext <;> simp [apply]

theorem inv_apply_apply (M : UnimodularMap) (p : ℤ × ℤ) :
    M.inv.apply (M.apply p) = p := by
  have hdet : M.det = M.a * M.d - M.b * M.c := rfl
  rcases M.det_eq with h | h
  · ext
    · calc (M.inv.apply (M.apply p)).1
          = M.det * (M.a * M.d - M.b * M.c) * p.1 := by simp [inv, apply]; ring
        _ = p.1 := by rw [hdet, h]; ring
    · calc (M.inv.apply (M.apply p)).2
          = M.det * (M.a * M.d - M.b * M.c) * p.2 := by simp [inv, apply]; ring
        _ = p.2 := by rw [hdet, h]; ring
  · ext
    · calc (M.inv.apply (M.apply p)).1
          = M.det * (M.a * M.d - M.b * M.c) * p.1 := by simp [inv, apply]; ring
        _ = p.1 := by rw [hdet, h]; ring
    · calc (M.inv.apply (M.apply p)).2
          = M.det * (M.a * M.d - M.b * M.c) * p.2 := by simp [inv, apply]; ring
        _ = p.2 := by rw [hdet, h]; ring

theorem apply_inv_apply (M : UnimodularMap) (p : ℤ × ℤ) :
    M.apply (M.inv.apply p) = p := by
  have hdet : M.det = M.a * M.d - M.b * M.c := rfl
  rcases M.det_eq with h | h
  · ext
    · calc (M.apply (M.inv.apply p)).1
          = M.det * (M.a * M.d - M.b * M.c) * p.1 := by simp [inv, apply]; ring
        _ = p.1 := by rw [hdet, h]; ring
    · calc (M.apply (M.inv.apply p)).2
          = M.det * (M.a * M.d - M.b * M.c) * p.2 := by simp [inv, apply]; ring
        _ = p.2 := by rw [hdet, h]; ring
  · ext
    · calc (M.apply (M.inv.apply p)).1
          = M.det * (M.a * M.d - M.b * M.c) * p.1 := by simp [inv, apply]; ring
        _ = p.1 := by rw [hdet, h]; ring
    · calc (M.apply (M.inv.apply p)).2
          = M.det * (M.a * M.d - M.b * M.c) * p.2 := by simp [inv, apply]; ring
        _ = p.2 := by rw [hdet, h]; ring

theorem apply_injective (M : UnimodularMap) : Function.Injective M.apply :=
  Function.LeftInverse.injective M.inv_apply_apply

theorem apply_bijective (M : UnimodularMap) : Function.Bijective M.apply :=
  ⟨M.apply_injective, Function.RightInverse.surjective M.apply_inv_apply⟩

theorem toReal_apply (M : UnimodularMap) (p : ℤ × ℤ) :
    toReal (M.apply p) = M.toRealLinear (toReal p) := by
  ext <;> simp [apply, toRealLinear]

theorem toRealLinear_inv_apply (M : UnimodularMap) (x : ℝ × ℝ) :
    M.inv.toRealLinear (M.toRealLinear x) = x := by
  have hdet : M.det = M.a * M.d - M.b * M.c := rfl
  rcases M.det_eq with h | h
  · have hr : (M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ) = 1 := by exact_mod_cast h
    have hdetr : (M.det : ℝ) = 1 := by rw [hdet]; exact_mod_cast h
    ext
    · calc (M.inv.toRealLinear (M.toRealLinear x)).1
          = (M.det : ℝ) * ((M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ)) * x.1 := by
            simp [inv, toRealLinear]; ring
        _ = x.1 := by rw [hdetr, hr]; ring
    · calc (M.inv.toRealLinear (M.toRealLinear x)).2
          = (M.det : ℝ) * ((M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ)) * x.2 := by
            simp [inv, toRealLinear]; ring
        _ = x.2 := by rw [hdetr, hr]; ring
  · have hr : (M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ) = -1 := by exact_mod_cast h
    have hdetr : (M.det : ℝ) = -1 := by rw [hdet]; exact_mod_cast h
    ext
    · calc (M.inv.toRealLinear (M.toRealLinear x)).1
          = (M.det : ℝ) * ((M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ)) * x.1 := by
            simp [inv, toRealLinear]; ring
        _ = x.1 := by rw [hdetr, hr]; ring
    · calc (M.inv.toRealLinear (M.toRealLinear x)).2
          = (M.det : ℝ) * ((M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ)) * x.2 := by
            simp [inv, toRealLinear]; ring
        _ = x.2 := by rw [hdetr, hr]; ring

theorem toRealLinear_apply_inv (M : UnimodularMap) (x : ℝ × ℝ) :
    M.toRealLinear (M.inv.toRealLinear x) = x := by
  have hdet : M.det = M.a * M.d - M.b * M.c := rfl
  rcases M.det_eq with h | h
  · have hr : (M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ) = 1 := by exact_mod_cast h
    have hdetr : (M.det : ℝ) = 1 := by rw [hdet]; exact_mod_cast h
    ext
    · calc (M.toRealLinear (M.inv.toRealLinear x)).1
          = (M.det : ℝ) * ((M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ)) * x.1 := by
            simp [inv, toRealLinear]; ring
        _ = x.1 := by rw [hdetr, hr]; ring
    · calc (M.toRealLinear (M.inv.toRealLinear x)).2
          = (M.det : ℝ) * ((M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ)) * x.2 := by
            simp [inv, toRealLinear]; ring
        _ = x.2 := by rw [hdetr, hr]; ring
  · have hr : (M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ) = -1 := by exact_mod_cast h
    have hdetr : (M.det : ℝ) = -1 := by rw [hdet]; exact_mod_cast h
    ext
    · calc (M.toRealLinear (M.inv.toRealLinear x)).1
          = (M.det : ℝ) * ((M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ)) * x.1 := by
            simp [inv, toRealLinear]; ring
        _ = x.1 := by rw [hdetr, hr]; ring
    · calc (M.toRealLinear (M.inv.toRealLinear x)).2
          = (M.det : ℝ) * ((M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ)) * x.2 := by
            simp [inv, toRealLinear]; ring
        _ = x.2 := by rw [hdetr, hr]; ring

theorem dot_transpose (M : UnimodularMap) (u p : ℤ × ℤ) :
    dot (M.transpose.apply u) p = dot u (M.apply p) := by
  simp only [dot_eq_sum, transpose, apply]
  ring

theorem image_convexHull (M : UnimodularMap) (S : Finset (ℤ × ℤ)) :
    M.toRealLinear '' convexHull ℝ (toReal '' (S : Set (ℤ × ℤ))) =
      convexHull ℝ (toReal '' ((S.image M.apply : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) := by
  rw [M.toRealLinear.image_convexHull]
  congr 1
  ext x
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨M.apply p, ⟨p, hp, rfl⟩, M.toReal_apply p⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨toReal p, ⟨p, hp, rfl⟩, (M.toReal_apply p).symm⟩

theorem mem_convexHull_image_iff (M : UnimodularMap) (S : Finset (ℤ × ℤ)) (x : ℝ × ℝ) :
    M.toRealLinear x ∈ convexHull ℝ (toReal '' ((S.image M.apply : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ↔
      x ∈ convexHull ℝ (toReal '' (S : Set (ℤ × ℤ))) := by
  rw [← M.image_convexHull]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have := congrArg M.inv.toRealLinear hxy
    simp only [M.toRealLinear_inv_apply] at this
    rwa [← this]
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem isDigitalConvex_image (M : UnimodularMap) {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S) :
    IsDigitalConvex (S.image M.apply) := by
  rw [isDigitalConvex_iff]
  intro z hz
  have h1 : M.toRealLinear (toReal (M.inv.apply z)) = toReal z := by
    rw [← M.toReal_apply, M.apply_inv_apply]
  rw [← h1, M.mem_convexHull_image_iff] at hz
  have hmem : M.inv.apply z ∈ S := hS.mem_of_mem_convexHull hz
  exact Finset.mem_image.mpr ⟨M.inv.apply z, hmem, M.apply_inv_apply z⟩

theorem dirWidth_image (M : UnimodularMap) (S : Finset (ℤ × ℤ)) (u : ℤ × ℤ) :
    dirWidth (S.image M.apply) u = dirWidth S (M.transpose.apply u) := by
  apply le_antisymm
  · rw [dirWidth_le_iff]
    intro a ha b hb
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    rw [← M.apply_sub, ← M.dot_transpose]
    exact dot_sub_le_dirWidth ha₀ hb₀
  · rw [dirWidth_le_iff]
    intro a ha b hb
    rw [M.dot_transpose, M.apply_sub]
    exact dot_sub_le_dirWidth (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)

theorem latticeWidth_image (M : UnimodularMap) (S : Finset (ℤ × ℤ)) :
    latticeWidth (S.image M.apply) = latticeWidth S := by
  apply le_antisymm
  · obtain ⟨u, hu, hwu⟩ := exists_dirWidth_eq_latticeWidth S
    let u' := M.transpose.inv.apply u
    have hu' : u' ≠ 0 := fun h ↦ hu (by
      have := congrArg M.transpose.apply h
      rw [M.transpose.apply_inv_apply, M.transpose.apply_zero] at this
      exact this)
    calc latticeWidth (S.image M.apply) ≤ dirWidth (S.image M.apply) u' :=
          latticeWidth_le_dirWidth _ hu'
      _ = dirWidth S (M.transpose.apply u') := M.dirWidth_image S u'
      _ = dirWidth S u := by rw [M.transpose.apply_inv_apply]
      _ = latticeWidth S := hwu
  · obtain ⟨u, hu, hwu⟩ := exists_dirWidth_eq_latticeWidth (S.image M.apply)
    have htu : M.transpose.apply u ≠ 0 := fun h ↦ hu (by
      have := congrArg M.transpose.inv.apply h
      rw [M.transpose.inv_apply_apply, M.transpose.inv.apply_zero] at this
      exact this)
    calc latticeWidth S ≤ dirWidth S (M.transpose.apply u) := latticeWidth_le_dirWidth S htu
      _ = dirWidth (S.image M.apply) u := (M.dirWidth_image S u).symm
      _ = latticeWidth (S.image M.apply) := hwu

theorem isCollinear_image (M : UnimodularMap) {T : Finset (ℤ × ℤ)} (hT : IsCollinear T) :
    IsCollinear (T.image M.apply) := by
  rw [isCollinear_iff] at hT ⊢
  obtain ⟨p₀, v₀, hline⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hT
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨M.toRealLinear p₀, M.toRealLinear v₀, ?_⟩
  rintro x ⟨q, hq, rfl⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨r, hr⟩ := hline (toReal p) ⟨p, hp, rfl⟩
  refine ⟨r, ?_⟩
  rw [M.toReal_apply, hr, vadd_eq_add, vadd_eq_add, map_add, map_smul]

theorem latticeDiameter_image (M : UnimodularMap) (S : Finset (ℤ × ℤ)) :
    latticeDiameter (S.image M.apply) = latticeDiameter S := by
  suffices hle : ∀ (N : UnimodularMap) (A : Finset (ℤ × ℤ)),
      latticeDiameter A ≤ latticeDiameter (A.image N.apply) by
    refine le_antisymm ?_ (hle M S)
    have hinv : (S.image M.apply).image M.inv.apply = S := by
      ext p
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        simpa only [M.inv_apply_apply] using hq
      · intro hp
        exact ⟨M.apply p, ⟨p, hp, rfl⟩, M.inv_apply_apply p⟩
    simpa only [hinv] using hle M.inv (S.image M.apply)
  intro N A
  rw [latticeDiameter_le_iff]
  intro T hTA hcol
  have hcard : (T.image N.apply).card = T.card :=
    Finset.card_image_of_injective T N.apply_injective
  rw [← hcard]
  exact card_sub_one_le_latticeDiameter (Finset.image_subset_image hTA) (N.isCollinear_image hcol)

/-- Given a primitive vector `v ∈ ℤ × ℤ`, constructs a unimodular map sending `v` to `(1, 0)`. -/
def sendingToE1 (v : ℤ × ℤ) (hv : IsPrimitive v) : UnimodularMap where
  a := Int.gcdA v.1 v.2
  b := Int.gcdB v.1 v.2
  c := -v.2
  d := v.1
  det_eq := by
    left
    have hbez : (Int.gcd v.1 v.2 : ℤ) = v.1 * Int.gcdA v.1 v.2 + v.2 * Int.gcdB v.1 v.2 :=
      Int.gcd_eq_gcd_ab v.1 v.2
    have hgcd : Int.gcd v.1 v.2 = 1 := by
      simpa [Int.gcd, isPrimitive_iff] using hv
    rw [hgcd, Nat.cast_one] at hbez
    linarith

theorem sendingToE1_apply (v : ℤ × ℤ) (hv : IsPrimitive v) :
    (sendingToE1 v hv).apply v = (1, 0) := by
  have hbez : (Int.gcd v.1 v.2 : ℤ) = v.1 * Int.gcdA v.1 v.2 + v.2 * Int.gcdB v.1 v.2 :=
    Int.gcd_eq_gcd_ab v.1 v.2
  have hgcd : Int.gcd v.1 v.2 = 1 := by
    simpa [Int.gcd, isPrimitive_iff] using hv
  rw [hgcd, Nat.cast_one] at hbez
  ext
  · simp only [sendingToE1, apply]
    linarith
  · simp only [sendingToE1, apply]
    ring

theorem apply_primitive (M : UnimodularMap) {v : ℤ × ℤ} (hv : IsPrimitive v) :
    IsPrimitive (M.apply v) := by
  rw [isPrimitive_iff]
  let g := Nat.gcd (M.apply v).1.natAbs (M.apply v).2.natAbs
  have hg1 : (g : ℤ) ∣ (M.apply v).1 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hg2 : (g : ℤ) ∣ (M.apply v).2 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have hv_eq : M.inv.apply (M.apply v) = v := M.inv_apply_apply v
  have hdv1 : (g : ℤ) ∣ v.1 := by
    rw [← hv_eq]
    exact dvd_add (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg2 _)
  have hdv2 : (g : ℤ) ∣ v.2 := by
    rw [← hv_eq]
    exact dvd_add (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg2 _)
  have hdvd : g ∣ Nat.gcd v.1.natAbs v.2.natAbs :=
    Nat.dvd_gcd (Int.ofNat_dvd_left.mp hdv1) (Int.ofNat_dvd_left.mp hdv2)
  rw [isPrimitive_iff.mp hv] at hdvd
  exact Nat.eq_one_of_dvd_one hdvd

end UnimodularMap

/-! ### Chord Maximizer at a Vertex Lemma (used in both Lemma 3 and Claim 3) -/

/-- Horizontal slice decomposition: for any finite set `P ⊂ ℤ²` and any point `(x₀, y₀) ∈ conv(P)`,
there exist `a, b ∈ P` with `a.2 ≤ y₀ ≤ b.2` and a point `(xL, y₀) ∈ [a, b]` with `xL ≤ x₀`, and
similarly `c, d ∈ P` with `c.2 ≤ y₀ ≤ d.2` and `(xR, y₀) ∈ [c, d]` with `x₀ ≤ xR`. -/
private theorem exists_crossing_segment_bounds {P : Finset (ℤ × ℤ)} {x₀ y₀ : ℝ}
    (hmem : (x₀, y₀) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ)))) :
    (∃ a ∈ P, ∃ b ∈ P, (a.2 : ℝ) ≤ y₀ ∧ y₀ ≤ (b.2 : ℝ) ∧
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ) = y₀ ∧
        (1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ) ≤ x₀) ∧
    (∃ c ∈ P, ∃ d ∈ P, (c.2 : ℝ) ≤ y₀ ∧ y₀ ≤ (d.2 : ℝ) ∧
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
        (1 - s) * (c.2 : ℝ) + s * (d.2 : ℝ) = y₀ ∧
        x₀ ≤ (1 - s) * (c.1 : ℝ) + s * (d.1 : ℝ)) := by
  classical
  have hmem' : (x₀, y₀) ∈ convexHull ℝ ((P.image toReal : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    simpa only [Finset.coe_image] using hmem
  obtain ⟨w, hw0, hw1, hsum⟩ := Finset.mem_convexHull'.mp hmem'
  let α : ℤ × ℤ → ℝ := fun p ↦ w (toReal p)
  have hα0 : ∀ p ∈ P, 0 ≤ α p := fun p hp ↦ hw0 (toReal p) (Finset.mem_image_of_mem _ hp)
  have hα1 : ∑ p ∈ P, α p = 1 := by
    have := Finset.sum_image (f := w) (g := toReal) (s := P)
      (fun a _ b _ h ↦ toReal_injective h)
    linarith
  have hx0 : ∑ p ∈ P, α p * (p.1 : ℝ) = x₀ := by
    have h1 := congrArg Prod.fst hsum
    simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] at h1
    have h2 := Finset.sum_image (f := fun z : ℝ × ℝ ↦ w z * z.1) (g := toReal) (s := P)
      (fun a _ b _ h ↦ toReal_injective h)
    simp only [toReal_fst] at h2
    dsimp only [α] at h2 ⊢
    linarith
  have hy0 : ∑ p ∈ P, α p * (p.2 : ℝ) = y₀ := by
    have h1 := congrArg Prod.snd hsum
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at h1
    have h2 := Finset.sum_image (f := fun z : ℝ × ℝ ↦ w z * z.2) (g := toReal) (s := P)
      (fun a _ b _ h ↦ toReal_injective h)
    simp only [toReal_snd] at h2
    dsimp only [α] at h2 ⊢
    linarith
  let Pneg := P.filter (fun p ↦ (p.2 : ℝ) < y₀)
  let Peq := P.filter (fun p ↦ (p.2 : ℝ) = y₀)
  let Ppos := P.filter (fun p ↦ y₀ < (p.2 : ℝ))
  suffices hgen : ∀ σ : ℝ,
      ∃ a ∈ P, ∃ b ∈ P, (a.2 : ℝ) ≤ y₀ ∧ y₀ ≤ (b.2 : ℝ) ∧
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
          (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ) = y₀ ∧
          σ * ((1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ)) ≤ σ * x₀ by
    obtain ⟨a, ha, b, hb, hya, hyb, t, ht0, ht1, hty, htx⟩ := hgen 1
    obtain ⟨c, hc, d, hd, hyc, hyd, s, hs0, hs1, hsy, hsx⟩ := hgen (-1)
    exact ⟨⟨a, ha, b, hb, hya, hyb, t, ht0, ht1, hty, by linarith⟩,
           ⟨c, hc, d, hd, hyc, hyd, s, hs0, hs1, hsy, by linarith⟩⟩
  intro σ
  by_contra hnone
  push Not at hnone
  have hpart : ∀ f : ℤ × ℤ → ℝ,
      ∑ p ∈ P, f p = ∑ p ∈ Pneg, f p + ∑ p ∈ Peq, f p + ∑ p ∈ Ppos, f p := by
    intro f
    have hdisj1 : Disjoint Pneg Peq := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; linarith
    have hdisj2 : Disjoint (Pneg ∪ Peq) Ppos := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Pneg, Peq, Ppos, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      rcases hp1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> linarith
    have hunion : (Pneg ∪ Peq) ∪ Ppos = P := by
      ext p
      simp only [Pneg, Peq, Ppos, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hp
        rcases lt_trichotomy (p.2 : ℝ) y₀ with h | h | h
        · exact Or.inl (Or.inl ⟨hp, h⟩)
        · exact Or.inl (Or.inr ⟨hp, h⟩)
        · exact Or.inr ⟨hp, h⟩
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  let Wneg : ℝ := ∑ a ∈ Pneg, α a * (y₀ - (a.2 : ℝ))
  let Wpos : ℝ := ∑ b ∈ Ppos, α b * ((b.2 : ℝ) - y₀)
  have hW_eq : Wneg = Wpos := by
    have hzero : ∑ p ∈ P, α p * ((p.2 : ℝ) - y₀) = 0 := by
      have : ∑ p ∈ P, α p * ((p.2 : ℝ) - y₀) =
          (∑ p ∈ P, α p * (p.2 : ℝ)) - y₀ * (∑ p ∈ P, α p) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [this, hy0, hα1]
      ring
    rw [hpart] at hzero
    have hmid : ∑ p ∈ Peq, α p * ((p.2 : ℝ) - y₀) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have := (Finset.mem_filter.mp hp).2
        rw [this, sub_self, mul_zero]
    have hneg : ∑ a ∈ Pneg, α a * ((a.2 : ℝ) - y₀) = -Wneg := by
      dsimp only [Wneg]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    linarith
  have hW_nn : 0 ≤ Wneg := Finset.sum_nonneg fun a ha ↦
    mul_nonneg (hα0 a (Finset.mem_filter.mp ha).1) (by linarith [(Finset.mem_filter.mp ha).2])
  have heq_gt : ∀ p ∈ Peq, σ * x₀ < σ * (p.1 : ℝ) := by
    intro p hp
    obtain ⟨hpP, hpy⟩ := Finset.mem_filter.mp hp
    have := hnone p hpP p hpP (le_of_eq hpy) (le_of_eq hpy.symm) 0 le_rfl (by norm_num)
      (by linarith)
    linarith
  rcases eq_or_lt_of_le hW_nn with hW0 | hWpos
  · have hα_neg : ∀ a ∈ Pneg, α a = 0 := by
      intro a ha
      have hterm0 : α a * (y₀ - (a.2 : ℝ)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
          mul_nonneg (hα0 x (Finset.mem_filter.mp hx).1)
            (by linarith [(Finset.mem_filter.mp hx).2])).mp hW0.symm a ha
      have hpos : 0 < y₀ - (a.2 : ℝ) := by linarith [(Finset.mem_filter.mp ha).2]
      exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt hpos)
    have hα_pos : ∀ b ∈ Ppos, α b = 0 := by
      intro b hb
      have hW0' : Wpos = 0 := by linarith
      have hterm0 : α b * ((b.2 : ℝ) - y₀) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
          mul_nonneg (hα0 x (Finset.mem_filter.mp hx).1)
            (by linarith [(Finset.mem_filter.mp hx).2])).mp hW0' b hb
      have hpos : 0 < (b.2 : ℝ) - y₀ := by linarith [(Finset.mem_filter.mp hb).2]
      exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt hpos)
    have hsum_eq1 : ∑ p ∈ Peq, α p = 1 := by
      have h1 := hα1
      rw [hpart] at h1
      have hs1 : ∑ a ∈ Pneg, α a = 0 := Finset.sum_eq_zero hα_neg
      have hs2 : ∑ b ∈ Ppos, α b = 0 := Finset.sum_eq_zero hα_pos
      linarith
    have hsum_eqx : ∑ p ∈ Peq, α p * (σ * (p.1 : ℝ)) = σ * x₀ := by
      have h1 : ∑ p ∈ P, α p * (σ * (p.1 : ℝ)) = σ * x₀ := by
        rw [← hx0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hpart] at h1
      have hs1 : ∑ a ∈ Pneg, α a * (σ * (a.1 : ℝ)) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by rw [hα_neg a ha, zero_mul]
      have hs2 : ∑ b ∈ Ppos, α b * (σ * (b.1 : ℝ)) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by rw [hα_pos b hb, zero_mul]
      linarith
    have hgt : σ * x₀ < ∑ p ∈ Peq, α p * (σ * (p.1 : ℝ)) := by
      have hdiff : ∑ p ∈ Peq, α p * (σ * (p.1 : ℝ) - σ * x₀) =
          (∑ p ∈ Peq, α p * (σ * (p.1 : ℝ))) - σ * x₀ := by
        calc ∑ p ∈ Peq, α p * (σ * (p.1 : ℝ) - σ * x₀)
            = (∑ p ∈ Peq, α p * (σ * (p.1 : ℝ))) - (∑ p ∈ Peq, α p) * (σ * x₀) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun p _ ↦ by ring
          _ = (∑ p ∈ Peq, α p * (σ * (p.1 : ℝ))) - σ * x₀ := by rw [hsum_eq1, one_mul]
      have hex : ∃ p ∈ Peq, 0 < α p := by
        by_contra hall
        push Not at hall
        have hle0 : ∑ p ∈ Peq, α p ≤ 0 := Finset.sum_nonpos hall
        linarith
      obtain ⟨p₀, hp₀, hαp₀⟩ := hex
      have hpos_sum : 0 < ∑ p ∈ Peq, α p * (σ * (p.1 : ℝ) - σ * x₀) :=
        Finset.sum_pos' (fun p hp ↦ mul_nonneg (hα0 p (Finset.mem_filter.mp hp).1)
            (le_of_lt (sub_pos.mpr (heq_gt p hp))))
          ⟨p₀, hp₀, mul_pos hαp₀ (sub_pos.mpr (heq_gt p₀ hp₀))⟩
      linarith
    linarith
  · have hpair_gt : ∀ a ∈ Pneg, ∀ b ∈ Ppos,
        (σ * x₀) * ((b.2 : ℝ) - (a.2 : ℝ)) <
          σ * (((b.2 : ℝ) - y₀) * (a.1 : ℝ) + (y₀ - (a.2 : ℝ)) * (b.1 : ℝ)) := by
      intro a ha b hb
      obtain ⟨haP, hya⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbP, hyb⟩ := Finset.mem_filter.mp hb
      have hden : 0 < (b.2 : ℝ) - (a.2 : ℝ) := by linarith
      let t : ℝ := (y₀ - (a.2 : ℝ)) / ((b.2 : ℝ) - (a.2 : ℝ))
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      have h1mt : 1 - t = ((b.2 : ℝ) - y₀) / ((b.2 : ℝ) - (a.2 : ℝ)) := by
        dsimp only [t]; field_simp; ring
      have hty : (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ) = y₀ := by
        rw [h1mt]; dsimp only [t]; field_simp; ring
      have hgt := hnone a haP b hbP hya.le hyb.le t ht0 ht1 hty
      have hmul := mul_lt_mul_of_pos_right hgt hden
      have hlhs : σ * ((1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ)) * ((b.2 : ℝ) - (a.2 : ℝ)) =
          σ * (((b.2 : ℝ) - y₀) * (a.1 : ℝ) + (y₀ - (a.2 : ℝ)) * (b.1 : ℝ)) := by
        rw [h1mt]; dsimp only [t]; field_simp
      linarith
    have hdbl_gt : (σ * x₀) * (Wneg * (∑ a ∈ Pneg, α a + ∑ b ∈ Ppos, α b)) <
        Wneg * (∑ a ∈ Pneg, α a * (σ * (a.1 : ℝ)) + ∑ b ∈ Ppos, α b * (σ * (b.1 : ℝ))) := by
      have hid1 : ∑ a ∈ Pneg, ∑ b ∈ Ppos,
            α a * α b * ((b.2 : ℝ) - (a.2 : ℝ)) =
          Wneg * (∑ b ∈ Ppos, α b) + Wpos * (∑ a ∈ Pneg, α a) := by
        have hsplit : ∀ a ∈ Pneg, ∀ b ∈ Ppos,
            α a * α b * ((b.2 : ℝ) - (a.2 : ℝ)) =
              (α a * (y₀ - (a.2 : ℝ))) * α b + α a * (α b * ((b.2 : ℝ) - y₀)) := by
          intro a _ b _; ring
        calc ∑ a ∈ Pneg, ∑ b ∈ Ppos, α a * α b * ((b.2 : ℝ) - (a.2 : ℝ))
            = ∑ a ∈ Pneg, ∑ b ∈ Ppos,
                ((α a * (y₀ - (a.2 : ℝ))) * α b + α a * (α b * ((b.2 : ℝ) - y₀))) :=
              Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hsplit a ha b hb
          _ = (∑ a ∈ Pneg, ∑ b ∈ Ppos, (α a * (y₀ - (a.2 : ℝ))) * α b) +
              (∑ a ∈ Pneg, ∑ b ∈ Ppos, α a * (α b * ((b.2 : ℝ) - y₀))) := by
              simp only [Finset.sum_add_distrib]
          _ = Wneg * (∑ b ∈ Ppos, α b) + Wpos * (∑ a ∈ Pneg, α a) := by
              have hA : ∑ a ∈ Pneg, ∑ b ∈ Ppos, (α a * (y₀ - (a.2 : ℝ))) * α b =
                  Wneg * (∑ b ∈ Ppos, α b) := by
                simp only [← Finset.mul_sum, ← Finset.sum_mul, Wneg]
              have hB : ∑ a ∈ Pneg, ∑ b ∈ Ppos, α a * (α b * ((b.2 : ℝ) - y₀)) =
                  Wpos * (∑ a ∈ Pneg, α a) := by
                simp only [← Finset.mul_sum, ← Finset.sum_mul, Wpos, mul_comm]
              rw [hA, hB]
      have hid2 : ∑ a ∈ Pneg, ∑ b ∈ Ppos,
            α a * α b * (σ * (((b.2 : ℝ) - y₀) * (a.1 : ℝ) + (y₀ - (a.2 : ℝ)) * (b.1 : ℝ))) =
          Wpos * (∑ a ∈ Pneg, α a * (σ * (a.1 : ℝ))) +
            Wneg * (∑ b ∈ Ppos, α b * (σ * (b.1 : ℝ))) := by
        have hsplit : ∀ a ∈ Pneg, ∀ b ∈ Ppos,
            α a * α b * (σ * (((b.2 : ℝ) - y₀) * (a.1 : ℝ) + (y₀ - (a.2 : ℝ)) * (b.1 : ℝ))) =
              (α a * (σ * (a.1 : ℝ))) * (α b * ((b.2 : ℝ) - y₀)) +
                (α a * (y₀ - (a.2 : ℝ))) * (α b * (σ * (b.1 : ℝ))) := by
          intro a _ b _; ring
        calc ∑ a ∈ Pneg, ∑ b ∈ Ppos,
              α a * α b * (σ * (((b.2 : ℝ) - y₀) * (a.1 : ℝ) + (y₀ - (a.2 : ℝ)) * (b.1 : ℝ)))
            = ∑ a ∈ Pneg, ∑ b ∈ Ppos,
                ((α a * (σ * (a.1 : ℝ))) * (α b * ((b.2 : ℝ) - y₀)) +
                  (α a * (y₀ - (a.2 : ℝ))) * (α b * (σ * (b.1 : ℝ)))) :=
              Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hsplit a ha b hb
          _ = (∑ a ∈ Pneg, ∑ b ∈ Ppos, (α a * (σ * (a.1 : ℝ))) * (α b * ((b.2 : ℝ) - y₀))) +
              (∑ a ∈ Pneg, ∑ b ∈ Ppos, (α a * (y₀ - (a.2 : ℝ))) * (α b * (σ * (b.1 : ℝ)))) := by
              simp only [Finset.sum_add_distrib]
          _ = Wpos * (∑ a ∈ Pneg, α a * (σ * (a.1 : ℝ))) +
              Wneg * (∑ b ∈ Ppos, α b * (σ * (b.1 : ℝ))) := by
              have hA : ∑ a ∈ Pneg, ∑ b ∈ Ppos,
                    (α a * (σ * (a.1 : ℝ))) * (α b * ((b.2 : ℝ) - y₀)) =
                  Wpos * (∑ a ∈ Pneg, α a * (σ * (a.1 : ℝ))) := by
                simp only [← Finset.mul_sum, ← Finset.sum_mul, Wpos, mul_comm]
              have hB : ∑ a ∈ Pneg, ∑ b ∈ Ppos,
                    (α a * (y₀ - (a.2 : ℝ))) * (α b * (σ * (b.1 : ℝ))) =
                  Wneg * (∑ b ∈ Ppos, α b * (σ * (b.1 : ℝ))) := by
                simp only [← Finset.mul_sum, ← Finset.sum_mul, Wneg]
              rw [hA, hB]
      have hexA : ∃ a ∈ Pneg, 0 < α a := by
        by_contra h
        push Not at h
        have hle : Wneg ≤ 0 := Finset.sum_nonpos fun a ha ↦
          mul_nonpos_of_nonpos_of_nonneg (h a ha) (by linarith [(Finset.mem_filter.mp ha).2])
        linarith
      have hexB : ∃ b ∈ Ppos, 0 < α b := by
        by_contra h
        push Not at h
        have hle : Wpos ≤ 0 := Finset.sum_nonpos fun b hb ↦
          mul_nonpos_of_nonpos_of_nonneg (h b hb) (by linarith [(Finset.mem_filter.mp hb).2])
        linarith
      obtain ⟨a₀, ha₀, hαa₀⟩ := hexA
      obtain ⟨b₀, hb₀, hαb₀⟩ := hexB
      have hdiff_pos : 0 < ∑ a ∈ Pneg, ∑ b ∈ Ppos,
          α a * α b * (σ * (((b.2 : ℝ) - y₀) * (a.1 : ℝ) + (y₀ - (a.2 : ℝ)) * (b.1 : ℝ)) -
            (σ * x₀) * ((b.2 : ℝ) - (a.2 : ℝ))) := by
        refine Finset.sum_pos' (fun a ha ↦ Finset.sum_nonneg fun b hb ↦ ?_) ⟨a₀, ha₀, ?_⟩
        · exact mul_nonneg (mul_nonneg (hα0 a (Finset.mem_filter.mp ha).1)
              (hα0 b (Finset.mem_filter.mp hb).1))
            (le_of_lt (sub_pos.mpr (hpair_gt a ha b hb)))
        · refine Finset.sum_pos' (fun b hb ↦ ?_) ⟨b₀, hb₀, ?_⟩
          · exact mul_nonneg (mul_nonneg hαa₀.le (hα0 b (Finset.mem_filter.mp hb).1))
              (le_of_lt (sub_pos.mpr (hpair_gt a₀ ha₀ b hb)))
          · exact mul_pos (mul_pos hαa₀ hαb₀) (sub_pos.mpr (hpair_gt a₀ ha₀ b₀ hb₀))
      have hdiff_eq : ∑ a ∈ Pneg, ∑ b ∈ Ppos,
            α a * α b * (σ * (((b.2 : ℝ) - y₀) * (a.1 : ℝ) + (y₀ - (a.2 : ℝ)) * (b.1 : ℝ)) -
              (σ * x₀) * ((b.2 : ℝ) - (a.2 : ℝ))) =
          (∑ a ∈ Pneg, ∑ b ∈ Ppos,
            α a * α b * (σ * (((b.2 : ℝ) - y₀) * (a.1 : ℝ) + (y₀ - (a.2 : ℝ)) * (b.1 : ℝ)))) -
          (σ * x₀) * (∑ a ∈ Pneg, ∑ b ∈ Ppos, α a * α b * ((b.2 : ℝ) - (a.2 : ℝ))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hdiff_eq, hid1, hid2, ← hW_eq] at hdiff_pos
      linarith
    have hnp_gt : (σ * x₀) * (∑ a ∈ Pneg, α a + ∑ b ∈ Ppos, α b) <
        ∑ a ∈ Pneg, α a * (σ * (a.1 : ℝ)) + ∑ b ∈ Ppos, α b * (σ * (b.1 : ℝ)) := by
      nlinarith
    have heq_ge : (σ * x₀) * (∑ p ∈ Peq, α p) ≤ ∑ p ∈ Peq, α p * (σ * (p.1 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have := mul_le_mul_of_nonneg_left (le_of_lt (heq_gt p hp))
        (hα0 p (Finset.mem_filter.mp hp).1)
      linarith
    have htot_eq : ∑ p ∈ P, α p * (σ * (p.1 : ℝ)) = σ * x₀ := by
      rw [← hx0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have h1 := hα1
    rw [hpart] at h1 htot_eq
    have hcomb_w : (σ * x₀) * (∑ a ∈ Pneg, α a + ∑ b ∈ Ppos, α b) +
        (σ * x₀) * (∑ p ∈ Peq, α p) = σ * x₀ := by
      calc (σ * x₀) * (∑ a ∈ Pneg, α a + ∑ b ∈ Ppos, α b) + (σ * x₀) * (∑ p ∈ Peq, α p)
          = (σ * x₀) * (∑ a ∈ Pneg, α a + ∑ p ∈ Peq, α p + ∑ b ∈ Ppos, α b) := by ring
        _ = (σ * x₀) * 1 := by rw [h1]
        _ = σ * x₀ := mul_one _
    linarith

/-- Horizontal version of the Chord Maximizer at a Vertex Lemma. -/
private theorem exists_mem_horiz_shift_mem_convexHull {P : Finset (ℤ × ℤ)} {x₀ y₀ t : ℝ}
    (ht : 0 ≤ t)
    (hp₀ : (x₀, y₀) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))))
    (hq₀ : (x₀ + t, y₀) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ)))) :
    ∃ a ∈ P,
      toReal a + (t, 0) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) ∨
      toReal a - (t, 0) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
  obtain ⟨a₁, ha₁, b₁, hb₁, hya₁, hyb₁, u₁, hu₁0, hu₁1, huy₁, hux₁⟩ :=
    (exists_crossing_segment_bounds hp₀).1
  obtain ⟨a₂, ha₂, b₂, hb₂, hya₂, hyb₂, u₂, hu₂0, hu₂1, huy₂, hux₂⟩ :=
    (exists_crossing_segment_bounds hq₀).2
  have hseg : ∀ p ∈ P, ∀ q ∈ P, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      ((1 - r) * (p.1 : ℝ) + r * (q.1 : ℝ), (1 - r) * (p.2 : ℝ) + r * (q.2 : ℝ)) ∈
        convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
    intro p hp q hq r hr0 hr1
    have h1 : toReal p ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) :=
      subset_convexHull ℝ _ ⟨p, hp, rfl⟩
    have h2 : toReal q ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) :=
      subset_convexHull ℝ _ ⟨q, hq, rfl⟩
    have := (convex_convexHull ℝ (toReal '' (P : Set (ℤ × ℤ)))) h1 h2
      (sub_nonneg.mpr hr1) hr0 (by ring)
    simpa only [toReal_eq_pair, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] using this
  have htrim_right : ∀ x x' y : ℝ,
      (x, y) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) →
      (x', y) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) →
      x + t ≤ x' →
      (x + t, y) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
    intro x x' y h1 h2 hle
    rcases eq_or_lt_of_le (show 0 ≤ x' - x by linarith) with heq | hpos
    · have ht0 : t = 0 := by linarith
      simpa [ht0] using h1
    · let r : ℝ := t / (x' - x)
      have hr0 : 0 ≤ r := div_nonneg ht hpos.le
      have hr1 : r ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hc := (convex_convexHull ℝ (toReal '' (P : Set (ℤ × ℤ)))) h1 h2
        (sub_nonneg.mpr hr1) hr0 (by ring)
      convert hc using 1
      ext
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, r]
        field_simp; ring
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
        ring
  have htrim_left : ∀ x x' y : ℝ,
      (x, y) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) →
      (x', y) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) →
      x + t ≤ x' →
      (x' - t, y) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
    intro x x' y h1 h2 hle
    rcases eq_or_lt_of_le (show 0 ≤ x' - x by linarith) with heq | hpos
    · have ht0 : t = 0 := by linarith
      simpa [ht0] using h2
    · let r : ℝ := t / (x' - x)
      have hr0 : 0 ≤ r := div_nonneg ht hpos.le
      have hr1 : r ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hc := (convex_convexHull ℝ (toReal '' (P : Set (ℤ × ℤ)))) h2 h1
        (sub_nonneg.mpr hr1) hr0 (by ring)
      convert hc using 1
      ext
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, r]
        field_simp; ring
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
        ring
  by_cases hflat1 : a₁.2 = b₁.2
  · have hya : (a₁.2 : ℝ) = y₀ := by
      have : (a₁.2 : ℝ) = (b₁.2 : ℝ) := by exact_mod_cast hflat1
      linarith
    have hle_min : min (a₁.1 : ℝ) (b₁.1 : ℝ) ≤ (1 - u₁) * (a₁.1 : ℝ) + u₁ * (b₁.1 : ℝ) := by
      rcases le_total (a₁.1 : ℝ) (b₁.1 : ℝ) with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    have hptR : ((1 - u₂) * (a₂.1 : ℝ) + u₂ * (b₂.1 : ℝ), y₀) ∈
        convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
      rw [← huy₂]; exact hseg a₂ ha₂ b₂ hb₂ u₂ hu₂0 hu₂1
    rcases le_total (a₁.1 : ℝ) (b₁.1 : ℝ) with h | h
    · refine ⟨a₁, ha₁, Or.inl ?_⟩
      have h1 : ((a₁.1 : ℝ), y₀) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
        rw [← hya]; exact subset_convexHull ℝ _ ⟨a₁, ha₁, rfl⟩
      have hres := htrim_right (a₁.1 : ℝ) ((1 - u₂) * (a₂.1 : ℝ) + u₂ * (b₂.1 : ℝ)) y₀ h1 hptR
        (by rw [min_eq_left h] at hle_min; linarith)
      simpa only [toReal_eq_pair, Prod.mk_add_mk, add_zero, hya] using hres
    · refine ⟨b₁, hb₁, Or.inl ?_⟩
      have hyb : (b₁.2 : ℝ) = y₀ := by
        have : (a₁.2 : ℝ) = (b₁.2 : ℝ) := by exact_mod_cast hflat1
        linarith
      have h1 : ((b₁.1 : ℝ), y₀) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
        rw [← hyb]; exact subset_convexHull ℝ _ ⟨b₁, hb₁, rfl⟩
      have hres := htrim_right (b₁.1 : ℝ) ((1 - u₂) * (a₂.1 : ℝ) + u₂ * (b₂.1 : ℝ)) y₀ h1 hptR
        (by rw [min_eq_right h] at hle_min; linarith)
      simpa only [toReal_eq_pair, Prod.mk_add_mk, add_zero, hyb] using hres
  · by_cases hflat2 : a₂.2 = b₂.2
    · have hya : (a₂.2 : ℝ) = y₀ := by
        have : (a₂.2 : ℝ) = (b₂.2 : ℝ) := by exact_mod_cast hflat2
        linarith
      have hle_max : (1 - u₂) * (a₂.1 : ℝ) + u₂ * (b₂.1 : ℝ) ≤ max (a₂.1 : ℝ) (b₂.1 : ℝ) := by
        rcases le_total (a₂.1 : ℝ) (b₂.1 : ℝ) with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]; nlinarith
      have hptL : ((1 - u₁) * (a₁.1 : ℝ) + u₁ * (b₁.1 : ℝ), y₀) ∈
          convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
        rw [← huy₁]; exact hseg a₁ ha₁ b₁ hb₁ u₁ hu₁0 hu₁1
      rcases le_total (a₂.1 : ℝ) (b₂.1 : ℝ) with h | h
      · refine ⟨b₂, hb₂, Or.inr ?_⟩
        have hyb : (b₂.2 : ℝ) = y₀ := by
          have : (a₂.2 : ℝ) = (b₂.2 : ℝ) := by exact_mod_cast hflat2
          linarith
        have h2 : ((b₂.1 : ℝ), y₀) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
          rw [← hyb]; exact subset_convexHull ℝ _ ⟨b₂, hb₂, rfl⟩
        have hres := htrim_left ((1 - u₁) * (a₁.1 : ℝ) + u₁ * (b₁.1 : ℝ)) (b₂.1 : ℝ) y₀ hptL h2
          (by rw [max_eq_right h] at hle_max; linarith)
        simpa only [toReal_eq_pair, Prod.mk_sub_mk, sub_zero, hyb] using hres
      · refine ⟨a₂, ha₂, Or.inr ?_⟩
        have h2 : ((a₂.1 : ℝ), y₀) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
          rw [← hya]; exact subset_convexHull ℝ _ ⟨a₂, ha₂, rfl⟩
        have hres := htrim_left ((1 - u₁) * (a₁.1 : ℝ) + u₁ * (b₁.1 : ℝ)) (a₂.1 : ℝ) y₀ hptL h2
          (by rw [max_eq_left h] at hle_max; linarith)
        simpa only [toReal_eq_pair, Prod.mk_sub_mk, sub_zero, hya] using hres
    · have hdy₁ : (0 : ℝ) < (b₁.2 : ℝ) - (a₁.2 : ℝ) := by
        have : a₁.2 < b₁.2 := lt_of_le_of_ne (by exact_mod_cast (hya₁.trans hyb₁)) hflat1
        have : (a₁.2 : ℝ) < (b₁.2 : ℝ) := by exact_mod_cast this
        linarith
      have hdy₂ : (0 : ℝ) < (b₂.2 : ℝ) - (a₂.2 : ℝ) := by
        have : a₂.2 < b₂.2 := lt_of_le_of_ne (by exact_mod_cast (hya₂.trans hyb₂)) hflat2
        have : (a₂.2 : ℝ) < (b₂.2 : ℝ) := by exact_mod_cast this
        linarith
      let xL : ℝ → ℝ := fun y ↦
        (a₁.1 : ℝ) + (y - (a₁.2 : ℝ)) / ((b₁.2 : ℝ) - (a₁.2 : ℝ)) * ((b₁.1 : ℝ) - (a₁.1 : ℝ))
      let xR : ℝ → ℝ := fun y ↦
        (a₂.1 : ℝ) + (y - (a₂.2 : ℝ)) / ((b₂.2 : ℝ) - (a₂.2 : ℝ)) * ((b₂.1 : ℝ) - (a₂.1 : ℝ))
      have hxL_mem : ∀ y, (a₁.2 : ℝ) ≤ y → y ≤ (b₁.2 : ℝ) →
          (xL y, y) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
        intro y hy1 hy2
        let r := (y - (a₁.2 : ℝ)) / ((b₁.2 : ℝ) - (a₁.2 : ℝ))
        have hr0 : 0 ≤ r := div_nonneg (by linarith) hdy₁.le
        have hr1 : r ≤ 1 := (div_le_one hdy₁).mpr (by linarith)
        convert hseg a₁ ha₁ b₁ hb₁ r hr0 hr1 using 1
        ext
        · dsimp only [xL, r]; ring
        · dsimp only [r]; field_simp; ring
      have hxR_mem : ∀ y, (a₂.2 : ℝ) ≤ y → y ≤ (b₂.2 : ℝ) →
          (xR y, y) ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
        intro y hy1 hy2
        let r := (y - (a₂.2 : ℝ)) / ((b₂.2 : ℝ) - (a₂.2 : ℝ))
        have hr0 : 0 ≤ r := div_nonneg (by linarith) hdy₂.le
        have hr1 : r ≤ 1 := (div_le_one hdy₂).mpr (by linarith)
        convert hseg a₂ ha₂ b₂ hb₂ r hr0 hr1 using 1
        ext
        · dsimp only [xR, r]; ring
        · dsimp only [r]; field_simp; ring
      have hxL_y0 : xL y₀ = (1 - u₁) * (a₁.1 : ℝ) + u₁ * (b₁.1 : ℝ) := by
        have hu1 : u₁ = (y₀ - (a₁.2 : ℝ)) / ((b₁.2 : ℝ) - (a₁.2 : ℝ)) := by
          field_simp; linarith
        dsimp only [xL]; rw [← hu1]; ring
      have hxR_y0 : xR y₀ = (1 - u₂) * (a₂.1 : ℝ) + u₂ * (b₂.1 : ℝ) := by
        have hu2 : u₂ = (y₀ - (a₂.2 : ℝ)) / ((b₂.2 : ℝ) - (a₂.2 : ℝ)) := by
          field_simp; linarith
        dsimp only [xR]; rw [← hu2]; ring
      have hgap_y0 : t ≤ xR y₀ - xL y₀ := by linarith
      let yLo : ℝ := max (a₁.2 : ℝ) (a₂.2 : ℝ)
      let yHi : ℝ := min (b₁.2 : ℝ) (b₂.2 : ℝ)
      have hyLo_le : yLo ≤ y₀ := max_le hya₁ hya₂
      have hy0_le : y₀ ≤ yHi := le_min hyb₁ hyb₂
      have haff : t ≤ xR yLo - xL yLo ∨ t ≤ xR yHi - xL yHi := by
        by_contra hboth
        push Not at hboth
        obtain ⟨hlo, hhi⟩ := hboth
        rcases eq_or_lt_of_le (hyLo_le.trans hy0_le) with heq | hpos
        · have hy0_eq : y₀ = yLo := by linarith
          rw [hy0_eq] at hgap_y0
          linarith
        · have hdiff_pos : 0 < yHi - yLo := by linarith
          let θ : ℝ := (y₀ - yLo) / (yHi - yLo)
          have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hdiff_pos.le
          have hθ1 : θ ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
          have hlin : xR y₀ - xL y₀ = (1 - θ) * (xR yLo - xL yLo) + θ * (xR yHi - xL yHi) := by
            have hy0_comb : y₀ = (1 - θ) * yLo + θ * yHi := by
              dsimp only [θ]; field_simp; ring
            dsimp only [xL, xR]
            rw [hy0_comb]
            field_simp; ring
          have hstrict : (1 - θ) * (xR yLo - xL yLo) + θ * (xR yHi - xL yHi) < t := by
            by_cases hθz : θ = 0
            · rw [hθz]; linarith
            · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz)
              have hA : (1 - θ) * (xR yLo - xL yLo) ≤ (1 - θ) * t :=
                mul_le_mul_of_nonneg_left hlo.le (by linarith)
              have hB : θ * (xR yHi - xL yHi) < θ * t :=
                mul_lt_mul_of_pos_left hhi hθpos
              linarith
          linarith
      rcases haff with hlo | hhi
      · have hmemL := hxL_mem yLo (le_max_left _ _) (hyLo_le.trans hyb₁)
        have hmemR := hxR_mem yLo (le_max_right _ _) (hyLo_le.trans hyb₂)
        rcases le_total (a₁.2 : ℝ) (a₂.2 : ℝ) with h12 | h21
        · have hyLo_eq : yLo = (a₂.2 : ℝ) := max_eq_right h12
          have hxR_eq : xR yLo = (a₂.1 : ℝ) := by dsimp only [xR]; rw [hyLo_eq]; simp
          refine ⟨a₂, ha₂, Or.inr ?_⟩
          have hres := htrim_left (xL yLo) (xR yLo) yLo hmemL hmemR (by linarith)
          rw [hxR_eq, hyLo_eq] at hres
          simpa only [toReal_eq_pair, Prod.mk_sub_mk, sub_zero] using hres
        · have hyLo_eq : yLo = (a₁.2 : ℝ) := max_eq_left h21
          have hxL_eq : xL yLo = (a₁.1 : ℝ) := by dsimp only [xL]; rw [hyLo_eq]; simp
          refine ⟨a₁, ha₁, Or.inl ?_⟩
          have hres := htrim_right (xL yLo) (xR yLo) yLo hmemL hmemR (by linarith)
          rw [hxL_eq, hyLo_eq] at hres
          simpa only [toReal_eq_pair, Prod.mk_add_mk, add_zero] using hres
      · have hmemL := hxL_mem yHi (hya₁.trans hy0_le) (min_le_left _ _)
        have hmemR := hxR_mem yHi (hya₂.trans hy0_le) (min_le_right _ _)
        rcases le_total (b₁.2 : ℝ) (b₂.2 : ℝ) with h12 | h21
        · have hyHi_eq : yHi = (b₁.2 : ℝ) := min_eq_left h12
          have hxL_eq : xL yHi = (b₁.1 : ℝ) := by
            dsimp only [xL]; rw [hyHi_eq, div_self hdy₁.ne']; ring
          refine ⟨b₁, hb₁, Or.inl ?_⟩
          have hres := htrim_right (xL yHi) (xR yHi) yHi hmemL hmemR (by linarith)
          rw [hxL_eq, hyHi_eq] at hres
          simpa only [toReal_eq_pair, Prod.mk_add_mk, add_zero] using hres
        · have hyHi_eq : yHi = (b₂.2 : ℝ) := min_eq_right h21
          have hxR_eq : xR yHi = (b₂.1 : ℝ) := by
            dsimp only [xR]; rw [hyHi_eq, div_self hdy₂.ne']; ring
          refine ⟨b₂, hb₂, Or.inr ?_⟩
          have hres := htrim_left (xL yHi) (xR yHi) yHi hmemL hmemR (by linarith)
          rw [hxR_eq, hyHi_eq] at hres
          simpa only [toReal_eq_pair, Prod.mk_sub_mk, sub_zero] using hres

/-- **Chord Maximizer at a Vertex Lemma**: for any finite set `P ⊂ ℤ²`, primitive vector `v`, and
`t ≥ 0`, if `conv(P)` contains two points `p₀, q₀` with `q₀ - p₀ = t • toReal v`, then there
exists a point `a ∈ P` such that `toReal a + t • toReal v ∈ conv(P)` or
`toReal a - t • toReal v ∈ conv(P)`. -/
theorem exists_mem_shift_mem_convexHull_of_sub_mem {P : Finset (ℤ × ℤ)} {v : ℤ × ℤ}
    (hv : IsPrimitive v) {t : ℝ} (ht : 0 ≤ t) {p₀ q₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))))
    (hq₀ : q₀ ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))))
    (hdiff : q₀ - p₀ = t • toReal v) :
    ∃ a ∈ P,
      toReal a + t • toReal v ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) ∨
      toReal a - t • toReal v ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
  let M := UnimodularMap.sendingToE1 v hv
  have hMv : M.toRealLinear (toReal v) = ((1 : ℝ), (0 : ℝ)) := by
    rw [← M.toReal_apply, UnimodularMap.sendingToE1_apply, toReal_mk]
    simp
  have hp' : M.toRealLinear p₀ ∈
      convexHull ℝ (toReal '' ((P.image M.apply : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) :=
    (M.mem_convexHull_image_iff P p₀).mpr hp₀
  have hq' : M.toRealLinear q₀ ∈
      convexHull ℝ (toReal '' ((P.image M.apply : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) :=
    (M.mem_convexHull_image_iff P q₀).mpr hq₀
  have hq_eq : M.toRealLinear q₀ = ((M.toRealLinear p₀).1 + t, (M.toRealLinear p₀).2) := by
    have h1 : M.toRealLinear q₀ - M.toRealLinear p₀ = t • ((1 : ℝ), (0 : ℝ)) := by
      rw [← map_sub, hdiff, map_smul, hMv]
    ext
    · have := congrArg Prod.fst h1; simp at this; linarith
    · have := congrArg Prod.snd h1; simp at this; linarith
  rw [hq_eq] at hq'
  obtain ⟨a', ha', hshift⟩ := exists_mem_horiz_shift_mem_convexHull ht hp' hq'
  obtain ⟨a, haP, rfl⟩ := Finset.mem_image.mp ha'
  refine ⟨a, haP, ?_⟩
  rcases hshift with hplus | hminus
  · left
    rw [← M.mem_convexHull_image_iff]
    have heq : M.toRealLinear (toReal a + t • toReal v) = toReal (M.apply a) + (t, 0) := by
      rw [map_add, map_smul, M.toReal_apply, hMv]
      ext <;> simp
    rwa [heq]
  · right
    rw [← M.mem_convexHull_image_iff]
    have heq : M.toRealLinear (toReal a - t • toReal v) = toReal (M.apply a) - (t, 0) := by
      rw [map_sub, map_smul, M.toReal_apply, hMv]
      ext <;> simp
    rwa [heq]

/-! ### Lattice diameter characterization for digital convex sets -/

/-- Any subset of the form `{a + k • v | 0 ≤ k ≤ g}` is collinear. -/
theorem isCollinear_lineSegment (a v : ℤ × ℤ) (g : ℕ) :
    IsCollinear ((Finset.range (g + 1)).image (fun k : ℕ ↦ a + (k : ℤ) • v)) := by
  rw [isCollinear_iff]
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨toReal a, toReal v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
  refine ⟨(k : ℝ), ?_⟩
  simp only [vadd_eq_add, toReal_add, toReal_smul, Int.cast_natCast, add_comm]

/-- If `a ∈ S` and `toReal a + t • toReal v ∈ conv(S)` for a digital convex set `S`, nonzero `v`,
and natural number `g ≤ t`, then `g ≤ latticeDiameter S`. -/
theorem le_latticeDiameter_of_shift_mem_convexHull {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S)
    {a v : ℤ × ℤ} (ha : a ∈ S) (hv : v ≠ 0) {t : ℝ} {g : ℕ} (hg : (g : ℝ) ≤ t)
    (hshift : toReal a + t • toReal v ∈ convexHull ℝ (toReal '' (S : Set (ℤ × ℤ)))) :
    g ≤ latticeDiameter S := by
  let T := (Finset.range (g + 1)).image (fun k : ℕ ↦ a + (k : ℤ) • v)
  have hTS : T ⊆ S := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
    have hk_le : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    apply hS.mem_of_mem_convexHull
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t by linarith [Nat.cast_nonneg (α := ℝ) g]) with
        ht0 | htpos
    · have hk0 : k = 0 := by
        have : (k : ℝ) ≤ 0 := (Nat.cast_le.mpr hk_le).trans (hg.trans ht0.symm.le)
        exact_mod_cast le_antisymm this (Nat.cast_nonneg k)
      subst hk0
      have ha_mem : toReal a ∈ convexHull ℝ (toReal '' (S : Set (ℤ × ℤ))) :=
        subset_convexHull ℝ (toReal '' (S : Set (ℤ × ℤ))) ⟨a, ha, rfl⟩
      simpa using ha_mem
    · let r : ℝ := (k : ℝ) / t
      have hr0 : 0 ≤ r := div_nonneg (Nat.cast_nonneg k) htpos.le
      have hr1 : r ≤ 1 := (div_le_one htpos).mpr ((Nat.cast_le.mpr hk_le).trans hg)
      have ha_mem : toReal a ∈ convexHull ℝ (toReal '' (S : Set (ℤ × ℤ))) :=
        subset_convexHull ℝ _ ⟨a, ha, rfl⟩
      have hc := (convex_convexHull ℝ (toReal '' (S : Set (ℤ × ℤ)))) ha_mem hshift
        (sub_nonneg.mpr hr1) hr0 (by ring)
      convert hc using 1
      ext
      · simp only [toReal_fst, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, r]
        field_simp; ring
      · simp only [toReal_snd, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, r]
        field_simp; ring
  have hinj : Function.Injective (fun k : ℕ ↦ a + (k : ℤ) • v) := by
    intro k₁ k₂ heq
    have hsub : ((k₁ : ℤ) - (k₂ : ℤ)) • v = 0 := by
      have : (k₁ : ℤ) • v = (k₂ : ℤ) • v := add_left_cancel heq
      rw [sub_smul, this, sub_self]
    have hcoeff : (k₁ : ℤ) - (k₂ : ℤ) = 0 := by
      by_contra hne
      apply hv
      ext
      · have h1 := congrArg Prod.fst hsub
        simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero, mul_eq_zero] at h1
        exact h1.resolve_left hne
      · have h2 := congrArg Prod.snd hsub
        simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_zero, mul_eq_zero] at h2
        exact h2.resolve_left hne
    omega
  have hcard : T.card = g + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hle := card_sub_one_le_latticeDiameter hTS (isCollinear_lineSegment a v g)
  omega

/-- For any two points `a, b ∈ S` of a digital convex set `S`,
`gcd(|b.1 - a.1|, |b.2 - a.2|) ≤ d(S)`. -/
theorem gcd_sub_le_latticeDiameter {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S)
    {a b : ℤ × ℤ} (ha : a ∈ S) (hb : b ∈ S) :
    Nat.gcd (b.1 - a.1).natAbs (b.2 - a.2).natAbs ≤ latticeDiameter S := by
  let g := Nat.gcd (b.1 - a.1).natAbs (b.2 - a.2).natAbs
  by_cases hg0 : g = 0
  · change g ≤ latticeDiameter S
    rw [hg0]
    exact Nat.zero_le _
  · obtain ⟨vx, hvx⟩ : (g : ℤ) ∣ (b.1 - a.1) := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    obtain ⟨vy, hvy⟩ : (g : ℤ) ∣ (b.2 - a.2) := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
    let v : ℤ × ℤ := (vx, vy)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hvx0 : vx = 0 := congrArg Prod.fst hv0
      have hvy0 : vy = 0 := congrArg Prod.snd hv0
      have h1 : b.1 - a.1 = 0 := by rw [hvx, hvx0, mul_zero]
      have h2 : b.2 - a.2 = 0 := by rw [hvy, hvy0, mul_zero]
      have : g = 0 := by simp [g, h1, h2]
      exact hg0 this
    have hshift : toReal a + (g : ℝ) • toReal v = toReal b := by
      ext
      · simp only [toReal_fst, v, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have : (b.1 : ℝ) - (a.1 : ℝ) = (g : ℝ) * (vx : ℝ) := by exact_mod_cast hvx
        linarith
      · simp only [toReal_snd, v, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have : (b.2 : ℝ) - (a.2 : ℝ) = (g : ℝ) * (vy : ℝ) := by exact_mod_cast hvy
        linarith
    refine le_latticeDiameter_of_shift_mem_convexHull hS ha hv_ne le_rfl ?_
    rw [hshift]
    exact subset_convexHull ℝ _ ⟨b, hb, rfl⟩

/-- Conversely, for any finite lattice set `S` (not necessarily digital convex), `latticeDiameter S`
is bounded above by `max_{a, b ∈ S} gcd(|b.1 - a.1|, |b.2 - a.2|)`. -/
theorem latticeDiameter_le_sup_gcd (S : Finset (ℤ × ℤ)) :
    latticeDiameter S ≤
      (S ×ˢ S).sup (fun ab ↦ Nat.gcd (ab.2.1 - ab.1.1).natAbs (ab.2.2 - ab.1.2).natAbs) := by
  rw [latticeDiameter_le_iff]
  intro T hTS hcol
  by_cases hT1 : T.card ≤ 1
  · omega
  · obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    let g0 := Nat.gcd (p₂.1 - p₁.1).natAbs (p₂.2 - p₁.2).natAbs
    have hg0_pos : 0 < g0 := by
      by_contra h0
      have hg0 : g0 = 0 := by omega
      have h1 : p₂.1 - p₁.1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).1
      have h2 : p₂.2 - p₁.2 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).2
      exact hne (Prod.ext (by omega) (by omega))
    obtain ⟨vx, hvx⟩ : (g0 : ℤ) ∣ (p₂.1 - p₁.1) := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    obtain ⟨vy, hvy⟩ : (g0 : ℤ) ∣ (p₂.2 - p₁.2) := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
    let v : ℤ × ℤ := (vx, vy)
    have hprim : IsPrimitive v := by
      rw [isPrimitive_iff]
      have h1 : (p₂.1 - p₁.1).natAbs = g0 * vx.natAbs := by
        rw [hvx, Int.natAbs_mul, Int.natAbs_natCast]
      have h2 : (p₂.2 - p₁.2).natAbs = g0 * vy.natAbs := by
        rw [hvy, Int.natAbs_mul, Int.natAbs_natCast]
      have heq : g0 = g0 * Nat.gcd vx.natAbs vy.natAbs := by
        calc g0 = Nat.gcd (p₂.1 - p₁.1).natAbs (p₂.2 - p₁.2).natAbs := rfl
          _ = Nat.gcd (g0 * vx.natAbs) (g0 * vy.natAbs) := by rw [h1, h2]
          _ = g0 * Nat.gcd vx.natAbs vy.natAbs := Nat.gcd_mul_left g0 _ _
      have hmul : g0 * 1 = g0 * Nat.gcd vx.natAbs vy.natAbs := by omega
      exact (Nat.mul_left_cancel hg0_pos hmul).symm
    let M := UnimodularMap.sendingToE1 v hprim
    have hcol' : IsCollinear (T.image M.apply) := M.isCollinear_image hcol
    have hMp2 : M.apply p₂ - M.apply p₁ = ((g0 : ℤ), 0) := by
      rw [← M.apply_sub]
      have hsub : p₂ - p₁ = (g0 : ℤ) • v := by
        ext <;> simp [v, hvx, hvy]
      rw [hsub, M.apply_smul, UnimodularMap.sendingToE1_apply]
      ext <;> simp
    have hconst_y : ∀ q ∈ T.image M.apply, q.2 = (M.apply p₁).2 := by
      intro q hq
      obtain ⟨r₀, d₀, hline⟩ :=
        (collinear_iff_exists_forall_eq_smul_vadd _).mp (isCollinear_iff.mp hcol')
      obtain ⟨t₁, ht₁⟩ :=
        hline (toReal (M.apply p₁)) ⟨M.apply p₁, Finset.mem_image_of_mem _ hp₁, rfl⟩
      obtain ⟨t₂, ht₂⟩ :=
        hline (toReal (M.apply p₂)) ⟨M.apply p₂, Finset.mem_image_of_mem _ hp₂, rfl⟩
      obtain ⟨tq, htq⟩ := hline (toReal q) ⟨q, hq, rfl⟩
      have hdiff1 : toReal (M.apply p₂) - toReal (M.apply p₁) = (t₂ - t₁) • d₀ := by
        rw [ht₁, ht₂, vadd_eq_add, vadd_eq_add]; module
      have hdiff2 : toReal q - toReal (M.apply p₁) = (tq - t₁) • d₀ := by
        rw [ht₁, htq, vadd_eq_add, vadd_eq_add]; module
      have hd1 : (t₂ - t₁) * d₀.1 = (g0 : ℝ) := by
        have h1 := congrArg Prod.fst hdiff1
        rw [← toReal_sub, hMp2] at h1
        simpa [toReal_fst] using h1.symm
      have hd2 : (t₂ - t₁) * d₀.2 = 0 := by
        have h2 := congrArg Prod.snd hdiff1
        rw [← toReal_sub, hMp2] at h2
        simpa [toReal_snd] using h2.symm
      have htne : t₂ - t₁ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hd1
        have : (0 : ℝ) < (g0 : ℝ) := by exact_mod_cast hg0_pos
        linarith
      have hd02 : d₀.2 = 0 := (mul_eq_zero.mp hd2).resolve_left htne
      have hq2 := congrArg Prod.snd hdiff2
      simp only [toReal_snd, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, hd02, mul_zero] at hq2
      have : (q.2 : ℝ) = ((M.apply p₁).2 : ℝ) := by linarith
      exact Int.cast_injective this
    let T' := T.image M.apply
    have hT'ne : T'.Nonempty := (Finset.card_pos.mp (by omega : 0 < T.card)).image _
    let xs := T'.image Prod.fst
    let xmin := xs.min' (hT'ne.image _)
    let xmax := xs.max' (hT'ne.image _)
    have hxs_sub : xs ⊆ Finset.Icc xmin xmax := fun x hx ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
    have hcard_le : T.card ≤ (xmax - xmin).toNat + 1 := by
      have hinj_fst : Set.InjOn Prod.fst (T' : Set (ℤ × ℤ)) := by
        intro a ha b hb hfst
        exact Prod.ext hfst ((hconst_y a ha).trans (hconst_y b hb).symm)
      have h1 : T.card = xs.card := by
        rw [Finset.card_image_of_injOn hinj_fst, Finset.card_image_of_injective T M.apply_injective]
      have h2 : xs.card ≤ (Finset.Icc xmin xmax).card := Finset.card_le_card hxs_sub
      rw [Int.card_Icc] at h2
      have hle : xmin ≤ xmax := Finset.min'_le _ _ (Finset.max'_mem xs (hT'ne.image _))
      omega
    obtain ⟨qa, hqaT', hqa_x⟩ := Finset.mem_image.mp (Finset.min'_mem xs (hT'ne.image _))
    obtain ⟨qb, hqbT', hqb_x⟩ := Finset.mem_image.mp (Finset.max'_mem xs (hT'ne.image _))
    obtain ⟨a, haT, rfl⟩ := Finset.mem_image.mp hqaT'
    obtain ⟨b, hbT, rfl⟩ := Finset.mem_image.mp hqbT'
    have hsubM : M.apply (b - a) = (xmax - xmin, 0) := by
      rw [M.apply_sub]
      ext
      · simp only [Prod.fst_sub, hqa_x, hqb_x]; rfl
      · simp [hconst_y (M.apply b) (Finset.mem_image_of_mem _ hbT),
              hconst_y (M.apply a) (Finset.mem_image_of_mem _ haT)]
    have hba_eq : b - a = (xmax - xmin) • M.inv.apply (1, 0) := by
      have := congrArg M.inv.apply hsubM
      rw [M.inv_apply_apply] at this
      rw [this]
      have hscale : (xmax - xmin, (0 : ℤ)) = (xmax - xmin) • ((1 : ℤ), (0 : ℤ)) := by
        ext <;> simp
      rw [hscale, M.inv.apply_smul]
    have hprim_inv : IsPrimitive (M.inv.apply (1, 0)) := M.inv.apply_primitive (by
      rw [isPrimitive_iff]; decide)
    have hgcd_eq : Nat.gcd (b.1 - a.1).natAbs (b.2 - a.2).natAbs = (xmax - xmin).natAbs := by
      have h1 : (b.1 - a.1).natAbs = (xmax - xmin).natAbs * (M.inv.apply (1, 0)).1.natAbs := by
        have := congrArg Prod.fst hba_eq
        simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at this
        rw [this, Int.natAbs_mul]
      have h2 : (b.2 - a.2).natAbs = (xmax - xmin).natAbs * (M.inv.apply (1, 0)).2.natAbs := by
        have := congrArg Prod.snd hba_eq
        simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at this
        rw [this, Int.natAbs_mul]
      rw [h1, h2, Nat.gcd_mul_left, isPrimitive_iff.mp hprim_inv, mul_one]
    have hle_min : xmin ≤ xmax := Finset.min'_le _ _ (Finset.max'_mem xs (hT'ne.image _))
    have hnatAbs : (xmax - xmin).toNat = (xmax - xmin).natAbs := by omega
    have hmem_prod : (a, b) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hTS haT, hTS hbT⟩
    have hsup := Finset.le_sup
      (f := fun ab : (ℤ × ℤ) × (ℤ × ℤ) ↦ Nat.gcd (ab.2.1 - ab.1.1).natAbs (ab.2.2 - ab.1.2).natAbs)
      hmem_prod
    dsimp only at hsup
    omega

/-- For any digital convex set `S`, the lattice diameter equals
`max_{a, b ∈ S} gcd(|b.1 - a.1|, |b.2 - a.2|)`. -/
theorem latticeDiameter_eq_sup_gcd {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S) :
    latticeDiameter S =
      (S ×ˢ S).sup (fun ab ↦ Nat.gcd (ab.2.1 - ab.1.1).natAbs (ab.2.2 - ab.1.2).natAbs) := by
  apply le_antisymm (latticeDiameter_le_sup_gcd S)
  rw [Finset.sup_le_iff]
  intro ab hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  exact gcd_sub_le_latticeDiameter hS ha hb

/-- Every nonempty digital convex set `S` contains a pair of points `a, b ∈ S` achieving the
lattice diameter `d(S)`. -/
theorem exists_diameter_pair {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S) (hSne : S.Nonempty) :
    ∃ a ∈ S, ∃ b ∈ S, Nat.gcd (b.1 - a.1).natAbs (b.2 - a.2).natAbs = latticeDiameter S := by
  rw [latticeDiameter_eq_sup_gcd hS]
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_mem_eq_sup (S ×ˢ S) (hSne.product hSne)
    (fun ab : (ℤ × ℤ) × (ℤ × ℤ) ↦ Nat.gcd (ab.2.1 - ab.1.1).natAbs (ab.2.2 - ab.1.2).natAbs)
  exact ⟨a, (Finset.mem_product.mp hab).1, b, (Finset.mem_product.mp hab).2, hmax.symm⟩

end Papers.arxiv_2004_07354
