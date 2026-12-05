module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LowerHullGeom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Lower-Hull Cavities, Bowyer–Watson Insertion, and Simultaneous Crimson Insertion

This module develops the geometric cavity engine and exact `ArcTri` insertion primitives
underlying the deterministic linear-time convex-polygon 3D lower-hull algorithm of
Aggarwal–Guibas–Saxe–Shor (1989) used in Lemma 3 (`lem:linmin`) of Eppstein (2020).

## Main definitions
* `inCavity`, `lexPosBool`: perturbed lower-hull cavity predicate.
* `insertGapArcTri`: exact single-point Bowyer–Watson cavity fan replacement on `ArcTri`.
* `buildBaseHullM`: deterministic `O(n²)` base-case builder for `ArcTri` (`n < 40`).
* `insertCrimsonM`: single-DFS `O(|B|)` simultaneous insertion of pairwise-isolated Crimson
  cavities into an `ArcTri`.

## Main results
* `det3D_planeVal_eq_zero`, `quad_det3D_expand`: exact 4-point determinant plane expansion.
* `bowyer_watson_radial_convex`, `crossing_cavity_disjoint`, `crossing_edge_dead`,
  `no_alternating_cavities`: the four 4-point quad corollaries.
* `exists_arcTri_locallyConvex`, `arcTri_unique_of_locallyConvex`: existence and uniqueness of
  the perturbed lower-hull triangulation `ArcTri` for any lower-left convex chain `H`.
* `buildBaseHullM_spec`, `insertCrimsonM_spec`: validity, local convexity, and tick bounds.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Convex-chain subsequences and 4-point quad determinant lemmas -/

/-- Any strictly increasing index subsequence of a lower-left convex chain is again a lower-left
convex chain. -/
theorem isLowerLeftConvexChain_of_strictMono {H : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) {idx : Array ℕ}
    (hmono : ∀ i j (hi : i < idx.size) (hj : j < idx.size), i < j → idx[i] < idx[j])
    (hbnd : ∀ i (hi : i < idx.size), idx[i] < H.size) :
    IsLowerLeftConvexChain (idx.map (fun k ↦ H[k]!)).toList := by
  have hlen : (idx.map (fun k ↦ H[k]!)).toList.length = idx.size := by simp
  have hget : ∀ i (hi : i < idx.size),
      (idx.map (fun k ↦ H[k]!)).toList[i]'(by simpa using hi) =
        H.toList[idx[i]]'(by simpa using hbnd i hi) := by
    intro i hi
    have hb := hbnd i hi
    simp [hb]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hlen] at hi hj
    rw [hget i hi, hget j hj]
    exact List.pairwise_iff_getElem.mp hH.1 _ _ (by simpa using hbnd i hi)
      (by simpa using hbnd j hj) (hmono i j hi hj hij)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hlen] at hi hj
    rw [hget i hi, hget j hj]
    exact List.pairwise_iff_getElem.mp hH.2.1 _ _ (by simpa using hbnd i hi)
      (by simpa using hbnd j hj) (hmono i j hi hj hij)
  · intro i hi
    rw [hlen] at hi
    have h0 : i < idx.size := by omega
    have h1 : i + 1 < idx.size := by omega
    have h2 : i + 2 < idx.size := by omega
    rw [hget i h0, hget (i + 1) h1, hget (i + 2) h2]
    exact cross2D_pos_of_chain hH (hmono i (i + 1) h0 h1 (by omega))
      (hmono (i + 1) (i + 2) h1 h2 (by omega)) (by simpa using hbnd (i + 2) h2)

/-- Strict 2D positivity of all four sub-triangles of a convex quadrilateral `a < b < c < d`
along a lower-left convex chain. -/
theorem quad_cross2D_pos_of_chain {H : List Point2D} (hH : IsLowerLeftConvexChain H)
    {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < H.length) :
    0 < cross2D H[a] H[b] H[c] ∧ 0 < cross2D H[a] H[c] H[d] ∧
    0 < cross2D H[b] H[c] H[d] ∧ 0 < cross2D H[d] H[a] H[b] := by
  refine ⟨cross2D_pos_of_chain hH hab hbc (by omega),
    cross2D_pos_of_chain hH (by omega) hcd hd,
    cross2D_pos_of_chain hH hbc hcd hd, ?_⟩
  exact cross2D_pos_of_cycOrder hH hd (by omega) (by omega) (Or.inr (Or.inl ⟨hab, by omega⟩))

/-- Strict 2D positivity of all four sub-triangles of a cyclic convex quadrilateral
`(a, b, c, d)` along a lower-left convex chain. -/
theorem quad_cross2D_pos_of_cyc {H : List Point2D} (hH : IsLowerLeftConvexChain H)
    {a b c d : ℕ} (ha : a < H.length) (hb : b < H.length) (hc : c < H.length) (hd : d < H.length)
    (hcyc : (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
      (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c)) :
    0 < cross2D H[a] H[b] H[c] ∧ 0 < cross2D H[a] H[c] H[d] ∧
    0 < cross2D H[b] H[c] H[d] ∧ 0 < cross2D H[d] H[a] H[b] := by
  refine ⟨cross2D_pos_of_cycOrder hH ha hb hc ?_,
    cross2D_pos_of_cycOrder hH ha hc hd ?_,
    cross2D_pos_of_cycOrder hH hb hc hd ?_,
    cross2D_pos_of_cycOrder hH hd ha hb ?_⟩
  · rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, h3⟩)
    · exact Or.inl ⟨h2, h3⟩
  · rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨by omega, h3⟩
    · exact Or.inr (Or.inl ⟨h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, by omega⟩)
  · rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h3⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, h3⟩)
  · rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, h3⟩)
    · exact Or.inl ⟨h2, h3⟩
    · exact Or.inl ⟨h1, h2⟩

/-- Boolean version of `lexPos`. -/
@[expose] noncomputable def lexPosBool (v : ℝ × ℝ) : Bool := by
  classical exact decide (lexPos v)

theorem lexPosBool_eq_true (v : ℝ × ℝ) : lexPosBool v = true ↔ lexPos v := by
  classical simp [lexPosBool]

/-- Cavity predicate: point `s` lies strictly below the perturbed lower-hull plane of `(p, q, r)`.
-/
@[expose] def inCavity (p q r s : Point2D) : Prop :=
  ¬ lexPos (orient3D p q r s)

/-- Characterization of `inCavity p q r s`. -/
theorem inCavity_iff (p q r s : Point2D) :
    inCavity p q r s ↔ ¬ lexPos (orient3D p q r s) := Iff.rfl

theorem orient3D_swap12 (p q r s : Point2D) : orient3D q p r s =
    (-(orient3D p q r s).1, -(orient3D p q r s).2) := by
  simp only [orient3D_eq]
  exact Prod.ext (det3D_swap12 p q r s zProd) (det3D_swap12 p q r s zTie)

theorem orient3D_swap23 (p q r s : Point2D) : orient3D p r q s =
    (-(orient3D p q r s).1, -(orient3D p q r s).2) := by
  simp only [orient3D_eq]
  exact Prod.ext (det3D_swap23 p q r s zProd) (det3D_swap23 p q r s zTie)

theorem lexPos_neg_iff {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    lexPos (-v.1, -v.2) ↔ ¬ lexPos v := by
  constructor
  · intro h1 h2
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;> linarith
  · intro h
    rcases lexPos_or_neg hv with hpos | hneg
    · exact (h hpos).elim
    · exact hneg

theorem inCavity_iff_zLex_lt {p q r s : Point2D} (hcr : 0 < cross2D p q r)
    (hne : orient3D p q r s ≠ (0, 0)) :
    inCavity p q r s ↔ lexLt (zLex s) (planeValLex p q r s) := by
  rw [inCavity, ← planeValLex_lt_zLex_iff hcr]
  constructor
  · intro hnot
    rcases lexPos_or_neg hne with hpos | hneg
    · exact (hnot ((planeValLex_lt_zLex_iff hcr).mpr hpos)).elim
    · have h1 := sub_planeVal_mul p q r s zProd hcr.ne'
      have h2 := sub_planeVal_mul p q r s zTie hcr.ne'
      simp only [orient3D_eq] at hneg
      rcases hneg with hlt | ⟨heq, hlt⟩
      · left
        change 0 < planeVal p q r s zProd - zProd s
        nlinarith
      · right
        change planeVal p q r s zProd - zProd s = 0 ∧ 0 < planeVal p q r s zTie - zTie s
        exact ⟨by nlinarith, by nlinarith⟩
  · intro hlt hgt
    rcases hlt with h1 | ⟨h1, h2⟩ <;> rcases hgt with h3 | ⟨h3, h4⟩ <;>
      simp only [planeValLex_eq, zLex_eq] at * <;> linarith

/-- Any affine plane `planeVal u v w · z` annihilates `det3D`. -/
theorem det3D_planeVal_eq_zero (u v w A B C D : Point2D) (z : Point2D → ℝ)
    (hcr : cross2D u v w ≠ 0) :
    det3D A B C D (fun p ↦ planeVal u v w p z) = 0 := by
  simp only [det3D_eq, planeVal_eq]
  field_simp [hcr]
  simp only [cross2D_eq]
  ring

/-- Exact 4-point determinant expansion relative to any plane `π = planeVal u v w · z`. -/
theorem det3D_sub_planeVal (u v w A B C D : Point2D) (z : Point2D → ℝ)
    (hcr : cross2D u v w ≠ 0) :
    det3D A B C D z =
      cross2D A C D * (z B - planeVal u v w B z) +
      cross2D A B C * (z D - planeVal u v w D z) -
      cross2D B C D * (z A - planeVal u v w A z) -
      cross2D D A B * (z C - planeVal u v w C z) := by
  simp only [det3D_eq, planeVal_eq]
  field_simp [hcr]
  simp only [cross2D_eq]
  ring

/-- Lexicographic pair helper: positive weighted combination of `≤_lex 0` pairs with at least one
`<_lex 0` is strictly negative in lex order. -/
private theorem lex_quad_neg {wA wB wC wD : ℝ} (hwA : 0 < wA) (hwB : 0 < wB)
    (hwC : 0 < wC) (hwD : 0 < wD) {a b c d : ℝ × ℝ}
    (ha : lexLe (0, 0) a) (hc : lexLe (0, 0) c)
    (hb : lexLe b (0, 0)) (hd : lexLt d (0, 0)) :
    ¬ lexPos (wB * b.1 + wD * d.1 - wA * a.1 - wC * c.1,
              wB * b.2 + wD * d.2 - wA * a.2 - wC * c.2) := by
  have ha1 : 0 ≤ a.1 := by
    rcases ha with rfl | h1 | ⟨h1, _⟩ <;> simp at * <;> linarith
  have hc1 : 0 ≤ c.1 := by
    rcases hc with rfl | h1 | ⟨h1, _⟩ <;> simp at * <;> linarith
  have hb1 : b.1 ≤ 0 := by
    rcases hb with rfl | h1 | ⟨h1, _⟩ <;> simp at * <;> linarith
  have hd1 : d.1 ≤ 0 := by
    rcases hd with h1 | ⟨h1, _⟩ <;> simp at * <;> linarith
  intro hpos
  rcases hpos with hgt | ⟨heq, hgt2⟩
  · nlinarith
  · have hda : d.1 = 0 := by nlinarith
    have hba : b.1 = 0 := by nlinarith
    have haa : a.1 = 0 := by nlinarith
    have hca : c.1 = 0 := by nlinarith
    have ha2 : 0 ≤ a.2 := by
      rcases ha with rfl | h1 | ⟨_, h2⟩ <;> simp at * <;> linarith
    have hc2 : 0 ≤ c.2 := by
      rcases hc with rfl | h1 | ⟨_, h2⟩ <;> simp at * <;> linarith
    have hb2 : b.2 ≤ 0 := by
      rcases hb with rfl | h1 | ⟨_, h2⟩ <;> simp at * <;> linarith
    have hd2 : d.2 < 0 := by
      rcases hd with h1 | ⟨_, h2⟩ <;> simp at * <;> linarith
    nlinarith

/-- Symmetric lexicographic pair helper: positive weighted combination of `≥_lex 0` on `(B, D)`
and `≤_lex 0` on `(A, C)` is non-negative, hence cannot be strictly negative. -/
private theorem lex_quad_pos {wA wB wC wD : ℝ} (hwA : 0 < wA) (hwB : 0 < wB)
    (hwC : 0 < wC) (hwD : 0 < wD) {a b c d : ℝ × ℝ}
    (ha : lexLe a (0, 0)) (hc : lexLe c (0, 0))
    (hb : lexLe (0, 0) b) (hd : lexLe (0, 0) d)
    (hne : (wB * b.1 + wD * d.1 - wA * a.1 - wC * c.1,
            wB * b.2 + wD * d.2 - wA * a.2 - wC * c.2) ≠ (0, 0)) :
    lexPos (wB * b.1 + wD * d.1 - wA * a.1 - wC * c.1,
            wB * b.2 + wD * d.2 - wA * a.2 - wC * c.2) := by
  have ha1 : a.1 ≤ 0 := by
    rcases ha with rfl | h1 | ⟨h1, _⟩ <;> simp at * <;> linarith
  have hc1 : c.1 ≤ 0 := by
    rcases hc with rfl | h1 | ⟨h1, _⟩ <;> simp at * <;> linarith
  have hb1 : 0 ≤ b.1 := by
    rcases hb with rfl | h1 | ⟨h1, _⟩ <;> simp at * <;> linarith
  have hd1 : 0 ≤ d.1 := by
    rcases hd with rfl | h1 | ⟨h1, _⟩ <;> simp at * <;> linarith
  by_cases h1 : 0 < wB * b.1 + wD * d.1 - wA * a.1 - wC * c.1
  · exact Or.inl h1
  · have heq1 : wB * b.1 + wD * d.1 - wA * a.1 - wC * c.1 = 0 := by nlinarith
    have haa : a.1 = 0 := by nlinarith
    have hca : c.1 = 0 := by nlinarith
    have hba : b.1 = 0 := by nlinarith
    have hda : d.1 = 0 := by nlinarith
    have ha2 : a.2 ≤ 0 := by
      rcases ha with rfl | h1 | ⟨_, h2⟩ <;> simp at * <;> linarith
    have hc2 : c.2 ≤ 0 := by
      rcases hc with rfl | h1 | ⟨_, h2⟩ <;> simp at * <;> linarith
    have hb2 : 0 ≤ b.2 := by
      rcases hb with rfl | h1 | ⟨_, h2⟩ <;> simp at * <;> linarith
    have hd2 : 0 ≤ d.2 := by
      rcases hd with rfl | h1 | ⟨_, h2⟩ <;> simp at * <;> linarith
    have h2nn : 0 ≤ wB * b.2 + wD * d.2 - wA * a.2 - wC * c.2 := by nlinarith
    have h2ne : wB * b.2 + wD * d.2 - wA * a.2 - wC * c.2 ≠ 0 := by
      intro h0
      exact hne (Prod.ext heq1 h0)
    exact Or.inr ⟨heq1, lt_of_le_of_ne h2nn h2ne.symm⟩

private theorem lexLe_sub_of_plane {p q : ℝ × ℝ} (h : lexLe p q) :
    lexLe (0, 0) (q.1 - p.1, q.2 - p.2) := by
  rcases h with rfl | h1 | ⟨h1, h2⟩
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inl (by simp at h1 ⊢; linarith))
  · exact Or.inr (Or.inr ⟨by simp at h1 ⊢; linarith, by simp at h2 ⊢; linarith⟩)

private theorem lexLt_sub_of_plane {p q : ℝ × ℝ} (h : lexLt p q) :
    lexLt (p.1 - q.1, p.2 - q.2) (0, 0) := by
  rcases h with h1 | ⟨h1, h2⟩
  · exact Or.inl (by simp at h1 ⊢; linarith)
  · exact Or.inr ⟨by simp at h1 ⊢; linarith, by simp at h2 ⊢; linarith⟩

/-- **Bowyer–Watson Radial Convexity (4-line Master Lemma)**:
If `(u, v, w)` is a triangle whose plane lies `≤_lex z` at `A, C`, equals `z` at `B`, and lies
strictly above `z` at `D`, where `(A, B, C, D)` is a CCW convex quadrilateral, then
`lexPos (orient3D A B D C)` holds (i.e. `¬ lexPos (orient3D A B C D)`). -/
theorem bowyer_watson_radial_convex {u v w A B C D : Point2D}
    (hcr : 0 < cross2D u v w)
    (hABC : 0 < cross2D A B C) (hACD : 0 < cross2D A C D)
    (hBCD : 0 < cross2D B C D) (hDAB : 0 < cross2D D A B)
    (hA : lexLe (planeValLex u v w A) (zLex A))
    (hC : lexLe (planeValLex u v w C) (zLex C))
    (hB : planeValLex u v w B = zLex B)
    (hD : lexLt (zLex D) (planeValLex u v w D))
    (hne : orient3D A B C D ≠ (0, 0)) :
    lexPos (orient3D A B D C) := by
  have h1 := det3D_sub_planeVal u v w A B C D zProd hcr.ne'
  have h2 := det3D_sub_planeVal u v w A B C D zTie hcr.ne'
  have hnot : ¬ lexPos (orient3D A B C D) := by
    rw [orient3D_eq, h1, h2]
    refine lex_quad_neg hBCD hACD hDAB hABC
      (b := (zProd B - planeVal u v w B zProd, zTie B - planeVal u v w B zTie))
      (lexLe_sub_of_plane hA) (lexLe_sub_of_plane hC) ?_ (lexLt_sub_of_plane hD)
    simp only [planeValLex_eq, zLex_eq, Prod.mk.injEq] at hB
    exact Or.inl (Prod.ext (by linarith [hB.1]) (by linarith [hB.2]))
  rw [orient3D_swap34]
  exact (lexPos_neg_iff hne).mpr hnot

/-- **AGSS Crossing-Diagonal Separation Lemma**:
If `(u, r₁, v, r₂)` is a CCW convex quadrilateral with `lexPos (orient3D u r₁ v r₂)`, then no
triangle `(a, b, c)` whose plane lies `≤_lex z` at `u` and `v` can lie strictly above `z` at
both `r₁` and `r₂`. -/
theorem crossing_cavity_disjoint {a b c u r₁ v r₂ : Point2D}
    (hcr : 0 < cross2D a b c)
    (h1 : 0 < cross2D u r₁ v) (h2 : 0 < cross2D u v r₂)
    (h3 : 0 < cross2D r₁ v r₂) (h4 : 0 < cross2D r₂ u r₁)
    (hor : lexPos (orient3D u r₁ v r₂))
    (hu : lexLe (planeValLex a b c u) (zLex u))
    (hv : lexLe (planeValLex a b c v) (zLex v))
    (hr1 : lexLt (zLex r₁) (planeValLex a b c r₁))
    (hr2 : lexLt (zLex r₂) (planeValLex a b c r₂)) : False := by
  have hd1 := det3D_sub_planeVal a b c u r₁ v r₂ zProd hcr.ne'
  have hd2 := det3D_sub_planeVal a b c u r₁ v r₂ zTie hcr.ne'
  have hnot : ¬ lexPos (orient3D u r₁ v r₂) := by
    rw [orient3D_eq, hd1, hd2]
    exact lex_quad_neg h3 h2 h4 h1 (lexLe_sub_of_plane hu) (lexLe_sub_of_plane hv)
      (Or.inr (lexLt_sub_of_plane hr1)) (lexLt_sub_of_plane hr2)
  exact hnot hor

/-- **Crossing-Edge Death Lemma**:
If `(u, v, a, b)` is a CCW convex quadrilateral with `¬ lexPos (orient3D u v a b)` (diagonal
`(v, b)` lies strictly below `(u, a)`), then no globally lower-convex triangle `(p, q, r)`
can touch `z` at both `u` and `a` while staying `≤_lex z` at `v` and `b`. -/
theorem crossing_edge_dead {p q r u v a b : Point2D}
    (hcr : 0 < cross2D p q r)
    (h1 : 0 < cross2D u v a) (h2 : 0 < cross2D u a b)
    (h3 : 0 < cross2D v a b) (h4 : 0 < cross2D b u v)
    (hne : orient3D u v a b ≠ (0, 0))
    (hdead : ¬ lexPos (orient3D u v a b))
    (hu : planeValLex p q r u = zLex u) (ha : planeValLex p q r a = zLex a)
    (hv : lexLe (planeValLex p q r v) (zLex v))
    (hb : lexLe (planeValLex p q r b) (zLex b)) : False := by
  have hd1 := det3D_sub_planeVal p q r u v a b zProd hcr.ne'
  have hd2 := det3D_sub_planeVal p q r u v a b zTie hcr.ne'
  have hpos : lexPos (orient3D u v a b) := by
    rw [orient3D_eq, hd1, hd2]
    refine lex_quad_pos h3 h2 h4 h1
      (a := (zProd u - planeVal p q r u zProd, zTie u - planeVal p q r u zTie))
      (c := (zProd a - planeVal p q r a zProd, zTie a - planeVal p q r a zTie))
      ?_ ?_ (lexLe_sub_of_plane hv) (lexLe_sub_of_plane hb) ?_
    · simp only [planeValLex_eq, zLex_eq, Prod.mk.injEq] at hu
      exact Or.inl (Prod.ext (by linarith [hu.1]) (by linarith [hu.2]))
    · simp only [planeValLex_eq, zLex_eq, Prod.mk.injEq] at ha
      exact Or.inl (Prod.ext (by linarith [ha.1]) (by linarith [ha.2]))
    · convert hne using 1
      exact Prod.ext hd1.symm hd2.symm
  exact hdead hpos

/-- **No-Alternating-Cavities Lemma**:
No two triangles `t₁ = (a₁, b₁, c₁)` and `t₂ = (a₂, b₂, c₂)` can alternate cavity membership
`(in t₁ \ t₂, in t₂ \ t₁, in t₁ \ t₂, in t₂ \ t₁)` across four points `(r₁, r₂, r₃, r₄)` in
strict CCW convex position. -/
theorem no_alternating_cavities {a₁ b₁ c₁ a₂ b₂ c₂ r₁ r₂ r₃ r₄ : Point2D}
    (hcr1 : 0 < cross2D a₁ b₁ c₁) (hcr2 : 0 < cross2D a₂ b₂ c₂)
    (h1 : 0 < cross2D r₁ r₂ r₃) (h2 : 0 < cross2D r₁ r₃ r₄)
    (h3 : 0 < cross2D r₂ r₃ r₄) (h4 : 0 < cross2D r₄ r₁ r₂)
    (h1a : lexLt (zLex r₁) (planeValLex a₁ b₁ c₁ r₁))
    (h1b : lexLt (planeValLex a₂ b₂ c₂ r₁) (zLex r₁))
    (h2a : lexLt (planeValLex a₁ b₁ c₁ r₂) (zLex r₂))
    (h2b : lexLt (zLex r₂) (planeValLex a₂ b₂ c₂ r₂))
    (h3a : lexLt (zLex r₃) (planeValLex a₁ b₁ c₁ r₃))
    (h3b : lexLt (planeValLex a₂ b₂ c₂ r₃) (zLex r₃))
    (h4a : lexLt (planeValLex a₁ b₁ c₁ r₄) (zLex r₄))
    (h4b : lexLt (zLex r₄) (planeValLex a₂ b₂ c₂ r₄)) : False := by
  have hd_sub : ∀ (z : Point2D → ℝ),
      cross2D r₁ r₃ r₄ * (planeVal a₁ b₁ c₁ r₂ z - planeVal a₂ b₂ c₂ r₂ z) +
      cross2D r₁ r₂ r₃ * (planeVal a₁ b₁ c₁ r₄ z - planeVal a₂ b₂ c₂ r₄ z) -
      cross2D r₂ r₃ r₄ * (planeVal a₁ b₁ c₁ r₁ z - planeVal a₂ b₂ c₂ r₁ z) -
      cross2D r₄ r₁ r₂ * (planeVal a₁ b₁ c₁ r₃ z - planeVal a₂ b₂ c₂ r₃ z) = 0 := by
    intro z
    simp only [planeVal_eq]
    field_simp [hcr1.ne', hcr2.ne']
    simp only [cross2D_eq]
    ring
  have e1 := hd_sub zProd
  have e2 := hd_sub zTie
  have d1 : lexLt (planeValLex a₂ b₂ c₂ r₁) (planeValLex a₁ b₁ c₁ r₁) := lexLt_trans h1b h1a
  have d2 : lexLt (planeValLex a₁ b₁ c₁ r₂) (planeValLex a₂ b₂ c₂ r₂) := lexLt_trans h2a h2b
  have d3 : lexLt (planeValLex a₂ b₂ c₂ r₃) (planeValLex a₁ b₁ c₁ r₃) := lexLt_trans h3b h3a
  have d4 : lexLt (planeValLex a₁ b₁ c₁ r₄) (planeValLex a₂ b₂ c₂ r₄) := lexLt_trans h4a h4b
  have h1_le : 0 ≤ planeVal a₁ b₁ c₁ r₁ zProd - planeVal a₂ b₂ c₂ r₁ zProd := by
    rcases d1 with h | ⟨h, _⟩ <;> simp only [planeValLex_eq] at h <;> linarith
  have h3_le : 0 ≤ planeVal a₁ b₁ c₁ r₃ zProd - planeVal a₂ b₂ c₂ r₃ zProd := by
    rcases d3 with h | ⟨h, _⟩ <;> simp only [planeValLex_eq] at h <;> linarith
  have h2_le : planeVal a₁ b₁ c₁ r₂ zProd - planeVal a₂ b₂ c₂ r₂ zProd ≤ 0 := by
    rcases d2 with h | ⟨h, _⟩ <;> simp only [planeValLex_eq] at h <;> linarith
  have h4_le : planeVal a₁ b₁ c₁ r₄ zProd - planeVal a₂ b₂ c₂ r₄ zProd ≤ 0 := by
    rcases d4 with h | ⟨h, _⟩ <;> simp only [planeValLex_eq] at h <;> linarith
  have h1_0 : planeVal a₁ b₁ c₁ r₁ zProd - planeVal a₂ b₂ c₂ r₁ zProd = 0 := by nlinarith
  have h2_0 : planeVal a₁ b₁ c₁ r₂ zProd - planeVal a₂ b₂ c₂ r₂ zProd = 0 := by nlinarith
  have h3_0 : planeVal a₁ b₁ c₁ r₃ zProd - planeVal a₂ b₂ c₂ r₃ zProd = 0 := by nlinarith
  have h4_0 : planeVal a₁ b₁ c₁ r₄ zProd - planeVal a₂ b₂ c₂ r₄ zProd = 0 := by nlinarith
  have h1_t : 0 < planeVal a₁ b₁ c₁ r₁ zTie - planeVal a₂ b₂ c₂ r₁ zTie := by
    rcases d1 with h | ⟨_, h⟩ <;> simp only [planeValLex_eq] at h <;> linarith
  have h3_t : 0 < planeVal a₁ b₁ c₁ r₃ zTie - planeVal a₂ b₂ c₂ r₃ zTie := by
    rcases d3 with h | ⟨_, h⟩ <;> simp only [planeValLex_eq] at h <;> linarith
  have h2_t : planeVal a₁ b₁ c₁ r₂ zTie - planeVal a₂ b₂ c₂ r₂ zTie < 0 := by
    rcases d2 with h | ⟨_, h⟩ <;> simp only [planeValLex_eq] at h <;> linarith
  have h4_t : planeVal a₁ b₁ c₁ r₄ zTie - planeVal a₂ b₂ c₂ r₄ zTie < 0 := by
    rcases d4 with h | ⟨_, h⟩ <;> simp only [planeValLex_eq] at h <;> linarith
  nlinarith

/-! ### Section 2: Cavity monotonicity across diagonals and exact `ArcTri` insertion -/

/-- Index shift for inserting a new point strictly after index `j`. -/
@[expose] def shiftIdx (j k : ℕ) : ℕ :=
  if k ≤ j then k else k + 1

/-- Formula for `shiftIdx j k`. -/
theorem shiftIdx_eq (j k : ℕ) : shiftIdx j k = if k ≤ j then k else k + 1 := rfl

/-- Shift every vertex index of an `ArcTri` via `shiftIdx j`. -/
@[expose] def shiftArcTri (j : ℕ) : ArcTri → ArcTri
  | .edge l r => .edge (shiftIdx j l) (shiftIdx j r)
  | .tri l m r L R =>
      .tri (shiftIdx j l) (shiftIdx j m) (shiftIdx j r) (shiftArcTri j L) (shiftArcTri j R)

/-- `shiftArcTri` on a boundary edge. -/
theorem shiftArcTri_edge (j l r : ℕ) :
    shiftArcTri j (.edge l r) = .edge (shiftIdx j l) (shiftIdx j r) := rfl

/-- `shiftArcTri` on a triangle node. -/
theorem shiftArcTri_tri (j l m r : ℕ) (L R : ArcTri) :
    shiftArcTri j (.tri l m r L R) =
      .tri (shiftIdx j l) (shiftIdx j m) (shiftIdx j r) (shiftArcTri j L) (shiftArcTri j R) := rfl

/-- Map every vertex index of an `ArcTri` through a monotone array `idxMap`. -/
@[expose] def mapArcTri (idxMap : Array ℕ) : ArcTri → ArcTri
  | .edge l r => .edge idxMap[l]! idxMap[r]!
  | .tri l m r L R => .tri idxMap[l]! idxMap[m]! idxMap[r]! (mapArcTri idxMap L)
    (mapArcTri idxMap R)

/-- Helper: `H'` obtained by inserting `p` at position `j + 1` of `H`. -/
@[expose] def insertPointArr (H : Array Point2D) (j : ℕ) (p : Point2D) : Array Point2D :=
  Array.ofFn fun i : Fin (H.size + 1) ↦
    if i.1 ≤ j then H[i.1]! else if i.1 = j + 1 then p else H[i.1 - 1]!

/-- Explicit `Array.ofFn` formula for `insertPointArr H j p`. -/
theorem insertPointArr_eq (H : Array Point2D) (j : ℕ) (p : Point2D) :
    insertPointArr H j p = Array.ofFn fun i : Fin (H.size + 1) ↦
      if i.1 ≤ j then H[i.1]! else if i.1 = j + 1 then p else H[i.1 - 1]! := rfl

theorem insertPointArr_size (H : Array Point2D) (j : ℕ) (p : Point2D) :
    (insertPointArr H j p).size = H.size + 1 := by
  simp [insertPointArr]

theorem insertPointArr_shiftIdx (H : Array Point2D) (j k : ℕ) (p : Point2D) (hk : k < H.size) :
    (insertPointArr H j p)[shiftIdx j k]! = H[k]! := by
  have hlt : shiftIdx j k < H.size + 1 := by simp only [shiftIdx]; split_ifs <;> omega
  rw [getElem!_pos _ _ (by rw [insertPointArr_size]; exact hlt)]
  by_cases hkj : k ≤ j
  · simp [insertPointArr, shiftIdx, hkj]
  · have h1 : ¬ (k + 1 ≤ j) := by omega
    have h2 : k ≠ j := by omega
    simp [insertPointArr, shiftIdx, hkj, h1, h2]

theorem insertPointArr_mid (H : Array Point2D) (j : ℕ) (p : Point2D) (hj : j + 1 ≤ H.size) :
    (insertPointArr H j p)[j + 1]! = p := by
  rw [getElem!_pos _ _ (by rw [insertPointArr_size]; omega)]
  simp only [insertPointArr, Array.getElem_ofFn]
  have h1 : ¬ (j + 1 ≤ j) := by omega
  simp [h1]

/-- If `H' = insertPointArr H j p` is a lower-left convex chain, then so is `H`. -/
theorem isLowerLeftConvexChain_of_insertPointArr {H : Array Point2D} {j : ℕ} {p : Point2D}
    (_hj : j + 1 < H.size) (hH' : IsLowerLeftConvexChain (insertPointArr H j p).toList) :
    IsLowerLeftConvexChain H.toList := by
  let idx : Array ℕ := Array.ofFn fun i : Fin H.size ↦ shiftIdx j i.1
  have hmono : ∀ a b (ha : a < idx.size) (hb : b < idx.size), a < b → idx[a] < idx[b] := by
    intro a b ha hb hab
    simp only [idx, Array.size_ofFn] at ha hb
    simp only [idx, Array.getElem_ofFn, shiftIdx]
    split_ifs <;> omega
  have hbnd : ∀ a (ha : a < idx.size), idx[a] < (insertPointArr H j p).size := by
    intro a ha
    simp only [idx, Array.size_ofFn] at ha
    rw [insertPointArr_size]
    simp only [idx, Array.getElem_ofFn, shiftIdx]
    split_ifs <;> omega
  have hsub := isLowerLeftConvexChain_of_strictMono hH' hmono hbnd
  have heq : (idx.map (fun k ↦ (insertPointArr H j p)[k]!)).toList = H.toList := by
    apply List.ext_getElem (by simp [idx])
    intro i hi1 hi2
    have hi : i < H.size := by simpa using hi2
    simp only [Array.toList_map, List.getElem_map, Array.getElem_toList, idx, Array.getElem_ofFn]
    rw [insertPointArr_shiftIdx H j i p hi]
    simp [hi]
  rwa [heq] at hsub

/-- Helper: `orient3D` is nonzero on any four pairwise-distinct points of a lower-left convex
chain. -/
theorem orient3D_ne_zero_of_distinct {H : List Point2D} (hH : IsLowerLeftConvexChain H)
    {a b c d : ℕ} (ha : a < H.length) (hb : b < H.length) (hc : c < H.length) (hd : d < H.length)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    orient3D H[a] H[b] H[c] H[d] ≠ (0, 0) := by
  have sw12 : ∀ p q r s, orient3D p q r s ≠ (0, 0) → orient3D q p r s ≠ (0, 0) := by
    intro p q r s h h0; apply h; rw [orient3D_swap12] at h0
    exact Prod.ext (by linarith [congrArg Prod.fst h0]) (by linarith [congrArg Prod.snd h0])
  have sw23 : ∀ p q r s, orient3D p q r s ≠ (0, 0) → orient3D p r q s ≠ (0, 0) := by
    intro p q r s h h0; apply h; rw [orient3D_swap23] at h0
    exact Prod.ext (by linarith [congrArg Prod.fst h0]) (by linarith [congrArg Prod.snd h0])
  have sw34 : ∀ p q r s, orient3D p q r s ≠ (0, 0) → orient3D p q s r ≠ (0, 0) := by
    intro p q r s h h0; apply h; rw [orient3D_swap34] at h0
    exact Prod.ext (by linarith [congrArg Prod.fst h0]) (by linarith [congrArg Prod.snd h0])
  have aux3 : ∀ x y z w (hx : x < H.length) (hy : y < H.length) (hz : z < H.length)
      (hw : w < H.length), x < y → x < z → x < w → y ≠ z → y ≠ w → z ≠ w →
      orient3D H[x] H[y] H[z] H[w] ≠ (0, 0) := by
    intro x y z w hx hy hz hw hxy hxz hxw hyz hyw hzw
    rcases lt_or_gt_of_ne hyz with h1 | h1
    · rcases lt_or_gt_of_ne hzw with h2 | h2
      · exact orient3D_ne_zero_of_chain hH hxy h1 h2 hw
      · rcases lt_or_gt_of_ne hyw with h3 | h3
        · exact sw34 _ _ _ _ (orient3D_ne_zero_of_chain hH hxy h3 h2 hz)
        · exact sw34 _ _ _ _ (sw23 _ _ _ _ (orient3D_ne_zero_of_chain hH hxw h3 h1 hz))
    · rcases lt_or_gt_of_ne hyw with h2 | h2
      · exact sw23 _ _ _ _ (orient3D_ne_zero_of_chain hH hxz h1 h2 hw)
      · rcases lt_or_gt_of_ne hzw with h3 | h3
        · exact sw23 _ _ _ _ (sw34 _ _ _ _ (orient3D_ne_zero_of_chain hH hxz h3 h2 hy))
        · exact sw34 _ _ _ _ (sw23 _ _ _ _ (sw34 _ _ _ _
            (orient3D_ne_zero_of_chain hH hxw h3 h1 hy)))
  by_cases h1 : a < b ∧ a < c ∧ a < d
  · exact aux3 a b c d ha hb hc hd h1.1 h1.2.1 h1.2.2 hbc hbd hcd
  · by_cases h2 : b < a ∧ b < c ∧ b < d
    · exact sw12 _ _ _ _ (aux3 b a c d hb ha hc hd h2.1 h2.2.1 h2.2.2 hac had hcd)
    · by_cases h3 : c < a ∧ c < b ∧ c < d
      · exact sw23 _ _ _ _ (sw12 _ _ _ _
          (aux3 c a b d hc ha hb hd h3.1 h3.2.1 h3.2.2 hab had hbd))
      · have h4 : d < a ∧ d < b ∧ d < c := by omega
        exact sw34 _ _ _ _ (sw23 _ _ _ _ (sw12 _ _ _ _
          (aux3 d a b c hd ha hb hc h4.1 h4.2.1 h4.2.2 hab hac hbc)))

/-- **Cavity Upward-Downward Monotonicity**:
In a valid `LocallyConvex` triangulation `t` on `H` where inserting `p` at gap `j` yields a
lower-left convex chain `H' = insertPointArr H j p`, if a subtree `sub` of `t` covering
`[l, r]` lies strictly on one side of gap `j` (`r ≤ j ∨ j + 1 ≤ l`) and its root triangle
is NOT in `K(p)`, then NO triangle inside `sub` is in `K(p)`. -/
theorem not_inCavity_of_root_not_inCavity {H : Array Point2D} {j : ℕ} {p : Point2D}
    (hj : j + 1 < H.size) (hH' : IsLowerLeftConvexChain (insertPointArr H j p).toList) :
    ∀ {t : ArcTri} {l r : ℕ}, t.Valid H.size l r → t.LocallyConvex H →
      (r ≤ j ∨ j + 1 ≤ l) →
      (match t with | .edge _ _ => True | .tri a b c _ _ => ¬ inCavity H[a]! H[b]! H[c]! p) →
      ∀ {a b c : ℕ}, t.HasTri a b c → ¬ inCavity H[a]! H[b]! H[c]! p := by
  have hH := isLowerLeftConvexChain_of_insertPointArr hj hH'
  have getH : ∀ {k : ℕ} (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) := by
    intro k hk; simp [hk]
  have getH' : ∀ {k : ℕ} (hk : k < H.size),
      H[k]! = (insertPointArr H j p).toList[shiftIdx j k]'(by
        rw [Array.length_toList,
          insertPointArr_size]; simp only [shiftIdx]; split_ifs <;> omega) := by
    intro k hk
    rw [← insertPointArr_shiftIdx H j k p hk]
    have hlt : shiftIdx j k < (insertPointArr H j p).size := by
      rw [insertPointArr_size]; simp only [shiftIdx]; split_ifs <;> omega
    simp [hlt]
  have getP : p = (insertPointArr H j p).toList[j + 1]'(by
      rw [Array.length_toList, insertPointArr_size]; omega) := by
    have hlt : j + 1 < (insertPointArr H j p).size := by rw [insertPointArr_size]; omega
    exact (insertPointArr_mid H j p (by omega)).symm.trans (by simp [hlt])
  intro t
  induction t with
  | edge _ _ => intro _ _ _ _ _ _ _ _ _ ht; exact ht.elim
  | tri l' m' r' L R ihL ihR =>
    intro l r hv hloc hside hroot a b c ht
    rcases hv with ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩
    rcases hloc with ⟨hlocL, hlocR, hlL, hlR⟩
    rcases ht with ⟨rfl, rfl, rfl⟩ | htL | htR
    · exact hroot
    · -- Descend into `L`: first prove `L`'s root is not in `K(p)`.
      cases L with
      | edge _ _ => exact htL.elim
      | tri lL mL rL LL LR =>
        have hvL' := hvL
        rcases hvL' with ⟨hlL_eq, hrL_eq, hlmL, hmLm, _, _, _⟩
        subst lL; subst rL
        have hLroot : ¬ inCavity H[l']! H[mL]! H[m']! p := by
          have hpos_root : lexPos (orient3D H[l']! H[m']! H[r']! p) := by
            simpa [inCavity] using hroot
          have hcr_root : 0 < cross2D H[l']! H[m']! H[r']! := by
            rw [getH (by omega), getH (by omega), getH hrk]
            exact cross2D_pos_of_chain hH hlm hmr (by simpa using hrk)
          have hcr_L : 0 < cross2D H[l']! H[mL]! H[m']! := by
            rw [getH (by omega), getH (by omega), getH (by omega)]
            exact cross2D_pos_of_chain hH hlmL hmLm (by simpa using (by omega : m' < H.size))
          have hpl_root : lexLt (planeValLex H[l']! H[m']! H[r']! p) (zLex p) :=
            (planeValLex_lt_zLex_iff hcr_root).mpr hpos_root
          have hcr_mL : cross2D H[l']! H[m']! H[mL]! < 0 := by
            rw [cross2D_swap23_lh]; linarith
          have hcr_p : 0 < cross2D H[l']! H[m']! p := by
            rw [getP, getH' (by omega), getH' (by omega)]
            have hsh_lt : shiftIdx j l' < shiftIdx j m' := by
              simp only [shiftIdx]; split_ifs <;> omega
            exact cross2D_pos_of_cycOrder hH'
              (by rw [Array.length_toList, insertPointArr_size]
                  simp only [shiftIdx]; split_ifs <;> omega)
              (by rw [Array.length_toList, insertPointArr_size]
                  simp only [shiftIdx]; split_ifs <;> omega)
              (by rw [Array.length_toList, insertPointArr_size]; omega)
              (by
                rcases hside with hs | hs
                · exact Or.inl ⟨hsh_lt, by simp only [shiftIdx]; split_ifs <;> omega⟩
                · exact Or.inr (Or.inr ⟨by simp only [shiftIdx]; split_ifs <;> omega, hsh_lt⟩))
          have hstep := (planeValLex_lt_across_edge hcr_root hcr_mL hlocL).1 hcr_p
          have hswap : planeValLex H[l']! H[m']! H[mL]! p = planeValLex H[l']! H[mL]! H[m']! p := by
            simp only [planeValLex_eq, planeVal_swap23 _ _ _ _ _ hcr_L.ne']
          rw [hswap] at hstep
          have hpl_L : lexLt (planeValLex H[l']! H[mL]! H[m']! p) (zLex p) :=
            lexLt_trans hstep hpl_root
          intro hcav
          exact hcav ((planeValLex_lt_zLex_iff hcr_L).mp hpl_L)
        exact ihL hvL hlL (by rcases hside with hs | hs <;> omega) hLroot htL
    · -- Symmetric descent into `R`:
      cases R with
      | edge _ _ => exact htR.elim
      | tri lR mR rR RL RR =>
        have hvR' := hvR
        rcases hvR' with ⟨hlR_eq, hrR_eq, hlmR, hmRr, _, _, _⟩
        subst lR; subst rR
        have hRroot : ¬ inCavity H[m']! H[mR]! H[r']! p := by
          have hpos_root : lexPos (orient3D H[l']! H[m']! H[r']! p) := by
            simpa [inCavity] using hroot
          have hcr_root : 0 < cross2D H[m']! H[r']! H[l']! := by
            rw [cross2D_cyc_lh, getH (by omega), getH (by omega), getH hrk]
            exact cross2D_pos_of_chain hH hlm hmr (by simpa using hrk)
          have hcr_R : 0 < cross2D H[m']! H[mR]! H[r']! := by
            rw [getH (by omega), getH (by omega), getH hrk]
            exact cross2D_pos_of_chain hH hlmR hmRr (by simpa using hrk)
          have hpl_root : lexLt (planeValLex H[m']! H[r']! H[l']! p) (zLex p) := by
            have hpos' : lexPos (orient3D H[m']! H[r']! H[l']! p) := by
              rw [orient3D_cyc]; exact hpos_root
            exact (planeValLex_lt_zLex_iff hcr_root).mpr hpos'
          have hcr_mR : cross2D H[m']! H[r']! H[mR]! < 0 := by
            rw [cross2D_swap23_lh]; linarith
          have hcr_p : 0 < cross2D H[m']! H[r']! p := by
            rw [getP, getH' (by omega), getH' hrk]
            have hsh_lt : shiftIdx j m' < shiftIdx j r' := by
              simp only [shiftIdx]; split_ifs <;> omega
            exact cross2D_pos_of_cycOrder hH'
              (by rw [Array.length_toList, insertPointArr_size]
                  simp only [shiftIdx]; split_ifs <;> omega)
              (by rw [Array.length_toList, insertPointArr_size]
                  simp only [shiftIdx]; split_ifs <;> omega)
              (by rw [Array.length_toList, insertPointArr_size]; omega)
              (by
                rcases hside with hs | hs
                · exact Or.inl ⟨hsh_lt, by simp only [shiftIdx]; split_ifs; omega⟩
                · exact Or.inr (Or.inr ⟨by simp only [shiftIdx]; split_ifs <;> omega, hsh_lt⟩))
          have hlocR' : lexPos (orient3D H[m']! H[r']! H[l']! H[mR]!) := by
            rwa [orient3D_cyc]
          have hstep := (planeValLex_lt_across_edge hcr_root hcr_mR hlocR').1 hcr_p
          have hswap : planeValLex H[m']! H[r']! H[mR]! p = planeValLex H[m']! H[mR]! H[r']! p := by
            simp only [planeValLex_eq, planeVal_swap23 _ _ _ _ _ hcr_R.ne']
          rw [hswap] at hstep
          have hpl_R : lexLt (planeValLex H[m']! H[mR]! H[r']! p) (zLex p) :=
            lexLt_trans hstep hpl_root
          intro hcav
          exact hcav ((planeValLex_lt_zLex_iff hcr_R).mp hpl_R)
        exact ihR hvR hlR (by rcases hside with hs | hs <;> omega) hRroot htR

/-- **Cavity Root-of-Gap Lemma**:
If `t` is a valid `LocallyConvex` triangulation on `H` and `p` is inserted at gap `j` inside
`[l, r]` (`l ≤ j ∧ j + 1 ≤ r`), and the root triangle of `t` is in `K(p)`, then EVERY child
subtree of `t` containing gap `j` either is `edge j (j+1)` or has its root triangle in `K(p)`. -/
theorem gap_child_inCavity_of_root {H : Array Point2D} {j : ℕ} {p : Point2D}
    (hj : j + 1 < H.size) (hH' : IsLowerLeftConvexChain (insertPointArr H j p).toList)
    {l m r : ℕ} {L R : ArcTri}
    (hv : (ArcTri.tri l m r L R).Valid H.size l r)
    (hloc : (ArcTri.tri l m r L R).LocallyConvex H)
    (hroot : inCavity H[l]! H[m]! H[r]! p) :
    (l ≤ j ∧ j + 1 ≤ m → match L with
      | .edge _ _ => True
      | .tri a b c _ _ => inCavity H[a]! H[b]! H[c]! p) ∧
    (m ≤ j ∧ j + 1 ≤ r → match R with
      | .edge _ _ => True
      | .tri a b c _ _ => inCavity H[a]! H[b]! H[c]! p) := by
  have hH := isLowerLeftConvexChain_of_insertPointArr hj hH'
  have getH : ∀ {k : ℕ} (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) := by
    intro k hk; simp [hk]
  have getH' : ∀ {k : ℕ} (hk : k < H.size),
      H[k]! = (insertPointArr H j p).toList[shiftIdx j k]'(by
        rw [Array.length_toList,
          insertPointArr_size]; simp only [shiftIdx]; split_ifs <;> omega) := by
    intro k hk
    rw [← insertPointArr_shiftIdx H j k p hk]
    have hlt : shiftIdx j k < (insertPointArr H j p).size := by
      rw [insertPointArr_size]; simp only [shiftIdx]; split_ifs <;> omega
    simp [hlt]
  have getP : p = (insertPointArr H j p).toList[j + 1]'(by
      rw [Array.length_toList, insertPointArr_size]; omega) := by
    have hlt : j + 1 < (insertPointArr H j p).size := by rw [insertPointArr_size]; omega
    exact (insertPointArr_mid H j p (by omega)).symm.trans (by simp [hlt])
  rcases hv with ⟨_, _, hlm, hmr, hrk, hvL, hvR⟩
  rcases hloc with ⟨hlocL, hlocR, _, _⟩
  constructor
  · intro hgapL
    cases L with
    | edge _ _ => trivial
    | tri lL mL rL LL LR =>
      rcases hvL with ⟨hlL_eq, hrL_eq, hlmL, hmLm, _, _, _⟩
      subst lL; subst rL
      have hcr_L : 0 < cross2D H[l]! H[mL]! H[m]! := by
        rw [getH (by omega), getH (by omega), getH (by omega)]
        exact cross2D_pos_of_chain hH hlmL hmLm (by simpa using (by omega : m < H.size))
      have hcr_L' : 0 < cross2D H[m]! H[l]! H[mL]! := by
        rw [← cross2D_cyc_lh]; exact hcr_L
      have hcr_root : 0 < cross2D H[l]! H[m]! H[r]! := by
        rw [getH (by omega), getH (by omega), getH hrk]
        exact cross2D_pos_of_chain hH hlm hmr (by simpa using hrk)
      have hcr_r : cross2D H[m]! H[l]! H[r]! < 0 := by
        rw [cross2D_swap12_lh]; linarith
      have hcr_p : 0 < cross2D H[m]! H[l]! p := by
        rw [getP, getH' (by omega), getH' (by omega)]
        have h1 : shiftIdx j l < j + 1 := by simp only [shiftIdx]; split_ifs <;> omega
        have h2 : j + 1 < shiftIdx j m := by simp only [shiftIdx]; split_ifs <;> omega
        exact cross2D_pos_of_cycOrder hH'
          (by rw [Array.length_toList, insertPointArr_size]
              simp only [shiftIdx]; split_ifs <;> omega)
          (by rw [Array.length_toList, insertPointArr_size]
              simp only [shiftIdx]; split_ifs <;> omega)
          (by rw [Array.length_toList, insertPointArr_size]; omega)
          (Or.inr (Or.inl ⟨h1, h2⟩))
      have hne_root : orient3D H[l]! H[m]! H[r]! p ≠ (0, 0) := by
        rw [getP, getH' (by omega), getH' (by omega), getH' hrk]
        have hl1 : shiftIdx j l < j + 1 := by simp only [shiftIdx]; split_ifs <;> omega
        have hm1 : j + 1 < shiftIdx j m := by simp only [shiftIdx]; split_ifs <;> omega
        have hmr1 : shiftIdx j m < shiftIdx j r := by simp only [shiftIdx]; split_ifs <;> omega
        have hr2 : shiftIdx j r < (insertPointArr H j p).toList.length := by
          rw [Array.length_toList, insertPointArr_size]; simp only [shiftIdx]; split_ifs <;> omega
        exact orient3D_ne_zero_of_distinct hH' (by omega) (by omega) hr2 (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hz_lt : lexLt (zLex p) (planeValLex H[l]! H[m]! H[r]! p) :=
        (inCavity_iff_zLex_lt hcr_root hne_root).mp hroot
      have hloc_L_pos : lexPos (orient3D H[m]! H[l]! H[mL]! H[r]!) := by
        have : orient3D H[m]! H[l]! H[mL]! H[r]! = orient3D H[l]! H[m]! H[r]! H[mL]! :=
          orient3D_swap_pairs H[l]! H[m]! H[r]! H[mL]!
        rwa [this]
      have hstep := (planeValLex_lt_across_edge hcr_L' hcr_r hloc_L_pos).1 hcr_p
      have hsw1 : planeValLex H[m]! H[l]! H[r]! p = planeValLex H[l]! H[m]! H[r]! p := by
        simp only [planeValLex_eq, planeVal_swap12 _ _ _ _ _ hcr_root.ne']
      have hsw2 : planeValLex H[m]! H[l]! H[mL]! p = planeValLex H[l]! H[mL]! H[m]! p := by
        have h1 := planeVal_cyc H[l]! H[mL]! H[m]! p zProd hcr_L.ne'
        have h2 := planeVal_cyc H[l]! H[mL]! H[m]! p zTie hcr_L.ne'
        have h3 := planeVal_cyc H[mL]! H[m]! H[l]! p zProd (by rw [cross2D_cyc_lh]; exact hcr_L.ne')
        have h4 := planeVal_cyc H[mL]! H[m]! H[l]! p zTie (by rw [cross2D_cyc_lh]; exact hcr_L.ne')
        simp only [planeValLex_eq, h3, h4, h1, h2]
      rw [hsw1, hsw2] at hstep
      have hz_lt_L : lexLt (zLex p) (planeValLex H[l]! H[mL]! H[m]! p) := lexLt_trans hz_lt hstep
      intro hpos_L
      have hgt_L := (planeValLex_lt_zLex_iff hcr_L).mpr hpos_L
      rcases hz_lt_L with a | ⟨a, b⟩ <;> rcases hgt_L with c | ⟨c, d⟩ <;>
        simp only [planeValLex_eq, zLex_eq] at * <;> linarith
  · intro hgapR
    cases R with
    | edge _ _ => trivial
    | tri lR mR rR RL RR =>
      rcases hvR with ⟨hlR_eq, hrR_eq, hlmR, hmRr, _, _, _⟩
      subst lR; subst rR
      have hcr_R : 0 < cross2D H[m]! H[mR]! H[r]! := by
        rw [getH (by omega), getH (by omega), getH hrk]
        exact cross2D_pos_of_chain hH hlmR hmRr (by simpa using hrk)
      have hcr_R' : 0 < cross2D H[r]! H[m]! H[mR]! := by
        rw [← cross2D_cyc_lh]; exact hcr_R
      have hcr_root : 0 < cross2D H[l]! H[m]! H[r]! := by
        rw [getH (by omega), getH (by omega), getH hrk]
        exact cross2D_pos_of_chain hH hlm hmr (by simpa using hrk)
      have hcr_l : cross2D H[r]! H[m]! H[l]! < 0 := by
        rw [cross2D_swap12_lh, cross2D_cyc_lh]; linarith
      have hcr_p : 0 < cross2D H[r]! H[m]! p := by
        rw [getP, getH' hrk, getH' (by omega)]
        have h1 : shiftIdx j m < j + 1 := by simp only [shiftIdx]; split_ifs <;> omega
        have h2 : j + 1 < shiftIdx j r := by simp only [shiftIdx]; split_ifs <;> omega
        exact cross2D_pos_of_cycOrder hH'
          (by rw [Array.length_toList, insertPointArr_size]
              simp only [shiftIdx]; split_ifs <;> omega)
          (by rw [Array.length_toList, insertPointArr_size]
              simp only [shiftIdx]; split_ifs <;> omega)
          (by rw [Array.length_toList, insertPointArr_size]; omega)
          (Or.inr (Or.inl ⟨h1, h2⟩))
      have hne_root : orient3D H[l]! H[m]! H[r]! p ≠ (0, 0) := by
        rw [getP, getH' (by omega), getH' (by omega), getH' hrk]
        have hlm1 : shiftIdx j l < shiftIdx j m := by simp only [shiftIdx]; split_ifs <;> omega
        have hm1 : shiftIdx j m < j + 1 := by simp only [shiftIdx]; split_ifs <;> omega
        have hr1 : j + 1 < shiftIdx j r := by simp only [shiftIdx]; split_ifs <;> omega
        have hr2 : shiftIdx j r < (insertPointArr H j p).toList.length := by
          rw [Array.length_toList, insertPointArr_size]; simp only [shiftIdx]; split_ifs <;> omega
        exact orient3D_ne_zero_of_distinct hH' (by omega) (by omega) hr2 (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hz_lt : lexLt (zLex p) (planeValLex H[l]! H[m]! H[r]! p) :=
        (inCavity_iff_zLex_lt hcr_root hne_root).mp hroot
      have hloc_R_pos : lexPos (orient3D H[r]! H[m]! H[mR]! H[l]!) := by
        have : orient3D H[r]! H[m]! H[mR]! H[l]! = orient3D H[l]! H[m]! H[r]! H[mR]! := by
          simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
        rwa [this]
      have hstep := (planeValLex_lt_across_edge hcr_R' hcr_l hloc_R_pos).1 hcr_p
      have hsw1 : planeValLex H[r]! H[m]! H[l]! p = planeValLex H[l]! H[m]! H[r]! p := by
        have h1 : planeValLex H[r]! H[m]! H[l]! p = planeValLex H[m]! H[r]! H[l]! p := by
          simp only [planeValLex_eq,
            planeVal_swap12 _ _ _ _ _ (by rw [cross2D_cyc_lh]; exact hcr_root.ne')]
        have h2 : planeValLex H[m]! H[r]! H[l]! p = planeValLex H[l]! H[m]! H[r]! p := by
          simp only [planeValLex_eq, planeVal_cyc _ _ _ _ _ hcr_root.ne']
        exact h1.trans h2
      have hsw2 : planeValLex H[r]! H[m]! H[mR]! p = planeValLex H[m]! H[mR]! H[r]! p := by
        have h1 := planeVal_cyc H[m]! H[mR]! H[r]! p zProd hcr_R.ne'
        have h2 := planeVal_cyc H[m]! H[mR]! H[r]! p zTie hcr_R.ne'
        have h3 := planeVal_cyc H[mR]! H[r]! H[m]! p zProd (by rw [cross2D_cyc_lh]; exact hcr_R.ne')
        have h4 := planeVal_cyc H[mR]! H[r]! H[m]! p zTie (by rw [cross2D_cyc_lh]; exact hcr_R.ne')
        simp only [planeValLex_eq, h3, h4, h1, h2]
      rw [hsw1, hsw2] at hstep
      have hz_lt_R : lexLt (zLex p) (planeValLex H[m]! H[mR]! H[r]! p) := lexLt_trans hz_lt hstep
      intro hpos_R
      have hgt_R := (planeValLex_lt_zLex_iff hcr_R).mpr hpos_R
      rcases hz_lt_R with a | ⟨a, b⟩ <;> rcases hgt_R with c | ⟨c, d⟩ <;>
        simp only [planeValLex_eq, zLex_eq] at * <;> linarith

/-! ### Section 3: Exact fan-comb cavity replacement, `buildBaseHullM`, and existence/uniqueness -/

/-- Build the left fan comb triangulating `[a₀, c]` from a contiguous list of boundary subtrees
covering `[a₀, a₁], [a₁, a₂], ..., [a_{p-1}, c - 1]`. -/
@[expose] def buildLeftComb (c : ℕ) : List (ℕ × ℕ × ArcTri) → ArcTri
  | [] => .edge (c - 1) c
  | (a, b, sub) :: rest => .tri a b c sub (buildLeftComb c rest)

/-- Build the right fan comb triangulating `[c, a_s]` from a contiguous list of boundary subtrees
covering `[c + 1, a_{p+2}], ..., [a_{s-1}, a_s]` (given in right-to-left order). -/
@[expose] def buildRightCombRev (c : ℕ) : List (ℕ × ℕ × ArcTri) → ArcTri
  | [] => .edge c (c + 1)
  | (a, b, sub) :: rest => .tri c a b (buildRightCombRev c rest) sub

/-- Build the right fan comb from a left-to-right list of boundary subtrees. -/
@[expose] def buildRightComb (c : ℕ) (rights : List (ℕ × ℕ × ArcTri)) : ArcTri :=
  buildRightCombRev c rights.reverse

/-- `buildLeftComb` on the empty list. -/
theorem buildLeftComb_nil (c : ℕ) : buildLeftComb c [] = .edge (c - 1) c := rfl

/-- `buildLeftComb` on a nonempty list. -/
theorem buildLeftComb_cons (c a b : ℕ) (sub : ArcTri) (rest : List (ℕ × ℕ × ArcTri)) :
    buildLeftComb c ((a, b, sub) :: rest) = .tri a b c sub (buildLeftComb c rest) := rfl

/-- `buildRightCombRev` on the empty list. -/
theorem buildRightCombRev_nil (c : ℕ) : buildRightCombRev c [] = .edge c (c + 1) := rfl

/-- `buildRightCombRev` on a nonempty list. -/
theorem buildRightCombRev_cons (c a b : ℕ) (sub : ArcTri) (rest : List (ℕ × ℕ × ArcTri)) :
    buildRightCombRev c ((a, b, sub) :: rest) = .tri c a b (buildRightCombRev c rest) sub := rfl

/-- `buildRightComb` equals `buildRightCombRev` on the reversed list. -/
theorem buildRightComb_eq (c : ℕ) (rights : List (ℕ × ℕ × ArcTri)) :
    buildRightComb c rights = buildRightCombRev c rights.reverse := rfl

/-- Collect the surviving boundary subtrees (already shifted via `shiftArcTri j`) of the cavity
`K(p)` inside `t`, split into subtrees strictly left of gap `j` (`r ≤ j`) and strictly right
of gap `j` (`j + 1 ≤ l`), both in left-to-right order. -/
@[expose] noncomputable def collectGapBoundary (H : Array Point2D) (p : Point2D) (j : ℕ) :
    ArcTri → List (ℕ × ℕ × ArcTri) × List (ℕ × ℕ × ArcTri)
  | .edge l r =>
      if l = j then ([], [])
      else if r ≤ j then ([(l, r, .edge l r)], [])
      else ([], [(l + 1, r + 1, .edge (l + 1) (r + 1))])
  | .tri l m r L R =>
      if !lexPosBool (orient3D H[l]! H[m]! H[r]! p) then
        let (lL, rL) := collectGapBoundary H p j L
        let (lR, rR) := collectGapBoundary H p j R
        (lL ++ lR, rL ++ rR)
      else if r ≤ j then
        ([(l, r, shiftArcTri j (.tri l m r L R))], [])
      else
        ([], [(l + 1, r + 1, shiftArcTri j (.tri l m r L R))])

/-- Exact Bowyer–Watson single-point insertion of `p` at gap `j` into `ArcTri` `t`. -/
@[expose] noncomputable def insertGapArcTri (H : Array Point2D) (p : Point2D) (j : ℕ) :
    ArcTri → ArcTri
  | .edge l r =>
      if l = j then
        .tri j (j + 1) (j + 2) (.edge j (j + 1)) (.edge (j + 1) (j + 2))
      else shiftArcTri j (.edge l r)
  | .tri l m r L R =>
      if !lexPosBool (orient3D H[l]! H[m]! H[r]! p) then
        let (lefts, rights) := collectGapBoundary H p j (.tri l m r L R)
        .tri (shiftIdx j l) (j + 1) (shiftIdx j r)
          (buildLeftComb (j + 1) lefts) (buildRightComb (j + 1) rights)
      else if j < m then
        .tri (shiftIdx j l) (shiftIdx j m) (shiftIdx j r)
          (insertGapArcTri H p j L) (shiftArcTri j R)
      else
        .tri (shiftIdx j l) (shiftIdx j m) (shiftIdx j r)
          (shiftArcTri j L) (insertGapArcTri H p j R)

/-- Monadic `O(k)` version of `collectGapBoundary` charging 1 tick per visited node. -/
@[expose] noncomputable def collectGapBoundaryM (H : Array Point2D) (p : Point2D) (j : ℕ) :
    ArcTri → TimeM ℕ (List (ℕ × ℕ × ArcTri) × List (ℕ × ℕ × ArcTri))
  | .edge l r => do
      TimeM.tick 1
      if l = j then pure ([], [])
      else if r ≤ j then pure ([(l, r, .edge l r)], [])
      else pure ([], [(l + 1, r + 1, .edge (l + 1) (r + 1))])
  | .tri l m r L R => do
      TimeM.tick 1
      if !lexPosBool (orient3D H[l]! H[m]! H[r]! p) then
        let (lL, rL) ← collectGapBoundaryM H p j L
        let (lR, rR) ← collectGapBoundaryM H p j R
        pure (lL ++ lR, rL ++ rR)
      else if r ≤ j then
        pure ([(l, r, shiftArcTri j (.tri l m r L R))], [])
      else
        pure ([], [(l + 1, r + 1, shiftArcTri j (.tri l m r L R))])

/-- Monadic `O(k)` version of `insertGapArcTri`. -/
@[expose] noncomputable def insertGapArcTriM (H : Array Point2D) (p : Point2D) (j : ℕ) :
    ArcTri → TimeM ℕ ArcTri
  | .edge l r => do
      TimeM.tick 1
      if l = j then
        pure (.tri j (j + 1) (j + 2) (.edge j (j + 1)) (.edge (j + 1) (j + 2)))
      else pure (shiftArcTri j (.edge l r))
  | .tri l m r L R => do
      TimeM.tick 1
      if !lexPosBool (orient3D H[l]! H[m]! H[r]! p) then
        let (lefts, rights) ← collectGapBoundaryM H p j (.tri l m r L R)
        pure (.tri (shiftIdx j l) (j + 1) (shiftIdx j r)
          (buildLeftComb (j + 1) lefts) (buildRightComb (j + 1) rights))
      else if j < m then
        let L' ← insertGapArcTriM H p j L
        pure (.tri (shiftIdx j l) (shiftIdx j m) (shiftIdx j r) L' (shiftArcTri j R))
      else
        let R' ← insertGapArcTriM H p j R
        pure (.tri (shiftIdx j l) (shiftIdx j m) (shiftIdx j r) (shiftArcTri j L) R')

/-- `collectGapBoundary` on a boundary edge. -/
theorem collectGapBoundary_edge (H : Array Point2D) (p : Point2D) (j l r : ℕ) :
    collectGapBoundary H p j (.edge l r) =
      if l = j then ([], [])
      else if r ≤ j then ([(l, r, .edge l r)], [])
      else ([], [(l + 1, r + 1, .edge (l + 1) (r + 1))]) := rfl

/-- `collectGapBoundary` on a triangle node. -/
theorem collectGapBoundary_tri (H : Array Point2D) (p : Point2D) (j l m r : ℕ) (L R : ArcTri) :
    collectGapBoundary H p j (.tri l m r L R) =
      if !lexPosBool (orient3D H[l]! H[m]! H[r]! p) then
        let (lL, rL) := collectGapBoundary H p j L
        let (lR, rR) := collectGapBoundary H p j R
        (lL ++ lR, rL ++ rR)
      else if r ≤ j then ([(l, r, shiftArcTri j (.tri l m r L R))], [])
      else ([], [(l + 1, r + 1, shiftArcTri j (.tri l m r L R))]) := rfl

/-- `insertGapArcTri` on a boundary edge. -/
theorem insertGapArcTri_edge (H : Array Point2D) (p : Point2D) (j l r : ℕ) :
    insertGapArcTri H p j (.edge l r) =
      if l = j then .tri j (j + 1) (j + 2) (.edge j (j + 1)) (.edge (j + 1) (j + 2))
      else shiftArcTri j (.edge l r) := rfl

/-- `insertGapArcTri` on a triangle node. -/
theorem insertGapArcTri_tri (H : Array Point2D) (p : Point2D) (j l m r : ℕ) (L R : ArcTri) :
    insertGapArcTri H p j (.tri l m r L R) =
      if !lexPosBool (orient3D H[l]! H[m]! H[r]! p) then
        let (lefts, rights) := collectGapBoundary H p j (.tri l m r L R)
        .tri (shiftIdx j l) (j + 1) (shiftIdx j r)
          (buildLeftComb (j + 1) lefts) (buildRightComb (j + 1) rights)
      else if j < m then
        .tri (shiftIdx j l) (shiftIdx j m) (shiftIdx j r)
          (insertGapArcTri H p j L) (shiftArcTri j R)
      else
        .tri (shiftIdx j l) (shiftIdx j m) (shiftIdx j r)
          (shiftArcTri j L) (insertGapArcTri H p j R) := rfl

/-- `collectGapBoundaryM` on a boundary edge. -/
theorem collectGapBoundaryM_edge (H : Array Point2D) (p : Point2D) (j l r : ℕ) :
    collectGapBoundaryM H p j (.edge l r) = (do
      TimeM.tick 1
      if l = j then pure ([], [])
      else if r ≤ j then pure ([(l, r, .edge l r)], [])
      else pure ([], [(l + 1, r + 1, .edge (l + 1) (r + 1))])) := rfl

/-- `collectGapBoundaryM` on a triangle node. -/
theorem collectGapBoundaryM_tri (H : Array Point2D) (p : Point2D) (j l m r : ℕ) (L R : ArcTri) :
    collectGapBoundaryM H p j (.tri l m r L R) = (do
      TimeM.tick 1
      if !lexPosBool (orient3D H[l]! H[m]! H[r]! p) then
        let (lL, rL) ← collectGapBoundaryM H p j L
        let (lR, rR) ← collectGapBoundaryM H p j R
        pure (lL ++ lR, rL ++ rR)
      else if r ≤ j then pure ([(l, r, shiftArcTri j (.tri l m r L R))], [])
      else pure ([], [(l + 1, r + 1, shiftArcTri j (.tri l m r L R))])) := rfl

/-- `insertGapArcTriM` on a boundary edge. -/
theorem insertGapArcTriM_edge (H : Array Point2D) (p : Point2D) (j l r : ℕ) :
    insertGapArcTriM H p j (.edge l r) = (do
      TimeM.tick 1
      if l = j then
        pure (.tri j (j + 1) (j + 2) (.edge j (j + 1)) (.edge (j + 1) (j + 2)))
      else pure (shiftArcTri j (.edge l r))) := rfl

/-- `insertGapArcTriM` on a triangle node. -/
theorem insertGapArcTriM_tri (H : Array Point2D) (p : Point2D) (j l m r : ℕ) (L R : ArcTri) :
    insertGapArcTriM H p j (.tri l m r L R) = (do
      TimeM.tick 1
      if !lexPosBool (orient3D H[l]! H[m]! H[r]! p) then
        let (lefts, rights) ← collectGapBoundaryM H p j (.tri l m r L R)
        pure (.tri (shiftIdx j l) (j + 1) (shiftIdx j r)
          (buildLeftComb (j + 1) lefts) (buildRightComb (j + 1) rights))
      else if j < m then
        let L' ← insertGapArcTriM H p j L
        pure (.tri (shiftIdx j l) (shiftIdx j m) (shiftIdx j r) L' (shiftArcTri j R))
      else
        let R' ← insertGapArcTriM H p j R
        pure (.tri (shiftIdx j l) (shiftIdx j m) (shiftIdx j r) (shiftArcTri j L) R')) := rfl

theorem shiftArcTri_valid_lc {H : Array Point2D} {j : ℕ} {p : Point2D}
    (_hj : j + 1 < H.size) :
    ∀ {t : ArcTri} {l r : ℕ}, t.Valid H.size l r → t.LocallyConvex H →
      (r ≤ j ∨ j + 1 ≤ l) →
      (shiftArcTri j t).Valid (H.size + 1) (shiftIdx j l) (shiftIdx j r) ∧
      (shiftArcTri j t).LocallyConvex (insertPointArr H j p) := by
  intro t
  induction t with
  | edge l' r' =>
    intro l r hv _ hside
    rcases hv with ⟨rfl, rfl, h1, hrk⟩
    refine ⟨⟨rfl, rfl, ?_, ?_⟩, trivial⟩
    · simp only [shiftIdx]; rcases hside with hs | hs <;> split_ifs <;> omega
    · simp only [shiftIdx]; split_ifs <;> omega
  | tri l' m' r' L R ihL ihR =>
    intro l r hv hloc hside
    rcases hv with ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩
    rcases hloc with ⟨hlocL, hlocR, hlL, hlR⟩
    have hL := ihL hvL hlL (by rcases hside with hs | hs <;> omega)
    have hR := ihR hvR hlR (by rcases hside with hs | hs <;> omega)
    refine ⟨⟨rfl, rfl, by simp only [shiftIdx]; split_ifs <;> omega,
      by simp only [shiftIdx]; split_ifs <;> omega,
      by simp only [shiftIdx]; split_ifs <;> omega, hL.1, hR.1⟩, ?_, ?_, hL.2, hR.2⟩
    · cases L with
      | edge _ _ => trivial
      | tri lL mL rL _ _ =>
        rcases hvL with ⟨hlL_eq, hrL_eq, hlmL, hmLm, _, _, _⟩
        subst lL; subst rL
        simp only [shiftArcTri]
        rw [insertPointArr_shiftIdx H j l' p (by omega),
            insertPointArr_shiftIdx H j m' p (by omega),
            insertPointArr_shiftIdx H j r' p hrk,
            insertPointArr_shiftIdx H j mL p (by omega)]
        exact hlocL
    · cases R with
      | edge _ _ => trivial
      | tri lR mR rR _ _ =>
        rcases hvR with ⟨hlR_eq, hrR_eq, hlmR, hmRr, _, _, _⟩
        subst lR; subst rR
        simp only [shiftArcTri]
        rw [insertPointArr_shiftIdx H j l' p (by omega),
            insertPointArr_shiftIdx H j m' p (by omega),
            insertPointArr_shiftIdx H j r' p hrk,
            insertPointArr_shiftIdx H j mR p (by omega)]
        exact hlocR

/-- Contiguous chain invariant for a list of boundary subtrees covering `[lo, hi]` inside `H'`
(with `hi ≤ c - 1` on the left, or `c + 1 ≤ lo` on the right), where every boundary triangle
root is not in `K(p)` and every boundary vertex is a vertex of some cavity triangle in `tFull`. -/
@[expose] def CombChainValid (H H' : Array Point2D) (tFull : ArcTri) (c : ℕ)
    (hmap : ℕ → ℕ) : List (ℕ × ℕ × ArcTri) → ℕ → ℕ → Prop
  | [], lo, hi => lo = hi
  | (a, b, sub) :: rest, lo, hi =>
      a = lo ∧ a < b ∧ b ≤ hi ∧
      sub.Valid H'.size a b ∧ sub.LocallyConvex H' ∧
      (match sub with
        | .edge _ _ => True
        | .tri u m v _ _ => lexPos (orient3D H'[u]! H'[m]! H'[v]! H'[c]!)) ∧
      (∃ ta tb tc, tFull.HasTri ta tb tc ∧ inCavity H[ta]! H[tb]! H[tc]! H'[c]! ∧
        (hmap ta = a ∨ hmap tb = a ∨ hmap tc = a)) ∧
      (∃ ta tb tc, tFull.HasTri ta tb tc ∧ inCavity H[ta]! H[tb]! H[tc]! H'[c]! ∧
        (hmap ta = b ∨ hmap tb = b ∨ hmap tc = b)) ∧
      CombChainValid H H' tFull c hmap rest b hi

theorem combChainValid_append {H H' : Array Point2D} {tFull : ArcTri} {c : ℕ} {hmap : ℕ → ℕ} :
    ∀ {xs ys : List (ℕ × ℕ × ArcTri)} {lo mid hi : ℕ},
      CombChainValid H H' tFull c hmap xs lo mid →
      CombChainValid H H' tFull c hmap ys mid hi →
      (∀ e ∈ xs, e.2.1 ≤ mid) → mid ≤ hi →
      CombChainValid H H' tFull c hmap (xs ++ ys) lo hi := by
  intro xs
  induction xs with
  | nil => intro ys lo mid hi hx hy _ _; subst hx; exact hy
  | cons hd tl ih =>
    rcases hd with ⟨a, b, sub⟩
    intro ys lo mid hi hx hy hle hmh
    rcases hx with ⟨rfl, hab, hbm, hv, hlc, hroot, hca, hcb, htl⟩
    exact ⟨rfl, hab, by omega, hv, hlc, hroot, hca, hcb,
      ih htl hy (fun e he ↦ hle e (List.mem_cons_of_mem _ he)) hmh⟩

/-- Helper: given a boundary vertex `b` appearing in some cavity triangle `(ta, tb, tc)` of
`tFull`, radial convexity holds for any quad `(a, b, d, c)` in strict CCW order. -/
theorem radial_convex_from_cav_tri {H H' : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) (hH' : IsLowerLeftConvexChain H'.toList)
    {tFull : ArcTri} (hvt : tFull.Valid H.size 0 (H.size - 1)) (hlct : tFull.LocallyConvex H)
    {c : ℕ} (hc : c < H'.size) {hmap : ℕ → ℕ}
    (hmap_eq : ∀ k, k < H.size → H'[hmap k]! = H[k]!)
    (hmap_lt : ∀ k, k < H.size → hmap k < H'.size)
    (hmap_mono : ∀ i j, i < j → j < H.size → hmap i < hmap j)
    (hc_fresh : ∀ k, k < H.size → hmap k ≠ c)
    {ta tb tc : ℕ} (ht : tFull.HasTri ta tb tc) (hcav : inCavity H[ta]! H[tb]! H[tc]! H'[c]!)
    {a b d : ℕ} (ha_inv : ∃ ka, ka < H.size ∧ hmap ka = a)
    (hd_inv : ∃ kd, kd < H.size ∧ hmap kd = d)
    (hb_mem : hmap ta = b ∨ hmap tb = b ∨ hmap tc = b)
    (hcyc : (a < b ∧ b < d ∧ d < c) ∨ (b < d ∧ d < c ∧ c < a) ∨
      (d < c ∧ c < a ∧ a < b) ∨ (c < a ∧ a < b ∧ b < d)) :
    lexPos (orient3D H'[a]! H'[b]! H'[c]! H'[d]!) := by
  have hbnds := ArcTri.hasTri_bounds hvt ht
  have hcr_t : 0 < cross2D H[ta]! H[tb]! H[tc]! := by
    have g : ∀ k (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) :=
      fun k hk ↦ by simp [hk]
    rw [g ta (by omega), g tb (by omega), g tc (by omega)]
    exact cross2D_pos_of_chain hH hbnds.2.1 hbnds.2.2.1 (by simpa using (by omega : tc < H.size))
  have getH' : ∀ k (hk : k < H'.size), H'[k]! = H'.toList[k]'(by simpa using hk) :=
    fun k hk ↦ by simp [hk]
  obtain ⟨ka, hka, rfl⟩ := ha_inv
  obtain ⟨kd, hkd, rfl⟩ := hd_inv
  have ha_lt : hmap ka < H'.size := hmap_lt ka hka
  have hd_lt : hmap kd < H'.size := hmap_lt kd hkd
  have hb_lt : b < H'.size := by
    rcases hb_mem with rfl | rfl | rfl <;> exact hmap_lt _ (by omega)
  have hq : 0 < cross2D H'[hmap ka]! H'[b]! H'[hmap kd]! ∧
      0 < cross2D H'[hmap ka]! H'[hmap kd]! H'[c]! ∧
      0 < cross2D H'[b]! H'[hmap kd]! H'[c]! ∧
      0 < cross2D H'[c]! H'[hmap ka]! H'[b]! := by
    rw [getH' _ ha_lt, getH' _ hb_lt, getH' _ hd_lt, getH' _ hc]
    exact quad_cross2D_pos_of_cyc hH' (by simpa using ha_lt) (by simpa using hb_lt)
      (by simpa using hd_lt) (by simpa using hc) hcyc
  have hle_glob : ∀ k (hk : k < H.size),
      lexLe (planeValLex H[ta]! H[tb]! H[tc]! H[k]!) (zLex H[k]!) := by
    intro k hk
    by_cases h1 : k = ta
    · subst h1; simp [planeValLex_eq, zLex_eq, planeVal_self1, lexLe_iff]
    · by_cases h2 : k = tb
      · subst h2; simp [planeValLex_eq, zLex_eq, planeVal_self2 _ _ _ _ hcr_t.ne', lexLe_iff]
      · by_cases h3 : k = tc
        · subst h3; simp [planeValLex_eq, zLex_eq, planeVal_self3 _ _ _ _ hcr_t.ne', lexLe_iff]
        · have hpos := ArcTri.globalConvex hH hvt hlct ht hk h1 h2 h3
          exact Or.inr ((planeValLex_lt_zLex_iff hcr_t).mpr hpos)
  have hA : lexLe (planeValLex H[ta]! H[tb]! H[tc]! H'[hmap ka]!) (zLex H'[hmap ka]!) := by
    rw [hmap_eq ka hka]; exact hle_glob ka hka
  have hD_le : lexLe (planeValLex H[ta]! H[tb]! H[tc]! H'[hmap kd]!) (zLex H'[hmap kd]!) := by
    rw [hmap_eq kd hkd]; exact hle_glob kd hkd
  have hB : planeValLex H[ta]! H[tb]! H[tc]! H'[b]! = zLex H'[b]! := by
    rcases hb_mem with rfl | rfl | rfl
    · rw [hmap_eq ta (by omega)]; simp [planeValLex_eq, zLex_eq, planeVal_self1]
    · rw [hmap_eq tb (by omega)]; simp [planeValLex_eq, zLex_eq, planeVal_self2 _ _ _ _ hcr_t.ne']
    · rw [hmap_eq tc (by omega)]; simp [planeValLex_eq, zLex_eq, planeVal_self3 _ _ _ _ hcr_t.ne']
  have hne_c : orient3D H[ta]! H[tb]! H[tc]! H'[c]! ≠ (0, 0) := by
    rw [← hmap_eq ta (by omega), ← hmap_eq tb (by omega), ← hmap_eq tc (by omega),
      getH' _ (hmap_lt ta (by omega)), getH' _ (hmap_lt tb (by omega)),
      getH' _ (hmap_lt tc (by omega)), getH' _ hc]
    have htab : hmap ta < hmap tb := hmap_mono ta tb hbnds.2.1 (by omega)
    have htbc : hmap tb < hmap tc := hmap_mono tb tc hbnds.2.2.1 (by omega)
    exact orient3D_ne_zero_of_distinct hH' (by simpa using hmap_lt ta (by omega))
      (by simpa using hmap_lt tb (by omega)) (by simpa using hmap_lt tc (by omega))
      (by simpa using hc) (by omega) (by omega) (hc_fresh ta (by omega))
      (by omega) (hc_fresh tb (by omega)) (hc_fresh tc (by omega))
  have hD_cav : lexLt (zLex H'[c]!) (planeValLex H[ta]! H[tb]! H[tc]! H'[c]!) :=
    (inCavity_iff_zLex_lt hcr_t hne_c).mp hcav
  have hne_q : orient3D H'[hmap ka]! H'[b]! H'[hmap kd]! H'[c]! ≠ (0, 0) := by
    rw [getH' _ ha_lt, getH' _ hb_lt, getH' _ hd_lt, getH' _ hc]
    refine orient3D_ne_zero_of_distinct hH' (by simpa using ha_lt) (by simpa using hb_lt)
      (by simpa using hd_lt) (by simpa using hc) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (rcases hcyc with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;> omega)
  exact bowyer_watson_radial_convex hcr_t hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    hA hD_le hB hD_cav hne_q

/-- Validity and local convexity of `buildLeftComb c xs` for any valid left boundary chain `xs`
covering `[lo, c - 1]`. -/
theorem buildLeftComb_valid_lc {H H' : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) (hH' : IsLowerLeftConvexChain H'.toList)
    {tFull : ArcTri} (hvt : tFull.Valid H.size 0 (H.size - 1)) (hlct : tFull.LocallyConvex H)
    {c : ℕ} (hc0 : 1 ≤ c) (hc : c < H'.size) {hmap : ℕ → ℕ}
    (hmap_eq : ∀ k, k < H.size → H'[hmap k]! = H[k]!)
    (hmap_lt : ∀ k, k < H.size → hmap k < H'.size)
    (hmap_mono : ∀ i j, i < j → j < H.size → hmap i < hmap j)
    (hc_fresh : ∀ k, k < H.size → hmap k ≠ c)
    (hc_prev : ∃ k, k < H.size ∧ hmap k = c - 1) :
    ∀ {xs : List (ℕ × ℕ × ArcTri)} {lo : ℕ},
      CombChainValid H H' tFull c hmap xs lo (c - 1) →
      (buildLeftComb c xs).Valid H'.size lo c ∧
      (buildLeftComb c xs).LocallyConvex H' ∧
      (match xs with
        | [] => buildLeftComb c xs = .edge (c - 1) c
        | (a, b, _) :: _ => ∃ L R, buildLeftComb c xs = .tri a b c L R) := by
  intro xs
  induction xs with
  | nil =>
    intro lo hch
    subst hch
    exact ⟨⟨rfl, rfl, by omega, hc⟩, trivial, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨a, b, sub⟩
    intro lo hch
    rcases hch with ⟨rfl, hab, hbc1, hvsub, hlcsub, hrootsub, hca, hcb, htl⟩
    have hrec := ih htl
    refine ⟨⟨rfl, rfl, hab, by omega, hc, hvsub, hrec.1⟩, ⟨?_, ?_, hlcsub, hrec.2.1⟩,
      ⟨sub, _, rfl⟩⟩
    · -- Local convexity across `(a, b)` against `sub`:
      cases sub with
      | edge _ _ => trivial
      | tri u m v _ _ =>
        rcases hvsub with ⟨hu_eq, hv_eq, _, _, _, _, _⟩
        subst u; subst v
        dsimp only
        have : orient3D H'[a]! H'[b]! H'[c]! H'[m]! = orient3D H'[a]! H'[m]! H'[b]! H'[c]! := by
          simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
        rw [this]
        exact hrootsub
    · -- Local convexity across `(b, c)` against `buildLeftComb c tl`:
      cases tl with
      | nil =>
        rcases hrec.2.2 with heq
        rw [heq]; trivial
      | cons hd2 tl2 =>
        rcases hd2 with ⟨b2, d, sub2⟩
        rcases htl with ⟨rfl, hbd, hdc1, _, _, _, _, hcd_cav, _⟩
        rcases hrec.2.2 with ⟨L2, R2, heq⟩
        rw [heq]
        obtain ⟨ta, tb, tc, htri, hcav, hbmem⟩ := hcb
        obtain ⟨ta1, tb1, tc1, htri1, _, hamem⟩ := hca
        obtain ⟨ta2, tb2, tc2, htri2, _, hdmem⟩ := hcd_cav
        have ha_inv : ∃ ka, ka < H.size ∧ hmap ka = a := by
          have hb1 := ArcTri.hasTri_bounds hvt htri1
          rcases hamem with h | h | h <;> exact ⟨_, by omega, h⟩
        have hd_inv : ∃ kd, kd < H.size ∧ hmap kd = d := by
          have hb2 := ArcTri.hasTri_bounds hvt htri2
          rcases hdmem with h | h | h <;> exact ⟨_, by omega, h⟩
        exact radial_convex_from_cav_tri hH hH' hvt hlct hc hmap_eq hmap_lt hmap_mono hc_fresh
          htri hcav ha_inv hd_inv hbmem (Or.inl ⟨hab, hbd, by omega⟩)

/-- Validity and local convexity of `buildRightCombRev c xs` for any reversed valid right boundary
chain (so `xs.reverse` is a `CombChainValid` covering `[c + 1, hi]`). -/
theorem buildRightComb_valid_lc {H H' : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) (hH' : IsLowerLeftConvexChain H'.toList)
    {tFull : ArcTri} (hvt : tFull.Valid H.size 0 (H.size - 1)) (hlct : tFull.LocallyConvex H)
    {c : ℕ} (hc1 : c + 1 < H'.size) {hmap : ℕ → ℕ}
    (hmap_eq : ∀ k, k < H.size → H'[hmap k]! = H[k]!)
    (hmap_lt : ∀ k, k < H.size → hmap k < H'.size)
    (hmap_mono : ∀ i j, i < j → j < H.size → hmap i < hmap j)
    (hc_fresh : ∀ k, k < H.size → hmap k ≠ c) :
    ∀ {xs : List (ℕ × ℕ × ArcTri)} {hi : ℕ}, hi < H'.size →
      CombChainValid H H' tFull c hmap xs (c + 1) hi →
      (buildRightComb c xs).Valid H'.size c hi ∧
      (buildRightComb c xs).LocallyConvex H' ∧
      (match xs.reverse with
        | [] => buildRightComb c xs = .edge c (c + 1)
        | (a, b, _) :: _ => ∃ L R, buildRightComb c xs = .tri c a b L R) := by
  have aux : ∀ (rev : List (ℕ × ℕ × ArcTri)) (hi : ℕ), hi < H'.size →
      CombChainValid H H' tFull c hmap rev.reverse (c + 1) hi →
      (buildRightCombRev c rev).Valid H'.size c hi ∧
      (buildRightCombRev c rev).LocallyConvex H' ∧
      (match rev with
        | [] => buildRightCombRev c rev = .edge c (c + 1)
        | (a, b, _) :: _ => ∃ L R, buildRightCombRev c rev = .tri c a b L R) := by
    have split_snoc : ∀ {ys : List (ℕ × ℕ × ArcTri)} {a b : ℕ} {sub : ArcTri} {lo hi : ℕ},
        CombChainValid H H' tFull c hmap (ys ++ [(a, b, sub)]) lo hi →
        b = hi ∧ a < b ∧ lo ≤ a ∧
        sub.Valid H'.size a b ∧ sub.LocallyConvex H' ∧
        (match sub with
          | .edge _ _ => True
          | .tri u m v _ _ => lexPos (orient3D H'[u]! H'[m]! H'[v]! H'[c]!)) ∧
        (∃ ta tb tc, tFull.HasTri ta tb tc ∧ inCavity H[ta]! H[tb]! H[tc]! H'[c]! ∧
          (hmap ta = a ∨ hmap tb = a ∨ hmap tc = a)) ∧
        (∃ ta tb tc, tFull.HasTri ta tb tc ∧ inCavity H[ta]! H[tb]! H[tc]! H'[c]! ∧
          (hmap ta = b ∨ hmap tb = b ∨ hmap tc = b)) ∧
        CombChainValid H H' tFull c hmap ys lo a := by
      intro ys
      induction ys with
      | nil =>
        intro a b sub lo hi h
        rcases h with ⟨rfl, hab, _, hv, hlc, hrt, hca, hcb, rfl⟩
        exact ⟨rfl, hab, le_rfl, hv, hlc, hrt, hca, hcb, rfl⟩
      | cons hd tl ih =>
        rcases hd with ⟨x, y, s⟩
        intro a b sub lo hi h
        rcases h with ⟨rfl, hxy, _, hv, hlc, hrt, hcx, hcy, htl⟩
        obtain ⟨rfl, hab, hya, hv2, hlc2, hrt2, hca, hcb, hrest⟩ := ih htl
        exact ⟨rfl, hab, by omega, hv2, hlc2, hrt2, hca, hcb,
          ⟨rfl, hxy, hya, hv, hlc, hrt, hcx, hcy, hrest⟩⟩
    intro rev
    induction rev with
    | nil =>
      intro hi hhi hch
      simp only [List.reverse_nil, CombChainValid] at hch
      subst hch
      exact ⟨⟨rfl, rfl, rfl, hhi⟩, trivial, rfl⟩
    | cons hd tl ih =>
      rcases hd with ⟨a, b, sub⟩
      intro hi hhi hch
      simp only [List.reverse_cons] at hch
      obtain ⟨rfl, hab, hca_lo, hvsub, hlcsub, hrootsub, hca, hcb, htl⟩ := split_snoc hch
      have hrec := ih a (by omega) htl
      refine ⟨⟨rfl, rfl, by omega, hab, hhi, hrec.1, hvsub⟩, ⟨?_, ?_, hrec.2.1, hlcsub⟩,
        ⟨_, sub, rfl⟩⟩
      · -- Local convexity across `(c, a)` against `buildRightCombRev c tl`:
        cases tl with
        | nil =>
          rcases hrec.2.2 with heq; rw [heq]; trivial
        | cons hd2 tl2 =>
          rcases hd2 with ⟨d, a2, sub2⟩
          simp only [List.reverse_cons] at htl
          obtain ⟨ha2, hda, _, _, _, _, hcd_cav, _, _⟩ := split_snoc htl
          subst a2
          rcases hrec.2.2 with ⟨L2, R2, heq⟩
          rw [heq]
          obtain ⟨ta, tb, tc, htri, hcav, hamem⟩ := hca
          obtain ⟨ta1, tb1, tc1, htri1, _, hdmem⟩ := hcd_cav
          obtain ⟨ta2, tb2, tc2, htri2, _, hbmem⟩ := hcb
          have hd_inv : ∃ kd, kd < H.size ∧ hmap kd = d := by
            have hb1 := ArcTri.hasTri_bounds hvt htri1
            rcases hdmem with h | h | h <;> exact ⟨_, by omega, h⟩
          have hb_inv : ∃ kb, kb < H.size ∧ hmap kb = b := by
            have hb2 := ArcTri.hasTri_bounds hvt htri2
            rcases hbmem with h | h | h <;> exact ⟨_, by omega, h⟩
          have hrad := radial_convex_from_cav_tri hH hH' hvt hlct (by omega) hmap_eq hmap_lt
            hmap_mono hc_fresh htri hcav hd_inv hb_inv hamem
            (Or.inr (Or.inr (Or.inr ⟨by omega, hda, hab⟩)))
          have hperm : orient3D H'[c]! H'[a]! H'[b]! H'[d]! =
              orient3D H'[d]! H'[a]! H'[c]! H'[b]! := by
            simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
          dsimp only
          rwa [hperm]
      · -- Local convexity across `(a, b)` against `sub`:
        cases sub with
        | edge _ _ => trivial
        | tri u m v _ _ =>
          rcases hvsub with ⟨hu_eq, hv_eq, _, _, _, _, _⟩
          subst u; subst v
          dsimp only
          have hperm : orient3D H'[c]! H'[a]! H'[b]! H'[m]! =
              orient3D H'[a]! H'[m]! H'[b]! H'[c]! := by
            simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
          rw [hperm]
          exact hrootsub
  intro xs hi hhi hch
  exact aux xs.reverse hi hhi (by simpa using hch)


end

end Papers.arxiv_2007_08123
