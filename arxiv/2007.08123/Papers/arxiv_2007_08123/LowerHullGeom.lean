module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.Defs
public import Papers.arxiv_2007_08123.ConvexHull2D
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# 3D Lower-Hull Triangulations and Linear-Time Logarithmic-Query Tree Contraction

This module provides the exact 3D lower-hull geometry and deterministic `O(k)`-build,
`O(log k)`-query hierarchical search structure used in **Lemma 3 (`lem:linmin`,
`main.tex:107-114`)** of David Eppstein's *Dynamic Products of Ranks* (`arXiv:2007.08123`).

Given a strictly convex lower-left hull chain `H : Array Point2D` (`IsLowerLeftConvexChain
H.toList`) lifted to `(x, y, x * y)` with deterministic symbolic tie-breaking `(x * y, x²)`:

* Every 4 distinct vertices of `H` are in strict general position (`orient3D_ne_zero_of_chain`).
* A triangulation of the convex `k`-gon `H` is represented inductively as `ArcTri`, directly
  encoding its dual binary tree. Local convexity across internal diagonals implies global
  lower-hull convexity (`ArcTri.globalConvex`).
* Across any internal diagonal `(u, v)` with adjacent triangles `(u, wIn, v)` and `(u, v, wOut)`,
  an exact `O(1)` diagonal-split oracle eliminates either the inside arc `[u, v]` or the outside
  arc `[v, u]` for any query `(a, b) : Point2D` (`diagonal_oracle_sound`).
* Bottom-up binary-tree Rake-and-Compress (`buildMinQueryM`) contracts the dual tree of any valid
  `ArcTri` of `k` vertices in deterministic `O(k)` ticks into a query tree `MinQueryTree` of
  height `O(log k)`, supporting `queryMinM` in deterministic `O(log k)` worst-case ticks.

## Main definitions

* `zProd`, `zTie`, `det3D`, `orient3D`, `lexPos`, `planeVal`, `planeValLex`, `zLex`
* `ArcTri`, `ArcTri.Valid`, `ArcTri.LocallyConvex`
* `DiagInfo`, `MinQueryTree`, `buildMinQueryM`, `queryMinM`

## Main results

* `cross2D_pos_of_chain`, `cross2D_pos_of_cycOrder`
* `orient3D_ne_zero_of_chain`: strict 4-point non-degeneracy on convex chains.
* `ArcTri.globalConvex`: local lower-hull convexity implies global lower-hull convexity.
* `diagonal_oracle_sound`: exact `O(1)` diagonal-split elimination theorem.
* `buildMinQueryM_spec`, `queryMinM_spec`: deterministic `O(k)` build and `O(log k)` worst-case
  shifted-product minimization query.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

/-! ### Part 1: 3D Lifted Orientation, Perturbed Tie-Breaking, and Non-Degeneracy -/

/-- Primary lifted height `z(x, y) = x * y`. -/
@[expose] def zProd (p : Point2D) : ℝ := p.1 * p.2

/-- Symbolic tie-breaking height `z_tie(x, y) = x²` ensuring strict 4-point general position on
every strictly convex chain. -/
@[expose] def zTie (p : Point2D) : ℝ := p.1 ^ 2

/-- Exact `4 × 4` lifted orientation determinant for four planar points `(p, q, r, s)` and height
function `z : Point2D → ℝ`. When `cross2D p q r > 0`, `det3D p q r s z > 0` iff `(s, z s)` lies
strictly above the plane through `(p, z p), (q, z q), (r, z r)`. -/
@[expose] def det3D (p q r s : Point2D) (z : Point2D → ℝ) : ℝ :=
  (z s - z p) * cross2D p q r - (z r - z p) * cross2D p q s + (z q - z p) * cross2D p r s

/-- Perturbed 3D orientation pair `(det3D ... zProd, det3D ... zTie)`. -/
@[expose] def orient3D (p q r s : Point2D) : ℝ × ℝ :=
  (det3D p q r s zProd, det3D p q r s zTie)

/-- Strict lexicographic positivity on `ℝ × ℝ`. -/
@[expose] def lexPos (v : ℝ × ℝ) : Prop :=
  0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)

/-- Strict lexicographic order on `ℝ × ℝ`. -/
@[expose] def lexLt (a b : ℝ × ℝ) : Prop :=
  lexPos (b.1 - a.1, b.2 - a.2)

/-- Weak lexicographic order on `ℝ × ℝ`. -/
@[expose] def lexLe (a b : ℝ × ℝ) : Prop :=
  a = b ∨ lexLt a b

/-- Value at `s` of the affine plane interpolating `z` at `p, q, r` (`cross2D p q r ≠ 0`). -/
@[expose] noncomputable def planeVal (p q r s : Point2D) (z : Point2D → ℝ) : ℝ :=
  z p + ((z r - z p) * cross2D p q s - (z q - z p) * cross2D p r s) / cross2D p q r

/-- Perturbed lexicographic height `(zProd p, zTie p)`. -/
@[expose] def zLex (p : Point2D) : ℝ × ℝ := (zProd p, zTie p)

/-- Perturbed lexicographic plane value at `s` through `(p, q, r)`. -/
@[expose] noncomputable def planeValLex (p q r s : Point2D) : ℝ × ℝ :=
  (planeVal p q r s zProd, planeVal p q r s zTie)

/-- Formula for `det3D p q r s z`. -/
theorem det3D_eq (p q r s : Point2D) (z : Point2D → ℝ) :
    det3D p q r s z =
      (z s - z p) * cross2D p q r - (z r - z p) * cross2D p q s + (z q - z p) * cross2D p r s := rfl

/-- Coordinate pair characterization of `orient3D p q r s`. -/
theorem orient3D_eq (p q r s : Point2D) :
    orient3D p q r s = (det3D p q r s zProd, det3D p q r s zTie) := rfl

/-- Characterization of `lexPos v`. -/
theorem lexPos_iff (v : ℝ × ℝ) : lexPos v ↔ 0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2) := Iff.rfl

/-- Characterization of `lexLt a b`. -/
theorem lexLt_iff (a b : ℝ × ℝ) : lexLt a b ↔ lexPos (b.1 - a.1, b.2 - a.2) := Iff.rfl

/-- Characterization of `lexLe a b`. -/
theorem lexLe_iff (a b : ℝ × ℝ) : lexLe a b ↔ a = b ∨ lexLt a b := Iff.rfl

/-- Formula for `planeVal p q r s z`. -/
theorem planeVal_eq (p q r s : Point2D) (z : Point2D → ℝ) :
    planeVal p q r s z =
      z p + ((z r - z p) * cross2D p q s - (z q - z p) * cross2D p r s) / cross2D p q r := rfl

/-- Coordinate pair characterization of `zLex p`. -/
theorem zLex_eq (p : Point2D) : zLex p = (zProd p, zTie p) := rfl

/-- Coordinate pair characterization of `planeValLex p q r s`. -/
theorem planeValLex_eq (p q r s : Point2D) :
    planeValLex p q r s = (planeVal p q r s zProd, planeVal p q r s zTie) := rfl

/-- Cyclic counterclockwise order on three natural numbers. -/
@[expose] def cycOrder (a b c : ℕ) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

theorem lexPos_smul_pos {c : ℝ} {v : ℝ × ℝ} (hc : 0 < c) (hv : lexPos v) :
    lexPos (c * v.1, c * v.2) := by
  rcases hv with h1 | ⟨h1, h2⟩
  · exact Or.inl (mul_pos hc h1)
  · exact Or.inr ⟨by simp [h1], mul_pos hc h2⟩

theorem lexLt_trans {a b c : ℝ × ℝ} (h1 : lexLt a b) (h2 : lexLt b c) : lexLt a c := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by linarith⟩

theorem lexLe_trans_lt {a b c : ℝ × ℝ} (h1 : lexLe a b) (h2 : lexLt b c) : lexLt a c := by
  rcases h1 with rfl | h1
  · exact h2
  · exact lexLt_trans h1 h2

theorem lexLt_trans_le {a b c : ℝ × ℝ} (h1 : lexLt a b) (h2 : lexLe b c) : lexLt a c := by
  rcases h2 with rfl | h2
  · exact h1
  · exact lexLt_trans h1 h2

theorem lexPos_fst_nonneg {v : ℝ × ℝ} (hv : lexPos v) : 0 ≤ v.1 := by
  rcases hv with h1 | ⟨h1, _⟩ <;> linarith

theorem cross2D_cyc_lh (p q r : Point2D) : cross2D q r p = cross2D p q r := by
  simp only [cross2D_eq]; ring

theorem cross2D_swap23_lh (p q r : Point2D) : cross2D p r q = -cross2D p q r := by
  simp only [cross2D_eq]; ring

theorem cross2D_swap12_lh (p q r : Point2D) : cross2D q p r = -cross2D p q r := by
  simp only [cross2D_eq]; ring

theorem cross2D_self12 (p q : Point2D) : cross2D p p q = 0 := by
  simp only [cross2D_eq]; ring

theorem cross2D_self13 (p q : Point2D) : cross2D p q p = 0 := by
  simp only [cross2D_eq]; ring

theorem cross2D_self23 (p q : Point2D) : cross2D p q q = 0 := by
  simp only [cross2D_eq]; ring

theorem det3D_cyc (p q r s : Point2D) (z : Point2D → ℝ) :
    det3D q r p s z = det3D p q r s z := by
  simp only [det3D, cross2D_eq]; ring

theorem det3D_swap_pairs (p q r s : Point2D) (z : Point2D → ℝ) :
    det3D q p s r z = det3D p q r s z := by
  simp only [det3D, cross2D_eq]; ring

theorem det3D_swap34 (p q r s : Point2D) (z : Point2D → ℝ) :
    det3D p q s r z = -det3D p q r s z := by
  simp only [det3D, cross2D_eq]; ring

theorem det3D_swap12 (p q r s : Point2D) (z : Point2D → ℝ) :
    det3D q p r s z = -det3D p q r s z := by
  simp only [det3D, cross2D_eq]; ring

theorem det3D_swap23 (p q r s : Point2D) (z : Point2D → ℝ) :
    det3D p r q s z = -det3D p q r s z := by
  simp only [det3D, cross2D_eq]; ring

theorem orient3D_cyc (p q r s : Point2D) : orient3D q r p s = orient3D p q r s := by
  simp only [orient3D, det3D_cyc]

theorem orient3D_swap_pairs (p q r s : Point2D) : orient3D q p s r = orient3D p q r s := by
  simp only [orient3D, det3D_swap_pairs]

theorem orient3D_swap34 (p q r s : Point2D) :
    orient3D p q s r = (-(orient3D p q r s).1, -(orient3D p q r s).2) := by
  unfold orient3D
  rw [det3D_swap34 p q r s zProd, det3D_swap34 p q r s zTie]

theorem det3D_diagramFn (p q r s : Point2D) (a b : ℝ) :
    det3D p q r s (fun w ↦ diagramFn w (a, b)) = det3D p q r s zProd := by
  simp only [det3D, cross2D_eq, diagramFn_eq, zProd]; ring

theorem sub_planeVal_mul (p q r s : Point2D) (z : Point2D → ℝ) (h : cross2D p q r ≠ 0) :
    (z s - planeVal p q r s z) * cross2D p q r = det3D p q r s z := by
  simp only [planeVal, det3D]
  field_simp [h]
  ring

theorem planeVal_self1 (p q r : Point2D) (z : Point2D → ℝ) :
    planeVal p q r p z = z p := by
  simp [planeVal, cross2D_self13]

theorem planeVal_self2 (p q r : Point2D) (z : Point2D → ℝ) (h : cross2D p q r ≠ 0) :
    planeVal p q r q z = z q := by
  unfold planeVal
  rw [cross2D_self23, cross2D_swap23_lh p q r]
  field_simp [h]
  ring

theorem planeVal_self3 (p q r : Point2D) (z : Point2D → ℝ) (h : cross2D p q r ≠ 0) :
    planeVal p q r r z = z r := by
  simp only [planeVal, cross2D_self23]
  field_simp [h]
  ring

theorem planeVal_cyc (p q r s : Point2D) (z : Point2D → ℝ) (h : cross2D p q r ≠ 0) :
    planeVal q r p s z = planeVal p q r s z := by
  unfold planeVal
  rw [cross2D_cyc_lh p q r]
  field_simp [h]
  simp only [cross2D_eq]
  ring

theorem planeVal_swap12 (p q r s : Point2D) (z : Point2D → ℝ) (h : cross2D p q r ≠ 0) :
    planeVal q p r s z = planeVal p q r s z := by
  unfold planeVal
  rw [cross2D_swap12_lh p q r]
  field_simp [h]
  simp only [cross2D_eq]
  ring

theorem planeVal_swap23 (p q r s : Point2D) (z : Point2D → ℝ) (h : cross2D p q r ≠ 0) :
    planeVal p r q s z = planeVal p q r s z := by
  unfold planeVal
  rw [cross2D_swap23_lh p q r]
  field_simp [h]
  ring

theorem planeValLex_lt_zLex_iff {p q r s : Point2D} (h : 0 < cross2D p q r) :
    lexLt (planeValLex p q r s) (zLex s) ↔ lexPos (orient3D p q r s) := by
  have hne : cross2D p q r ≠ 0 := h.ne'
  have h1 : zProd s - planeVal p q r s zProd = det3D p q r s zProd / cross2D p q r := by
    rw [eq_div_iff hne]; exact sub_planeVal_mul p q r s zProd hne
  have h2 : zTie s - planeVal p q r s zTie = det3D p q r s zTie / cross2D p q r := by
    rw [eq_div_iff hne]; exact sub_planeVal_mul p q r s zTie hne
  simp only [lexLt, lexPos, planeValLex, zLex, orient3D, h1, h2]
  constructor
  · rintro (hpos | ⟨h0, hpos2⟩)
    · exact Or.inl (by rwa [div_pos_iff_of_pos_right h] at hpos)
    · refine Or.inr ⟨?_, by rwa [div_pos_iff_of_pos_right h] at hpos2⟩
      exact (div_eq_zero_iff.mp h0).resolve_right hne
  · rintro (hpos | ⟨h0, hpos2⟩)
    · exact Or.inl (div_pos hpos h)
    · exact Or.inr ⟨by simp [h0], div_pos hpos2 h⟩

/-- Key exact identity comparing two planes sharing an edge `(u, v)`. -/
theorem planeVal_diff_mul (u v w₁ w₂ s : Point2D) (z : Point2D → ℝ)
    (h1 : cross2D u v w₁ ≠ 0) (h2 : cross2D u v w₂ ≠ 0) :
    (planeVal u v w₂ s z - planeVal u v w₁ s z) * (cross2D u v w₁ * cross2D u v w₂) =
      cross2D u v s * det3D u v w₁ w₂ z := by
  simp only [planeVal, det3D]
  field_simp [h1, h2]
  simp only [cross2D_eq]
  ring

/-- Two-triangle comparison lemma: if triangles `(u, v, w₁)` and `(v, u, w₂)` lie on opposite sides
of `(u, v)` (`cross2D u v w₁ > 0`, `cross2D u v w₂ < 0`) and `lexPos (orient3D u v w₁ w₂)`, then:
- for any `s` with `cross2D u v s > 0`, `planeValLex u v w₂ s <_lex planeValLex u v w₁ s`;
- for any `s` with `cross2D u v s < 0`, `planeValLex u v w₁ s <_lex planeValLex u v w₂ s`. -/
theorem planeValLex_lt_across_edge {u v w₁ w₂ s : Point2D}
    (h1 : 0 < cross2D u v w₁) (h2 : cross2D u v w₂ < 0)
    (hloc : lexPos (orient3D u v w₁ w₂)) :
    (0 < cross2D u v s → lexLt (planeValLex u v w₂ s) (planeValLex u v w₁ s)) ∧
    (cross2D u v s < 0 → lexLt (planeValLex u v w₁ s) (planeValLex u v w₂ s)) := by
  have hd_neg : cross2D u v w₁ * cross2D u v w₂ < 0 := mul_neg_of_pos_of_neg h1 h2
  have hd_pos : 0 < -(cross2D u v w₁ * cross2D u v w₂) := by linarith
  have heq1 := planeVal_diff_mul u v w₁ w₂ s zProd h1.ne' h2.ne
  have heq2 := planeVal_diff_mul u v w₁ w₂ s zTie h1.ne' h2.ne
  constructor
  · intro hs
    have hc : 0 < cross2D u v s / (-(cross2D u v w₁ * cross2D u v w₂)) := div_pos hs hd_pos
    have hsm := lexPos_smul_pos hc hloc
    have hf1 : planeVal u v w₁ s zProd - planeVal u v w₂ s zProd =
        cross2D u v s / (-(cross2D u v w₁ * cross2D u v w₂)) * det3D u v w₁ w₂ zProd := by
      rw [div_mul_eq_mul_div, eq_div_iff hd_pos.ne']; linarith
    have hf2 : planeVal u v w₁ s zTie - planeVal u v w₂ s zTie =
        cross2D u v s / (-(cross2D u v w₁ * cross2D u v w₂)) * det3D u v w₁ w₂ zTie := by
      rw [div_mul_eq_mul_div, eq_div_iff hd_pos.ne']; linarith
    simpa only [lexLt, planeValLex, orient3D, hf1, hf2] using hsm
  · intro hs
    have hc : 0 < (-cross2D u v s) / (-(cross2D u v w₁ * cross2D u v w₂)) :=
      div_pos (by linarith) hd_pos
    have hsm := lexPos_smul_pos hc hloc
    have hf1 : planeVal u v w₂ s zProd - planeVal u v w₁ s zProd =
        (-cross2D u v s) / (-(cross2D u v w₁ * cross2D u v w₂)) * det3D u v w₁ w₂ zProd := by
      rw [div_mul_eq_mul_div, eq_div_iff hd_pos.ne']; linarith
    have hf2 : planeVal u v w₂ s zTie - planeVal u v w₁ s zTie =
        (-cross2D u v s) / (-(cross2D u v w₁ * cross2D u v w₂)) * det3D u v w₁ w₂ zTie := by
      rw [div_mul_eq_mul_div, eq_div_iff hd_pos.ne']; linarith
    simpa only [lexLt, planeValLex, orient3D, hf1, hf2] using hsm

/-- Affine linearity of `planeVal` along convex combinations. -/
theorem planeVal_affine_comb (p q r u v : Point2D) (t : ℝ) (z : Point2D → ℝ) :
    planeVal p q r ((1 - t) * u.1 + t * v.1, (1 - t) * u.2 + t * v.2) z =
      (1 - t) * planeVal p q r u z + t * planeVal p q r v z := by
  simp only [planeVal, cross2D_eq]
  ring

/-- Affine cone expansion of `planeVal`: any point `w` expands in the basis `(q₁ - p, q₂ - p)`
with exact Cramer coefficients `α = cross2D p w q₂ / Δ`, `β = cross2D p q₁ w / Δ`. -/
theorem planeVal_cone_expand (a b c p q₁ q₂ w : Point2D) (z : Point2D → ℝ)
    (habc : cross2D a b c ≠ 0) (hpq : cross2D p q₁ q₂ ≠ 0) :
    planeVal a b c w z - planeVal a b c p z =
      (cross2D p w q₂ / cross2D p q₁ q₂) * (planeVal a b c q₁ z - planeVal a b c p z) +
      (cross2D p q₁ w / cross2D p q₁ q₂) * (planeVal a b c q₂ z - planeVal a b c p z) := by
  simp only [planeVal]
  field_simp [habc, hpq]
  simp only [cross2D_eq]
  ring

/-- Exact convex-quadrilateral diagonal intersection identity: in any quadrilateral `(A, B, C, D)`,
`(cross2D A C D) * B + (cross2D A B C) * D = (cross2D B C D) * A + (cross2D D A B) * C`
and `cross2D A C D + cross2D A B C = cross2D B C D + cross2D D A B`. -/
theorem quad_diag_intersect (A B C D : Point2D) :
    cross2D A C D + cross2D A B C = cross2D B C D + cross2D D A B ∧
    cross2D A C D * B.1 + cross2D A B C * D.1 = cross2D B C D * A.1 + cross2D D A B * C.1 ∧
    cross2D A C D * B.2 + cross2D A B C * D.2 = cross2D B C D * A.2 + cross2D D A B * C.2 := by
  simp only [cross2D_eq]
  exact ⟨by ring, by ring, by ring⟩

/-- Strict 2D convexity on all triples `a < b < c` of a lower-left convex chain. -/
theorem cross2D_pos_of_chain {H : List Point2D} (hH : IsLowerLeftConvexChain H)
    {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < H.length) :
    0 < cross2D H[a] H[b] H[c] := by
  have hx_lt : ∀ {i j : ℕ} (hi : i < H.length) (hj : j < H.length), i < j → H[i].1 < H[j].1 :=
    fun hi hj hij ↦ List.pairwise_iff_getElem.mp hH.1 _ _ hi hj hij
  -- Edge slopes `s i = (H[i+1].2 - H[i].2) / (H[i+1].1 - H[i].1)` are strictly increasing.
  let slope (i : ℕ) (hi : i + 1 < H.length) : ℝ :=
    (H[i + 1].2 - H[i].2) / (H[i + 1].1 - H[i].1)
  have hslope_step : ∀ (i : ℕ) (hi : i + 2 < H.length),
      slope i (by omega) < slope (i + 1) hi := by
    intro i hi
    have hpos1 : 0 < H[i + 1].1 - H[i].1 := sub_pos.mpr (hx_lt (by omega) (by omega) (by omega))
    have hpos2 : 0 < H[i + 2].1 - H[i + 1].1 :=
      sub_pos.mpr (hx_lt (by omega) hi (by omega))
    have hcr : 0 < cross2D H[i] H[i + 1] H[i + 2] := hH.2.2 i hi
    have hid : cross2D H[i] H[i + 1] H[i + 2] =
        (H[i + 1].1 - H[i].1) * (H[i + 2].2 - H[i + 1].2) -
        (H[i + 1].2 - H[i].2) * (H[i + 2].1 - H[i + 1].1) := by
      simp only [cross2D_eq]; ring
    simp only [slope]
    rw [div_lt_div_iff₀ hpos1 hpos2]
    linarith
  have hslope_mono : ∀ (i j : ℕ) (hi : i + 1 < H.length) (hj : j + 1 < H.length),
      i ≤ j → slope i hi ≤ slope j hj := by
    intro i j hi hj hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have hmid := ih (by omega) (by omega)
      have hst := hslope_step (i + d) (by omega)
      exact hmid.trans hst.le
  -- Bound chord slopes via telescoping sums.
  have hchord_le : ∀ (u v : ℕ) (huv : u < v) (hv : v < H.length),
      (H[v].2 - H[u].2) ≤ slope (v - 1) (by omega) * (H[v].1 - H[u].1) := by
    intro u v huv hv
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
    induction d with
    | zero =>
      have hpos : 0 < H[u + 1].1 - H[u].1 := sub_pos.mpr (hx_lt (by omega) hv (by omega))
      have heq : u + 1 - 1 = u := by omega
      simp only [slope, heq]
      rw [div_mul_cancel₀ _ hpos.ne']
    | succ d ih =>
      have hprev := ih (by omega) (by omega)
      have hdx_prev : 0 ≤ H[u + 1 + d].1 - H[u].1 :=
        sub_nonneg.mpr (hx_lt (by omega) (by omega) (by omega)).le
      have hsl_le : slope (u + 1 + d - 1) (by omega) ≤ slope (u + 1 + (d + 1) - 1) (by omega) :=
        hslope_mono _ _ _ _ (by omega)
      have hlast_pos : 0 < H[u + 1 + (d + 1)].1 - H[u + 1 + d].1 :=
        sub_pos.mpr (hx_lt (by omega) hv (by omega))
      have hlast_eq : H[u + 1 + (d + 1)].2 - H[u + 1 + d].2 =
          slope (u + 1 + (d + 1) - 1) (by omega) *
            (H[u + 1 + (d + 1)].1 - H[u + 1 + d].1) := by
        have heq1 : u + 1 + (d + 1) - 1 = u + 1 + d := by omega
        have heq2 : u + 1 + d + 1 = u + 1 + (d + 1) := by omega
        simp only [slope, heq1, heq2]
        rw [div_mul_cancel₀ _ hlast_pos.ne']
      nlinarith
  have hchord_ge : ∀ (u v : ℕ) (huv : u < v) (hv : v < H.length),
      slope u (by omega) * (H[v].1 - H[u].1) ≤ (H[v].2 - H[u].2) := by
    intro u v huv hv
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
    induction d with
    | zero =>
      have hpos : 0 < H[u + 1].1 - H[u].1 := sub_pos.mpr (hx_lt (by omega) hv (by omega))
      simp only [slope]
      rw [div_mul_cancel₀ _ hpos.ne']
    | succ d ih =>
      have hprev := ih (by omega) (by omega)
      have hlast_pos : 0 < H[u + 1 + (d + 1)].1 - H[u + 1 + d].1 :=
        sub_pos.mpr (hx_lt (by omega) hv (by omega))
      have hsl_le : slope u (by omega) ≤ slope (u + 1 + d) (by omega) :=
        hslope_mono _ _ _ _ (by omega)
      have hlast_eq : H[u + 1 + (d + 1)].2 - H[u + 1 + d].2 =
          slope (u + 1 + d) (by omega) * (H[u + 1 + (d + 1)].1 - H[u + 1 + d].1) := by
        have heq2 : u + 1 + d + 1 = u + 1 + (d + 1) := by omega
        simp only [slope, heq2]
        rw [div_mul_cancel₀ _ hlast_pos.ne']
      nlinarith
  have h1 := hchord_le a b hab (by omega)
  have h2 := hchord_ge b c hbc hc
  have hgap : slope (b - 1) (by omega) < slope b (by omega) := by
    have := hslope_step (b - 1) (by omega)
    have hb_eq : b - 1 + 1 = b := by omega
    simpa only [hb_eq] using this
  have hdx1 : 0 < H[b].1 - H[a].1 := sub_pos.mpr (hx_lt (by omega) (by omega) hab)
  have hdx2 : 0 < H[c].1 - H[b].1 := sub_pos.mpr (hx_lt (by omega) hc hbc)
  have hid : cross2D H[a] H[b] H[c] =
      (H[b].1 - H[a].1) * (H[c].2 - H[b].2) - (H[b].2 - H[a].2) * (H[c].1 - H[b].1) := by
    simp only [cross2D_eq]; ring
  rw [hid]
  have hmul_gap : slope (b - 1) (by omega) * ((H[b].1 - H[a].1) * (H[c].1 - H[b].1)) <
      slope b (by omega) * ((H[b].1 - H[a].1) * (H[c].1 - H[b].1)) :=
    mul_lt_mul_of_pos_right hgap (mul_pos hdx1 hdx2)
  have hm1 : (H[b].2 - H[a].2) * (H[c].1 - H[b].1) ≤
      slope (b - 1) (by omega) * ((H[b].1 - H[a].1) * (H[c].1 - H[b].1)) := by
    have := mul_le_mul_of_nonneg_right h1 hdx2.le; linarith
  have hm2 : slope b (by omega) * ((H[b].1 - H[a].1) * (H[c].1 - H[b].1)) ≤
      (H[b].1 - H[a].1) * (H[c].2 - H[b].2) := by
    have := mul_le_mul_of_nonneg_left h2 hdx1.le; linarith
  linarith

/-- Strict 2D positivity for any three indices in cyclic counterclockwise order `cycOrder`. -/
theorem cross2D_pos_of_cycOrder {H : List Point2D} (hH : IsLowerLeftConvexChain H)
    {a b c : ℕ} (ha : a < H.length) (hb : b < H.length) (hc : c < H.length)
    (hcyc : cycOrder a b c) :
    0 < cross2D H[a] H[b] H[c] := by
  rcases hcyc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cross2D_pos_of_chain hH h1 h2 hc
  · rw [← cross2D_cyc_lh]; exact cross2D_pos_of_chain hH h1 h2 ha
  · rw [← cross2D_cyc_lh, ← cross2D_cyc_lh]; exact cross2D_pos_of_chain hH h1 h2 hb

/-- **Strict 4-point non-degeneracy**: for any 4 points with strictly increasing `x`-coordinates
and non-collinear first three points (`0 < cross2D p₀ p₁ p₂`), the perturbed 3D orientation
`orient3D p₀ p₁ p₂ p₃` is strictly nonzero. -/
theorem orient3D_ne_zero_of_lt {p₀ p₁ p₂ p₃ : Point2D}
    (hx01 : p₀.1 < p₁.1) (hx12 : p₁.1 < p₂.1) (hx23 : p₂.1 < p₃.1)
    (hcr : 0 < cross2D p₀ p₁ p₂) :
    orient3D p₀ p₁ p₂ p₃ ≠ (0, 0) := by
  intro heq
  have hd0 : det3D p₀ p₁ p₂ p₃ zProd = 0 := congrArg Prod.fst heq
  have hd1 : det3D p₀ p₁ p₂ p₃ zTie = 0 := congrArg Prod.snd heq
  set Δ := cross2D p₀ p₁ p₂
  have hΔ : Δ ≠ 0 := hcr.ne'
  -- Express both plane equations `A_z * x + B_z * y + C_z = z(x, y)` on `{p₀, p₁, p₂, p₃}`.
  let B1 : ℝ := ((zTie p₂ - zTie p₀) * (p₁.1 - p₀.1) - (zTie p₁ - zTie p₀) * (p₂.1 - p₀.1)) / Δ
  let A1 : ℝ := ((zTie p₁ - zTie p₀) * (p₂.2 - p₀.2) - (zTie p₂ - zTie p₀) * (p₁.2 - p₀.2)) / Δ
  let C1 : ℝ := zTie p₀ - A1 * p₀.1 - B1 * p₀.2
  have hB1_eq : B1 = (p₂.1 - p₀.1) * (p₁.1 - p₀.1) * (p₂.1 - p₁.1) / Δ := by
    simp only [B1, zTie]; ring
  have hB1_pos : 0 < B1 := by
    rw [hB1_eq]
    have h1 : 0 < p₂.1 - p₀.1 := by linarith
    have h2 : 0 < p₁.1 - p₀.1 := by linarith
    have h3 : 0 < p₂.1 - p₁.1 := by linarith
    exact div_pos (mul_pos (mul_pos h1 h2) h3) hcr
  have htie_eq : ∀ q : Point2D, planeVal p₀ p₁ p₂ q zTie = A1 * q.1 + B1 * q.2 + C1 := by
    intro q
    simp only [planeVal, A1, B1, C1, cross2D_eq, Δ]
    field_simp [hΔ]
    ring
  have htie_pts : ∀ q ∈ [p₀, p₁, p₂, p₃], zTie q = A1 * q.1 + B1 * q.2 + C1 := by
    intro q hq
    rw [← htie_eq q]
    rcases List.mem_cons.mp hq with hq0 | hq
    · rw [hq0]; exact (planeVal_self1 p₀ p₁ p₂ zTie).symm
    · rcases List.mem_cons.mp hq with hq1 | hq
      · rw [hq1]; exact (planeVal_self2 p₀ p₁ p₂ zTie hΔ).symm
      · rcases List.mem_cons.mp hq with hq2 | hq
        · rw [hq2]; exact (planeVal_self3 p₀ p₁ p₂ zTie hΔ).symm
        · rw [List.mem_singleton.mp hq]
          have hsub := sub_planeVal_mul p₀ p₁ p₂ p₃ zTie hΔ
          rw [hd1] at hsub
          have := (mul_eq_zero.mp hsub).resolve_right hΔ
          linarith
  let B0 : ℝ := ((zProd p₂ - zProd p₀) * (p₁.1 - p₀.1) - (zProd p₁ - zProd p₀) * (p₂.1 - p₀.1)) / Δ
  let A0 : ℝ := ((zProd p₁ - zProd p₀) * (p₂.2 - p₀.2) - (zProd p₂ - zProd p₀) * (p₁.2 - p₀.2)) / Δ
  let C0 : ℝ := zProd p₀ - A0 * p₀.1 - B0 * p₀.2
  have hprod_eq : ∀ q : Point2D, planeVal p₀ p₁ p₂ q zProd = A0 * q.1 + B0 * q.2 + C0 := by
    intro q
    simp only [planeVal, A0, B0, C0, cross2D_eq, Δ]
    field_simp [hΔ]
    ring
  have hprod_pts : ∀ q ∈ [p₀, p₁, p₂, p₃], zProd q = A0 * q.1 + B0 * q.2 + C0 := by
    intro q hq
    rw [← hprod_eq q]
    rcases List.mem_cons.mp hq with hq0 | hq
    · rw [hq0]; exact (planeVal_self1 p₀ p₁ p₂ zProd).symm
    · rcases List.mem_cons.mp hq with hq1 | hq
      · rw [hq1]; exact (planeVal_self2 p₀ p₁ p₂ zProd hΔ).symm
      · rcases List.mem_cons.mp hq with hq2 | hq
        · rw [hq2]; exact (planeVal_self3 p₀ p₁ p₂ zProd hΔ).symm
        · rw [List.mem_singleton.mp hq]
          have hsub := sub_planeVal_mul p₀ p₁ p₂ p₃ zProd hΔ
          rw [hd0] at hsub
          have := (mul_eq_zero.mp hsub).resolve_right hΔ
          linarith
  -- Substitute `y = (x² - A1 * x - C1) / B1` into `x * y = A0 * x + B0 * y + C0` to obtain a
  -- non-degenerate cubic vanishing at 4 distinct points `p₀.1 < p₁.1 < p₂.1 < p₃.1`.
  let c2 : ℝ := 1 / B1
  let c1 : ℝ := -A1 / B1
  let c0 : ℝ := -C1 / B1
  let d2 : ℝ := c1 - B0 * c2
  let d1 : ℝ := c0 - B0 * c1 - A0
  let d0 : ℝ := -B0 * c0 - C0
  have hc2_pos : 0 < c2 := div_pos zero_lt_one hB1_pos
  have hcubic : ∀ q ∈ [p₀, p₁, p₂, p₃],
      c2 * q.1 ^ 3 + d2 * q.1 ^ 2 + d1 * q.1 + d0 = 0 := by
    intro q hq
    have ht := htie_pts q hq
    have hp := hprod_pts q hq
    simp only [zTie, zProd] at ht hp
    have hy : q.2 = c2 * q.1 ^ 2 + c1 * q.1 + c0 := by
      simp only [c2, c1, c0]
      field_simp [hB1_pos.ne']
      linarith
    have hsub : q.1 * (c2 * q.1 ^ 2 + c1 * q.1 + c0) =
        A0 * q.1 + B0 * (c2 * q.1 ^ 2 + c1 * q.1 + c0) + C0 := by
      rw [← hy]; exact hp
    simp only [d2, d1, d0]
    linarith
  have hP0 := hcubic p₀ (by simp)
  have hP1 := hcubic p₁ (by simp)
  have hP2 := hcubic p₂ (by simp)
  have hP3 := hcubic p₃ (by simp)
  -- Three divided-difference steps isolate `c2 * (p₃.1 - p₀.1) = 0`.
  have hQ01 : c2 * (p₀.1 ^ 2 + p₀.1 * p₁.1 + p₁.1 ^ 2) + d2 * (p₀.1 + p₁.1) + d1 = 0 := by
    have hfac : (p₁.1 - p₀.1) *
        (c2 * (p₀.1 ^ 2 + p₀.1 * p₁.1 + p₁.1 ^ 2) + d2 * (p₀.1 + p₁.1) + d1) = 0 := by
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left (sub_pos.mpr hx01).ne'
  have hQ12 : c2 * (p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2) + d2 * (p₁.1 + p₂.1) + d1 = 0 := by
    have hfac : (p₂.1 - p₁.1) *
        (c2 * (p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2) + d2 * (p₁.1 + p₂.1) + d1) = 0 := by
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left (sub_pos.mpr hx12).ne'
  have hQ23 : c2 * (p₂.1 ^ 2 + p₂.1 * p₃.1 + p₃.1 ^ 2) + d2 * (p₂.1 + p₃.1) + d1 = 0 := by
    have hfac : (p₃.1 - p₂.1) *
        (c2 * (p₂.1 ^ 2 + p₂.1 * p₃.1 + p₃.1 ^ 2) + d2 * (p₂.1 + p₃.1) + d1) = 0 := by
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left (sub_pos.mpr hx23).ne'
  have hR012 : c2 * (p₀.1 + p₁.1 + p₂.1) + d2 = 0 := by
    have hfac : (p₂.1 - p₀.1) * (c2 * (p₀.1 + p₁.1 + p₂.1) + d2) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left (by linarith : p₂.1 - p₀.1 ≠ 0)
  have hR123 : c2 * (p₁.1 + p₂.1 + p₃.1) + d2 = 0 := by
    have hfac : (p₃.1 - p₁.1) * (c2 * (p₁.1 + p₂.1 + p₃.1) + d2) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left (by linarith : p₃.1 - p₁.1 ≠ 0)
  have hfin : c2 * (p₃.1 - p₀.1) = 0 := by linarith
  have hpos : 0 < c2 * (p₃.1 - p₀.1) := mul_pos hc2_pos (by linarith)
  linarith

/-- Any 4 distinct indices `i < j < k < l` of a lower-left convex chain have nonzero `orient3D`. -/
theorem orient3D_ne_zero_of_chain {H : List Point2D} (hH : IsLowerLeftConvexChain H)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < H.length) :
    orient3D H[i] H[j] H[k] H[l] ≠ (0, 0) :=
  orient3D_ne_zero_of_lt
    (List.pairwise_iff_getElem.mp hH.1 _ _ (by omega) (by omega) hij)
    (List.pairwise_iff_getElem.mp hH.1 _ _ (by omega) (by omega) hjk)
    (List.pairwise_iff_getElem.mp hH.1 _ _ (by omega) hl hkl)
    (cross2D_pos_of_chain hH hij hjk (by omega))

/-- Total strict trichotomy of `lexPos`: for any nonzero `v : ℝ × ℝ`, either `lexPos v` or
`lexPos (-v.1, -v.2)`. -/
theorem lexPos_or_neg {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    lexPos v ∨ lexPos (-v.1, -v.2) := by
  rcases lt_trichotomy 0 v.1 with hpos | h0 | hneg
  · exact Or.inl (Or.inl hpos)
  · rcases lt_trichotomy 0 v.2 with hpos2 | h02 | hneg2
    · exact Or.inl (Or.inr ⟨h0.symm, hpos2⟩)
    · exfalso; apply hv; ext <;> linarith
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · exact Or.inr (Or.inl (by linarith))

/-! ### Part 2: Convex-Polygon Triangulations (`ArcTri`) and Local → Global Convexity -/

/-- Inductive representation of a triangulation of a convex sub-arc `[l, r]` of a convex `k`-gon.
Each `tri l m r L R` represents the triangle `(l, m, r)` (`l < m < r`) together with recursive
triangulations `L` of `[l, m]` and `R` of `[m, r]`; `edge l r` represents a boundary edge
`r = l + 1` (0 triangles). -/
inductive ArcTri : Type where
  /-- Boundary edge `(l, l + 1)` with no triangles. -/
  | edge (l r : ℕ) : ArcTri
  /-- Triangle `(l, m, r)` (`l < m < r`) splitting `[l, r]` into `[l, m]` and `[m, r]`. -/
  | tri (l m r : ℕ) (left right : ArcTri) : ArcTri

namespace ArcTri

/-- Number of triangles in an `ArcTri`. -/
@[expose] def numTris : ArcTri → ℕ
  | .edge _ _ => 0
  | .tri _ _ _ L R => 1 + L.numTris + R.numTris

/-- `numTris` on a boundary edge is `0`. -/
theorem numTris_edge (l r : ℕ) : (ArcTri.edge l r).numTris = 0 := rfl

/-- `numTris` on an internal triangle node. -/
theorem numTris_tri (l m r : ℕ) (L R : ArcTri) :
    (ArcTri.tri l m r L R).numTris = 1 + L.numTris + R.numTris := rfl

/-- Structural validity of an `ArcTri` triangulating `[l, r]` inside a `k`-gon. -/
@[expose] def Valid (k : ℕ) : ArcTri → ℕ → ℕ → Prop
  | .edge l' r', l, r => l' = l ∧ r' = r ∧ r = l + 1 ∧ r < k
  | .tri l' m r' L R, l, r =>
      l' = l ∧ r' = r ∧ l < m ∧ m < r ∧ r < k ∧ L.Valid k l m ∧ R.Valid k m r

/-- Membership of a triangle `(a, b, c)` in an `ArcTri`. -/
@[expose] def HasTri : ArcTri → ℕ → ℕ → ℕ → Prop
  | .edge _ _, _, _, _ => False
  | .tri l m r L R, a, b, c => (a = l ∧ b = m ∧ c = r) ∨ L.HasTri a b c ∨ R.HasTri a b c

/-- `HasTri` on a boundary edge is `False`. -/
theorem hasTri_edge (l r a b c : ℕ) : (ArcTri.edge l r).HasTri a b c ↔ False := Iff.rfl

/-- `HasTri` on an internal triangle node. -/
theorem hasTri_tri (l m r : ℕ) (L R : ArcTri) (a b c : ℕ) :
    (ArcTri.tri l m r L R).HasTri a b c ↔
      (a = l ∧ b = m ∧ c = r) ∨ L.HasTri a b c ∨ R.HasTri a b c := Iff.rfl

/-- Local lower-hull convexity of an `ArcTri` with respect to lifted vertices `H : Array Point2D`:
every internal diagonal `(l, m)` or `(m, r)` between a triangle and its child triangle satisfies
strict perturbed lower-hull convexity (`lexPos (orient3D ...)`). -/
@[expose] def LocallyConvex (H : Array Point2D) : ArcTri → Prop
  | .edge _ _ => True
  | .tri l m r L R =>
      (match L with
        | .edge _ _ => True
        | .tri _ mL _ _ _ => lexPos (orient3D H[l]! H[m]! H[r]! H[mL]!)) ∧
      (match R with
        | .edge _ _ => True
        | .tri _ mR _ _ _ => lexPos (orient3D H[l]! H[m]! H[r]! H[mR]!)) ∧
      L.LocallyConvex H ∧ R.LocallyConvex H

theorem numTris_eq {k l r : ℕ} {t : ArcTri} (hv : t.Valid k l r) :
    t.numTris = r - l - 1 := by
  induction t generalizing l r with
  | edge l' r' =>
    rcases hv with ⟨rfl, rfl, h1, _⟩
    simp [numTris]; omega
  | tri l' m r' L R ihL ihR =>
    rcases hv with ⟨rfl, rfl, hlm, hmr, _, hvL, hvR⟩
    have hL := ihL hvL
    have hR := ihR hvR
    simp only [numTris, hL, hR]
    omega

theorem hasTri_bounds {k l r a b c : ℕ} {t : ArcTri} (hv : t.Valid k l r) (ht : t.HasTri a b c) :
    l ≤ a ∧ a < b ∧ b < c ∧ c ≤ r ∧ r < k := by
  induction t generalizing l r with
  | edge _ _ => exact ht.elim
  | tri l' m r' L R ihL ihR =>
    rcases hv with ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩
    rcases ht with ⟨rfl, rfl, rfl⟩ | hL | hR
    · exact ⟨le_rfl, hlm, hmr, le_rfl, hrk⟩
    · have := ihL hvL hL; omega
    · have := ihR hvR hR; omega

/-- Helper: every triangle in a locally convex `t = tri l m r L R` lies `≤_lex` below the root
plane `(l, m, r)` at every vertex `v` strictly outside `[l, r]`. -/
private theorem plane_le_root_outside {H : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) :
    ∀ {l m r : ℕ} {L R : ArcTri},
      (ArcTri.tri l m r L R).Valid H.size l r →
      (ArcTri.tri l m r L R).LocallyConvex H →
      ∀ {a b c v : ℕ}, (ArcTri.tri l m r L R).HasTri a b c →
        v < H.size → (v < l ∨ r < v) →
        lexLe (planeValLex H[a]! H[b]! H[c]! H[v]!) (planeValLex H[l]! H[m]! H[r]! H[v]!) := by
  intro l m r L R
  have get_eq : ∀ {i : ℕ} (hi : i < H.size), H[i]! = H.toList[i]'(by simpa using hi) := by
    intro i hi
    simp [hi]
  -- Induction on the tree structure `t` via a generalized helper.
  have aux : ∀ (t : ArcTri) (l r : ℕ), t.Valid H.size l r → t.LocallyConvex H →
      ∀ {a b c v : ℕ}, t.HasTri a b c → v < H.size → (v < l ∨ r < v) →
        match t with
        | .edge _ _ => True
        | .tri l' m' r' _ _ =>
            lexLe (planeValLex H[a]! H[b]! H[c]! H[v]!)
              (planeValLex H[l']! H[m']! H[r']! H[v]!) := by
    intro t
    induction t with
    | edge _ _ => intro _ _ _ _ _ _ _ _ _ _; trivial
    | tri l' m' r' L R ihL ihR =>
      intro l r hv hloc a b c v ht hvlt hout
      rcases hv with ⟨hl_eq, hr_eq, hlm, hmr, hrk, hvL, hvR⟩
      subst l; subst r
      rcases hloc with ⟨hlocL, hlocR, hlcL, hlcR⟩
      rcases ht with ⟨rfl, rfl, rfl⟩ | hL | hR
      · exact Or.inl rfl
      · cases L with
        | edge _ _ => exact hL.elim
        | tri lL mL rL LL LR =>
          have hvL' := hvL
          rcases hvL' with ⟨hlL, hrL, hlmL, hmLm, _, _, _⟩
          subst lL; subst rL
          have houtL : v < l' ∨ m' < v := by omega
          have hsub := ihL l' m' hvL hlcL hL hvlt houtL
          -- Compare root of L `(l', mL, m')` with `(l', m', r')` across `(l', m')`.
          have hcr1 : 0 < cross2D H[l']! H[m']! H[r']! := by
            rw [get_eq (by omega), get_eq (by omega), get_eq hrk]
            exact cross2D_pos_of_chain hH hlm hmr (by simpa using hrk)
          have hcr2 : cross2D H[l']! H[m']! H[mL]! < 0 := by
            rw [get_eq (by omega), get_eq (by omega), get_eq (by omega)]
            have hpos := cross2D_pos_of_chain hH hlmL hmLm (by simpa using (by omega : m' < H.size))
            rw [cross2D_swap23_lh]; linarith
          have hcrv : 0 < cross2D H[l']! H[m']! H[v]! := by
            rw [get_eq (by omega), get_eq (by omega), get_eq hvlt]
            exact cross2D_pos_of_cycOrder hH (by simpa using (by omega : l' < H.size))
              (by simpa using (by omega : m' < H.size)) (by simpa using hvlt)
              (by rcases hout with h1 | h2
                  · exact Or.inr (Or.inr ⟨h1, hlm⟩)
                  · exact Or.inl ⟨hlm, by omega⟩)
          have hstep := (planeValLex_lt_across_edge hcr1 hcr2 hlocL).1 hcrv
          have hswap : planeValLex H[l']! H[m']! H[mL]! H[v]! =
              planeValLex H[l']! H[mL]! H[m']! H[v]! := by
            have hcrL : cross2D H[l']! H[mL]! H[m']! ≠ 0 := by
              rw [cross2D_swap23_lh]; exact neg_ne_zero.mpr hcr2.ne
            simp only [planeValLex, planeVal_swap23 _ _ _ _ _ hcrL]
          rw [hswap] at hstep
          exact Or.inr (lexLe_trans_lt hsub hstep)
      · cases R with
        | edge _ _ => exact hR.elim
        | tri lR mR rR RL RR =>
          have hvR' := hvR
          rcases hvR' with ⟨hlR, hrR, hlmR, hmRr, _, _, _⟩
          subst lR; subst rR
          have houtR : v < m' ∨ r' < v := by omega
          have hsub := ihR m' r' hvR hlcR hR hvlt houtR
          -- Compare root of R `(m', mR, r')` with `(l', m', r')` across `(m', r')`.
          have hcr1 : 0 < cross2D H[m']! H[r']! H[l']! := by
            rw [get_eq (by omega), get_eq hrk, get_eq (by omega)]
            exact cross2D_pos_of_cycOrder hH (by simpa using (by omega : m' < H.size))
              (by simpa using hrk) (by simpa using (by omega : l' < H.size))
              (Or.inr (Or.inr ⟨hlm, hmr⟩))
          have hcr2 : cross2D H[m']! H[r']! H[mR]! < 0 := by
            rw [get_eq (by omega), get_eq hrk, get_eq (by omega)]
            have hpos := cross2D_pos_of_chain hH hlmR hmRr (by simpa using hrk)
            rw [cross2D_swap23_lh]; linarith
          have hcrv : 0 < cross2D H[m']! H[r']! H[v]! := by
            rw [get_eq (by omega), get_eq hrk, get_eq hvlt]
            exact cross2D_pos_of_cycOrder hH (by simpa using (by omega : m' < H.size))
              (by simpa using hrk) (by simpa using hvlt)
              (by rcases hout with h1 | h2
                  · exact Or.inr (Or.inr ⟨by omega, hmr⟩)
                  · exact Or.inl ⟨hmr, h2⟩)
          have hlocR' : lexPos (orient3D H[m']! H[r']! H[l']! H[mR]!) := by
            rw [orient3D_cyc]; exact hlocR
          have hstep := (planeValLex_lt_across_edge hcr1 hcr2 hlocR').1 hcrv
          have hswap1 : planeValLex H[m']! H[r']! H[mR]! H[v]! =
              planeValLex H[m']! H[mR]! H[r']! H[v]! := by
            have hcrR : cross2D H[m']! H[mR]! H[r']! ≠ 0 := by
              rw [cross2D_swap23_lh]; exact neg_ne_zero.mpr hcr2.ne
            simp only [planeValLex, planeVal_swap23 _ _ _ _ _ hcrR]
          have hswap2 : planeValLex H[m']! H[r']! H[l']! H[v]! =
              planeValLex H[l']! H[m']! H[r']! H[v]! := by
            have hcr0 : cross2D H[l']! H[m']! H[r']! ≠ 0 := by
              rw [← cross2D_cyc_lh]; exact hcr1.ne'
            simp only [planeValLex, planeVal_cyc _ _ _ _ _ hcr0]
          rw [hswap1, hswap2] at hstep
          exact Or.inr (lexLe_trans_lt hsub hstep)
  intro hv hloc a b c v ht hvlt hout
  exact aux (ArcTri.tri l m r L R) l r hv hloc ht hvlt hout

/-- **Local → Global Lower-Hull Convexity**: in any valid locally convex triangulation `t` of
`[l, r]`, every triangle `(a, b, c)` in `t` satisfies
`planeValLex H[a] H[b] H[c] H[v] ≤_lex zLex H[v]`
for all `v ∈ [l, r]`, with strict inequality whenever `v ∉ {a, b, c}`. -/
theorem globalConvex_arc {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList) :
    ∀ {t : ArcTri} {l r : ℕ}, t.Valid H.size l r → t.LocallyConvex H →
      ∀ {a b c v : ℕ}, t.HasTri a b c → l ≤ v → v ≤ r →
        v ≠ a → v ≠ b → v ≠ c →
        lexPos (orient3D H[a]! H[b]! H[c]! H[v]!) := by
  have get_eq : ∀ {i : ℕ} (hi : i < H.size), H[i]! = H.toList[i]'(by simpa using hi) := by
    intro i hi
    simp [hi]
  intro t
  induction t with
  | edge _ _ => intro _ _ _ _ _ _ _ _ ht; exact ht.elim
  | tri l' m' r' L R ihL ihR =>
    intro l r hv hloc a b c v ht hlv hvr hva hvb hvc
    rcases hv with ⟨hl_eq, hr_eq, hlm, hmr, hrk, hvL, hvR⟩
    subst l; subst r
    rcases hloc with ⟨hlocL, hlocR, hlcL, hlcR⟩
    have hcrRoot : 0 < cross2D H[l']! H[m']! H[r']! := by
      rw [get_eq (by omega), get_eq (by omega), get_eq hrk]
      exact cross2D_pos_of_chain hH hlm hmr (by simpa using hrk)
    -- First establish that the root plane `(l', m', r')` is `≤_lex zLex H[v]` for all `v ∈ [l',
    -- r']`,
    -- strictly so when `v ∉ {l', m', r'}`.
    have hroot_lt : ∀ w, l' ≤ w → w ≤ r' → w ≠ l' → w ≠ m' → w ≠ r' →
        lexLt (planeValLex H[l']! H[m']! H[r']! H[w]!) (zLex H[w]!) := by
      intro w hlw hwr hwl hwm hwr'
      by_cases hwL : w < m'
      · cases L with
        | edge _ _ => rcases hvL with ⟨_, _, h1, _⟩; omega
        | tri lL mL rL LL LR =>
          have hvL' := hvL
          rcases hvL' with ⟨hlL, hrL, hlmL, hmLm, _, _, _⟩
          subst lL; subst rL
          have hcr2 : cross2D H[l']! H[m']! H[mL]! < 0 := by
            rw [get_eq (by omega), get_eq (by omega), get_eq (by omega)]
            have hp := cross2D_pos_of_chain hH hlmL hmLm (by simpa using (by omega : m' < H.size))
            rw [cross2D_swap23_lh]; linarith
          have hcrw : cross2D H[l']! H[m']! H[w]! < 0 := by
            rw [get_eq (by omega), get_eq (by omega), get_eq (by omega)]
            have hp := cross2D_pos_of_chain hH (by omega : l' < w) hwL
              (by simpa using (by omega : m' < H.size))
            rw [cross2D_swap23_lh]; linarith
          have hstep := (planeValLex_lt_across_edge hcrRoot hcr2 hlocL).2 hcrw
          have hcrL : 0 < cross2D H[l']! H[mL]! H[m']! := by
            rw [cross2D_swap23_lh]; linarith
          have hswap : planeValLex H[l']! H[m']! H[mL]! H[w]! =
              planeValLex H[l']! H[mL]! H[m']! H[w]! := by
            simp only [planeValLex, planeVal_swap23 _ _ _ _ _ hcrL.ne']
          rw [hswap] at hstep
          by_cases hwmL : w = mL
          · subst hwmL
            have hself : planeValLex H[l']! H[w]! H[m']! H[w]! = zLex H[w]! := by
              simp only [planeValLex, zLex, planeVal_self2 _ _ _ _ hcrL.ne']
            rwa [hself] at hstep
          · have hih := ihL hvL hlcL (Or.inl ⟨rfl, rfl, rfl⟩) hlw hwL.le hwl hwmL hwm
            have hz := (planeValLex_lt_zLex_iff hcrL).mpr hih
            exact lexLt_trans hstep hz
      · have hwR : m' < w := by omega
        cases R with
        | edge _ _ => rcases hvR with ⟨_, _, h1, _⟩; omega
        | tri lR mR rR RL RR =>
          have hvR' := hvR
          rcases hvR' with ⟨hlR, hrR, hlmR, hmRr, _, _, _⟩
          subst lR; subst rR
          have hcr1 : 0 < cross2D H[m']! H[r']! H[l']! := by
            rw [cross2D_cyc_lh]; exact hcrRoot
          have hcr2 : cross2D H[m']! H[r']! H[mR]! < 0 := by
            rw [get_eq (by omega), get_eq hrk, get_eq (by omega)]
            have hp := cross2D_pos_of_chain hH hlmR hmRr (by simpa using hrk)
            rw [cross2D_swap23_lh]; linarith
          have hcrw : cross2D H[m']! H[r']! H[w]! < 0 := by
            rw [get_eq (by omega), get_eq hrk, get_eq (by omega)]
            have hp := cross2D_pos_of_chain hH hwR (by omega : w < r') (by simpa using hrk)
            rw [cross2D_swap23_lh]; linarith
          have hlocR' : lexPos (orient3D H[m']! H[r']! H[l']! H[mR]!) := by
            rw [orient3D_cyc]; exact hlocR
          have hstep := (planeValLex_lt_across_edge hcr1 hcr2 hlocR').2 hcrw
          have hcrR : 0 < cross2D H[m']! H[mR]! H[r']! := by
            rw [cross2D_swap23_lh]; linarith
          have hswap1 : planeValLex H[m']! H[r']! H[mR]! H[w]! =
              planeValLex H[m']! H[mR]! H[r']! H[w]! := by
            simp only [planeValLex, planeVal_swap23 _ _ _ _ _ hcrR.ne']
          have hswap2 : planeValLex H[m']! H[r']! H[l']! H[w]! =
              planeValLex H[l']! H[m']! H[r']! H[w]! := by
            simp only [planeValLex, planeVal_cyc _ _ _ _ _ hcrRoot.ne']
          rw [hswap1, hswap2] at hstep
          by_cases hwmR : w = mR
          · subst hwmR
            have hself : planeValLex H[m']! H[w]! H[r']! H[w]! = zLex H[w]! := by
              simp only [planeValLex, zLex, planeVal_self2 _ _ _ _ hcrR.ne']
            rwa [hself] at hstep
          · have hih := ihR hvR hlcR (Or.inl ⟨rfl, rfl, rfl⟩) hwR.le hwr hwm hwmR hwr'
            have hz := (planeValLex_lt_zLex_iff hcrR).mpr hih
            exact lexLt_trans hstep hz
    have hroot_le : ∀ w, l' ≤ w → w ≤ r' →
        lexLe (planeValLex H[l']! H[m']! H[r']! H[w]!) (zLex H[w]!) := by
      intro w hlw hwr
      by_cases hwl : w = l'
      · subst hwl; left; simp [planeValLex, zLex, planeVal_self1]
      · by_cases hwm : w = m'
        · subst hwm; left; simp [planeValLex, zLex, planeVal_self2 _ _ _ _ hcrRoot.ne']
        · by_cases hwr' : w = r'
          · subst hwr'; left; simp [planeValLex, zLex, planeVal_self3 _ _ _ _ hcrRoot.ne']
          · exact Or.inr (hroot_lt w hlw hwr hwl hwm hwr')
    -- Now prove the theorem for `(a, b, c)`.
    rcases ht with ⟨rfl, rfl, rfl⟩ | hL | hR
    · exact (planeValLex_lt_zLex_iff hcrRoot).mp (hroot_lt v hlv hvr hva hvb hvc)
    · by_cases hv_in : v ≤ m'
      · exact ihL hvL hlcL hL hlv hv_in hva hvb hvc
      · have hmv : m' < v := by omega
        have hbnds := hasTri_bounds hvL hL
        have hcrABC : 0 < cross2D H[a]! H[b]! H[c]! := by
          rw [get_eq (by omega), get_eq (by omega), get_eq (by omega)]
          exact cross2D_pos_of_chain hH hbnds.2.1 hbnds.2.2.1
            (by simpa using (by omega : c < H.size))
        cases L with
        | edge _ _ => exact hL.elim
        | tri lL mL rL LL LR =>
          have hvL' := hvL
          rcases hvL' with ⟨hlL, hrL, hlmL, hmLm, _, _, _⟩
          subst lL; subst rL
          have hleL := plane_le_root_outside hH hvL hlcL hL (by omega) (Or.inr hmv)
          have hcr2 : cross2D H[l']! H[m']! H[mL]! < 0 := by
            rw [get_eq (by omega), get_eq (by omega), get_eq (by omega)]
            have hp := cross2D_pos_of_chain hH hlmL hmLm (by simpa using (by omega : m' < H.size))
            rw [cross2D_swap23_lh]; linarith
          have hcrv : 0 < cross2D H[l']! H[m']! H[v]! := by
            rw [get_eq (by omega), get_eq (by omega), get_eq (by omega)]
            exact cross2D_pos_of_chain hH hlm hmv (by simpa using (by omega : v < H.size))
          have hstep := (planeValLex_lt_across_edge hcrRoot hcr2 hlocL).1 hcrv
          have hcrL : cross2D H[l']! H[mL]! H[m']! ≠ 0 := by
            rw [cross2D_swap23_lh]; exact neg_ne_zero.mpr hcr2.ne
          have hswap : planeValLex H[l']! H[m']! H[mL]! H[v]! =
              planeValLex H[l']! H[mL]! H[m']! H[v]! := by
            simp only [planeValLex, planeVal_swap23 _ _ _ _ _ hcrL]
          rw [hswap] at hstep
          have hlt := lexLt_trans_le (lexLe_trans_lt hleL hstep) (hroot_le v hlv hvr)
          exact (planeValLex_lt_zLex_iff hcrABC).mp hlt
    · by_cases hv_in : m' ≤ v
      · exact ihR hvR hlcR hR hv_in hvr hva hvb hvc
      · have hvm : v < m' := by omega
        have hbnds := hasTri_bounds hvR hR
        have hcrABC : 0 < cross2D H[a]! H[b]! H[c]! := by
          rw [get_eq (by omega), get_eq (by omega), get_eq (by omega)]
          exact cross2D_pos_of_chain hH hbnds.2.1 hbnds.2.2.1
            (by simpa using (by omega : c < H.size))
        cases R with
        | edge _ _ => exact hR.elim
        | tri lR mR rR RL RR =>
          have hvR' := hvR
          rcases hvR' with ⟨hlR, hrR, hlmR, hmRr, _, _, _⟩
          subst lR; subst rR
          have hleR := plane_le_root_outside hH hvR hlcR hR (by omega) (Or.inl hvm)
          have hcr1 : 0 < cross2D H[m']! H[r']! H[l']! := by
            rw [cross2D_cyc_lh]; exact hcrRoot
          have hcr2 : cross2D H[m']! H[r']! H[mR]! < 0 := by
            rw [get_eq (by omega), get_eq hrk, get_eq (by omega)]
            have hp := cross2D_pos_of_chain hH hlmR hmRr (by simpa using hrk)
            rw [cross2D_swap23_lh]; linarith
          have hcrv : 0 < cross2D H[m']! H[r']! H[v]! := by
            rw [get_eq (by omega), get_eq hrk, get_eq (by omega)]
            exact cross2D_pos_of_cycOrder hH (by simpa using (by omega : m' < H.size))
              (by simpa using hrk) (by simpa using (by omega : v < H.size))
              (Or.inr (Or.inr ⟨hvm, hmr⟩))
          have hlocR' : lexPos (orient3D H[m']! H[r']! H[l']! H[mR]!) := by
            rw [orient3D_cyc]; exact hlocR
          have hstep := (planeValLex_lt_across_edge hcr1 hcr2 hlocR').1 hcrv
          have hcrR : cross2D H[m']! H[mR]! H[r']! ≠ 0 := by
            rw [cross2D_swap23_lh]; exact neg_ne_zero.mpr hcr2.ne
          have hswap1 : planeValLex H[m']! H[r']! H[mR]! H[v]! =
              planeValLex H[m']! H[mR]! H[r']! H[v]! := by
            simp only [planeValLex, planeVal_swap23 _ _ _ _ _ hcrR]
          have hswap2 : planeValLex H[m']! H[r']! H[l']! H[v]! =
              planeValLex H[l']! H[m']! H[r']! H[v]! := by
            simp only [planeValLex, planeVal_cyc _ _ _ _ _ hcrRoot.ne']
          rw [hswap1, hswap2] at hstep
          have hlt := lexLt_trans_le (lexLe_trans_lt hleR hstep) (hroot_le v hlv hvr)
          exact (planeValLex_lt_zLex_iff hcrABC).mp hlt

/-- Full global convexity on a complete triangulation of `[0, H.size - 1]`. -/
theorem globalConvex {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {t : ArcTri} (hv : t.Valid H.size 0 (H.size - 1)) (hloc : t.LocallyConvex H)
    {a b c v : ℕ} (ht : t.HasTri a b c) (hvlt : v < H.size)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) :
    lexPos (orient3D H[a]! H[b]! H[c]! H[v]!) :=
  globalConvex_arc hH hv hloc ht (Nat.zero_le v) (by omega) hva hvb hvc

end ArcTri

/-! ### Part 3: Exact `O(1)` Diagonal-Split Oracle -/

/-- Metadata for an internal diagonal `(u, v)` (`u < v`) of the convex `k`-gon `H`:
`wIn` is the third vertex of the adjacent triangle inside `[u, v]` (`u < wIn < v`), and `wOut` is
the third vertex of the adjacent triangle outside `[u, v]` (`wOut < u ∨ v < wOut`). -/
structure DiagInfo where
  /-- Lower endpoint index `u < v`. -/
  u : ℕ
  /-- Upper endpoint index `v > u`. -/
  v : ℕ
  /-- Third vertex of the incident triangle on the inside arc `[u, v]`. -/
  wIn : ℕ
  /-- Third vertex of the incident triangle on the outside arc `[v, u]`. -/
  wOut : ℕ

/-- Validity of `DiagInfo` relative to a full triangulation `t` of `H`. -/
@[expose] def DiagInfo.Valid (H : Array Point2D) (t : ArcTri) (d : DiagInfo) : Prop :=
  d.u < d.wIn ∧ d.wIn < d.v ∧ d.v < H.size ∧ d.wOut < H.size ∧
  (d.wOut < d.u ∨ d.v < d.wOut) ∧
  t.HasTri d.u d.wIn d.v ∧
  (if d.wOut < d.u then t.HasTri d.wOut d.u d.v else t.HasTri d.u d.v d.wOut)

/-- Constant-time (`1`-tick) diagonal-split decision oracle: returns `true` to descend into the
inside arc `[d.u, d.v]` and `false` to descend into the outside arc `[d.v, d.u]`. -/
noncomputable def diagonalGoInM (H : Array Point2D) (d : DiagInfo) (a b : ℝ) : TimeM ℕ Bool := do
  TimeM.tick 1
  let g : Point2D → ℝ := fun p ↦ diagramFn p (a, b)
  let pu := H[d.u]!
  let pv := H[d.v]!
  let pIn := if g pu ≤ g pv then H[d.u + 1]! else H[d.v - 1]!
  let pE := if g pu ≤ g pv then pu else pv
  let valIn := planeVal pu H[d.wIn]! pv pIn g
  pure (decide (valIn < g pE))

/-- **Exact Diagonal-Split Oracle Soundness Theorem**:
For any valid internal diagonal `d` of a locally convex lower-hull triangulation `t` of `H` and
any query `(a, b)`:
- if `(diagonalGoInM H d a b).ret = true`, then `min(g(H[u]), g(H[v])) ≤ g(H[w])` for EVERY
  vertex `w` on the outside arc (`w ≤ d.u ∨ d.v ≤ w`);
- if `(diagonalGoInM H d a b).ret = false`, then `min(g(H[u]), g(H[v])) ≤ g(H[w])` for EVERY
  vertex `w` on the inside arc (`d.u ≤ w ∧ w ≤ d.v`). -/
theorem diagonal_oracle_sound {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {t : ArcTri} (hv : t.Valid H.size 0 (H.size - 1)) (hloc : t.LocallyConvex H)
    {d : DiagInfo} (hd : d.Valid H t) (a b : ℝ) :
    let g : Point2D → ℝ := fun p ↦ diagramFn p (a, b)
    let pE := if g H[d.u]! ≤ g H[d.v]! then d.u else d.v
    (diagonalGoInM H d a b).time = 1 ∧
    ((diagonalGoInM H d a b).ret = true →
      ∀ w, w < H.size → (w ≤ d.u ∨ d.v ≤ w) → g H[pE]! ≤ g H[w]!) ∧
    ((diagonalGoInM H d a b).ret = false →
      ∀ w, d.u ≤ w → w ≤ d.v → g H[pE]! ≤ g H[w]!) := by
  have get_eq : ∀ {i : ℕ} (hi : i < H.size), H[i]! = H.toList[i]'(by simpa using hi) := by
    intro i hi; simp [hi]
  rcases hd with ⟨huwIn, hwInv, hvlt, hwOutlt, hout_pos, htriIn, htriOut⟩
  set g : Point2D → ℝ := fun p ↦ diagramFn p (a, b)
  set pE : ℕ := if g H[d.u]! ≤ g H[d.v]! then d.u else d.v
  have hpE_le_u : g H[pE]! ≤ g H[d.u]! := by
    simp only [pE]; split_ifs with h <;> linarith
  have hpE_le_v : g H[pE]! ≤ g H[d.v]! := by
    simp only [pE]; split_ifs with h <;> linarith
  have hcrIn : 0 < cross2D H[d.u]! H[d.wIn]! H[d.v]! := by
    rw [get_eq (by omega), get_eq (by omega), get_eq hvlt]
    exact cross2D_pos_of_chain hH huwIn hwInv (by simpa using hvlt)
  have hcrOut : 0 < cross2D H[d.u]! H[d.v]! H[d.wOut]! := by
    rw [get_eq (by omega), get_eq hvlt, get_eq hwOutlt]
    exact cross2D_pos_of_cycOrder hH (by simpa using (by omega : d.u < H.size))
      (by simpa using hvlt) (by simpa using hwOutlt)
      (by
        rcases hout_pos with h1 | h2
        · exact Or.inr (Or.inr ⟨h1, by omega⟩)
        · exact Or.inl ⟨by omega, h2⟩)
  -- Global lower-hull property for both planes with `g`:
  have hLin_le_g : ∀ w, w < H.size → planeVal H[d.u]! H[d.wIn]! H[d.v]! H[w]! g ≤ g H[w]! := by
    intro w hw
    by_cases hwu : w = d.u
    · subst hwu; rw [planeVal_self1]
    · by_cases hww : w = d.wIn
      · subst hww; rw [planeVal_self2 _ _ _ _ hcrIn.ne']
      · by_cases hwv : w = d.v
        · subst hwv; rw [planeVal_self3 _ _ _ _ hcrIn.ne']
        · have hpos := ArcTri.globalConvex hH hv hloc htriIn hw hwu hww hwv
          have hnn : 0 ≤ det3D H[d.u]! H[d.wIn]! H[d.v]! H[w]! g := by
            rw [show g = fun p ↦ diagramFn p (a, b) from rfl, det3D_diagramFn]
            exact lexPos_fst_nonneg hpos
          have hsub := sub_planeVal_mul H[d.u]! H[d.wIn]! H[d.v]! H[w]! g hcrIn.ne'
          nlinarith
  have hLout_le_g : ∀ w, w < H.size → planeVal H[d.u]! H[d.v]! H[d.wOut]! H[w]! g ≤ g H[w]! := by
    intro w hw
    by_cases hwu : w = d.u
    · subst hwu; rw [planeVal_self1]
    · by_cases hwv : w = d.v
      · subst hwv; rw [planeVal_self2 _ _ _ _ hcrOut.ne']
      · by_cases hww : w = d.wOut
        · subst hww; rw [planeVal_self3 _ _ _ _ hcrOut.ne']
        · have hpos : lexPos (orient3D H[d.u]! H[d.v]! H[d.wOut]! H[w]!) := by
            by_cases hlt : d.wOut < d.u
            · simp only [hlt, ↓reduceIte] at htriOut
              have h1 := ArcTri.globalConvex hH hv hloc htriOut hw hww hwu hwv
              simpa only [orient3D_cyc] using h1
            · simp only [hlt, ↓reduceIte] at htriOut
              exact ArcTri.globalConvex hH hv hloc htriOut hw hwu hwv hww
          have hnn : 0 ≤ det3D H[d.u]! H[d.v]! H[d.wOut]! H[w]! g := by
            rw [show g = fun p ↦ diagramFn p (a, b) from rfl, det3D_diagramFn]
            exact lexPos_fst_nonneg hpos
          have hsub := sub_planeVal_mul H[d.u]! H[d.v]! H[d.wOut]! H[w]! g hcrOut.ne'
          nlinarith
  -- Plane comparison across `(d.u, d.v)` on the outside arc (`cross2D u v s > 0`):
  have hLin_le_Lout : ∀ w, w < H.size → (w < d.u ∨ d.v < w) →
      planeVal H[d.u]! H[d.wIn]! H[d.v]! H[w]! g ≤ planeVal H[d.u]! H[d.v]! H[d.wOut]! H[w]! g := by
    intro w hw houtw
    have hcrIn' : cross2D H[d.u]! H[d.v]! H[d.wIn]! < 0 := by rw [cross2D_swap23_lh]; linarith
    have hcrw : 0 < cross2D H[d.u]! H[d.v]! H[w]! := by
      rw [get_eq (by omega), get_eq hvlt, get_eq hw]
      exact cross2D_pos_of_cycOrder hH (by simpa using (by omega : d.u < H.size))
        (by simpa using hvlt) (by simpa using hw)
        (by
          rcases houtw with h1 | h2
          · exact Or.inr (Or.inr ⟨h1, by omega⟩)
          · exact Or.inl ⟨by omega, h2⟩)
    have hdet_nn : 0 ≤ det3D H[d.u]! H[d.v]! H[d.wOut]! H[d.wIn]! g := by
      rw [show g = fun p ↦ diagramFn p (a, b) from rfl, det3D_diagramFn]
      have hpos : lexPos (orient3D H[d.u]! H[d.v]! H[d.wOut]! H[d.wIn]!) := by
        by_cases hlt : d.wOut < d.u
        · simp only [hlt, ↓reduceIte] at htriOut
          have h1 := ArcTri.globalConvex hH hv hloc htriOut (v := d.wIn) (by omega)
            (by omega) (by omega) (by omega)
          simpa only [orient3D_cyc] using h1
        · simp only [hlt, ↓reduceIte] at htriOut
          exact ArcTri.globalConvex hH hv hloc htriOut (v := d.wIn) (by omega)
            (by omega) (by omega) (by omega)
      exact lexPos_fst_nonneg hpos
    have hdiff := planeVal_diff_mul H[d.u]! H[d.v]! H[d.wOut]! H[d.wIn]! H[w]! g
      hcrOut.ne' hcrIn'.ne
    have hswap : planeVal H[d.u]! H[d.v]! H[d.wIn]! H[w]! g =
        planeVal H[d.u]! H[d.wIn]! H[d.v]! H[w]! g :=
      planeVal_swap23 _ _ _ _ _ hcrIn.ne'
    rw [hswap] at hdiff
    have hprod_neg : cross2D H[d.u]! H[d.v]! H[d.wOut]! * cross2D H[d.u]! H[d.v]! H[d.wIn]! < 0 :=
      mul_neg_of_pos_of_neg hcrOut hcrIn'
    have hrhs_nn : 0 ≤ cross2D H[d.u]! H[d.v]! H[w]! *
        det3D H[d.u]! H[d.v]! H[d.wOut]! H[d.wIn]! g := mul_nonneg hcrw.le hdet_nn
    nlinarith
  -- Define boundary neighbors `pIn` and `pOut` of `pE`.
  set pIn : ℕ := if g H[d.u]! ≤ g H[d.v]! then d.u + 1 else d.v - 1
  set pOut : ℕ := if g H[d.u]! ≤ g H[d.v]! then
      (if d.u = 0 then H.size - 1 else d.u - 1)
    else
      (if d.v + 1 < H.size then d.v + 1 else 0)
  have hpIn_bnds : d.u < pIn ∧ pIn < d.v := by
    simp only [pIn]; split_ifs <;> omega
  have hpOut_bnds : pOut < H.size ∧ (pOut < d.u ∨ d.v < pOut) := by
    simp only [pOut]; split_ifs <;> omega
  have hLin_u : planeVal H[d.u]! H[d.wIn]! H[d.v]! H[d.u]! g = g H[d.u]! := planeVal_self1 _ _ _ _
  have hLin_v : planeVal H[d.u]! H[d.wIn]! H[d.v]! H[d.v]! g = g H[d.v]! :=
    planeVal_self3 _ _ _ _ hcrIn.ne'
  have hLout_u : planeVal H[d.u]! H[d.v]! H[d.wOut]! H[d.u]! g = g H[d.u]! := planeVal_self1 _ _ _ _
  have hLout_v : planeVal H[d.u]! H[d.v]! H[d.wOut]! H[d.v]! g = g H[d.v]! :=
    planeVal_self2 _ _ _ _ hcrOut.ne'
  have hLin_pE : planeVal H[d.u]! H[d.wIn]! H[d.v]! H[pE]! g = g H[pE]! := by
    simp only [pE]
    split_ifs
    · exact hLin_u
    · exact hLin_v
  have hLout_pE : planeVal H[d.u]! H[d.v]! H[d.wOut]! H[pE]! g = g H[pE]! := by
    simp only [pE]
    split_ifs
    · exact hLout_u
    · exact hLout_v
  -- Cone elimination on the inside arc if `g H[pE]! ≤ planeVal ... H[pIn]! g`.
  have hcone_in : g H[pE]! ≤ planeVal H[d.u]! H[d.wIn]! H[d.v]! H[pIn]! g →
      ∀ w, d.u ≤ w → w ≤ d.v → g H[pE]! ≤ g H[w]! := by
    intro hge w hlw hwv
    by_cases hwu : w = d.u
    · subst hwu; exact hpE_le_u
    · by_cases hwv' : w = d.v
      · subst hwv'; exact hpE_le_v
      · by_cases hwin : w = pIn
        · subst hwin; exact hge.trans (hLin_le_g _ (by omega))
        · refine le_trans ?_ (hLin_le_g w (by omega))
          by_cases hcmp : g H[d.u]! ≤ g H[d.v]!
          · have hpE_eq : pE = d.u := by simp [pE, hcmp]
            have hpIn_eq : pIn = d.u + 1 := by simp [pIn, hcmp]
            have hcrB : 0 < cross2D H[d.u]! H[pIn]! H[d.v]! := by
              rw [get_eq (by omega), get_eq (by omega), get_eq hvlt]
              exact cross2D_pos_of_chain hH hpIn_bnds.1 hpIn_bnds.2 (by simpa using hvlt)
            have hexp := planeVal_cone_expand H[d.u]! H[d.wIn]! H[d.v]!
              H[d.u]! H[pIn]! H[d.v]! H[w]! g hcrIn.ne' hcrB.ne'
            have hα : 0 < cross2D H[d.u]! H[w]! H[d.v]! := by
              rw [get_eq (by omega), get_eq (by omega), get_eq hvlt]
              exact cross2D_pos_of_chain hH (by omega) (by omega) (by simpa using hvlt)
            have hβ : 0 < cross2D H[d.u]! H[pIn]! H[w]! := by
              rw [get_eq (by omega), get_eq (by omega), get_eq (by omega)]
              exact cross2D_pos_of_chain hH hpIn_bnds.1 (by omega)
                (by simpa using (by omega : w < H.size))
            have h1 : 0 ≤ cross2D H[d.u]! H[w]! H[d.v]! / cross2D H[d.u]! H[pIn]! H[d.v]! :=
              div_nonneg hα.le hcrB.le
            have h2 : 0 ≤ cross2D H[d.u]! H[pIn]! H[w]! / cross2D H[d.u]! H[pIn]! H[d.v]! :=
              div_nonneg hβ.le hcrB.le
            rw [hpE_eq] at hge ⊢
            rw [hLin_u, hLin_v] at hexp
            nlinarith
          · have hpE_eq : pE = d.v := by simp [pE, hcmp]
            have hpIn_eq : pIn = d.v - 1 := by simp [pIn, hcmp]
            have hcrB : 0 < cross2D H[d.v]! H[d.u]! H[pIn]! := by
              rw [get_eq hvlt, get_eq (by omega), get_eq (by omega)]
              exact cross2D_pos_of_cycOrder hH (by simpa using hvlt)
                (by simpa using (by omega : d.u < H.size))
                (by simpa using (by omega : pIn < H.size))
                (Or.inr (Or.inl ⟨hpIn_bnds.1, hpIn_bnds.2⟩))
            have hexp := planeVal_cone_expand H[d.u]! H[d.wIn]! H[d.v]!
              H[d.v]! H[d.u]! H[pIn]! H[w]! g hcrIn.ne' hcrB.ne'
            have hα : 0 < cross2D H[d.v]! H[w]! H[pIn]! := by
              rw [get_eq hvlt, get_eq (by omega), get_eq (by omega)]
              exact cross2D_pos_of_cycOrder hH (by simpa using hvlt)
                (by simpa using (by omega : w < H.size))
                (by simpa using (by omega : pIn < H.size))
                (Or.inr (Or.inl ⟨by omega, hpIn_bnds.2⟩))
            have hβ : 0 < cross2D H[d.v]! H[d.u]! H[w]! := by
              rw [get_eq hvlt, get_eq (by omega), get_eq (by omega)]
              exact cross2D_pos_of_cycOrder hH (by simpa using hvlt)
                (by simpa using (by omega : d.u < H.size))
                (by simpa using (by omega : w < H.size))
                (Or.inr (Or.inl ⟨by omega, by omega⟩))
            have h1 : 0 ≤ cross2D H[d.v]! H[w]! H[pIn]! / cross2D H[d.v]! H[d.u]! H[pIn]! :=
              div_nonneg hα.le hcrB.le
            have h2 : 0 ≤ cross2D H[d.v]! H[d.u]! H[w]! / cross2D H[d.v]! H[d.u]! H[pIn]! :=
              div_nonneg hβ.le hcrB.le
            rw [hpE_eq] at hge ⊢
            rw [hLin_u, hLin_v] at hexp
            nlinarith
  -- Cone elimination on the outside arc if `g H[pE]! ≤ planeVal ... H[pOut]! g`.
  have hcone_out : g H[pE]! ≤ planeVal H[d.u]! H[d.v]! H[d.wOut]! H[pOut]! g →
      ∀ w, w < H.size → (w ≤ d.u ∨ d.v ≤ w) → g H[pE]! ≤ g H[w]! := by
    intro hge w hw houtw
    by_cases hwu : w = d.u
    · subst hwu; exact hpE_le_u
    · by_cases hwv' : w = d.v
      · subst hwv'; exact hpE_le_v
      · by_cases hwout : w = pOut
        · subst hwout; exact hge.trans (hLout_le_g _ hpOut_bnds.1)
        · refine le_trans ?_ (hLout_le_g w hw)
          by_cases hcmp : g H[d.u]! ≤ g H[d.v]!
          · have hpE_eq : pE = d.u := by simp [pE, hcmp]
            have hcycB : cycOrder d.u d.v pOut := by
              rcases hpOut_bnds.2 with h1 | h2
              · exact Or.inr (Or.inr ⟨h1, by omega⟩)
              · exact Or.inl ⟨by omega, h2⟩
            have hcrB : 0 < cross2D H[d.u]! H[d.v]! H[pOut]! := by
              rw [get_eq (by omega), get_eq hvlt, get_eq hpOut_bnds.1]
              exact cross2D_pos_of_cycOrder hH (by simpa using (by omega : d.u < H.size))
                (by simpa using hvlt) (by simpa using hpOut_bnds.1) hcycB
            have hexp := planeVal_cone_expand H[d.u]! H[d.v]! H[d.wOut]!
              H[d.u]! H[d.v]! H[pOut]! H[w]! g hcrOut.ne' hcrB.ne'
            have hcycα : cycOrder d.u w pOut := by
              simp only [pOut, hcmp, ↓reduceIte] at hwout ⊢
              split_ifs at hwout ⊢ with hu0
              · exact Or.inl ⟨by omega, by omega⟩
              · rcases houtw with h1 | h2
                · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
                · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
            have hcycβ : cycOrder d.u d.v w := by
              rcases houtw with h1 | h2
              · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
              · exact Or.inl ⟨by omega, by omega⟩
            have hα : 0 < cross2D H[d.u]! H[w]! H[pOut]! := by
              rw [get_eq (by omega), get_eq hw, get_eq hpOut_bnds.1]
              exact cross2D_pos_of_cycOrder hH (by simpa using (by omega : d.u < H.size))
                (by simpa using hw) (by simpa using hpOut_bnds.1) hcycα
            have hβ : 0 < cross2D H[d.u]! H[d.v]! H[w]! := by
              rw [get_eq (by omega), get_eq hvlt, get_eq hw]
              exact cross2D_pos_of_cycOrder hH (by simpa using (by omega : d.u < H.size))
                (by simpa using hvlt) (by simpa using hw) hcycβ
            have h1 : 0 ≤ cross2D H[d.u]! H[w]! H[pOut]! / cross2D H[d.u]! H[d.v]! H[pOut]! :=
              div_nonneg hα.le hcrB.le
            have h2 : 0 ≤ cross2D H[d.u]! H[d.v]! H[w]! / cross2D H[d.u]! H[d.v]! H[pOut]! :=
              div_nonneg hβ.le hcrB.le
            rw [hpE_eq] at hge ⊢
            rw [hLout_u, hLout_v] at hexp
            nlinarith
          · have hpE_eq : pE = d.v := by simp [pE, hcmp]
            have hcycB : cycOrder d.v pOut d.u := by
              rcases hpOut_bnds.2 with h1 | h2
              · exact Or.inr (Or.inl ⟨h1, by omega⟩)
              · exact Or.inr (Or.inr ⟨by omega, h2⟩)
            have hcrB : 0 < cross2D H[d.v]! H[pOut]! H[d.u]! := by
              rw [get_eq hvlt, get_eq hpOut_bnds.1, get_eq (by omega)]
              exact cross2D_pos_of_cycOrder hH (by simpa using hvlt)
                (by simpa using hpOut_bnds.1) (by simpa using (by omega : d.u < H.size)) hcycB
            have hexp := planeVal_cone_expand H[d.u]! H[d.v]! H[d.wOut]!
              H[d.v]! H[pOut]! H[d.u]! H[w]! g hcrOut.ne' hcrB.ne'
            have hcycα : cycOrder d.v w d.u := by
              rcases houtw with h1 | h2
              · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
            have hcycβ : cycOrder d.v pOut w := by
              simp only [pOut, hcmp, ↓reduceIte] at hwout ⊢
              split_ifs at hwout ⊢ with hv1
              · rcases houtw with h1 | h2
                · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
                · exact Or.inl ⟨by omega, by omega⟩
              · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            have hα : 0 < cross2D H[d.v]! H[w]! H[d.u]! := by
              rw [get_eq hvlt, get_eq hw, get_eq (by omega)]
              exact cross2D_pos_of_cycOrder hH (by simpa using hvlt)
                (by simpa using hw) (by simpa using (by omega : d.u < H.size)) hcycα
            have hβ : 0 < cross2D H[d.v]! H[pOut]! H[w]! := by
              rw [get_eq hvlt, get_eq hpOut_bnds.1, get_eq hw]
              exact cross2D_pos_of_cycOrder hH (by simpa using hvlt)
                (by simpa using hpOut_bnds.1) (by simpa using hw) hcycβ
            have h1 : 0 ≤ cross2D H[d.v]! H[w]! H[d.u]! / cross2D H[d.v]! H[pOut]! H[d.u]! :=
              div_nonneg hα.le hcrB.le
            have h2 : 0 ≤ cross2D H[d.v]! H[pOut]! H[w]! / cross2D H[d.v]! H[pOut]! H[d.u]! :=
              div_nonneg hβ.le hcrB.le
            rw [hpE_eq] at hge ⊢
            rw [hLout_u, hLout_v] at hexp
            nlinarith
  -- Crossing-diagonal lemma: `planeVal_in(pIn) < g(pE)` implies `g(pE) ≤ planeVal_out(pOut)`!
  have hnot_both : planeVal H[d.u]! H[d.wIn]! H[d.v]! H[pIn]! g < g H[pE]! →
      g H[pE]! ≤ planeVal H[d.u]! H[d.v]! H[d.wOut]! H[pOut]! g := by
    intro hltIn
    by_contra hltOut_neg
    have hltOut : planeVal H[d.u]! H[d.v]! H[d.wOut]! H[pOut]! g < g H[pE]! := not_le.mp hltOut_neg
    have hIn_pOut : planeVal H[d.u]! H[d.wIn]! H[d.v]! H[pOut]! g < g H[pE]! :=
      lt_of_le_of_lt (hLin_le_Lout pOut hpOut_bnds.1 hpOut_bnds.2) hltOut
    set A := H[d.u]!; set B := H[pIn]!; set C := H[d.v]!; set D := H[pOut]!
    have hd1 : 0 < cross2D A B C := by
      rw [show A = H[d.u]! from rfl, show B = H[pIn]! from rfl, show C = H[d.v]! from rfl]
      rw [get_eq (by omega), get_eq (by omega), get_eq hvlt]
      exact cross2D_pos_of_chain hH hpIn_bnds.1 hpIn_bnds.2 (by simpa using hvlt)
    have hd2 : 0 < cross2D A C D := by
      rw [show A = H[d.u]! from rfl, show C = H[d.v]! from rfl, show D = H[pOut]! from rfl]
      rw [get_eq (by omega), get_eq hvlt, get_eq hpOut_bnds.1]
      exact cross2D_pos_of_cycOrder hH (by simpa using (by omega : d.u < H.size))
        (by simpa using hvlt) (by simpa using hpOut_bnds.1)
        (by rcases hpOut_bnds.2 with h1 | h2
            · exact Or.inr (Or.inr ⟨h1, by omega⟩)
            · exact Or.inl ⟨by omega, h2⟩)
    have hd3 : 0 < cross2D B C D := by
      rw [show B = H[pIn]! from rfl, show C = H[d.v]! from rfl, show D = H[pOut]! from rfl]
      rw [get_eq (by omega), get_eq hvlt, get_eq hpOut_bnds.1]
      exact cross2D_pos_of_cycOrder hH (by simpa using (by omega : pIn < H.size))
        (by simpa using hvlt) (by simpa using hpOut_bnds.1)
        (by rcases hpOut_bnds.2 with h1 | h2
            · exact Or.inr (Or.inr ⟨by omega, hpIn_bnds.2⟩)
            · exact Or.inl ⟨hpIn_bnds.2, h2⟩)
    have hd4 : 0 < cross2D D A B := by
      rw [show D = H[pOut]! from rfl, show A = H[d.u]! from rfl, show B = H[pIn]! from rfl]
      rw [get_eq hpOut_bnds.1, get_eq (by omega), get_eq (by omega)]
      exact cross2D_pos_of_cycOrder hH (by simpa using hpOut_bnds.1)
        (by simpa using (by omega : d.u < H.size))
        (by simpa using (by omega : pIn < H.size))
        (by rcases hpOut_bnds.2 with h1 | h2
            · exact Or.inl ⟨h1, hpIn_bnds.1⟩
            · exact Or.inr (Or.inl ⟨hpIn_bnds.1, by omega⟩))
    have hq := quad_diag_intersect A B C D
    set S := cross2D A C D + cross2D A B C
    have hS : 0 < S := by linarith
    set τ := cross2D A B C / S
    set θ := cross2D D A B / S
    have h1τ : 1 - τ = cross2D A C D / S := by simp only [τ, S]; field_simp [hS.ne']; ring
    have h1θ : 1 - θ = cross2D B C D / S := by simp only [θ, S, hq.1]; field_simp [hS.ne']; ring
    have hq_eq : ((1 - τ) * B.1 + τ * D.1, (1 - τ) * B.2 + τ * D.2) =
        ((1 - θ) * A.1 + θ * C.1, (1 - θ) * A.2 + θ * C.2) := by
      ext
      · dsimp only; rw [h1τ, h1θ]; simp only [τ, θ]; field_simp [hS.ne']; exact hq.2.1
      · dsimp only; rw [h1τ, h1θ]; simp only [τ, θ]; field_simp [hS.ne']; exact hq.2.2
    have hval1 := planeVal_affine_comb A H[d.wIn]! C B D τ g
    have hval2 := planeVal_affine_comb A H[d.wIn]! C A C θ g
    rw [hq_eq] at hval1
    have heq_val : (1 - τ) * planeVal A H[d.wIn]! C B g + τ * planeVal A H[d.wIn]! C D g =
        (1 - θ) * planeVal A H[d.wIn]! C A g + θ * planeVal A H[d.wIn]! C C g := by
      linarith
    rw [hLin_u, hLin_v] at heq_val
    have hτ0 : 0 < τ := div_pos hd1 hS
    have h1τ0 : 0 < 1 - τ := by rw [h1τ]; exact div_pos hd2 hS
    have hθ0 : 0 < θ := div_pos hd4 hS
    have h1θ0 : 0 < 1 - θ := by rw [h1θ]; exact div_pos hd3 hS
    nlinarith
  have hret_eq : (diagonalGoInM H d a b).ret =
      decide (planeVal H[d.u]! H[d.wIn]! H[d.v]! H[pIn]! g < g H[pE]!) := by
    simp only [diagonalGoInM, TimeM.ret_bind, TimeM.ret_pure, g, pIn, pE]
    by_cases hcmp : diagramFn H[d.u]! (a, b) ≤ diagramFn H[d.v]! (a, b) <;>
      simp [hcmp]
  refine ⟨by simp [diagonalGoInM], ?_, ?_⟩
  · intro htrue
    rw [hret_eq, decide_eq_true_eq] at htrue
    exact hcone_out (hnot_both htrue)
  · intro hfalse
    rw [hret_eq, decide_eq_false_iff_not, not_lt] at hfalse
    exact hcone_in hfalse


end Papers.arxiv_2007_08123
